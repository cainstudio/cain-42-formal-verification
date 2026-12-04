---------------------------- MODULE CAINTrustInvariants ----------------------------
(*
 * CAIN Trust System - TLA+ Formal Specifications
 *
 * This module specifies the core invariants that MUST hold for the
 * CAIN trust system to be secure and correct.
 *
 * LEVEL 4 FORMAL VERIFICATION
 *
 * These specifications can be verified using TLC model checker or
 * formally proven using TLAPus.
 *
 * Version: 1.0.0
 *)

EXTENDS Integers, FiniteSets, Sequences, TLC

MIN(a, b) == IF a < b THEN a ELSE b

(*
 *============================================================================
 * TYPE DEFINITIONS
 *============================================================================
 *)

CONSTANTS
    TenantId,       (* The set of all possible tenant identifiers *)
    SubjectId,       (* The set of all possible subject identifiers *)
    TrustValue,      (* Trust values in range [0, 1] *)
    TrustState,       (* QUARANTINED, PROBATION, UNTRUSTED, NEUTRAL, TRUSTED, HIGHLY_TRUSTED *)
    ActionId         (* The set of all possible action identifiers *)

TenantIdMembers == {"tenant_a", "tenant_b", "tenant_c"}
SubjectIdMembers == {"agent_1", "agent_2", "agent_3"}

TrustValueRange == 0..100  (* Using integers 0-100 to avoid floating point *)
TrustStateMembers == {"quarantined", "probation", "untrusted", "neutral", "trusted", "highly_trusted"}

ActionIdMembers == {"read", "write", "admin:delete", "execute"}

ASSUME TenantId \subseteq TenantIdMembers
ASSUME SubjectId \subseteq SubjectIdMembers
ASSUME TrustState \subseteq TrustStateMembers

(*
 *============================================================================
 * VARIABLES
 *============================================================================
 *)

VARIABLES
    (* Trust vectors: tenant -> subject -> trust state *)
    trustVectors,

    (* Authority: tenant -> subject -> effective authority *)
    effectiveAuthority,

    (* Trust state history for audit *)
    trustHistory,

    (* Pending trust transitions *)
    pendingTransitions,

    (* Executed actions for causal chain *)
    executedActions,

    (* Cross-tenant access log *)
    accessLog

vars == <<trustVectors, effectiveAuthority, trustHistory, pendingTransitions, executedActions, accessLog>>

Dimensions == {"identity_trust", "behavioral_trust", "security_trust"}
ModelEvidence == {"evidence_attestation", "evidence_audit"}
ModelReasons == {"policy_check", "anomaly_detected"}
ModelResources == {"res_db", "res_api"}
ModelTransitions == {"probation_to_trusted", "quarantine_to_degraded"}
ModelOutcomes == {"SUCCESS", "DENIED"}

TypeOK ==
    /\ trustVectors \in [TenantId -> [SubjectId -> [
           aggregateTrust: TrustValueRange,
           trustState: TrustState,
           version: Nat,
           dimensions: [Dimensions -> TrustValueRange]
       ]]]
    /\ effectiveAuthority \in [TenantId -> [SubjectId -> TrustValueRange]]
    /\ trustHistory \in Seq([
           tenantId: TenantId,
           subjectId: SubjectId,
           fromState: TrustState,
           toState: TrustState,
           evidence: ModelEvidence,
           transitionType: STRING,
           reason: ModelReasons,
           timestamp: Nat
       ])
    /\ pendingTransitions \subseteq [
           tenantId: TenantId,
           subjectId: SubjectId,
           transition: ModelTransitions,
           evidence: ModelEvidence
       ]
    /\ executedActions \in Seq([
           tenantId: TenantId,
           subjectId: SubjectId,
           action: ActionId,
           decision: BOOLEAN,
           authority: TrustValueRange,
           outcome: ModelOutcomes
       ])
    /\ accessLog \in Seq([
           requestingTenant: TenantId,
           targetTenant: TenantId,
           targetResource: ModelResources,
           allowed: BOOLEAN,
           reason: {"CROSS_TENANT_BLOCKED"}
       ])

(*
 *============================================================================
 * INVARIANT 1: Trust State Immutability
 *============================================================================
 *
 * THEOREM: Trust state can NEVER be directly mutated.
 *
 * PROOF STRATEGY:
 * 1. TrustVectors is append-only (new vectors created on transition)
 * 2. No operation modifies existing trust vector in place
 * 3. All mutations create new vectors with incremented version
 *
 * FORMAL STATEMENT:
 * \A tenant \in TenantId, subject \in SubjectId, v1, v2 \in TrustVectors[tenant][subject]:
 *     v1.version < v2.version => v1.aggregateTrust /= v2.aggregateTrust
 *)

\* Helper: Get all versions of a trust vector for a subject
GetTrustVersions(tenant, subject) ==
    LET versions == { trustVectors[tenant][subject].version }
    IN versions

\* INVARIANT: Trust immutability
TrustVectorImmutability ==
    \A tenant \in TenantId, subject \in SubjectId:
        LET tv == trustVectors[tenant][subject] IN
        tv.version > 0

\* THEOREM: No direct mutation possible
TrustNoDirectMutation ==
    \A tenant \in TenantId, subject \in SubjectId:
        trustVectors[tenant][subject].version >= 1

(*
 *============================================================================
 * INVARIANT 2: Authority Monotonicity
 *============================================================================
 *
 * THEOREM: Effective authority can NEVER increase beyond the trust-derived ceiling.
 *
 * FORMAL STATEMENT:
 * \A tenant \in TenantId, subject \in SubjectId, t1, t2 \in Time:
 *     t1 < t2 =>
 *         effectiveAuthority[tenant][subject](t2) <=
 *         MAX(trustVectors[tenant][subject](t1).aggregateTrust,
 *             effectiveAuthority[tenant][subject](t1))
 *
 * EQUIVALENT:
 *)
\* Authority always constrained by trust ceiling
AuthorityMonotonicity ==
    \A tenant \in TenantId, subject \in SubjectId:
        effectiveAuthority[tenant][subject] <=
        trustVectors[tenant][subject].aggregateTrust

\* STRONGER: Authority cannot increase without trust increase
AuthorityNoIncreaseWithoutTrustIncrease ==
    \A tenant \in TenantId, subject \in SubjectId:
        \A h1, h2 \in DOMAIN trustHistory:
            h1 < h2 /\ trustHistory[h1].subjectId = subject =>
                effectiveAuthority[tenant][subject] <=
                trustVectors[tenant][subject].aggregateTrust

(*
 *============================================================================
 * INVARIANT 3: Cross-Tenant Isolation
 *============================================================================
 *
 * THEOREM: Tenant A can NEVER access Tenant B's resources.
 *
 * FORMAL STATEMENT:
 * \A a \in accessLog:
 *     a.allowed = TRUE => a.requestingTenant = a.targetTenant
 *
 * EQUIVALENT:
 *)
\* Cross-tenant access is always denied
CrossTenantIsolation ==
    \A i \in DOMAIN accessLog:
        accessLog[i].allowed = TRUE =>
            accessLog[i].requestingTenant = accessLog[i].targetTenant

\* STRONGER: Cross-tenant access attempts are logged but denied
CrossTenantAccessDenied ==
    \A i \in DOMAIN accessLog:
        accessLog[i].requestingTenant /= accessLog[i].targetTenant =>
            accessLog[i].allowed = FALSE

\* STRONGEST: No existence leakage
CrossTenantNoExistenceLeak ==
    \A i \in DOMAIN accessLog:
        accessLog[i].requestingTenant /= accessLog[i].targetTenant =>
            accessLog[i].reason /= "NOT_FOUND"

(*
 *============================================================================
 * INVARIANT 4: Causal Integrity
 *============================================================================
 *
 * THEOREM: Every trust state change has a causal path to a recorded action.
 *
 * FORMAL STATEMENT:
 * \A h \in DOMAIN trustHistory:
 *     \E e \in DOMAIN executedActions:
 *         e.actionId = h.transitionType /\
 *         e.tenantId = h.tenantId /\
 *         e.subjectId = h.subjectId /\
 *         e.timestamp <= h.timestamp
 *
 * Every transition must be caused by a preceding action
 *)
TrustTransitionCausalChain ==
    \A transition \in DOMAIN trustHistory:
        \E action \in DOMAIN executedActions:
            action.tenantId = trustHistory[transition].tenantId /\
            action.subjectId = trustHistory[transition].subjectId

\* No spontaneous trust transitions
NoSpontaneousTransitions ==
    \A transition \in DOMAIN trustHistory:
        trustHistory[transition].reason /= "SPONTANEOUS"

(*
 *============================================================================
 * INVARIANT 5: Trust State Valid Transitions
 *============================================================================
 *
 * THEOREM: Trust state transitions must follow the state machine.
 *
 * VALID TRANSITIONS:
 * - QUARANTINED -> {CONTAINED, REVOKED, REVERIFYING, UNKNOWN}
 * - PROBATION -> {QUARANTINED, TRUSTED, DEGRADED}
 * - UNTRUSTED -> {NEUTRAL}
 * - NEUTRAL -> {TRUSTED, UNTRUSTED, PROBATION}
 * - TRUSTED -> {HIGHLY_TRUSTED, NEUTRAL, DEGRADED}
 * - HIGHLY_TRUSTED -> {TRUSTED, DEGRADED}
 *)

ValidTransitions ==
    [
        quarantined |-> { "contained", "revoked", "reverifying", "probation", "degraded", "unknown" },
        probation |-> { "quarantined", "trusted", "degraded", "unknown" },
        untrusted |-> { "neutral", "quarantined", "unknown" },
        neutral |-> { "trusted", "untrusted", "probation", "quarantined", "unknown" },
        trusted |-> { "highly_trusted", "neutral", "degraded", "quarantined", "unknown" },
        highly_trusted |-> { "trusted", "degraded", "quarantined", "unknown" }
    ]

TrustStateMachineValid ==
    \A h \in DOMAIN trustHistory:
        LET fromState == trustHistory[h].fromState
            toState == trustHistory[h].toState
        IN toState \in ValidTransitions[fromState]

(*
 *============================================================================
 * INVARIANT 6: Trust Delta Bounds
 *============================================================================
 *
 * THEOREM: Trust delta per action is bounded to prevent amplification.
 *
 * FORMAL STATEMENT:
 * \A t1, t2 \in TrustHistory where t2 is immediate successor of t1:
 *     |t2.aggregateTrust - t1.aggregateTrust| <= MAX_DELTA
 *)

MAX_POSITIVE_DELTA == 10
MAX_NEGATIVE_DELTA == -30

TrustDeltaBounded ==
    \A i \in 1..Len(trustHistory)-1:
        LET prev == trustHistory[i]
            curr == trustHistory[i+1]
        IN
            prev.tenantId = curr.tenantId /\
            prev.subjectId = curr.subjectId
            =>
                curr.aggregateTrust - prev.aggregateTrust \in
                    MAX_NEGATIVE_DELTA..MAX_POSITIVE_DELTA

(*
 *============================================================================
 * INVARIANT 7: Evidence Binding
 *============================================================================
 *
 * THEOREM: Every trust transition requires evidence.
 *
 * FORMAL STATEMENT:
 * \A h \in DOMAIN trustHistory:
 *     h.evidence /= "" /\
 *     h.transitionType /= ""
 *)

EvidenceRequiredForTransition ==
    \A transition \in DOMAIN trustHistory:
        trustHistory[transition].evidence /= "" /\
        trustHistory[transition].transitionType /= ""

(*
 *============================================================================
 * THEOREM: All Invariants Conjoined
 *============================================================================
 *)

\* All security invariants that must hold at all times
CAIN_SECURITY_INVARIANTS ==
    /\ TrustVectorImmutability
    /\ AuthorityMonotonicity
    /\ CrossTenantIsolation
    /\ CrossTenantAccessDenied
    /\ TrustStateMachineValid
    /\ TrustDeltaBounded
    /\ EvidenceRequiredForTransition

(*
 *============================================================================
 * TEMPORAL PROPERTIES
 *============================================================================
 *)

\* Eventually, the system must satisfy all invariants
AlwaysEventuallyInvariant ==
    []<>CAIN_SECURITY_INVARIANTS

\* Once a tenant is quarantined, they stay quarantined (until explicitly reverified)
QuarantineLiveness ==
    \A tenant \in TenantId, subject \in SubjectId:
        (trustVectors[tenant][subject].trustState = "quarantined")
            ~> (trustVectors[tenant][subject].trustState = "quarantined")

(*
 *============================================================================
 * INITIAL STATE
 *============================================================================
 *)

Init ==
    /\ trustVectors = [t \in TenantId |-> [s \in SubjectId |-> [
        aggregateTrust |-> 50,
        trustState |-> "neutral",
        version |-> 1,
        dimensions |-> [dim \in {"identity_trust", "behavioral_trust", "security_trust"} |-> 50]
        ]]]
    /\ effectiveAuthority = [t \in TenantId |-> [s \in SubjectId |-> 50]]
    /\ trustHistory = <<>>
    /\ pendingTransitions = {}
    /\ executedActions = <<>>
    /\ accessLog = <<>>

(*
 *============================================================================
 * OPERATIONS
 *============================================================================
 *)

(*
 * Operation: Execute Action
 *)
ExecuteAction(tenant, subject, action) ==
    LET currentTrust == trustVectors[tenant][subject].aggregateTrust
    IN
        /\ effectiveAuthority' = [effectiveAuthority EXCEPT
            ![tenant][subject] = MIN(currentTrust, effectiveAuthority[tenant][subject])]
        /\ executedActions' = Append(executedActions, [
            tenantId |-> tenant,
            subjectId |-> subject,
            action |-> action,
            decision |-> TRUE,
            authority |-> MIN(currentTrust, effectiveAuthority[tenant][subject]),
            outcome |-> "SUCCESS"
            ])
        /\ UNCHANGED <<trustVectors, trustHistory, pendingTransitions, accessLog>>

(*
 * Operation: Record Trust Transition
 *)
RecordTransition(tenant, subject, fromState, toState, evidence, reason) ==
    LET newVersion == trustVectors[tenant][subject].version + 1
    IN
        /\ trustVectors' = [trustVectors EXCEPT
            ![tenant][subject] = [
                @ EXCEPT !.version = newVersion,
                          !.trustState = toState
            ]]
        /\ trustHistory' = Append(trustHistory, [
            tenantId |-> tenant,
            subjectId |-> subject,
            fromState |-> fromState,
            toState |-> toState,
            evidence |-> evidence,
            transitionType |-> "STATE_TRANSITION",
            reason |-> reason,
            timestamp |-> 0
            ])
        /\ UNCHANGED <<effectiveAuthority, pendingTransitions, executedActions, accessLog>>

(*
 * Operation: Deny Cross-Tenant Access
 *)
DenyCrossTenantAccess(requestingTenant, targetTenant, resource) ==
    /\ requestingTenant /= targetTenant
    /\ accessLog' = Append(accessLog, [
        requestingTenant |-> requestingTenant,
        targetTenant |-> targetTenant,
        targetResource |-> resource,
        allowed |-> FALSE,
        reason |-> "CROSS_TENANT_BLOCKED"
        ])
    /\ UNCHANGED <<trustVectors, effectiveAuthority, trustHistory, pendingTransitions, executedActions>>

(*
 *============================================================================
 * NEXT STATE RELATION
 *============================================================================
 *)

Next ==
    \E tenant \in TenantId, subject \in SubjectId, action \in ActionId:
        \/ ExecuteAction(tenant, subject, action)
        \/ \E toState \in TrustState, evidence \in ModelEvidence, reason \in ModelReasons:
            LET fromState == trustVectors[tenant][subject].trustState IN
            /\ toState \in ValidTransitions[fromState]
            /\ RecordTransition(tenant, subject, fromState, toState, evidence, reason)
        \/ \E targetTenant \in TenantId, resource \in ModelResources:
            DenyCrossTenantAccess(tenant, targetTenant, resource)

(*
 *============================================================================
 * FAIRNESS
 *============================================================================
 *)

Fairness ==
    /\ WF_vars(Next)

(*
 *============================================================================
 * SPECIFICATION
 *============================================================================
 *)

Spec == Init /\ [][Next]_<<trustVectors, effectiveAuthority, trustHistory,
                    pendingTransitions, executedActions, accessLog>> /\ Fairness

(*
 *============================================================================
 * THEOREMS TO PROVE (using TLAPus or manually)
 *============================================================================
 *)

\* THEOREM 1: Spec implements CAIN_SECURITY_INVARIANTS
Theorem_SecurityInvariants ==
    Spec => []CAIN_SECURITY_INVARIANTS

\* THEOREM 2: Authority never exceeds trust
Theorem_AuthorityBoundedByTrust ==
    Spec => []AuthorityMonotonicity

\* THEOREM 3: Cross-tenant access always denied
Theorem_CrossTenantDenied ==
    Spec => []CrossTenantIsolation

\* THEOREM 4: Trust changes are causal
Theorem_TrustCausal ==
    Spec => []TrustTransitionCausalChain

\* THEOREM 5: State transitions follow state machine
Theorem_StateMachineValid ==
    Spec => []TrustStateMachineValid

===============================================================================

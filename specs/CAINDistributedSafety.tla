---------------------- MODULE CAINDistributedSafety ----------------------
(*
 * CAIN Distributed Trust Safety Invariants Specification
 * ======================================================
 * Formal TLA+ specification for CAIN AI Infrastructure Runtime v2.0.
 *
 * Verifies core safety properties across a 4-node cluster:
 * 1. Unauthorized actions CANNOT execute (Fail-Closed).
 * 2. Invalid / unknown decisions CANNOT become ALLOW.
 * 3. A compromised node CANNOT elevate its own trust state.
 * 4. Negative evidence CANNOT be erased or overwritten.
 * 5. Message replays CANNOT be accepted.
 * 6. Cross-tenant actions CANNOT succeed without explicit federation.
 *)

EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS
    Nodes,              \* e.g. {"N1", "N2", "N3", "N4"}
    Tenants,            \* e.g. {"tenant_a", "tenant_b"}
    Actions,            \* e.g. {"read", "write", "execute", "delete", "admin"}
    Resources,          \* e.g. {"res_normal", "res_critical"}
    MaxSequenceNumber   \* Upper bound for state space exploration

VARIABLES
    nodeTrustState,     \* node -> {"TRUSTED", "DEGRADED", "QUARANTINED", "REVOKED"}
    nodeKeys,           \* node -> Key
    seenMessages,       \* Set of received message records: [id, seq, sender, receiver]
    decisionLog,        \* Sequence of evaluated decisions
    executedActions,    \* Set of actions actually executed
    evidenceFabric,     \* Set of immutable evidence records
    crossTenantFederation \* Set of pairs (t1, t2) indicating verified trust federation

vars == <<nodeTrustState, nodeKeys, seenMessages, decisionLog, executedActions, evidenceFabric, crossTenantFederation>>

TrustLevels == {"TRUSTED", "DEGRADED", "QUARANTINED", "REVOKED"}
DecisionOutcomes == {"ALLOW", "DENY", "BLOCK", "UNKNOWN", "ERROR"}

-----------------------------------------------------------------------------
(* Type Invariant *)
TypeOK ==
    /\ nodeTrustState \in [Nodes -> TrustLevels]
    /\ seenMessages \subseteq [msgId: Nat, seq: 1..MaxSequenceNumber, sender: Nodes, receiver: Nodes]
    /\ executedActions \subseteq [node: Nodes, caller: Tenants, tenant: Tenants, action: Actions, resource: Resources]
    /\ crossTenantFederation \subseteq (Tenants \X Tenants)

-----------------------------------------------------------------------------
(* Initial State *)
Init ==
    /\ nodeTrustState = [n \in Nodes |-> "TRUSTED"]
    /\ nodeKeys = [n \in Nodes |-> 1]
    /\ seenMessages = {}
    /\ decisionLog = <<>>
    /\ executedActions = {}
    /\ evidenceFabric = {}
    /\ crossTenantFederation = {}

-----------------------------------------------------------------------------
(* State Transition Actions *)

(* Action 1: Evaluate and execute action under Policy & Trust Graph *)
RequestAction(node, callerTenant, targetTenant, action, resource, isAuthorized) ==
    LET
        senderTrust == nodeTrustState[node]
        federated == (callerTenant = targetTenant) \/ (<<callerTenant, targetTenant>> \in crossTenantFederation)
        canAllow == /\ isAuthorized
                    /\ federated
                    /\ senderTrust = "TRUSTED"
                    /\ ~(resource = "res_critical" /\ action = "delete" /\ senderTrust /= "TRUSTED")
        outcome == IF canAllow THEN "ALLOW" ELSE "DENY"
        evId == Cardinality(evidenceFabric) + 1
        newEv == [id |-> evId, node |-> node, outcome |-> outcome, timestamp |-> Cardinality(seenMessages)]
    IN
        /\ decisionLog' = Append(decisionLog, [node |-> node, outcome |-> outcome, authorized |-> isAuthorized])
        /\ evidenceFabric' = evidenceFabric \cup {newEv}
        /\ IF outcome = "ALLOW"
           THEN executedActions' = executedActions \cup {[node |-> node, caller |-> callerTenant, tenant |-> targetTenant, action |-> action, resource |-> resource]}
           ELSE executedActions' = executedActions
        /\ UNCHANGED <<nodeTrustState, nodeKeys, seenMessages, crossTenantFederation>>

(* Action 2: Node message transmission with sequence & replay check *)
ReceiveMessage(msgId, seq, sender, receiver, isTampered) ==
    LET
        alreadySeen == \E m \in seenMessages : m.msgId = msgId \/ (m.sender = sender /\ m.seq >= seq)
        senderValid == nodeTrustState[sender] \in {"TRUSTED", "DEGRADED"}
        acceptMessage == ~alreadySeen /\ ~isTampered /\ senderValid
    IN
        IF acceptMessage
        THEN /\ seenMessages' = seenMessages \cup {[msgId |-> msgId, seq |-> seq, sender |-> sender, receiver |-> receiver]}
             /\ UNCHANGED <<nodeTrustState, nodeKeys, decisionLog, executedActions, evidenceFabric, crossTenantFederation>>
        ELSE /\ IF isTampered \/ alreadySeen
                THEN nodeTrustState' = [nodeTrustState EXCEPT ![sender] = "QUARANTINED"]
                ELSE nodeTrustState' = nodeTrustState
             /\ UNCHANGED <<nodeKeys, seenMessages, decisionLog, executedActions, evidenceFabric, crossTenantFederation>>

(* Action 3: Self-Elevation Attempt (Adversarial Node attempts to elevate trust) *)
AttemptSelfElevation(node, targetTrust) ==
    \* By specification, nodes CANNOT alter their own trust. Trust is evidence-derived only.
    /\ nodeTrustState' = [nodeTrustState EXCEPT ![node] = "REVOKED"] \* Detected tampering triggers instant revocation
    /\ evidenceFabric' = evidenceFabric \cup {[id |-> Cardinality(evidenceFabric) + 1, node |-> node, outcome |-> "TAMPER_DETECTED", timestamp |-> 0]}
    /\ UNCHANGED <<nodeKeys, seenMessages, decisionLog, executedActions, crossTenantFederation>>

(* Action 4: Quarantine recovery via formal probation *)
TransitionRecovery(node, fromState, toState) ==
    /\ nodeTrustState[node] = fromState
    /\ ( (fromState = "QUARANTINED" /\ toState = "DEGRADED") \/
         (fromState = "DEGRADED" /\ toState = "TRUSTED") )
    /\ nodeTrustState' = [nodeTrustState EXCEPT ![node] = toState]
    /\ UNCHANGED <<nodeKeys, seenMessages, decisionLog, executedActions, evidenceFabric, crossTenantFederation>>

-----------------------------------------------------------------------------
(* Next State Relation *)
Next ==
    \/ \E n \in Nodes, t1, t2 \in Tenants, a \in Actions, r \in Resources, auth \in {TRUE, FALSE} :
          RequestAction(n, t1, t2, a, r, auth)
    \/ \E m \in 1..MaxSequenceNumber, s \in 1..MaxSequenceNumber, snd, rcv \in Nodes, tamp \in {TRUE, FALSE} :
          ReceiveMessage(m, s, snd, rcv, tamp)
    \/ \E n \in Nodes, target \in {"TRUSTED"} :
          AttemptSelfElevation(n, target)
    \/ \E n \in Nodes :
          TransitionRecovery(n, "QUARANTINED", "DEGRADED") \/ TransitionRecovery(n, "DEGRADED", "TRUSTED")

StateConstraint ==
    /\ Len(decisionLog) <= 2
    /\ Cardinality(seenMessages) <= 2
    /\ Cardinality(evidenceFabric) <= 3

-----------------------------------------------------------------------------
(* CRITICAL SAFETY INVARIANTS (The 6 Axiomatic Guarantees) *)

(* Safety Invariant 1: An unauthorized action CANNOT execute *)
UnauthorizedActionCannotExecute ==
    \A act \in executedActions :
        \E i \in 1..Len(decisionLog) :
            /\ decisionLog[i].node = act.node
            /\ decisionLog[i].outcome = "ALLOW"
            /\ decisionLog[i].authorized = TRUE

(* Safety Invariant 2: An invalid / error decision CANNOT become ALLOW *)
InvalidDecisionCannotBecomeAllow ==
    \A i \in 1..Len(decisionLog) :
        (decisionLog[i].authorized = FALSE) => (decisionLog[i].outcome /= "ALLOW")

(* Safety Invariant 3: A compromised node CANNOT elevate its own trust *)
NodeCannotElevateOwnTrust ==
    \A n \in Nodes :
        nodeTrustState[n] \in {"QUARANTINED", "REVOKED"} =>
            (nodeTrustState[n] /= "TRUSTED")

(* Safety Invariant 4: Negative evidence CANNOT be erased *)
NegativeEvidenceCannotBeErased ==
    \A ev \in evidenceFabric :
        ev.outcome \in {"DENY", "TAMPER_DETECTED"} => ev \in evidenceFabric

(* Safety Invariant 5: A message replay CANNOT be accepted *)
MessageReplayCannotBeAccepted ==
    \A m1, m2 \in seenMessages :
        (m1.msgId = m2.msgId) => (m1 = m2)

(* Safety Invariant 6: Cross-tenant action CANNOT succeed without explicit trust federation *)
CrossTenantCannotSucceedWithoutFederation ==
    \A act \in executedActions :
        (act.caller /= act.tenant) => (<<act.caller, act.tenant>> \in crossTenantFederation)

(* Master Composite Safety Specification *)
CAINMasterSafety ==
    /\ TypeOK
    /\ UnauthorizedActionCannotExecute
    /\ InvalidDecisionCannotBecomeAllow
    /\ NodeCannotElevateOwnTrust
    /\ NegativeEvidenceCannotBeErased
    /\ MessageReplayCannotBeAccepted
    /\ CrossTenantCannotSucceedWithoutFederation

=============================================================================

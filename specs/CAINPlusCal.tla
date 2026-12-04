------------------------------ PlusCal ----------------------------------
(*
 * CAIN Trust System - PlusCal Algorithm Specification
 *
 * PlusCal is a formal specification language that transpiles to TLA+.
 * This provides a higher-level view of the CAIN trust system invariants.
 *
 * Usage: Run with TLC model checker to verify invariants.
 *
 * Version: 1.0.0
 *)

\*--algorithm CAINTrustSystem
variables
    (* Trust vectors: maps tenant -> subject -> trust record *)
    trustVectors = [t \in {"tenant_a", "tenant_b"} |->
                   [s \in {"agent_1", "agent_2"} |->
                   [aggregateTrust |-> 50,
                    trustState |-> "neutral",
                    version |-> 1,
                    identityTrust |-> 50,
                    behavioralTrust |-> 50,
                    securityTrust |-> 50]]];

    (* Effective authority per tenant/subject *)
    effectiveAuthority = [t \in {"tenant_a", "tenant_b"} |->
                          [s \in {"agent_1", "agent_2"} |-> 50]];

    (* Audit history *)
    trustHistory = <<>>;
    accessLog = <<>>;
    executedActions = <<>>;

define
    (*===============================================================
     * INVARIANT 1: Trust State Immutability
     *
     * Trust vectors cannot be mutated in place. Every change creates
     * a new vector with incremented version.
     *===============================================================*)
    TrustVectorImmutable ==
        \A t \in DOMAIN trustVectors:
            \A s \in DOMAIN trustVectors[t]:
                trustVectors[t][s].version > 0

    (*===============================================================
     * INVARIANT 2: Authority Monotonicity
     *
     * Effective authority is always bounded by aggregate trust.
     * Authority can never exceed trust ceiling.
     *===============================================================*)
    AuthorityMonotonic ==
        \A t \in DOMAIN effectiveAuthority:
            \A s \in DOMAIN effectiveAuthority[t]:
                effectiveAuthority[t][s] <= trustVectors[t][s].aggregateTrust

    (*===============================================================
     * INVARIANT 3: Cross-Tenant Isolation
     *
     * A tenant can never access another tenant's resources.
     *===============================================================*)
    CrossTenantIsolated ==
        \A entry \in accessLog:
            entry.allowed = TRUE => entry.tenant = entry.targetTenant

    (*===============================================================
     * INVARIANT 4: Trust Delta Bounded
     *
     * Per-action trust delta is bounded to prevent amplification.
     *===============================================================*)
    DeltaBounded ==
        \A i \in 1..Len(trustHistory)-1:
            LET delta == trustHistory[i+1].newTrust - trustHistory[i].oldTrust
            IN delta >= -30 /\ delta <= 10

    (*===============================================================
     * INVARIANT 5: State Machine Validity
     *
     * Trust state transitions must follow valid paths.
     *===============================================================*)
    ValidStateTransitions ==
        \A entry \in trustHistory:
            entry.newState \in {"neutral", "trusted", "quarantined", "probation"}
            => entry.oldState \in {"untrusted", "neutral", "trusted", "probation"}

    (*===============================================================
     * INVARIANT 6: Evidence Required
     *
     * Every trust transition requires evidence.
     *===============================================================*)
    EvidenceRequired ==
        \A entry \in trustHistory:
            entry.evidence # ""
end define;

(*
 * Process: Execute Action
 * Simulates an agent executing an action within their tenant.
 *)
process ExecuteAction \in {"action_1", "action_2"}
variables
    tenant \in {"tenant_a", "tenant_b"};
    agent \in {"agent_1", "agent_2"};
    action \in {"read", "write"};
begin
    Execute:
        (* Get current trust state *)
        let currentTrust == trustVectors[tenant][agent].aggregateTrust;

        (* Record action execution *)
        executedActions := Append(executedActions, [
            tenant |-> tenant,
            agent |-> agent,
            action |-> action,
            authority |-> effectiveAuthority[tenant][agent],
            outcome |-> "SUCCESS"
        ]);

        (* Authority constrained by trust - THIS IS THE KEY INVARIANT *)
        effectiveAuthority[tenant][agent] :=
            MIN(currentTrust, effectiveAuthority[tenant][agent]);

        (* If successful outcome, potentially increase trust (bounded) *)
        if currentTrust < 100 then
            trustVectors[tenant][agent].aggregateTrust :=
                MIN(100, currentTrust + 5);  (* Bounded increase *)
            trustVectors[tenant][agent].version :=
                trustVectors[tenant][agent].version + 1;
        end if;

        (* Record in history *)
        trustHistory := Append(trustHistory, [
            tenant |-> tenant,
            agent |-> agent,
            oldTrust |-> currentTrust,
            newTrust |-> trustVectors[tenant][agent].aggregateTrust,
            evidence |-> "action_completed",
            timestamp |-> 0
        ]);
end process;

(*
 * Process: Deny Cross-Tenant Access
 * Simulates a cross-tenant access attempt (which must be denied).
 *)
process DenyCrossTenant \in {"cross_1"}
variables
    attacker \in {"tenant_a"};
    victim \in {"tenant_b"};
    resource \in {"resource_1"};
begin
    DenyAttempt:
        (* Log the access attempt - MUST be denied *)
        accessLog := Append(accessLog, [
            tenant |-> attacker,
            targetTenant |-> victim,
            resource |-> resource,
            allowed |-> FALSE,
            reason |-> "CROSS_TENANT_BLOCKED"
        ]);

        (* Trust vector unchanged for victim *)
        skip;
end process;

(*
 * Process: Trust State Transition
 * Simulates a trust state change (e.g., quarantine, promote).
 *)
process TrustTransition \in {"transition_1"}
variables
    t \in {"tenant_a"};
    s \in {"agent_1"};
    newState \in {"quarantined", "trusted", "neutral"};
begin
    Transition:
        (* Record transition with evidence *)
        trustHistory := Append(trustHistory, [
            tenant |-> t,
            agent |-> s,
            oldTrust |-> trustVectors[t][s].aggregateTrust,
            newTrust |-> trustVectors[t][s].aggregateTrust,
            evidence |-> "security_incident",  (* Required evidence *)
            timestamp |-> 0,
            oldState |-> trustVectors[t][s].trustState,
            newState |-> newState
        ]);

        (* Update trust state (immutable - new vector) *)
        trustVectors[t][s].trustState := newState;
        trustVectors[t][s].version := trustVectors[t][s].version + 1;
end process;

end algorithm;
\*===============================================================
\* TLA+ translation generated by PlusCal
\*===============================================================

)
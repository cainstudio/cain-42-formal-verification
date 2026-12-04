------------------------- MODULE CAINTLAConfig -------------------------
(*
 * TLA+ Configuration for CAIN Trust System
 *
 * This file configures the TLC model checker to verify the invariants.
 *)

\* Specify constants
CONSTANTS
    TenantId = {"tenant_a", "tenant_b"}
    SubjectId = {"agent_1", "agent_2"}
    TrustState = {"quarantined", "probation", "untrusted", "neutral", "trusted", "highly_trusted"}
    ActionId = {"read", "write", "admin:delete", "execute"}

\* Check invariants with these values
CONSTANT
    MAX_POSITIVE_DELTA = 10
    MAX_NEGATIVE_DELTA = -30

\* Override defaults
TenantIdMembers == {"tenant_a", "tenant_b"}
SubjectIdMembers == {"agent_1", "agent_2"}
TrustValueRange == 0..100

\* Invariant to check
INVARIANT
    CAIN_SECURITY_INVARIANTS
    /\ TrustVectorImmutability
    /\ AuthorityMonotonicity
    /\ CrossTenantIsolation
    /\ TrustDeltaBounded
    /\ EvidenceRequiredForTransition

\* Temporal property to check
TEMPORAL_PROPERTY
    AlwaysEventuallyInvariant

\* Initialization predicate
INIT
    Init

\* Next-state relation
NEXT
    Next

\* Fairness conditions
FAIRNESS
    Fairness

\* View for simulation
VIEW
    <<trustVectors, effectiveAuthority, accessLog>>

=============================================================================
*)
END MODULE

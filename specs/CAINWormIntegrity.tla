---------------------------- MODULE CAINWormIntegrity ----------------------------
(***************************************************************************)
(* Bounded model of CAIN's evidence log and its execution guard.          *)
(* An action is proposed by a principal, may be authorized by a DIFFERENT *)
(* authorizer only if its risk is within the ceiling and the principal's  *)
(* trust meets the risk floor, and only authorized actions are appended   *)
(* to the log. The log's only mutating operation is append.               *)
(*                                                                         *)
(* This proves properties of THIS MODEL with TLC. It does not prove that  *)
(* the Python implementation conforms to the model.                        *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Principals, MaxRisk, RiskCeiling, MaxLog

VARIABLES log, seq, trust, pending

vars == <<log, seq, trust, pending>>

Risk == 0..MaxRisk
TrustLevels == 0..MaxRisk
RiskFloor(r) == r   \* required trust grows with risk

Record == [seq: Nat, principal: Principals, authorizer: Principals, risk: Risk, trust: TrustLevels]

TypeOK ==
  /\ log \in Seq(Record)
  /\ seq \in Nat
  /\ trust \in [Principals -> TrustLevels]
  /\ pending \subseteq [principal: Principals, risk: Risk]

Init ==
  /\ log = <<>>
  /\ seq = 0
  /\ trust \in [Principals -> TrustLevels]
  /\ pending = {}

Propose(p, r) ==
  /\ Cardinality(pending) < 2
  /\ pending' = pending \cup {[principal |-> p, risk |-> r]}
  /\ UNCHANGED <<log, seq, trust>>

\* Authorization guard + append (the only way anything enters the log).
AuthorizeAndAppend(a, prop) ==
  /\ prop \in pending
  /\ Len(log) < MaxLog
  /\ a /= prop.principal                               \* no self-authoring
  /\ prop.risk <= RiskCeiling                           \* zero-trust risk ceiling
  /\ trust[prop.principal] >= RiskFloor(prop.risk)       \* trust floor
  /\ log' = Append(log, [seq |-> seq + 1, principal |-> prop.principal, authorizer |-> a,
                         risk |-> prop.risk, trust |-> trust[prop.principal]])
  /\ seq' = seq + 1
  /\ pending' = pending \ {prop}
  /\ UNCHANGED trust

Deny(prop) ==
  /\ prop \in pending
  /\ pending' = pending \ {prop}
  /\ UNCHANGED <<log, seq, trust>>

\* Trust may change at any time (including collapse); it never rewrites the log.
TrustChange(p, t) ==
  /\ trust' = [trust EXCEPT ![p] = t]
  /\ UNCHANGED <<log, seq, pending>>

Next ==
  \/ \E p \in Principals, r \in Risk : Propose(p, r)
  \/ \E a \in Principals, prop \in pending : AuthorizeAndAppend(a, prop)
  \/ \E prop \in pending : Deny(prop)
  \/ \E p \in Principals, t \in TrustLevels : TrustChange(p, t)

Spec == Init /\ [][Next]_vars

(* ---- Invariants (state predicates) ---- *)
MonotonicSequenceIntegrity ==
  \A i, j \in 1..Len(log) : i < j => log[i].seq < log[j].seq

NoSelfAuthoring ==
  \A i \in 1..Len(log) : log[i].authorizer /= log[i].principal

FailClosedZeroTrustRiskCeiling ==
  \A i \in 1..Len(log) : log[i].risk <= RiskCeiling /\ log[i].trust >= RiskFloor(log[i].risk)

SeqMatchesLength == seq = Len(log)

(* ---- Action property: existing entries never change, log never shrinks ---- *)
AppendOnlyIntegrity ==
  [][ /\ Len(log') >= Len(log)
      /\ \A i \in 1..Len(log) : log'[i] = log[i] ]_log

StateConstraint == Len(log) <= MaxLog
==================================================================================

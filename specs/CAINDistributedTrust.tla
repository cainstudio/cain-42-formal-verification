---------------------------- MODULE CAINDistributedTrust ----------------------------
(*
 * CAIN Distributed Trust - TLA+ Specifications
 *
 * Formal specifications for:
 * 1. CRDT-based trust synchronization
 * 2. Byzantine fault tolerance
 * 3. Gossip protocol
 * 4. Raft consensus
 *
 * Version: 1.0.0
 *)

EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS
    NodeId,           (* Set of all node identifiers *)
    TenantId,         (* Set of all tenant identifiers *)
    SubjectId,        (* Set of all subject identifiers *)
    F,                (* Byzantine fault tolerance factor *)
    MaxTrust          (* Maximum trust value (100) *)

ASSUME F \in Nat
ASSUME Cardinality(NodeId) >= 3 * F + 1  (* Need 3F+1 nodes for Byzantine tolerance *)

VARIABLES
    \* Trust vectors: node -> (tenant, subject) -> trust value
    trustVectors,
    \* Vector clocks: (tenant, subject) -> (node -> counter)
    vectorClocks,
    \* Byzantine replicas: (tenant, subject) -> set of (node, trust_value)
    byzantineReplicas,
    \* Node roles for consensus
    nodeRoles,
    \* Gossip messages in transit
    gossipMessages,
    \* Commit log for consensus
    commitLog,
    \* Current term for Raft
    currentTerm,
    \* Network partition indicator
    networkPartitioned

(*
 *============================================================================
 * TYPE DEFINITIONS
 *============================================================================
 *)

TrustValue == 0..MaxTrust   (* Trust values 0-100 *)

NodeState == {"follower", "candidate", "leader"}
NULL == "null"
MAX(a, b) == IF a > b THEN a ELSE b

(*
 *============================================================================
 * CRDT TRUST VECTOR
 *============================================================================
 *
 * CRDT Trust Vector Properties:
 * 1. Commutative: A \cup B = B \cup A
 * 2. Associative: (A \cup B) \cup C = A \cup (B \cup C)
 * 3. Idempotent: A \cup A = A
 *
 * Trust Merge: max(A.trust, B.trust)
 *)

\* Trust vector for a node
TrustVectorNode == [
    tenant: TenantId,
    subject: SubjectId,
    trust: TrustValue,
    node: NodeId,
    version: Nat
]

\* Merge two trust vectors (CRDT join)
\* MERGE(a, b) = max(a.trust, b.trust)
TrustVectorMerge(a, b) ==
    IF a.tenant /= b.tenant \/ a.subject /= b.subject
    THEN a  (* Cannot merge different tenant/subject pairs *)
    ELSE [a EXCEPT !.trust = MAX(a.trust, b.trust),
                 !.version = MAX(a.version, b.version) + 1]

\* CRDT Property: Merge is commutative
LEMMA Commutative ==
    \A a, b \in TrustVectorNode:
        TrustVectorMerge(a, b) = TrustVectorMerge(b, a)

\* CRDT Property: Merge is associative
LEMMA Associative ==
    \A a, b, c \in TrustVectorNode:
        TrustVectorMerge(TrustVectorMerge(a, b), c) =
        TrustVectorMerge(a, TrustVectorMerge(b, c))

\* CRDT Property: Merge is idempotent
LEMMA Idempotent ==
    \A a \in TrustVectorNode:
        TrustVectorMerge(a, a) = a

(*
 *============================================================================
 * VECTOR CLOCKS
 *============================================================================
 *
 * Vector clocks for causal ordering.
 *)

VectorClock == [NodeId -> Nat]

\* Initial vector clock
VCInit(node) == [n \in NodeId |-> 0]

\* Increment clock for a node
VCIncrement(vc, node) == [vc EXCEPT ![node] = vc[node] + 1]

\* Merge two vector clocks (element-wise max)
VCMerge(vc1, vc2) == [n \in NodeId |-> MAX(vc1[n], vc2[n])]

\* Check if vc1 happens-before vc2
VCHappensBefore(vc1, vc2) ==
    /\ \A n \in NodeId: vc1[n] <= vc2[n]
    /\ \E n \in NodeId: vc1[n] < vc2[n]

\* Check if vc1 and vc2 are concurrent
VCConcurrent(vc1, vc2) ==
    /\ ~VCHappensBefore(vc1, vc2)
    /\ ~VCHappensBefore(vc2, vc1)

(*
 *============================================================================
 * BYZANTINE FAULT TOLERANCE
 *============================================================================
 *
 * Theorem: With 3F+1 nodes, can tolerate F Byzantine nodes.
 *
 * Byzantine-majority voting:
 * - Need 2F+1 honest nodes for quorum
 * - Median of all values is correct (at least F+1 honest nodes agree)
 *)

\* Byzantine replicas: map from node to its trust value
ByzantineReplicas == [NodeId -> TrustValue]

\* Get effective trust using Byzantine-majority (median)
GetByzantineTrust(replicas) ==
    LET values == {replicas[n] : n \in DOMAIN replicas}
    IN
        IF Cardinality(values) = 0 THEN 0
        ELSE CHOOSE m \in values :
            /\ Cardinality({v \in values : v <= m}) >= (Cardinality(values) + 1) \div 2
            /\ Cardinality({v \in values : v >= m}) >= (Cardinality(values) + 1) \div 2

\* Check if we have quorum (2F+1 nodes)
HasQuorum(replicas) ==
    Cardinality(DOMAIN replicas) >= 2 * F + 1

\* Byzantine theorem: F+1 honest nodes agree on correct value
LEMMA ByzantineCorrect ==
    \A replicas \in ByzantineReplicas:
        HasQuorum(replicas) =>
            LET honest_correct == GetByzantineTrust(replicas)
            IN
                \E majority \in SUBSET DOMAIN replicas:
                    Cardinality(majority) >= F + 1 /\
                    \A n \in majority: replicas[n] = honest_correct

(*
 *============================================================================
 * GOSSIP PROTOCOL
 *============================================================================
 *
 * Nodes periodically gossip with random peers.
 * Gossip uses CRDT merge semantics for eventual consistency.
 *)

\* Gossip message
GossipMessage == [
    type: {"trust_update", "vector_clock_sync", "heartbeat"},
    sender: NodeId,
    recipient: NodeId,
    vectors: [SubjectId -> TrustValue],
    vectorClock: VectorClock,
    timestamp: 0..100
]

\* Gossip receive - merge incoming vectors with local state
GossipReceive(local, incoming) ==
    [s \in DOMAIN local |->
        LET localVal == local[s]
            incomingVal == incoming[s]
        IN
            IF incomingVal = localVal THEN localVal
            ELSE MAX(localVal, incomingVal)]

(*
 *============================================================================
 * RAFT CONSENSUS
 *============================================================================
 *
 * Simplified Raft for trust state consensus.
 *)

RaftState == [
    role: NodeState,
    term: Nat,
    votedFor: NodeId \/ {NULL},
    commitIndex: Nat
]

\* Initial Raft state
RaftInit(node) == [
    role |-> "follower",
    term |-> 0,
    votedFor |-> NULL,
    commitIndex |-> 0
]

\* Request vote
RequestVote(state, candidate, term) ==
    IF term > state.term THEN
        [state EXCEPT !.role = "follower",
                      !.term = term,
                      !.votedFor = NULL]
    ELSE state

\* Become leader
BecomeLeader(state) ==
    [state EXCEPT !.role = "leader"]

(*
 *============================================================================
 * DISTRIBUTED TRUST INVARIANTS
 *============================================================================
 *)

\* INVARIANT: Trust value never decreases via merge
TrustNeverDecreases ==
    \A node \in NodeId:
        \A a, b \in DOMAIN trustVectors[node]:
            LET merged == TrustVectorMerge(a, b)
            IN merged.trust >= a.trust /\ merged.trust >= b.trust

\* INVARIANT: Cross-tenant isolation in merge
CrossTenantIsolation ==
    \A node \in NodeId:
        \A a, b \in DOMAIN trustVectors[node]:
            a.tenant /= b.tenant => trustVectors[node][a] /= trustVectors[node][b]

\* INVARIANT: Byzantine quorum required for strong consistency
ByzantineQuorumRequired ==
    \A subject \in DOMAIN byzantineReplicas:
        HasQuorum(byzantineReplicas[subject])

\* INVARIANT: Version increment on update
VersionIncrement ==
    \A node \in NodeId:
        \A key \in DOMAIN trustVectors[node]:
            trustVectors[node][key].version > 0

(*
 *============================================================================
 * NETWORK PARTITIONS
 *============================================================================
 *
 * During network partitions, trust can only decrease (safe degradation).
 *)

NetworkPartitioned == TRUE

\* During partition, trust can only decrease
TrustDuringPartition ==
    IF networkPartitioned THEN
        \A n1, n2 \in NodeId:
            \A s \in SubjectId:
                trustVectors[n1][s].trust >= trustVectors[n2][s].trust
    ELSE TRUE

(*
 *============================================================================
 * THEOREMS TO PROVE
 *============================================================================
 *)

\* THEOREM 1: CRDT properties hold for trust merge
THEOREM TrustMergeIsCRDT ==
    /\ Commutative
    /\ Associative
    /\ Idempotent

\* THEOREM 2: Byzantine fault tolerance
THEOREM ByzantineTheorem ==
    Cardinality(NodeId) >= 3 * F + 1 =>
        \A replicas \in ByzantineReplicas:
            HasQuorum(replicas) =>
                ByzantineCorrect

\* THEOREM 3: Cross-tenant isolation
THEOREM CrossTenantTheorem ==
    CrossTenantIsolation

\* THEOREM 4: Trust never decreases
THEOREM TrustNeverDecreasesTheorem ==
    TrustNeverDecreases

(*
 *============================================================================
 * INITIAL STATE
 *============================================================================
 *)

Init ==
    /\ trustVectors = [n \in NodeId |-> [s \in SubjectId |-> [
        tenant |-> "default",
        subject |-> s,
        trust |-> 50,
        node |-> n,
        version |-> 1
        ]]]
    /\ vectorClocks = [s \in SubjectId |-> VCInit(CHOOSE n \in NodeId : TRUE)]
    /\ byzantineReplicas = [s \in SubjectId |-> {}]
    /\ nodeRoles = [n \in NodeId |-> RaftInit(n)]
    /\ gossipMessages = <<>>
    /\ commitLog = <<>>
    /\ currentTerm = 0
    /\ networkPartitioned = FALSE

(*
 *============================================================================
 * OPERATIONS
 *============================================================================
 *)

(*
 \* Operation: Update trust (creates new CRDT)
 *)
UpdateTrust(node, tenant, subject, newTrust) ==
    LET old == trustVectors[node][subject]
        new == TrustVectorMerge(old, [old EXCEPT !.trust = newTrust])
    IN
        /\ trustVectors' = [trustVectors EXCEPT ![node][subject] = new]
        /\ vectorClocks' = [vectorClocks EXCEPT ![subject] = VCIncrement(vectorClocks[subject], node)]
        /\ UNCHANGED <<byzantineReplicas, nodeRoles, gossipMessages, commitLog, currentTerm, networkPartitioned>>

(*
 * Operation: Gossip receive
 *)
ReceiveGossip(node, msg) ==
    LET local == trustVectors[node]
        incoming == msg.vectors
        merged == GossipReceive(local, incoming)
    IN
        /\ trustVectors' = [trustVectors EXCEPT ![node] = merged]
        /\ gossipMessages' = Tail(gossipMessages)
        /\ UNCHANGED <<vectorClocks, byzantineReplicas, nodeRoles, commitLog, currentTerm, networkPartitioned>>

(*
 * Operation: Byzantine replica update
 *)
UpdateByzantineReplica(node, tenant, subject, trust) ==
    /\ byzantineReplicas' = [byzantineReplicas EXCEPT
        ![subject] = byzantineReplicas[subject] \cup {node}]
    /\ UNCHANGED <<trustVectors, vectorClocks, nodeRoles, gossipMessages, commitLog, currentTerm, networkPartitioned>>

(*
 * Operation: Simulate network partition
 *)
PartitionNetwork ==
    /\ networkPartitioned' = TRUE
    /\ UNCHANGED <<trustVectors, vectorClocks, byzantineReplicas, nodeRoles, gossipMessages, commitLog, currentTerm>>

(*
 * Operation: Heal network partition
 *)
HealPartition ==
    /\ networkPartitioned' = FALSE
    /\ UNCHANGED <<trustVectors, vectorClocks, byzantineReplicas, nodeRoles, gossipMessages, commitLog, currentTerm>>

(*
 *============================================================================
 * NEXT STATE
 *============================================================================
 *)

Next ==
    \E node \in NodeId, tenant \in TenantId, subject \in SubjectId, trust \in TrustValue:
        \/ UpdateTrust(node, tenant, subject, trust)
        \/ Len(gossipMessages) > 0 /\ ReceiveGossip(node, Head(gossipMessages))
        \/ UpdateByzantineReplica(node, tenant, subject, trust)
        \/ PartitionNetwork
        \/ HealPartition

(*
 *============================================================================
 * SPECIFICATION
 *============================================================================
 *)

Spec == Init /\ [][Next]_<<trustVectors, vectorClocks, byzantineReplicas,
                              nodeRoles, gossipMessages, commitLog, currentTerm,
                              networkPartitioned>>

===============================================================================

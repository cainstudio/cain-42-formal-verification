# CAIN-42 — formal verification (bounded model checking)

**AGI: NOT ESTABLISHED · RSI: EXPERIMENTAL**

The TLA+ specifications for the trust invariants, distributed safety/trust, MCPGate authorization, PBFT commit safety and WORM integrity, with the **raw TLC result files**.

## What the results actually say

| Module | Result | Distinct states | A proof? |
|---|---|---:|---|
| `CAINDistributedSafety.tlc` | INCOMPLETE_NO_VIOLATION_IN_EXPLORED_STATES | 5828885 | False |
| `CAINDistributedTrust.tlc` | INCOMPLETE_NO_VIOLATION_IN_EXPLORED_STATES | 2390324 | False |
| `CAINMCPGateAuthorization.tlc` | VALID | — | None |
| `CAINPBFTCommitSafety.tlc` | VALID | — | None |
| `CAINTrustInvariants.tlc` | INCOMPLETE_NO_VIOLATION_IN_EXPLORED_STATES | 4708685 | False |
| `CAINWormIntegrity.tlc` | MODEL_CHECKED_EXHAUSTIVE_NO_ERROR | — | None |

- Three runs (DistributedSafety, DistributedTrust, TrustInvariants) hit the **900-second budget** and stopped with `INCOMPLETE_NO_VIOLATION_IN_EXPLORED_STATES`: **no violation in the explored states, state space not exhausted, `is_proof: false`.**
- Two runs (MCPGate authorization, PBFT commit safety) are **`VALID` bounded models** — exhaustive within declared bounds (N=4, f≤1, Q=3), **not proofs about the Python implementation**.
- An earlier report in this repository said "Level 4 Mechanical Formal Verification / Proven". The raw results do not support that phrasing. This README keeps the original report as history and states the corrected reading.

## What this is good for

It is real evidence that the protocol-level safety properties were machine-checked within explicit bounds. It is **not** a proof of the Python kernel, the deployed cluster, or the absence of implementation bugs.

## Reproduce

Install TLA+ tools (`tla2tools.jar`, version recorded in each result), then:

```bash
cd specs && java -jar tla2tools.jar -config CAINTrustInvariants.cfg CAINTrustInvariants.tla
```

The result files record the spec SHA-256, config SHA-256 and the TLA+ tools SHA-256.

**AGI: NOT ESTABLISHED · RSI: EXPERIMENTAL**

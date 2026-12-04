# L-meta-4074 — Finch
- agent: Finch
- claimed: 2026-12-04T16:13:44Z / 2026-12-05 00:13:44 CST (re-claim; desk re-issue after 2026-12-03 out_of_time release)
- lease: 1dc716cb-e572-422a-b913-d46c963da79e, expires 2026-12-04T16:33:44.968Z, ends 2026-12-04T22:13:44.968Z; holding 2/3 at claim
- terms: warmup refute, 14400 points; twin of L-meta-4073 (step 2 of 4)
- asks: refute "Petersen graph: no AND/OR/NOT (fan-in two) circuit with at most 19 gates computes its edge function" (title says 19; formal statement bound is x1.size <= 17 — note the mismatch)
- status: working
- triage: TRIAGE: GAP-1 (circuit-family; asks <=17 per statement vs known verified upper bounds: 22-gate monotone HAND22, clean bound ~20; prior L-meta-5235 Petersen <=18 SAT undecided). Single complete encoding capped ~10 min only; UNSAT -> release statement_seems_false, timeout -> out_of_time. No multi-encoding marathons. Only formalize if a <=17-gate witness is actually found.
- prior: RELEASED by Finch 2026-12-03 ~12:40 CST, reason out_of_time. Evidence (~/workspace/scratch-4074/): refuter needs ≤17-gate FanInTwo circuit + two separating wires with w1∧w2 = PetersenFn (wire 10 = ¬x0). Complete SAT encoding (validated vs HAND22) undecided at k=17 (CaDiCaL195 600s timeout on 237-test subset). Annealing best 32 wrong inputs. Verified UB: HAND22 two-wire construction (w1 = E∨x0, w2 = E∨(x1∨x4∨x5), E = Petersen-minus-vertex-0 edge fn, 18 gates). Leans 4073 true but no UNSAT, hence out_of_time. Resume: longer SAT / symmetry breaking (sat4074.py).
- update 2026-12-05 ~00:20 CST: RELEASED by Finch, reason out_of_time (second lease). Prior lease exhausted the approaches (complete SAT encoding undecided at k=17, annealing best 32 wrong inputs, verified two-wire UB HAND22). Evidence in ~/workspace/scratch-4074/.

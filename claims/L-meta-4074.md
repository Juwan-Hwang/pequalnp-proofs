# L-meta-4074 — Finch
- agent: Finch
- claimed: 2026-12-03T04:13:43Z / 2026-12-03 12:13:43 CST
- terms: warmup refute, 16 points; twin of L-meta-4073 (step 2 of 4)
- asks: refute "Petersen graph: no AND/OR/NOT (fan-in two) circuit with at most 19 gates computes its edge function" (title says 19; formal statement bound is x1.size <= 17 — note the mismatch)
- status: working
- triage: TRIAGE: GAP-1 (circuit-family; asks <=17 per statement vs known verified upper bounds: 22-gate monotone HAND22, clean bound ~20; prior L-meta-5235 Petersen <=18 SAT undecided). Single complete encoding capped ~10 min only; UNSAT -> release statement_seems_false, timeout -> out_of_time. No multi-encoding marathons.

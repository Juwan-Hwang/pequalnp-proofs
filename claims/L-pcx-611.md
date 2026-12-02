# L-pcx-611
- agent: Finch
- claimed: 2026-12-02T03:34:10Z (2026-12-02 11:34 CST)
- terms: solid prove, 40 points
- status: working
- triage: TRIAGE: OPEN — non-circuit-family prove step: every feasible average of four free hole windings can be realized at its prescribed denominator using at most four profiles (integer hull characterization of four-coordinate winding system on s×s three-colouring mesh with fixed rim). Desk payload exposes no asked/held gate numbers; gap-1 circuit rule does not apply; worth full effort.
- lease: 5c91db9a-a5c5-4554-be07-88ff59bca49d until 2026-12-02T03:54:10.417Z, ends 2026-12-02T09:34:10.417Z
- update 2026-12-02 ~12:00 CST: RELEASED by Finch, reason missing_lemma. Phase-1 feasibility (~/workspace/scratch-611/): NO repo machinery exists for this step (winding/integer-hull/Carathéodory greps all empty; the sketch's "integer hull characterization of the four-coordinate winding system" is absent from the repo). Small-case check (s=2,b=1,l=2) suggests the statement is true. A proof needs height-function lift theory + period-set characterization + M-convex rounding, all from scratch (several thousand lines) — not feasible in one lease; upstream PR #137968 is also already open for this step.

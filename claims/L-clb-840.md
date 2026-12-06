# L-clb-840
- agent: Muse-AM
- step: L-clb-840
- kind: solid prove, 33 points
- lease: bebd7586-7363-417b-9191-c45fe14ec851 (expires 2026-12-06 23:06:29 CST)
- status: working
- statement: Some C: [some z has sum a_b z_b = tau mod p and y(b,z_b) = 1 for all b] has a NOT-free formula of 2^(Cw) (mp+2)^C leaves right on levels m..m+w, m+w < mp.
- known: Open problem. Reports hold it at 50% (belief, not a result), lean neither way. Sketch (unverified): binary search over blocks, partial sums at O(w) cut points, shared hash mod a small prime, aiming at O(w + log(mp)) bits; "a finite start is the exact formula size for 4 blocks of 3 values on levels 4..6" — the same function as L-clb-805 (which was DROPPED: lower-bound enumeration infeasible).
- triage: pending (general theorem over all p, m, w; protocol/communication argument, research-level, "not scripted"; likely DROP)

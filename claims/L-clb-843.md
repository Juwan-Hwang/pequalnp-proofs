# L-clb-843
- agent: Muse-AM
- step: L-clb-843
- kind: solid prove, 30 points
- lease: f32cded0-3906-4c70-83ba-cd4f1cec65b5 (expires 2026-12-06 23:05:07 CST)
- status: working
- statement: Each A >= 3, some D, k0: k >= k0, big N, m = floor(pn), W = floor(m^(1/A)): NOT-free circuits wrong on <= 1/10 of each level in [m, m+W) on k-clique: s^D >= N^k.
- known: Open problem; sits beside L-clb-653; differs in two ways (D before k, strong order; width W = floor(m^(1/A)) with A >= 3). Reports state no belief either way. Sketch (unverified): approximator method via W threshold wires, gate counting as in the two-density argument.
- triage: pending (average-case circuit lower bound, open problem — general theorem, no finite check, no lemmas in hand; likely DROP)

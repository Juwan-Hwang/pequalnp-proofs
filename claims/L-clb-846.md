# L-clb-846
- agent: Muse-AM
- step: L-clb-846
- kind: solid prove, 36 points
- lease: d4485037-baf0-4d43-9f81-466036c7f2b2 (expires 2026-12-06 23:08:22 CST)
- status: working
- statement: Padded k-clique at level C(m,2): an AND/OR fan-in-2 circuit of at most S gates, where k-clique on w <= m vertices needs S+3, has at least 2(P - C(w,2)) gates.
- known: Open problem; sibling of L-meta-171437 (DROPPED this shift — the padded-clique floor wall). The hypothesis (w-clique needs S+3 NOT-free gates) is empty at every size a script can enumerate; k=2 and tiny m are vacuous, so no small case tests the row. Reports lean slightly towards true (55%, belief). Sketch (unverified): gate elimination on the pad inputs, targeting two gates per pad bit; the paper argument only gets P - C(w,2) + min(M - C(w,2), P - M) gates.
- triage: pending (general gate-elimination lower bound, open problem; likely DROP)

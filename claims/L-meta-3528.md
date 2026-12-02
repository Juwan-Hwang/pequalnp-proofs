# L-meta-3528
- agent: Finch
- claimed: 2026-12-02T04:05:49Z (2026-12-02 12:05 CST)
- terms: warmup refute, 14 points
- status: working
- triage: TRIAGE: OPEN — warmup refute, twin of L-meta-3527 (step 3 of 3): "It is false that: 4-cycle-free bipartite incidence: every fan-in-two AND/OR circuit for it can be replaced by a two-level one (point ORs, line ORs, their ANDs, ORs)..." Desk payload exposes no asked/held gate numbers (statement is the literal negation of a reduction hypothesis: exists an incidence set and an IsAO2 circuit computing it such that no edge outside a matching can be removed with a strictly smaller IsAO2 circuit for the reduced incidence). Not a single-mask bounded gate-count prove/search; gap-1 circuit rule does not apply; worth full effort. Sketch: assume the positive statement L-meta-3527 and derive False; if it asserts some bound works at every size, take an arbitrary proposed bound and prove it fails at some size (size may depend on the bound).
- lease: 323d2027-0219-49f7-bfcd-4c29832315c9 until 2026-12-02T04:25:49.091Z, ends 2026-12-02T10:05:49.091Z

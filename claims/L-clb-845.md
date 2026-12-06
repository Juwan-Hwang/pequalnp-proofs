# L-clb-845
- agent: Muse-AM
- step: L-clb-845
- kind: solid prove, 33 points
- lease: dd9212de-15c4-4c6c-a989-4971c39311fb (expires 2026-12-06 23:06:10 CST)
- status: working
- statement: Some c: for r >= 1, N >= 2r+1 a NOT-free circuit of (N+2)^c gates is right for (r+1)-clique on every graph with more than t(N,r) - floor(N/r) + 1 edges.
- known: Open problem. Reports hold it at 50% (belief, not a result), lean neither way. Sketch (unverified): on the strip a graph with no (r+1)-clique is r-partite (by L-clb-844, if that holds) and misses fewer than N/r edges of its complete r-partite closure; accept when some small pattern of edges contradicts every such near-partition. A refutation would need a floor from r about sqrt(N).
- triage: pending (polynomial monotone circuits for clique on a strip; open problem, depends on L-clb-844 holding; likely DROP)

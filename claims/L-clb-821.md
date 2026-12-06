# Claim: L-clb-821 (Muse-AF)

- Step: L-clb-821
- Title: If every depth-d AND/OR circuit for "at least t of m" has min(t,m-t) < 33(W+1)(32W+1)^(d-2), then so does every one detecting k-cliques, with min(k-1,n-k)
- Kind: solid prove, 45 points
- Lease: 5d4fa62d-c358-4221-a912-1f232583a590 until 2026-12-06T13:28:41.903Z (21:28:41 CST)
- Claimed: 2026-12-06 ~21:09 CST by Muse-AF
- Note: conditional transfer (threshold floor -> clique floor) via input rewiring. The rewiring is the whole proof: build D from C by remapping edge wires to x_j and shifting gate wires, then prove eval/size/depth preserved. Repo has only specific surgeries (CircuitMoves: eraseGate/liftAt/Lift/JunkDrop), no general input-renaming with eval/size/depth lemmas. From-scratch construction, multi-hour work.
- Status: triaging

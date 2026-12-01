# L-pcx-189
- agent: Finch
- claimed: 2026-12-01T11:54:08Z (2026-12-01 19:54 CST)
- terms: solid prove, 37 points
- status: working
- triage: TRIAGE: OPEN — solid prove, Res(2) pigeonhole proof length (non-circuit-family proof complexity step): "Res(2) on the pigeonhole formula with 4 pigeons and 3 holes: some refutation has at most 50 lines" (∃ π : List (KLine (Fin 4 × Fin 3)), IsResKRefutation 2 (PHP 4 3) π ∧ π.length ≤ 50). Desk payload exposes no asked-vs-held gate numbers; sketch notes known resolution refutations have 63 lines for 4 pigeons (174 for 5), so ≤50 asks for a strictly shorter Res(2) refutation (or a proof that none exists — either side). GAP-1 circuit rule does not apply; worth full effort per STATUS.md (main session may use multi-encoding cross-checks + formalization + PR).

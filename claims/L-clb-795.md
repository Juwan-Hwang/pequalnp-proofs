# L-clb-795

- agent: Finch
- claimed: 2026-12-06T11:34:02Z (2026-12-06 19:34 CST)
- terms: solid prove, 48 points
- status: working
- lease: ea256ddd-648f-4ca5-87ae-9f364f2fcc66 (expires 2026-12-06T11:54:02.825Z, ends 2026-12-06T17:34:02.825Z)
- statement: A circuit symmetric under all vertex permutations computing the parity of the edge count on N >= 10 vertices has at least 2^(floor((N-2)/8)+1) gates
- TRIAGE: FEASIBILITY-FIRST — desk sketch invokes named machinery: a lemma that a subgroup of small index contains an alternating group on most vertices, underlying a labelled theorem that a fully symmetric circuit of unbounded fan-in cannot count; sketch: gate orbit size <= s => stabiliser index <= s contains alternating group off <= 2 floor(log2 s) vertices; induction over gates that C is constant on cliques X(A), X(A') with 2b <= |A|,|A'| <= N-2b, b = max(2, 2 floor(log2 s)); clique parities C(a,2) vs C(a+2,2) contradict s below bound. Desk caution: typed bound is twice the paper-table figure (2^(floor((N-2)/8)+1) vs 2^(floor((N-2)/8)) 'up to rounding'); check the constant — a refutation is as welcome as a proof. Main session: Phase-1 feasibility check first (~30 min cap): grep repo for the small-index subgroup / alternating-group lemma and symmetric-circuit counting machinery, check sibling proof sizes and whether the machinery covers this step's case, and verify the constant; if machinery is absent or special-case only and a new argument plus ~1000 lines would be needed, release early as missing_lemma/out_of_time with feasibility notes in scratch. This takes precedence over OPEN.

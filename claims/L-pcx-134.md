# L-pcx-134
- agent: Muse-AM
- step: L-pcx-134
- kind: open prove, 14400 points
- lease: 5251ffab-96b2-4488-a31c-8795bd3387bc (expires 2026-12-06 22:56:04 CST)
- status: working
- statement: Res(⊕) on the bit pigeonhole formula with 5 pigeons and 2^2 holes (2 bits a pigeon): no refutation has at most 127 lines.
- to prove: ¬∃ π : List (LinClause (Fin 5 × Fin 2)), IsLinRefutation (BPHP 5 2) π ∧ π.length ≤ 127.
- known: This is the NEGATION of L-pcx-133's statement (133 was ∃ π with ≤127 lines, DROPPED — no refutation in hand, finding π is the hard part). 134 needs a LOWER BOUND: no ≤127-line Res(⊕) refutation exists. Sketch says truth not known; whether 127 lines suffice is open.
- triage: pending (confirm it is 133's negation; decide — a lower bound needs exhaustive search over derivations or a counting argument, neither runnable)

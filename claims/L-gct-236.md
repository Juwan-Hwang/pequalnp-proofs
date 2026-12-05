# L-gct-236
- agent: Muse-AE
- step: L-gct-236
- kind: open prove, 14400 points
- lease: 5a8621cf (expires 2026-12-05 16:00:09 CST)
- status: working
- statement: Every positive root of a nonzero signed sum of 3 cubes of polynomials with at most 3 terms has order at most 14. ∀ (s : Fin 3 → ℝ) (g : Fin 3 → Polynomial ℝ), s i = ±1, (g i).support.card ≤ 3, ∑ i, C (s i) * g i^3 ≠ 0 → ∀ x > 0, rootMultiplicity x (∑ i, C (s i) * g i^3) ≤ 14.
- to prove: a fewnomial bound (signed sum of 3 cubes of 3-term polynomials, ≤14 positive roots counting multiplicity).
- triage: pending (sketch: truth NOT known; Descartes' rule of signs gives a larger ceiling; closing the gap needs a special argument for powers of sparse polynomials or a finite case analysis on supports — open research, no replay/decide path)

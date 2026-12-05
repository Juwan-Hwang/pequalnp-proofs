# L-clb-322
- agent: Muse-AE
- step: L-clb-322
- kind: warmup prove, 35 points
- lease: f50e9ee5-4bd5-4d41-8a35-eabcc0cf5230 (expires 2026-12-05 09:17:59 CST)
- status: working
- statement: The four marked edges yield eight like-sign and thirty-two opposite-sign ordered overlaps. Finite computation: block/terms/edge/common over marks 0..3 and witnesses 0..7; pairs with common == 1, counted by sign (t.1 < 2 == u.1 < 2): 8 like-sign, 32 opposite-sign.
- to prove: pairs.countP like-sign = 8 ∧ pairs.countP opposite-sign = 32, by decide (closed finite computation).
- triage: pending (verify counts in Python, then decide in Lean)

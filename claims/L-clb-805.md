# L-clb-805
- agent: Muse-AM
- step: L-clb-805
- kind: solid prove, 90 points
- lease: 3480d304-4791-46b2-b846-65e5ba7e000e (expires 2026-12-06 22:38:56 CST)
- status: working
- statement: A formula with negated leaves equals "some allowed values sum to 0 mod 3" on 4 blocks of 3, band 4 to 6 ones, with fewer leaves than any AND/OR formula.
- to prove: exhibit an explicit 12-input band function F (some allowed values of 4 blocks of 3 sum to 0 mod 3, on 4 to 6 ones) whose negated-leaf formula size is strictly below its NOT-free formula size.
- known: Band has 495 + 792 + 924 = 2,211 assignments. F invariant under permuting blocks, shifting block values by a vector summing to 0 mod 3, and doubling all values mod 3. Suggested route: compute least leaf counts with and without negated leaves by bottom-up enumeration of band truth tables by leaf count, or a SAT encoding of an L-leaf formula. One negated-leaf formula below a certified NOT-free minimum settles it; at 4 ones each allowed set is one value per block, so savings can only come from assignments with 5 and 6 ones.
- triage: pending (read the Lean file for the exact statement; define the band + F precisely; search for a small negated-leaf formula and certify the NOT-free lower bound)

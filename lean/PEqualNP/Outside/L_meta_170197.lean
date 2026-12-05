import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072535194112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 3]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel

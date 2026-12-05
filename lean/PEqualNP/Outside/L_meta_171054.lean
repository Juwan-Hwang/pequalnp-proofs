import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171054 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433980550405681392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel

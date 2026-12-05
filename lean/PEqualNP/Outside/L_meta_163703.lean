import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163703 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084391809008577024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 1]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel

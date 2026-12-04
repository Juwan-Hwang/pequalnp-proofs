import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140529 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8391460049216894068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [7]⟩,
            ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 6]⟩], 9⟩, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.FanInTwo
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide

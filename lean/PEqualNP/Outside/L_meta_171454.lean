import Mathlib
import PEqualNP.Defs
import PEqualNP.MetaComplexity.L005

theorem PEqualNP.Outside.L_meta_171454 : (¬ (PEqualNP.Library.NP ⊆ PEqualNP.CircuitLowerBounds.PPoly) → PEqualNP.Library.P ≠ PEqualNP.Library.NP) := by
  intro h hEq
  apply h
  rw [← hEq]
  exact PEqualNP.MetaComplexity.L005

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26381 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE h
  subst hE
  obtain ⟨col, hcol⟩ := h
  have edge : ∀ u v : ℕ, (u, v) ∈ [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)] → col u ≠ col v :=
    fun u v hh => hcol (u, v) hh
  -- key: the case col 0 = 0, col 2 = 1
  have key : ∀ c : ℕ → Fin 3, (∀ e ∈ [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)], c e.1 ≠ c e.2) → c 0 = 0 → c 2 = 1 → False := by
    intro c hc h0 h2
    have edge' : ∀ u v : ℕ, (u, v) ∈ [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)] → c u ≠ c v :=
      fun u v hh => hc (u, v) hh
    have n6 : c 6 ≠ 0 := by have hh := edge' 0 6 (by decide); rw [h0] at hh; exact hh.symm
    have n9 : c 9 ≠ 0 := by have hh := edge' 0 9 (by decide); rw [h0] at hh; exact hh.symm
    have n3 : c 3 ≠ 1 := by have hh := edge' 2 3 (by decide); rw [h2] at hh; exact hh.symm
    have n4 : c 4 ≠ 1 := by have hh := edge' 2 4 (by decide); rw [h2] at hh; exact hh.symm
    have n5 : c 5 ≠ 1 := by have hh := edge' 2 5 (by decide); rw [h2] at hh; exact hh.symm
    rcases (show c 3 = 0 ∨ c 3 = 2 by omega) with h3 | h3
    · -- branch A: c 3 = 0
      have a1 : c 1 ≠ 0 := by have hh := edge' 1 3 (by decide); rwa [h3] at hh
      have a4 : c 4 = 2 := by
        have a : c 4 ≠ 0 := by have hh := edge' 3 4 (by decide); rw [h3] at hh; exact hh.symm
        omega
      have a8 : c 8 ≠ 2 := by have hh := edge' 4 8 (by decide); rw [a4] at hh; exact hh.symm
      have a9 : c 9 = 1 := by
        have a : c 9 ≠ 2 := by have hh := edge' 4 9 (by decide); rw [a4] at hh; exact hh.symm
        omega
      have a7 : c 7 ≠ 1 := by have hh := edge' 7 9 (by decide); rwa [a9] at hh
      have a1' : c 1 = 2 := by
        have a : c 1 ≠ 1 := by have hh := edge' 1 9 (by decide); rwa [a9] at hh
        omega
      have a5 : c 5 = 0 := by
        have a : c 5 ≠ 2 := by have hh := edge' 1 5 (by decide); rw [a1'] at hh; exact hh.symm
        omega
      have a7' : c 7 = 2 := by
        have a : c 7 ≠ 0 := by have hh := edge' 5 7 (by decide); rw [a5] at hh; exact hh.symm
        omega
      have a8' : c 8 = 1 := by
        have a : c 8 ≠ 0 := by have hh := edge' 5 8 (by decide); rw [a5] at hh; exact hh.symm
        omega
      have a6 : c 6 = 1 := by
        have a : c 6 ≠ 2 := by have hh := edge' 6 7 (by decide); rwa [a7'] at hh
        omega
      have hh := edge' 6 8 (by decide)
      rw [a6, a8'] at hh
      exact hh rfl
    · -- branch B: c 3 = 2
      have b1 : c 1 ≠ 2 := by have hh := edge' 1 3 (by decide); rwa [h3] at hh
      have b4 : c 4 = 0 := by
        have a : c 4 ≠ 2 := by have hh := edge' 3 4 (by decide); rw [h3] at hh; exact hh.symm
        omega
      have b6 : c 6 = 1 := by
        have a : c 6 ≠ 2 := by have hh := edge' 3 6 (by decide); rw [h3] at hh; exact hh.symm
        omega
      have b8 : c 8 ≠ 0 := by have hh := edge' 4 8 (by decide); rw [b4] at hh; exact hh.symm
      have b7 : c 7 ≠ 1 := by have hh := edge' 6 7 (by decide); rw [b6] at hh; exact hh.symm
      have b8' : c 8 = 2 := by
        have a : c 8 ≠ 1 := by have hh := edge' 6 8 (by decide); rw [b6] at hh; exact hh.symm
        omega
      have b5 : c 5 = 0 := by
        have a : c 5 ≠ 2 := by have hh := edge' 5 8 (by decide); rwa [b8'] at hh
        omega
      have b1' : c 1 = 1 := by
        have a : c 1 ≠ 0 := by have hh := edge' 1 5 (by decide); rwa [b5] at hh
        omega
      have b9 : c 9 = 2 := by
        have a : c 9 ≠ 1 := by have hh := edge' 1 9 (by decide); rw [b1'] at hh; exact hh.symm
        omega
      have b7' : c 7 = 2 := by
        have a : c 7 ≠ 0 := by have hh := edge' 5 7 (by decide); rw [b5] at hh; exact hh.symm
        omega
      have hh := edge' 7 9 (by decide)
      rw [b7', b9] at hh
      exact hh rfl
  -- general case: permute colours so col 0 = 0, col 2 = 1
  have h02 : col 0 ≠ col 2 := edge 0 2 (by decide)
  rcases (show col 0 = 0 ∨ col 0 = 1 ∨ col 0 = 2 by omega) with h0 | h0 | h0 <;>
  rcases (show col 2 = 0 ∨ col 2 = 1 ∨ col 2 = 2 by omega) with h2 | h2 | h2
  · exact absurd (h0.trans h2.symm) h02
  · exact key col hcol h0 h2
  · -- col 0 = 0, col 2 = 2: π = swap 1 2
    have hπ : Function.Injective (Equiv.swap (1 : Fin 3) 2) := (Equiv.swap 1 2).injective
    have hc' : ∀ e ∈ [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)], (Equiv.swap (1 : Fin 3) 2) (col e.1) ≠ (Equiv.swap (1 : Fin 3) 2) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => (Equiv.swap (1 : Fin 3) 2) (col n)) hc' (by rw [h0]; decide) (by rw [h2]; decide)
  · -- col 0 = 1, col 2 = 0: π = swap 0 1
    have hπ : Function.Injective (Equiv.swap (0 : Fin 3) 1) := (Equiv.swap 0 1).injective
    have hc' : ∀ e ∈ [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)], (Equiv.swap (0 : Fin 3) 1) (col e.1) ≠ (Equiv.swap (0 : Fin 3) 1) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => (Equiv.swap (0 : Fin 3) 1) (col n)) hc' (by rw [h0]; decide) (by rw [h2]; decide)
  · exact absurd (h0.trans h2.symm) h02
  · -- col 0 = 1, col 2 = 2: π = (swap 0 1) then (swap 1 2)
    have hπ : Function.Injective ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) := ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)).injective
    have hc' : ∀ e ∈ [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)], ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) (col e.1) ≠ ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) (col n)) hc' (by rw [h0]; decide) (by rw [h2]; decide)
  · -- col 0 = 2, col 2 = 0: π = (swap 0 2) then (swap 0 1)
    have hπ : Function.Injective ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) := ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)).injective
    have hc' : ∀ e ∈ [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)], ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) (col e.1) ≠ ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) (col n)) hc' (by rw [h0]; decide) (by rw [h2]; decide)
  · -- col 0 = 2, col 2 = 1: π = swap 0 2
    have hπ : Function.Injective (Equiv.swap (0 : Fin 3) 2) := (Equiv.swap 0 2).injective
    have hc' : ∀ e ∈ [(0, 2), (0, 6), (0, 9), (1, 3), (1, 5), (1, 9), (2, 3), (2, 4), (2, 5), (3, 4), (3, 6), (4, 8), (4, 9), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9)], (Equiv.swap (0 : Fin 3) 2) (col e.1) ≠ (Equiv.swap (0 : Fin 3) 2) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => (Equiv.swap (0 : Fin 3) 2) (col n)) hc' (by rw [h0]; decide) (by rw [h2]; decide)
  · exact absurd (h0.trans h2.symm) h02

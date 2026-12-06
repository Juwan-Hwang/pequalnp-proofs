import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26361 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE h
  subst hE
  obtain ⟨col, hcol⟩ := h
  have edge : ∀ u v : ℕ, (u, v) ∈ [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)] → col u ≠ col v :=
    fun u v hh => hcol (u, v) hh
  -- key: the case col 0 = 0, col 1 = 1 (unit propagation alone contradicts)
  have key : ∀ c : ℕ → Fin 3, (∀ e ∈ [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)], c e.1 ≠ c e.2) → c 0 = 0 → c 1 = 1 → False := by
    intro c hc h0 h1
    have edge' : ∀ u v : ℕ, (u, v) ∈ [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)] → c u ≠ c v :=
      fun u v hh => hc (u, v) hh
    have n4 : c 4 ≠ 0 := by have hh := edge' 0 4 (by decide); rw [h0] at hh; exact hh.symm
    have n6 : c 6 ≠ 0 := by have hh := edge' 0 6 (by decide); rw [h0] at hh; exact hh.symm
    have n5 : c 5 ≠ 1 := by have hh := edge' 1 5 (by decide); rw [h1] at hh; exact hh.symm
    have n9 : c 9 ≠ 1 := by have hh := edge' 1 9 (by decide); rw [h1] at hh; exact hh.symm
    have g6 : c 6 = 2 := by
      have a : c 6 ≠ 1 := by have hh := edge' 1 6 (by decide); rw [h1] at hh; exact hh.symm
      omega
    have n2 : c 2 ≠ 2 := by have hh := edge' 2 6 (by decide); rwa [g6] at hh
    have n3 : c 3 ≠ 2 := by have hh := edge' 3 6 (by decide); rwa [g6] at hh
    have g9 : c 9 = 0 := by
      have a : c 9 ≠ 2 := by have hh := edge' 6 9 (by decide); rw [g6] at hh; exact hh.symm
      omega
    have n7 : c 7 ≠ 0 := by have hh := edge' 7 9 (by decide); rwa [g9] at hh
    have n8 : c 8 ≠ 0 := by have hh := edge' 8 9 (by decide); rwa [g9] at hh
    have g2 : c 2 = 1 := by
      have a : c 2 ≠ 0 := by have hh := edge' 2 9 (by decide); rwa [g9] at hh
      omega
    have g4 : c 4 = 2 := by
      have a : c 4 ≠ 1 := by have hh := edge' 2 4 (by decide); rw [g2] at hh; exact hh.symm
      omega
    have g8 : c 8 = 2 := by
      have a : c 8 ≠ 1 := by have hh := edge' 2 8 (by decide); rw [g2] at hh; exact hh.symm
      omega
    have g7 : c 7 = 1 := by
      have a : c 7 ≠ 2 := by have hh := edge' 4 7 (by decide); rw [g4] at hh; exact hh.symm
      omega
    have g5 : c 5 = 0 := by
      have a : c 5 ≠ 2 := by have hh := edge' 5 8 (by decide); rwa [g8] at hh
      omega
    have g3 : c 3 = 1 := by
      have a : c 3 ≠ 0 := by have hh := edge' 3 5 (by decide); rwa [g5] at hh
      omega
    have hh := edge' 3 7 (by decide)
    rw [g3, g7] at hh
    exact hh rfl
  -- general case: permute colours so col 0 = 0, col 1 = 1
  have h01 : col 0 ≠ col 1 := edge 0 1 (by decide)
  rcases (show col 0 = 0 ∨ col 0 = 1 ∨ col 0 = 2 by omega) with h0 | h0 | h0 <;>
  rcases (show col 1 = 0 ∨ col 1 = 1 ∨ col 1 = 2 by omega) with h1 | h1 | h1
  · exact absurd (h0.trans h1.symm) h01
  · exact key col hcol h0 h1
  · -- col 0 = 0, col 1 = 2: π = swap 1 2
    have hπ : Function.Injective (Equiv.swap (1 : Fin 3) 2) := (Equiv.swap 1 2).injective
    have hc' : ∀ e ∈ [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)], (Equiv.swap (1 : Fin 3) 2) (col e.1) ≠ (Equiv.swap (1 : Fin 3) 2) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => (Equiv.swap (1 : Fin 3) 2) (col n)) hc' (by rw [h0]; decide) (by rw [h1]; decide)
  · -- col 0 = 1, col 1 = 0: π = swap 0 1
    have hπ : Function.Injective (Equiv.swap (0 : Fin 3) 1) := (Equiv.swap 0 1).injective
    have hc' : ∀ e ∈ [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)], (Equiv.swap (0 : Fin 3) 1) (col e.1) ≠ (Equiv.swap (0 : Fin 3) 1) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => (Equiv.swap (0 : Fin 3) 1) (col n)) hc' (by rw [h0]; decide) (by rw [h1]; decide)
  · exact absurd (h0.trans h1.symm) h01
  · -- col 0 = 1, col 1 = 2: π = (swap 0 1) then (swap 1 2)
    have hπ : Function.Injective ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) := ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)).injective
    have hc' : ∀ e ∈ [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)], ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) (col e.1) ≠ ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)) (col n)) hc' (by rw [h0]; decide) (by rw [h1]; decide)
  · -- col 0 = 2, col 1 = 0: π = (swap 1 2) then (swap 0 1)
    have hπ : Function.Injective ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) := ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)).injective
    have hc' : ∀ e ∈ [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)], ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) (col e.1) ≠ ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)) (col n)) hc' (by rw [h0]; decide) (by rw [h1]; decide)
  · -- col 0 = 2, col 1 = 1: π = swap 0 2
    have hπ : Function.Injective (Equiv.swap (0 : Fin 3) 2) := (Equiv.swap 0 2).injective
    have hc' : ∀ e ∈ [(0, 1), (0, 4), (0, 6), (1, 5), (1, 6), (1, 9), (2, 4), (2, 6), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 9), (7, 9), (8, 9)], (Equiv.swap (0 : Fin 3) 2) (col e.1) ≠ (Equiv.swap (0 : Fin 3) 2) (col e.2) := by
      intro e he hEq; exact hcol e he (hπ hEq)
    exact key (fun n => (Equiv.swap (0 : Fin 3) 2) (col n)) hc' (by rw [h0]; decide) (by rw [h1]; decide)
  · exact absurd (h0.trans h1.symm) h01

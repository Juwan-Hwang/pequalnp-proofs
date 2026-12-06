import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26918 : (
  let N : List (List ℕ) := [[2, 6], [2, 3], [3, 4], [0, 2], [0, 5], [3, 7], [1, 5], [1, 2]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N h
  obtain ⟨p, q, hp0, hq0, hstep, hdisj⟩ := h
  have hN0 : N.getD 0 [] = [2, 6] := rfl
  have hN1 : N.getD 1 [] = [2, 3] := rfl
  have hN3 : N.getD 3 [] = [0, 2] := rfl
  have hN5 : N.getD 5 [] = [3, 7] := rfl
  have hN6 : N.getD 6 [] = [1, 5] := rfl
  have hN7 : N.getD 7 [] = [1, 2] := rfl
  -- p hits 2
  have hp2 : ∃ i, p i = 2 := by
    have h1 : p 1 ∈ N.getD 3 [] := by
      have hh : p 1 ∈ N.getD (p 0) [] := (hstep 0).1
      rwa [hp0] at hh
    rw [hN3] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h1 | h1
    · have h2 : p 2 ∈ N.getD 0 [] := by
        have hh : p 2 ∈ N.getD (p 1) [] := (hstep 1).1
        rwa [h1] at hh
      rw [hN0] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2
      · exact ⟨2, h2⟩
      · exact absurd (h2.trans hq0.symm) (hdisj 2 0)
    · exact ⟨1, h1⟩
  obtain ⟨i, hi⟩ := hp2
  -- q hits 2
  have hq2 : ∃ j, q j = 2 := by
    have h1 : q 1 ∈ N.getD 6 [] := by
      have hh : q 1 ∈ N.getD (q 0) [] := (hstep 0).2
      rwa [hq0] at hh
    rw [hN6] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h1 | h1
    · -- q 1 = 1
      have h2 : q 2 ∈ N.getD 1 [] := by
        have hh : q 2 ∈ N.getD (q 1) [] := (hstep 1).2
        rwa [h1] at hh
      rw [hN1] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2
      · exact ⟨2, h2⟩
      · exact absurd (hp0.trans h2.symm) (hdisj 0 2)
    · -- q 1 = 5
      have h2 : q 2 ∈ N.getD 5 [] := by
        have hh : q 2 ∈ N.getD (q 1) [] := (hstep 1).2
        rwa [h1] at hh
      rw [hN5] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2
      · exact absurd (hp0.trans h2.symm) (hdisj 0 2)
      · -- q 2 = 7
        have h3 : q 3 ∈ N.getD 7 [] := by
          have hh : q 3 ∈ N.getD (q 2) [] := (hstep 2).2
          rwa [h2] at hh
        rw [hN7] at h3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with h3 | h3
        · -- q 3 = 1
          have h4 : q 4 ∈ N.getD 1 [] := by
            have hh : q 4 ∈ N.getD (q 3) [] := (hstep 3).2
            rwa [h3] at hh
          rw [hN1] at h4
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
          rcases h4 with h4 | h4
          · exact ⟨4, h4⟩
          · exact absurd (hp0.trans h4.symm) (hdisj 0 4)
        · exact ⟨3, h3⟩
  obtain ⟨j, hj⟩ := hq2
  exact absurd (hi.trans hj.symm) (hdisj i j)

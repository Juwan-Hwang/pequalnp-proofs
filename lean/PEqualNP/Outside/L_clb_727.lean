import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_727_aux

open Finset
open PEqualNP.CircuitLowerBounds

def ipSign (n : ℕ) (x y : Fin n → Bool) : ℤ :=
  (-1) ^ (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card

theorem ipSign_eq_prod (n : ℕ) (x y : Fin n → Bool) :
    ipSign n x y = ∏ i : Fin n, (if x i = true ∧ y i = true then (-1 : ℤ) else 1) := by
  unfold ipSign
  rw [Finset.prod_ite]
  simp

theorem ipSign_sq (n : ℕ) (x y : Fin n → Bool) : ipSign n x y * ipSign n x y = 1 := by
  unfold ipSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem ipSign_orth (n : ℕ) (y y' : Fin n → Bool) :
    ∑ x : Fin n → Bool, ipSign n x y * ipSign n x y' = if y = y' then (2 : ℤ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → Bool, ipSign n x y * ipSign n x y' =
      ∏ i : Fin n, ((if x i = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if x i = true ∧ y' i = true then (-1 : ℤ) else 1)) := by
    intro x
    rw [ipSign_eq_prod, ipSign_eq_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun (i : Fin n) (b : Bool) => (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i : Fin n, (∑ b : Bool, (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1)) = if y i = y' i then 2 else 0 := by
    intro i
    cases y i <;> cases y' i <;> simp
  simp_rw [h3]
  rw [Finset.prod_ite_zero]
  by_cases h : y = y'
  · subst h; simp
  · have : ¬ ∀ i ∈ (univ : Finset (Fin n)), y i = y' i :=
      fun hh => h (funext fun i => hh i (mem_univ i))
    rw [if_neg this, if_neg h]

theorem ipSign_total (n : ℕ) :
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ipSign n x y = (2 : ℤ) ^ n := by
  have h1 : ∀ x : Fin n → Bool, ipSign n x (fun _ => false) = 1 := by
    intro x
    simp [ipSign]
  rw [Finset.sum_comm]
  have h2 : ∀ y : Fin n → Bool, ∑ x : Fin n → Bool, ipSign n x y =
      if y = (fun _ => false) then (2 : ℤ) ^ n else 0 := by
    intro y
    rw [← ipSign_orth n y (fun _ => false)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h1, mul_one]
  simp_rw [h2]
  simp

theorem ipSign_comm (n : ℕ) (x y : Fin n → Bool) : ipSign n x y = ipSign n y x := by
  unfold ipSign
  congr 2
  refine Finset.filter_congr fun i _ => ?_
  rw [and_comm]

theorem ipSign_orth_symm (n : ℕ) (x x' : Fin n → Bool) :
    ∑ y : Fin n → Bool, ipSign n x y * ipSign n x' y = if x = x' then (2 : ℤ) ^ n else 0 := by
  have h := ipSign_orth n x x'
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ipSign_comm n x y, ipSign_comm n x' y]

theorem ipSign_eq_neg_one_iff (n : ℕ) (x y : Fin n → Bool) :
    ipSign n x y = -1 ↔ Odd (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card := by
  unfold ipSign
  constructor
  · intro h
    by_contra hodd
    have hev : Even (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card :=
      Nat.even_iff.mpr (by
        have h1 := Nat.mod_lt (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card
          (by norm_num : 0 < 2)
        have h2 : ¬ (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1 :=
          fun hh => hodd (Nat.odd_iff.mpr hh)
        omega)
    rw [hev.neg_one_pow] at h
    norm_num at h
  · intro hodd
    exact hodd.neg_one_pow

theorem ipSign_eq_one_iff (n : ℕ) (x y : Fin n → Bool) :
    ipSign n x y = 1 ↔ ¬ Odd (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card := by
  unfold ipSign
  constructor
  · intro h hodd
    rw [hodd.neg_one_pow] at h
    norm_num at h
  · intro hodd
    have hev : Even (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card :=
      Nat.even_iff.mpr (by
        have h1 := Nat.mod_lt (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card
          (by norm_num : 0 < 2)
        have h2 : ¬ (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1 :=
          fun hh => hodd (Nat.odd_iff.mpr hh)
        omega)
    exact hev.neg_one_pow

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq_foldl (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepW x := rfl

theorem foldl_stepW_length (gs : List Gate) (x : List Bool) :
    (gs.foldl stepW x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, stepW]; omega

theorem foldl_stepW_getD (gs : List Gate) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (gs.foldl stepW x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have hlen : (stepW x g).length = x.length + 1 := by simp [stepW]
    rw [List.foldl_cons, ih _ (by omega),
      show stepW x g = x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)] from rfl]
    exact List.getD_append _ _ _ _ h

def Wpref (C : Circuit) (x : List Bool) (j : ℕ) : List Bool :=
  (C.gates.take j).foldl stepW x

theorem Wpref_length (C : Circuit) (x : List Bool) (j : ℕ) (hj : j ≤ C.gates.length) :
    (Wpref C x j).length = x.length + j := by
  unfold Wpref
  rw [foldl_stepW_length, List.length_take, Nat.min_eq_left hj]

theorem Wpref_succ (C : Circuit) (x : List Bool) (j : ℕ) (g : Gate)
    (hg : C.gates[j]? = some g) : Wpref C x (j + 1) = stepW (Wpref C x j) g := by
  unfold Wpref
  rw [List.take_add_one, hg]
  simp [List.foldl_append]

theorem wires_getD_eq_Wpref (C : Circuit) (x : List Bool) (j : ℕ) (hj : j ≤ C.gates.length)
    (i : ℕ) (hi : i < x.length + j) :
    (C.wires x).getD i false = (Wpref C x j).getD i false := by
  rw [wires_eq_foldl, ← List.take_append_drop j C.gates, List.foldl_append]
  show ((C.gates.drop j).foldl stepW ((C.gates.take j).foldl stepW x)).getD i false
    = ((C.gates.take j).foldl stepW x).getD i false
  exact foldl_stepW_getD _ _ _ (by
    rw [foldl_stepW_length, List.length_take, Nat.min_eq_left hj]; exact hi)

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  rw [wires_eq_foldl, foldl_stepW_length]

theorem wires_getD_lt (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := by
  rw [wires_eq_foldl]
  exact foldl_stepW_getD _ _ _ hi

theorem wires_getD_ge (C : Circuit) (x : List Bool) (i : ℕ) (hi : x.length + C.gates.length ≤ i) :
    (C.wires x).getD i false = false := by
  rw [wires_eq_foldl, List.getD_eq_default _ _ (by rw [foldl_stepW_length]; exact hi)]

theorem wires_getD_gate (C : Circuit) (x : List Bool) (j : ℕ) (g : Gate)
    (hg : C.gates[j]? = some g) :
    (C.wires x).getD (x.length + j) false =
      g.op.eval (g.inputs.map fun i => if i < x.length + j then (C.wires x).getD i false else false) := by
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hg
  have hlen : (Wpref C x j).length = x.length + j := Wpref_length C x j (le_of_lt hj)
  have h1 : (C.wires x).getD (x.length + j) false =
      g.op.eval (g.inputs.map fun i => (Wpref C x j).getD i false) := by
    rw [wires_getD_eq_Wpref C x (j + 1) (by omega) (x.length + j) (by omega),
      Wpref_succ C x j g hg]
    simp only [stepW]
    rw [← hlen, List.getD_append_right _ _ _ _ (le_refl _)]
    simp
  rw [h1]
  refine congrArg g.op.eval (List.map_congr_left fun i _ => ?_)
  by_cases hi : i < x.length + j
  · rw [if_pos hi, wires_getD_eq_Wpref C x j (le_of_lt hj) i hi]
  · rw [if_neg hi, List.getD_eq_default _ _ (by rw [hlen]; omega)]

def opCount (op : GateOp) (len k : ℕ) : Bool :=
  match op with
  | GateOp.and => decide (k = len)
  | GateOp.or => decide (0 < k)
  | GateOp.not => true
  | GateOp.mod t => decide (k % t = 0)
  | GateOp.maj => decide (len ≤ 2 * k)

theorem all_id_eq (l : List Bool) : l.all id = decide (l.count true = l.length) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hle : l.count true ≤ l.length := List.count_le_length
    cases b
    · have hne : ¬ (l.count true = l.length + 1) := by omega
      simp [List.all_cons, List.count_cons, hne]
    · simp [List.all_cons, List.count_cons, ih]

theorem any_id_eq (l : List Bool) : l.any id = decide (0 < l.count true) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [List.any_cons, List.count_cons, ih]
    · simp [List.any_cons, List.count_cons]

theorem eval_opCount (op : GateOp) (l : List Bool) (hop : op ≠ GateOp.not) :
    op.eval l = opCount op l.length (l.count true) := by
  cases op with
  | and => exact all_id_eq l
  | or => exact any_id_eq l
  | not => exact absurd rfl hop
  | mod t => rfl
  | maj => rfl

theorem count_split {m : ℕ} (l : List ℕ) (r : ℕ → (Fin m → Bool) → (Fin m → Bool) → Bool)
    (h : ∀ i ∈ l, (∀ x y y', r i x y = r i x y') ∨ (∀ x x' y, r i x y = r i x' y)) :
    ∃ sx sy : (Fin m → Bool) → ℕ, (∀ y, sy y ≤ l.length) ∧
      ∀ x y, (l.map (fun i => r i x y)).count true = sx x + sy y := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨sx, sy, hsy, hcount⟩ := ih (fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))
    rcases h i List.mem_cons_self with hx | hy
    · refine ⟨fun x => (if r i x (fun _ => false) then 1 else 0) + sx x, sy,
        fun y => Nat.le_succ_of_le (hsy y), fun x y => ?_⟩
      rw [List.map_cons, List.count_cons, hcount x y, hx x y (fun _ => false)]
      cases hri : r i x (fun _ => false) <;> simp [hri] <;> omega
    · refine ⟨sx, fun y => (if r i (fun _ => false) y then 1 else 0) + sy y,
        fun y => by
          have hy1 := hsy y
          show (if r i (fun _ => false) y then 1 else 0) + sy y ≤ l.length + 1
          split <;> omega, fun x y => ?_⟩
      rw [List.map_cons, List.count_cons, hcount x y, hy x (fun _ => false) y]
      cases hri : r i (fun _ => false) y <;> simp [hri] <;> omega

theorem sum_map_sign (l : List Bool) :
    (l.map (fun b => if b then (1 : ℤ) else -1)).sum = 2 * (l.count true) - l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [List.count_cons, ih] <;> push_cast <;> ring

theorem list_sq_sum_le (l : List ℤ) :
    l.sum ^ 2 ≤ (l.length : ℤ) * (l.map (fun a => a ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    push_cast
    by_cases hn : (l.length : ℤ) = 0
    · have hl : l = [] := List.length_eq_zero_iff.mp (by exact_mod_cast hn)
      simp [hl]
    · have hn' : (0 : ℤ) < l.length :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by exact_mod_cast hn))
      have key : (l.length : ℤ) *
            (((l.length : ℤ) + 1) * (a ^ 2 + (l.map (fun a => a ^ 2)).sum) - (a + l.sum) ^ 2)
          = (l.sum - (l.length : ℤ) * a) ^ 2
            + ((l.length : ℤ) + 1) * ((l.length : ℤ) * (l.map (fun a => a ^ 2)).sum - l.sum ^ 2) := by
        ring
      have hnn : 0 ≤ (l.length : ℤ) *
            (((l.length : ℤ) + 1) * (a ^ 2 + (l.map (fun a => a ^ 2)).sum) - (a + l.sum) ^ 2) := by
        rw [key]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr ih))
      have hX : 0 ≤ ((l.length : ℤ) + 1) * (a ^ 2 + (l.map (fun a => a ^ 2)).sum)
          - (a + l.sum) ^ 2 := by
        by_contra hcon
        push_neg at hcon
        have hneg := mul_neg_of_pos_of_neg hn' hcon
        linarith
      linarith

theorem sum_list_sum_swap {m : ℕ} (l : List ℕ) (F : ℕ → (Fin m → Bool) → (Fin m → Bool) → ℤ) :
    (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, (l.map (fun i => F i x y)).sum)
      = (l.map (fun i => ∑ x : Fin m → Bool, ∑ y : Fin m → Bool, F i x y)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem corr_psi_bound {m : ℕ} (ψ : ℕ → ℤ) (hψ : ∀ k, ψ k * ψ k = 1)
    (sx sy : (Fin m → Bool) → ℕ) (W : ℕ) (hsy : ∀ y, sy y ≤ W) :
    (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * ψ (sx x + sy y)) ^ 2
      ≤ ((W : ℤ) + 1) * ((2 : ℤ) ^ m) ^ 3 := by
  set T : (Fin m → Bool) → ℤ :=
    fun y => ∑ x : Fin m → Bool, ipSign m x y * ψ (sx x + sy y) with hT
  have hcorr : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * ψ (sx x + sy y))
      = ∑ y : Fin m → Bool, T y := Finset.sum_comm
  have horth : ∀ v : ℕ, (∑ y : Fin m → Bool,
        (∑ x : Fin m → Bool, ipSign m x y * ψ (sx x + v)) ^ 2) = ((2 : ℤ) ^ m) ^ 2 := by
    intro v
    have h1 : ∀ y : Fin m → Bool, (∑ x : Fin m → Bool, ipSign m x y * ψ (sx x + v)) ^ 2
        = ∑ x : Fin m → Bool, ∑ x' : Fin m → Bool,
            ipSign m x y * ipSign m x' y * (ψ (sx x + v) * ψ (sx x' + v)) := by
      intro y
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : Fin m → Bool, (∑ y : Fin m → Bool, ∑ x' : Fin m → Bool,
          ipSign m x y * ipSign m x' y * (ψ (sx x + v) * ψ (sx x' + v)))
        = ∑ x' : Fin m → Bool, (ψ (sx x + v) * ψ (sx x' + v)) *
            (∑ y : Fin m → Bool, ipSign m x y * ipSign m x' y) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    simp_rw [h2, ipSign_orth_symm]
    have h3 : ∀ x : Fin m → Bool, (∑ x' : Fin m → Bool,
          ψ (sx x + v) * ψ (sx x' + v) * (if x = x' then (2 : ℤ) ^ m else 0))
        = (2 : ℤ) ^ m := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp [hψ]
      · intro x' _ hx'
        rw [if_neg (Ne.symm hx')]
        simp
      · simp
    simp_rw [h3]
    simp [pow_two]
  have hinner : ∀ v : ℕ, (∑ y ∈ Finset.univ.filter (fun y => sy y = v), T y ^ 2)
      ≤ ((2 : ℤ) ^ m) ^ 2 := by
    intro v
    have heq : (∑ y ∈ Finset.univ.filter (fun y => sy y = v), T y ^ 2)
        = ∑ y ∈ Finset.univ.filter (fun y => sy y = v),
            (∑ x : Fin m → Bool, ipSign m x y * ψ (sx x + v)) ^ 2 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyv : sy y = v := (Finset.mem_filter.mp hy).2
      simp only [hT]
      rw [hyv]
    rw [heq, ← horth v]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y _ _ => sq_nonneg _)
  have hT2 : (∑ y : Fin m → Bool, T y ^ 2) ≤ ((W : ℤ) + 1) * ((2 : ℤ) ^ m) ^ 2 := by
    have hsplit : (∑ y : Fin m → Bool, T y ^ 2)
        = ∑ v ∈ Finset.range (W + 1), ∑ y ∈ Finset.univ.filter (fun y => sy y = v), T y ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (W + 1))
        (g := sy) (f := fun y => T y ^ 2)
        (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hsy y)))).symm
    rw [hsplit]
    have hle := Finset.sum_le_card_nsmul (Finset.range (W + 1))
      (fun v => ∑ y ∈ Finset.univ.filter (fun y => sy y = v), T y ^ 2) (((2 : ℤ) ^ m) ^ 2)
      (fun v _ => hinner v)
    rw [Finset.card_range] at hle
    refine hle.trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    push_cast
    ring
  calc (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * ψ (sx x + sy y)) ^ 2
      = (∑ y : Fin m → Bool, T y) ^ 2 := by rw [hcorr]
    _ ≤ (Finset.univ.card : ℤ) * ∑ y : Fin m → Bool, T y ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (2 : ℤ) ^ m * ∑ y : Fin m → Bool, T y ^ 2 := by simp
    _ ≤ (2 : ℤ) ^ m * (((W : ℤ) + 1) * ((2 : ℤ) ^ m) ^ 2) :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
    _ = ((W : ℤ) + 1) * ((2 : ℤ) ^ m) ^ 3 := by ring

def wv (C : Circuit) {m : ℕ} (e : (Fin m → Bool) → (Fin m → Bool) → List Bool) (i : ℕ)
    (x y : Fin m → Bool) : Bool :=
  (C.wires (e x y)).getD i false

def rd (C : Circuit) {m : ℕ} (e : (Fin m → Bool) → (Fin m → Bool) → List Bool) (N j i : ℕ)
    (x y : Fin m → Bool) : Bool :=
  if i < N + j then wv C e i x y else false

def XSide {m : ℕ} (f : (Fin m → Bool) → (Fin m → Bool) → Bool) : Prop :=
  ∀ x y y', f x y = f x y'

def YSide {m : ℕ} (f : (Fin m → Bool) → (Fin m → Bool) → Bool) : Prop :=
  ∀ x x' y, f x y = f x' y

theorem wv_lt {m N : ℕ} (C : Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool)
    (hlen : ∀ x y, (e x y).length = N) (i : ℕ) (hi : i < N) (x y : Fin m → Bool) :
    wv C e i x y = (e x y).getD i false :=
  wires_getD_lt C (e x y) i (by rw [hlen x y]; exact hi)

theorem wv_input_side {m N : ℕ} (C : Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool)
    (hlen : ∀ x y, (e x y).length = N)
    (hside : ∀ p : ℕ, (∀ x x' y, (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ x y y', (e x y).getD p false = (e x y').getD p false))
    (i : ℕ) (hi : i < N) : XSide (wv C e i) ∨ YSide (wv C e i) := by
  rcases hside i with h | h
  · right
    intro x x' y
    rw [wv_lt C e hlen i hi, wv_lt C e hlen i hi, h x x' y]
  · left
    intro x y y'
    rw [wv_lt C e hlen i hi, wv_lt C e hlen i hi, h x y y']

theorem wv_gate {m N : ℕ} (C : Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool)
    (hlen : ∀ x y, (e x y).length = N) (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
    (x y : Fin m → Bool) :
    wv C e (N + j) x y = g.op.eval (g.inputs.map fun i => rd C e N j i x y) := by
  have h := wires_getD_gate C (e x y) j g hg
  rw [hlen x y] at h
  exact h

theorem wv_not_gate_side {m N : ℕ} (C : Circuit)
    (e : (Fin m → Bool) → (Fin m → Bool) → List Bool)
    (hlen : ∀ x y, (e x y).length = N)
    (hside : ∀ p : ℕ, (∀ x x' y, (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ x y y', (e x y).getD p false = (e x y').getD p false))
    (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g) (hop : g.op = GateOp.not)
    (hinputs : ∀ i' ∈ g.inputs, i' < N) :
    XSide (wv C e (N + j)) ∨ YSide (wv C e (N + j)) := by
  have hgate : ∀ x y, wv C e (N + j) x y
      = !((g.inputs.map fun i => rd C e N j i x y).headD false) := by
    intro x y
    rw [wv_gate C e hlen j g hg x y, hop]
    rfl
  cases hinputs' : g.inputs with
  | nil =>
    left
    intro x y y'
    rw [hgate, hgate]
    simp [hinputs']
  | cons i₀ rest =>
    have hi₀ : i₀ < N := hinputs i₀ (by rw [hinputs']; exact List.mem_cons_self)
    have hval : ∀ x y, wv C e (N + j) x y = !((e x y).getD i₀ false) := by
      intro x y
      rw [hgate, hinputs']
      have hhead : (List.map (fun i => rd C e N j i x y) (i₀ :: rest)).headD false
          = rd C e N j i₀ x y := rfl
      rw [hhead]
      unfold rd
      rw [if_pos (by omega : i₀ < N + j), wv_lt C e hlen i₀ hi₀]
    rcases hside i₀ with h | h
    · right
      intro x x' y
      rw [hval, hval, h x x' y]
    · left
      intro x y y'
      rw [hval, hval, h x y y']

theorem side_phi {m : ℕ} (f : (Fin m → Bool) → (Fin m → Bool) → Bool) (W : ℕ)
    (h : XSide f ∨ YSide f) :
    ∃ φ : ℕ → Bool, ∃ sx sy : (Fin m → Bool) → ℕ, (∀ y, sy y ≤ W + 1) ∧
      ∀ x y, f x y = φ (sx x + sy y) := by
  rcases h with hx | hy
  · refine ⟨fun k => decide (k = 1), fun x => if f x (fun _ => false) then 1 else 0,
      fun _ => 0, fun y => Nat.zero_le _, fun x y => ?_⟩
    rw [hx x y (fun _ => false)]
    show f x (fun _ => false) = decide ((if f x (fun _ => false) then 1 else 0) + 0 = 1)
    rcases Bool.eq_false_or_eq_true (f x (fun _ => false)) with h | h <;> simp [h]
  · refine ⟨fun k => decide (k = 1), fun _ => 0,
      fun y => if f (fun _ => false) y then 1 else 0,
      fun y => by
        show (if f (fun _ => false) y then 1 else 0) ≤ W + 1
        split <;> omega, fun x y => ?_⟩
    rw [hy x (fun _ => false) y]
    show f (fun _ => false) y = decide (0 + (if f (fun _ => false) y then 1 else 0) = 1)
    rcases Bool.eq_false_or_eq_true (f (fun _ => false) y) with h | h <;> simp [h]

theorem rd_side {m N F W : ℕ} (C : Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool)
    (hlen : ∀ x y, (e x y).length = N)
    (hside : ∀ p : ℕ, (∀ x x' y, (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ x y y', (e x y).getD p false = (e x y').getD p false))
    (hgates : ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g →
      (N + j = C.output → g.op ∈ ({GateOp.and, GateOp.or, GateOp.maj} : Set GateOp) ∧
        g.inputs.length ≤ F) ∧
      (N + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < N ∨ N + j ≤ i ∨
        ∃ h : Gate, C.gates[i - N]? = some h ∧ h.op = GateOp.not ∧ ∀ i' ∈ h.inputs, i' < N))
    (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g) (hjout : N + j ≠ C.output)
    (i : ℕ) (hi : i ∈ g.inputs) : XSide (rd C e N j i) ∨ YSide (rd C e N j i) := by
  obtain ⟨-, hinputs⟩ := (hgates j g hg).2 hjout
  have hrd_eq : ∀ x y, i < N + j → rd C e N j i x y = wv C e i x y := by
    intro x y hij
    unfold rd
    rw [if_pos hij]
  have hconst : ∀ x y, N + j ≤ i → rd C e N j i x y = false := by
    intro x y hij
    unfold rd
    rw [if_neg (by omega)]
  rcases hinputs i hi with h1 | h2 | ⟨h, hh, hhop, hhinputs⟩
  · rcases wv_input_side C e hlen hside i h1 with hx | hy
    · left
      intro x y y'
      rw [hrd_eq x y (by omega), hrd_eq x y' (by omega), hx x y y']
    · right
      intro x x' y
      rw [hrd_eq x y (by omega), hrd_eq x' y (by omega), hy x x' y]
  · left
    intro x y y'
    rw [hconst x y h2, hconst x y' h2]
  · by_cases hi1 : i < N
    · rcases wv_input_side C e hlen hside i hi1 with hx | hy
      · left
        intro x y y'
        rw [hrd_eq x y (by omega), hrd_eq x y' (by omega), hx x y y']
      · right
        intro x x' y
        rw [hrd_eq x y (by omega), hrd_eq x' y (by omega), hy x x' y]
    · by_cases hi2 : i < N + j
      · have hNi : N + (i - N) = i := by omega
        have hside_wv := wv_not_gate_side C e hlen hside (i - N) h hh hhop hhinputs
        rw [hNi] at hside_wv
        rcases hside_wv with hx | hy
        · left
          intro x y y'
          rw [hrd_eq x y hi2, hrd_eq x y' hi2, hx x y y']
        · right
          intro x x' y
          rw [hrd_eq x y hi2, hrd_eq x' y hi2, hy x x' y]
      · left
        intro x y y'
        rw [hconst x y (by omega), hconst x y' (by omega)]

theorem wv_gate_phi {m N F W : ℕ} (C : Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool)
    (hlen : ∀ x y, (e x y).length = N)
    (hside : ∀ p : ℕ, (∀ x x' y, (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ x y y', (e x y).getD p false = (e x y').getD p false))
    (hgates : ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g →
      (N + j = C.output → g.op ∈ ({GateOp.and, GateOp.or, GateOp.maj} : Set GateOp) ∧
        g.inputs.length ≤ F) ∧
      (N + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < N ∨ N + j ≤ i ∨
        ∃ h : Gate, C.gates[i - N]? = some h ∧ h.op = GateOp.not ∧ ∀ i' ∈ h.inputs, i' < N))
    (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g) (hjout : N + j ≠ C.output) :
    ∃ φ : ℕ → Bool, ∃ sx sy : (Fin m → Bool) → ℕ, (∀ y, sy y ≤ W + 1) ∧
      ∀ x y, wv C e (N + j) x y = φ (sx x + sy y) := by
  obtain ⟨hW, -⟩ := (hgates j g hg).2 hjout
  have hrd : ∀ i ∈ g.inputs, XSide (rd C e N j i) ∨ YSide (rd C e N j i) :=
    fun i hi => rd_side C e hlen hside hgates j g hg hjout i hi
  by_cases hop : g.op = GateOp.not
  · have hgate : ∀ x y, wv C e (N + j) x y
        = !((g.inputs.map fun i => rd C e N j i x y).headD false) := by
      intro x y
      rw [wv_gate C e hlen j g hg x y, hop]
      rfl
    have hside_wv : XSide (wv C e (N + j)) ∨ YSide (wv C e (N + j)) := by
      cases hinputs' : g.inputs with
      | nil =>
        left
        intro x y y'
        rw [hgate, hgate]
        simp [hinputs']
      | cons i₀ rest =>
        have hval : ∀ x y, wv C e (N + j) x y = !(rd C e N j i₀ x y) := by
          intro x y
          rw [hgate, hinputs']
          rfl
        rcases hrd i₀ (by rw [hinputs']; exact List.mem_cons_self) with hx | hy
        · left
          intro x y y'
          rw [hval, hval, hx x y y']
        · right
          intro x x' y
          rw [hval, hval, hy x x' y]
    exact side_phi _ W hside_wv
  · obtain ⟨sx, sy, hsy, hcount⟩ := count_split g.inputs (rd C e N j) hrd
    refine ⟨fun k => opCount g.op g.inputs.length k, sx, sy,
      fun y => le_trans (hsy y) (by omega), fun x y => ?_⟩
    rw [wv_gate C e hlen j g hg x y, eval_opCount g.op _ hop, List.length_map, hcount x y]

theorem wv_phi {m N F W : ℕ} (C : Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool)
    (hlen : ∀ x y, (e x y).length = N)
    (hside : ∀ p : ℕ, (∀ x x' y, (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ x y y', (e x y).getD p false = (e x y').getD p false))
    (hgates : ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g →
      (N + j = C.output → g.op ∈ ({GateOp.and, GateOp.or, GateOp.maj} : Set GateOp) ∧
        g.inputs.length ≤ F) ∧
      (N + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < N ∨ N + j ≤ i ∨
        ∃ h : Gate, C.gates[i - N]? = some h ∧ h.op = GateOp.not ∧ ∀ i' ∈ h.inputs, i' < N))
    (i : ℕ) (hi : i ≠ C.output) :
    ∃ φ : ℕ → Bool, ∃ sx sy : (Fin m → Bool) → ℕ, (∀ y, sy y ≤ W + 1) ∧
      ∀ x y, wv C e i x y = φ (sx x + sy y) := by
  by_cases hiN : i < N
  · exact side_phi _ W (wv_input_side C e hlen hside i hiN)
  by_cases hiG : i < N + C.gates.length
  · obtain ⟨g, hg⟩ : ∃ g, C.gates[i - N]? = some g :=
      ⟨_, List.getElem?_eq_getElem (by omega : i - N < C.gates.length)⟩
    have hNi : N + (i - N) = i := by omega
    have hphi := wv_gate_phi C e hlen hside hgates (i - N) g hg (by rw [hNi]; exact hi)
    rwa [hNi] at hphi
  · refine ⟨fun _ => false, fun _ => 0, fun _ => 0, fun y => Nat.zero_le _, fun x y => ?_⟩
    show (C.wires (e x y)).getD i false = false
    exact wires_getD_ge C (e x y) i (by rw [hlen x y]; omega)

def corrOf {m : ℕ} (f : (Fin m → Bool) → (Fin m → Bool) → Bool) : ℤ :=
  ∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * (if f x y then (1 : ℤ) else -1)

theorem corrOf_phi_bound {m : ℕ} (f : (Fin m → Bool) → (Fin m → Bool) → Bool)
    (φ : ℕ → Bool) (sx sy : (Fin m → Bool) → ℕ) (W : ℕ)
    (hf : ∀ x y, f x y = φ (sx x + sy y)) (hsy : ∀ y, sy y ≤ W) :
    (corrOf f) ^ 2 ≤ ((W : ℤ) + 1) * ((2 : ℤ) ^ m) ^ 3 := by
  have hψ : ∀ k : ℕ, (if φ k then (1 : ℤ) else -1) * (if φ k then (1 : ℤ) else -1) = 1 := by
    intro k
    cases h : φ k <;> simp [h]
  have heq : corrOf f = ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
      ipSign m x y * (if φ (sx x + sy y) then (1 : ℤ) else -1) := by
    unfold corrOf
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hf x y]
  rw [heq]
  exact corr_psi_bound (fun k => if φ k then (1 : ℤ) else -1) hψ sx sy W hsy

theorem sum_map_sign' {α : Type} (l : List α) (f : α → Bool) :
    (l.map (fun a => if f a then (1 : ℤ) else -1)).sum
      = 2 * ((l.map f).count true) - l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hfa : f a = true
    · simp only [List.map_cons, List.sum_cons, List.count_cons, List.length_cons, ih]
      simp [hfa]
      push_cast
      ring
    · have hfa' : f a = false := by
        cases h : f a with
        | false => rfl
        | true => exact absurd h hfa
      simp only [List.map_cons, List.sum_cons, List.count_cons, List.length_cons, ih]
      simp [hfa']
      push_cast
      ring

theorem final_alg1 {u t Fp Fz Wz : ℤ} (hu : u ≤ 2 * t - 1) (ht : t ≤ Fp)
    (hFpF : Fp ≤ Fz) (hFp1 : 1 ≤ Fp) (hWz : 0 ≤ Wz) :
    u ≤ 8 * Fz ^ 2 * (Wz + 2) := by
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ Fz - 1 by linarith) (show (0 : ℤ) ≤ Fz by linarith),
    mul_nonneg (show (0 : ℤ) ≤ Fz ^ 2 by positivity) hWz]

theorem final_alg2 {u t Fp Fz Wz : ℤ}
    (hsq : (u - 2 * t + 1) ^ 2 ≤ 4 * Fp ^ 2 * ((Wz + 2) * u))
    (ht : t ≤ Fp) (hFpF : Fp ≤ Fz) (hFp1 : 1 ≤ Fp) (hWz : 0 ≤ Wz) (hu : 0 < u) :
    u ≤ 8 * Fz ^ 2 * (Wz + 2) := by
  have hu_sq : u ^ 2 ≤ 4 * Fp ^ 2 * ((Wz + 2) * u) + 2 * u * (2 * Fp - 1) := by
    nlinarith [hsq, sq_nonneg (2 * t - 1),
      mul_nonneg hu.le (show (0 : ℤ) ≤ Fp - t by linarith)]
  have hu3 : u ≤ 4 * Fp ^ 2 * (Wz + 2) + 2 * (2 * Fp - 1) := by
    have h1 : u * u ≤ u * (4 * Fp ^ 2 * (Wz + 2) + 2 * (2 * Fp - 1)) := by
      rw [pow_two] at hu_sq
      nlinarith [hu_sq]
    exact le_of_mul_le_mul_left h1 hu
  nlinarith [hu3,
    mul_nonneg (show (0 : ℤ) ≤ Fz ^ 2 - Fp ^ 2 by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ Fz - Fp by linarith)
        (show (0 : ℤ) ≤ Fz + Fp by linarith)])
      (show (0 : ℤ) ≤ Wz + 2 by linarith),
    mul_nonneg (show (0 : ℤ) ≤ Fp - 1 by linarith) (show (0 : ℤ) ≤ Fp by linarith)]

end PEqualNP.Outside.L_clb_727_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_clb_727_aux

theorem PEqualNP.Outside.L_clb_727 : (∀ (m N F W : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool),
  1 ≤ m →
  (∀ (x y : Fin m → Bool), (e x y).length = N) →
  (∀ p : ℕ, (∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
    (∀ (x y y' : Fin m → Bool), (e x y).getD p false = (e x y').getD p false)) →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (N + j = C.output → g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.maj} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ F) ∧
    (N + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < N ∨ N + j ≤ i ∨
      ∃ h : PEqualNP.CircuitLowerBounds.Gate, C.gates[i - N]? = some h ∧ h.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ ∀ i' ∈ h.inputs, i' < N)) →
  (∀ (x y : Fin m → Bool), C.eval (e x y) = true ↔
    Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card) →
  2 ^ m ≤ 8 * F ^ 2 * (W + 2)) := by
  intro m N F W C e hm hlen hside hgates hip
  set e₀ : Fin m → Bool := fun i => decide (i = ⟨0, hm⟩) with he₀
  set z₀ : Fin m → Bool := fun _ => false with hz₀
  have hcard11 : (Finset.univ.filter (fun i : Fin m => e₀ i = true ∧ e₀ i = true)).card = 1 := by
    have hset : Finset.univ.filter (fun i : Fin m => e₀ i = true ∧ e₀ i = true) = {⟨0, hm⟩} := by
      ext i
      simp [he₀]
    rw [hset]
    simp
  have hcard00 : (Finset.univ.filter (fun i : Fin m => z₀ i = true ∧ z₀ i = true)).card = 0 := by
    simp [hz₀]
  have hcard10 : (Finset.univ.filter (fun i : Fin m => e₀ i = true ∧ z₀ i = true)).card = 0 := by
    simp [hz₀]
  have hcard01 : (Finset.univ.filter (fun i : Fin m => z₀ i = true ∧ e₀ i = true)).card = 0 := by
    simp [hz₀]
  have hev11 : C.eval (e e₀ e₀) = true := (hip e₀ e₀).mpr (by rw [hcard11]; exact ⟨0, rfl⟩)
  have hev00 : C.eval (e z₀ z₀) = false := by
    cases h' : C.eval (e z₀ z₀) with
    | false => rfl
    | true =>
      exfalso
      have hodd := (hip z₀ z₀).mp h'
      rw [hcard00] at hodd
      obtain ⟨k, hk⟩ := hodd
      omega
  have hev10 : C.eval (e e₀ z₀) = false := by
    cases h' : C.eval (e e₀ z₀) with
    | false => rfl
    | true =>
      exfalso
      have hodd := (hip e₀ z₀).mp h'
      rw [hcard10] at hodd
      obtain ⟨k, hk⟩ := hodd
      omega
  have hev01 : C.eval (e z₀ e₀) = false := by
    cases h' : C.eval (e z₀ e₀) with
    | false => rfl
    | true =>
      exfalso
      have hodd := (hip z₀ e₀).mp h'
      rw [hcard01] at hodd
      obtain ⟨k, hk⟩ := hodd
      omega
  by_cases hout1 : C.output < N
  · rcases wv_input_side C e hlen hside C.output hout1 with hx | hy
    · have heq : wv C e C.output e₀ e₀ = wv C e C.output e₀ z₀ := hx e₀ e₀ z₀
      have e1 : wv C e C.output e₀ e₀ = true := hev11
      have e2 : wv C e C.output e₀ z₀ = false := hev10
      rw [e1, e2] at heq
      simp at heq
    · have heq : wv C e C.output e₀ e₀ = wv C e C.output z₀ e₀ := hy e₀ z₀ e₀
      have e1 : wv C e C.output e₀ e₀ = true := hev11
      have e2 : wv C e C.output z₀ e₀ = false := hev01
      rw [e1, e2] at heq
      simp at heq
  by_cases hout2 : N + C.gates.length ≤ C.output
  · have heq : C.eval (e e₀ e₀) = false :=
      wires_getD_ge C (e e₀ e₀) C.output (by rw [hlen e₀ e₀]; exact hout2)
    rw [hev11] at heq
    simp at heq
  obtain ⟨jstar, hjstar_eq, hjstar_lt⟩ : ∃ j, C.output = N + j ∧ j < C.gates.length :=
    ⟨C.output - N, by omega, by omega⟩
  obtain ⟨gstar, hgstar⟩ : ∃ g, C.gates[jstar]? = some g :=
    ⟨_, List.getElem?_eq_getElem hjstar_lt⟩
  obtain ⟨hop, hF⟩ := (hgates jstar gstar hgstar).1 hjstar_eq.symm
  set F' : ℕ := gstar.inputs.length with hF'
  set S : (Fin m → Bool) → (Fin m → Bool) → ℤ :=
    fun x y => (gstar.inputs.map (fun i => if rd C e N jstar i x y then (1 : ℤ) else -1)).sum with hS
  have hS_eq : ∀ x y, S x y
      = 2 * ((gstar.inputs.map (fun i => rd C e N jstar i x y)).count true) - F' := by
    intro x y
    show (gstar.inputs.map (fun i => if rd C e N jstar i x y then (1 : ℤ) else -1)).sum = _
    rw [sum_map_sign', hF']
  have hcount_le : ∀ x y, (gstar.inputs.map (fun i => rd C e N jstar i x y)).count true ≤ F' := by
    intro x y
    have h := List.count_le_length (a := true)
      (l := gstar.inputs.map (fun i => rd C e N jstar i x y))
    rwa [List.length_map] at h
  have hwv_out : ∀ x y, wv C e (N + jstar) x y
      = opCount gstar.op F' ((gstar.inputs.map (fun i => rd C e N jstar i x y)).count true) := by
    intro x y
    rw [wv_gate C e hlen jstar gstar hgstar x y,
      eval_opCount gstar.op _ (by
        intro hnot
        rw [hnot] at hop
        simp at hop),
      List.length_map, ← hF']
  have hwv_eval : ∀ x y, wv C e (N + jstar) x y = C.eval (e x y) := by
    intro x y
    rw [← hjstar_eq]
    rfl
  obtain ⟨t, ht⟩ : ∃ t : ℤ, ∀ x y, (wv C e (N + jstar) x y = true ↔ t ≤ S x y) := by
    have hop' : gstar.op = GateOp.and ∨ gstar.op = GateOp.or ∨ gstar.op = GateOp.maj := by
      simpa using hop
    rcases hop' with hop1 | hop1 | hop1
    · refine ⟨F', fun x y => ?_⟩
      rw [hwv_out x y, hop1]
      show (decide ((gstar.inputs.map (fun i => rd C e N jstar i x y)).count true = F') = true) ↔ _
      simp only [decide_eq_true_eq, hS_eq]
      have hc := hcount_le x y
      constructor <;> intro h <;> omega
    · refine ⟨2 - F', fun x y => ?_⟩
      rw [hwv_out x y, hop1]
      show (decide (0 < (gstar.inputs.map (fun i => rd C e N jstar i x y)).count true) = true) ↔ _
      simp only [decide_eq_true_eq, hS_eq]
      constructor <;> intro h <;> omega
    · refine ⟨0, fun x y => ?_⟩
      rw [hwv_out x y, hop1]
      show (decide (F' ≤ 2 * (gstar.inputs.map (fun i => rd C e N jstar i x y)).count true) = true) ↔ _
      simp only [decide_eq_true_eq, hS_eq]
      constructor <;> intro h <;> omega
  have hS_le : ∀ x y, S x y ≤ F' := by
    intro x y
    rw [hS_eq x y]
    have hc := hcount_le x y
    omega
  have hS_ge : ∀ x y, -(F' : ℤ) ≤ S x y := by
    intro x y
    rw [hS_eq x y]
    have hc := hcount_le x y
    omega
  have ht_le : t ≤ F' := by
    have h1 : t ≤ S e₀ e₀ := (ht e₀ e₀).mp (by rw [hwv_eval]; exact hev11)
    exact le_trans h1 (hS_le e₀ e₀)
  have ht_ge : 1 - (F' : ℤ) ≤ t := by
    have h1 : ¬ t ≤ S z₀ z₀ := by
      intro hle
      have htrue : wv C e (N + jstar) z₀ z₀ = true := (ht z₀ z₀).mpr hle
      rw [hwv_eval, hev00] at htrue
      simp at htrue
    have h2 := hS_ge z₀ z₀
    omega
  have hpt : ∀ x y, ipSign m x y * (2 * S x y - 2 * t + 1) ≤ -1 := by
    intro x y
    by_cases hodd : Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card
    · have hs : ipSign m x y = -1 := (ipSign_eq_neg_one_iff m x y).mpr hodd
      have htrue : wv C e (N + jstar) x y = true := by
        rw [hwv_eval]
        exact (hip x y).mpr hodd
      have hle : t ≤ S x y := (ht x y).mp htrue
      rw [hs]
      linarith
    · have hs : ipSign m x y = 1 := (ipSign_eq_one_iff m x y).mpr hodd
      have hfalse : ¬ t ≤ S x y := by
        intro hle
        have htrue : wv C e (N + jstar) x y = true := (ht x y).mpr hle
        rw [hwv_eval] at htrue
        exact hodd ((hip x y).mp htrue)
      rw [hs]
      omega
  have hsum : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * (2 * S x y - 2 * t + 1))
      ≤ -(((2 : ℤ) ^ m) ^ 2) := by
    have h1 : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * (2 * S x y - 2 * t + 1))
        ≤ ∑ _x : Fin m → Bool, ∑ _y : Fin m → Bool, (-1 : ℤ) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    refine h1.trans (le_of_eq ?_)
    simp [pow_two]
  have hexp : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * (2 * S x y - 2 * t + 1))
      = 2 * (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * S x y)
        - (2 * t - 1) * (2 : ℤ) ^ m := by
    have h1 : ∀ x y : Fin m → Bool, ipSign m x y * (2 * S x y - 2 * t + 1)
        = 2 * (ipSign m x y * S x y) - (2 * t - 1) * ipSign m x y := by
      intro x y
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ipSign_total]
  have hD : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * S x y)
      = (gstar.inputs.map (fun i => corrOf (rd C e N jstar i))).sum := by
    have h1 : ∀ x y : Fin m → Bool, ipSign m x y * S x y
        = (gstar.inputs.map
            (fun i => ipSign m x y * (if rd C e N jstar i x y then (1 : ℤ) else -1))).sum := by
      intro x y
      show ipSign m x y
          * (gstar.inputs.map (fun i => if rd C e N jstar i x y then (1 : ℤ) else -1)).sum = _
      rw [← List.sum_map_mul_left]
    simp_rw [h1]
    rw [sum_list_sum_swap]
    rfl
  have hD2 : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * S x y) ^ 2
      ≤ (F' : ℤ) * (gstar.inputs.map (fun i => (corrOf (rd C e N jstar i)) ^ 2)).sum := by
    rw [hD]
    have h := list_sq_sum_le (gstar.inputs.map (fun i => corrOf (rd C e N jstar i)))
    rwa [List.length_map, List.map_map, ← hF'] at h
  have hcorr_bound : ∀ i, (corrOf (rd C e N jstar i)) ^ 2
      ≤ ((W : ℤ) + 2) * ((2 : ℤ) ^ m) ^ 3 := by
    intro i
    by_cases hi : i < N + jstar
    · have hiout : i ≠ C.output := by rw [hjstar_eq]; omega
      obtain ⟨φ, sx, sy, hsy, hφ⟩ := wv_phi C e hlen hside hgates i hiout
      have hrd : ∀ x y, rd C e N jstar i x y = φ (sx x + sy y) := by
        intro x y
        unfold rd
        rw [if_pos hi]
        exact hφ x y
      have h := corrOf_phi_bound (rd C e N jstar i) φ sx sy (W + 1) hrd hsy
      refine h.trans (le_of_eq ?_)
      push_cast
      ring
    · have hrd : ∀ x y, rd C e N jstar i x y = false := by
        intro x y
        unfold rd
        rw [if_neg hi]
      have hcorr_eq : corrOf (rd C e N jstar i) = -((2 : ℤ) ^ m) := by
        unfold corrOf
        simp_rw [hrd]
        simp [ipSign_total]
      rw [hcorr_eq]
      have hpos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
      have hu1 : (1 : ℤ) ≤ (2 : ℤ) ^ m := hpos
      nlinarith [sq_nonneg ((2 : ℤ) ^ m), mul_nonneg hpos.le (show (0 : ℤ) ≤ ((W : ℤ) + 2) * (2 : ℤ) ^ m - 1 by nlinarith [hpos])]
  have hsum_corr2 : (gstar.inputs.map (fun i => (corrOf (rd C e N jstar i)) ^ 2)).sum
      ≤ (F' : ℤ) * (((W : ℤ) + 2) * ((2 : ℤ) ^ m) ^ 3) := by
    have h := List.sum_le_length_nsmul
      (gstar.inputs.map (fun i => (corrOf (rd C e N jstar i)) ^ 2))
      (((W : ℤ) + 2) * ((2 : ℤ) ^ m) ^ 3) (by
        intro z hz
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
        exact hcorr_bound i)
    rwa [List.length_map, nsmul_eq_mul, ← hF'] at h
  have hD2' : (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * S x y) ^ 2
      ≤ (F' : ℤ) ^ 2 * (((W : ℤ) + 2) * ((2 : ℤ) ^ m) ^ 3) := by
    refine hD2.trans ?_
    have hF'nn : (0 : ℤ) ≤ F' := by positivity
    calc (F' : ℤ) * (gstar.inputs.map (fun i => (corrOf (rd C e N jstar i)) ^ 2)).sum
        ≤ (F' : ℤ) * ((F' : ℤ) * (((W : ℤ) + 2) * ((2 : ℤ) ^ m) ^ 3)) :=
          mul_le_mul_of_nonneg_left hsum_corr2 hF'nn
      _ = (F' : ℤ) ^ 2 * (((W : ℤ) + 2) * ((2 : ℤ) ^ m) ^ 3) := by ring
  have hmain : ((2 : ℤ) ^ m) ^ 2 - (2 * t - 1) * (2 : ℤ) ^ m
      ≤ -2 * (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * S x y) := by
    rw [hexp] at hsum
    linarith
  have hFp1 : (1 : ℤ) ≤ F' := by omega
  have hFpF : (F' : ℤ) ≤ F := by exact_mod_cast hF
  have hFz1 : (1 : ℤ) ≤ F := le_trans hFp1 hFpF
  have hu2 : (2 : ℤ) ≤ (2 : ℤ) ^ m := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hm
    simpa using h
  have hpos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
  have hgoal : (2 : ℤ) ^ m ≤ 8 * (F : ℤ) ^ 2 * ((W : ℤ) + 2) := by
    by_cases hB : ((2 : ℤ) ^ m) ^ 2 - (2 * t - 1) * (2 : ℤ) ^ m ≤ 0
    · have hu_le : (2 : ℤ) ^ m ≤ 2 * t - 1 := by
        by_contra hcon
        push_neg at hcon
        have h1 : (2 * t - 1) * (2 : ℤ) ^ m < (2 : ℤ) ^ m * (2 : ℤ) ^ m :=
          mul_lt_mul_of_pos_right hcon hpos
        rw [pow_two] at hB
        linarith
      exact final_alg1 hu_le ht_le hFpF hFp1 (by positivity)
    · push_neg at hB
      have hB2 : (((2 : ℤ) ^ m) ^ 2 - (2 * t - 1) * (2 : ℤ) ^ m) ^ 2
          ≤ 4 * (F' : ℤ) ^ 2 * (((W : ℤ) + 2) * ((2 : ℤ) ^ m) ^ 3) := by
        have h1 : (((2 : ℤ) ^ m) ^ 2 - (2 * t - 1) * (2 : ℤ) ^ m) ^ 2
            ≤ (-2 * (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * S x y)) ^ 2 :=
          sq_le_sq' (by linarith [hmain, hB]) hmain
        refine h1.trans ?_
        have h2 : (-2 * (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * S x y)) ^ 2
            = 4 * (∑ x : Fin m → Bool, ∑ y : Fin m → Bool, ipSign m x y * S x y) ^ 2 := by ring
        rw [h2]
        linarith [hD2']
      have hsq : ((2 : ℤ) ^ m - 2 * t + 1) ^ 2
          ≤ 4 * (F' : ℤ) ^ 2 * (((W : ℤ) + 2) * (2 : ℤ) ^ m) := by
        have e1 : ((2 : ℤ) ^ m) ^ 2 - (2 * t - 1) * (2 : ℤ) ^ m
            = (2 : ℤ) ^ m * ((2 : ℤ) ^ m - 2 * t + 1) := by ring
        rw [e1] at hB2
        have e2 : ((2 : ℤ) ^ m * ((2 : ℤ) ^ m - 2 * t + 1)) ^ 2
            = ((2 : ℤ) ^ m) ^ 2 * ((2 : ℤ) ^ m - 2 * t + 1) ^ 2 := by ring
        rw [e2] at hB2
        have e3 : (4 : ℤ) * (F' : ℤ) ^ 2 * (((W : ℤ) + 2) * ((2 : ℤ) ^ m) ^ 3)
            = ((2 : ℤ) ^ m) ^ 2 * (4 * (F' : ℤ) ^ 2 * (((W : ℤ) + 2) * (2 : ℤ) ^ m)) := by ring
        rw [e3] at hB2
        exact le_of_mul_le_mul_left hB2 (by positivity)
      exact final_alg2 hsq ht_le hFpF hFp1 (by positivity) hpos
  exact_mod_cast hgoal

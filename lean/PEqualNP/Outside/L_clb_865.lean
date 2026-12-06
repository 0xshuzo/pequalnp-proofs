import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_865

section helpers

open Finset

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

theorem lindsey (n : ℕ) (A B : Finset (Fin n → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 ≤ (A.card : ℤ) * (B.card : ℤ) * 2 ^ n := by
  have h1 : (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 ≤
      (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 ≤
      ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)
  have h3 : ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 = (B.card : ℤ) * 2 ^ n := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ y ∈ B, ∑ x : Fin n → Bool, ∑ y' ∈ B, ipSign n x y * ipSign n x y' = 2 ^ n := by
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [ipSign_orth]
      simp [hy]
    rw [Finset.sum_congr rfl this]
    simp
  calc (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2
      ≤ (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 := h1
    _ ≤ (A.card : ℤ) * ((B.card : ℤ) * 2 ^ n) := by
        apply mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
    _ = (A.card : ℤ) * (B.card : ℤ) * 2 ^ n := by ring

theorem exists_lower_subset {α : Type*} [DecidableEq α] (f : α → ℤ) (S : Finset α) :
    ∀ m : ℕ, m ≤ S.card → ∃ S1 : Finset α, S1 ⊆ S ∧ S1.card = m ∧
      ∀ x1 ∈ S1, ∀ x2 ∈ S \ S1, f x1 ≤ f x2 := by
  intro m
  induction m with
  | zero => intro _; exact ⟨∅, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨S1, hsub, hcard, hle⟩ := ih (by omega)
    have hne : (S \ S1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image (S \ S1) f hne
    have hz' := Finset.mem_sdiff.mp hz
    refine ⟨insert z S1, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hz'.1 hsub
    · rw [Finset.card_insert_of_notMem hz'.2, hcard]
    · intro x1 hx1 x2 hx2
      have hx2' := Finset.mem_sdiff.mp hx2
      have hx2S : x2 ∈ S \ S1 :=
        Finset.mem_sdiff.mpr ⟨hx2'.1, fun h => hx2'.2 (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.mp hx1 with rfl | h
      · exact hzmin x2 hx2S
      · exact hle x1 h x2 hx2S

theorem sqrt_mul_add_sqrt_mul_le (p q r u : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu : 0 ≤ u) :
    Real.sqrt (p * q) + Real.sqrt (r * u) ≤ Real.sqrt ((p + r) * (q + u)) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : Real.sqrt (p * q) * Real.sqrt (r * u) = Real.sqrt (p * u) * Real.sqrt (r * q) := by
    rw [← Real.sqrt_mul (mul_nonneg hp hq), ← Real.sqrt_mul (mul_nonneg hp hu)]
    congr 1; ring
  have h2 := Real.sq_sqrt (mul_nonneg hp hq)
  have h3 := Real.sq_sqrt (mul_nonneg hr hu)
  have h4 := Real.sq_sqrt (mul_nonneg hp hu)
  have h5 := Real.sq_sqrt (mul_nonneg hr hq)
  nlinarith [sq_nonneg (Real.sqrt (p * u) - Real.sqrt (r * q))]

theorem rect_bound (n : ℕ) (A B : Finset (Fin n → Bool)) :
    |((∑ x ∈ A, ∑ y ∈ B, ipSign n x y : ℤ) : ℝ)| ≤
      Real.sqrt ((2 : ℝ) ^ n * A.card * B.card) := by
  apply Real.abs_le_sqrt
  have h := lindsey n A B
  have h' : (((∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 : ℤ) : ℝ) ≤
      (((A.card : ℤ) * (B.card : ℤ) * 2 ^ n : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

def stairSum (n : ℕ) (a b : (Fin n → Bool) → ℤ) (t : ℤ) (S D : Finset (Fin n → Bool)) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ D, if t ≤ a x + b y then ipSign n x y else 0

theorem stairSum_bound (n : ℕ) (a b : (Fin n → Bool) → ℤ) (t : ℤ) :
    ∀ k : ℕ, ∀ S D : Finset (Fin n → Bool), S.card ≤ 2 ^ k →
      |((stairSum n a b t S D : ℤ) : ℝ)| ≤
        ((k : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ n * S.card * D.card) := by
  intro k
  classical
  induction k with
  | zero =>
    intro S D hS
    have h1 : stairSum n a b t S D =
        ∑ x ∈ S, ∑ y ∈ D.filter (fun y => t ≤ a x + b y), ipSign n x y := by
      unfold stairSum
      exact Finset.sum_congr rfl (fun x _ => (Finset.sum_filter _ _).symm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hS) with h0 | h1'
    · rw [Finset.card_eq_zero.mp h0]
      simp [stairSum]
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1'
      rw [h1]
      have h2 := rect_bound n {x} (D.filter (fun y => t ≤ a x + b y))
      have h3 : Real.sqrt ((2 : ℝ) ^ n * (({x} : Finset (Fin n → Bool)).card : ℝ) *
            ((D.filter (fun y => t ≤ a x + b y)).card : ℝ)) ≤
          Real.sqrt ((2 : ℝ) ^ n * (({x} : Finset (Fin n → Bool)).card : ℝ) * (D.card : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have : ((D.filter (fun y => t ≤ a x + b y)).card : ℝ) ≤ (D.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h4 := h2.trans h3
      simpa using h4
  | succ k ih =>
    intro S D hS
    obtain ⟨S1, hsub, hcard, hle⟩ := exists_lower_subset a S (S.card / 2) (Nat.div_le_self _ _)
    have hc2 : (S \ S1).card = S.card - S.card / 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hS1k : S1.card ≤ 2 ^ k := by omega
    have hS2k : (S \ S1).card ≤ 2 ^ k := by omega
    have hs : (S.card : ℝ) = (S1.card : ℝ) + ((S \ S1).card : ℝ) := by
      have : S.card = S1.card + (S \ S1).card := by omega
      exact_mod_cast this
    obtain ⟨E, hEdef⟩ : ∃ E : (Fin n → Bool) → Prop,
        ∀ y, E y ↔ ∀ x ∈ S \ S1, t ≤ a x + b y := ⟨_, fun _ => Iff.rfl⟩
    have hd : (D.card : ℝ) = ((D.filter E).card : ℝ) + ((D.filter (fun y => ¬ E y)).card : ℝ) := by
      have := Finset.card_filter_add_card_filter_not (s := D) E
      exact_mod_cast this.symm
    have hlow : stairSum n a b t S1 D = stairSum n a b t S1 (D.filter E) := by
      unfold stairSum
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hE : E y
      · simp [hE]
      · have : ¬ t ≤ a x + b y := by
          intro hxy
          apply hE
          rw [hEdef]
          intro x2 hx2
          have := hle x hx x2 hx2
          linarith
        simp [hE, this]
    have hupp : stairSum n a b t (S \ S1) D =
        stairSum n a b t (S \ S1) (D.filter (fun y => ¬ E y)) +
          ∑ x ∈ S \ S1, ∑ y ∈ D.filter E, ipSign n x y := by
      unfold stairSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases hE : E y
      · have : t ≤ a x + b y := (hEdef y).mp hE x hx
        simp [hE, this]
      · simp [hE]
    have hsplit : stairSum n a b t S D = stairSum n a b t (S \ S1) D + stairSum n a b t S1 D := by
      unfold stairSum
      exact (Finset.sum_sdiff hsub).symm
    have b1 := ih S1 (D.filter E) hS1k
    have b2 := ih (S \ S1) (D.filter (fun y => ¬ E y)) hS2k
    have b3 := rect_bound n (S \ S1) (D.filter E)
    set N : ℝ := (2 : ℝ) ^ n with hN
    have hNpos : 0 ≤ N := by positivity
    set s1 : ℝ := (S1.card : ℝ) with hs1
    set s2 : ℝ := ((S \ S1).card : ℝ) with hs2
    set d1 : ℝ := ((D.filter E).card : ℝ) with hd1
    set d2 : ℝ := ((D.filter (fun y => ¬ E y)).card : ℝ) with hd2
    have hs1n : 0 ≤ s1 := by positivity
    have hs2n : 0 ≤ s2 := by positivity
    have hd1n : 0 ≤ d1 := by positivity
    have hd2n : 0 ≤ d2 := by positivity
    have hQ : Real.sqrt (N * s1 * d1) + Real.sqrt (N * s2 * d2) ≤
        Real.sqrt (N * (s1 + s2) * (d1 + d2)) := by
      have := sqrt_mul_add_sqrt_mul_le (N * s1) d1 (N * s2) d2 (by positivity) hd1n
        (by positivity) hd2n
      have e : (N * s1 + N * s2) * (d1 + d2) = N * (s1 + s2) * (d1 + d2) := by ring
      rwa [e] at this
    have hR : Real.sqrt (N * s2 * d1) ≤ Real.sqrt (N * (s1 + s2) * (d1 + d2)) := by
      apply Real.sqrt_le_sqrt
      have h1 : N * s2 * d1 ≤ N * (s1 + s2) * d1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hNpos) hd1n
      have h2 : N * (s1 + s2) * d1 ≤ N * (s1 + s2) * (d1 + d2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h1.trans h2
    rw [hsplit, hupp, hlow, hs, hd]
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have tri := abs_add_three
      ((stairSum n a b t (S \ S1) (D.filter (fun y => ¬ E y)) : ℤ) : ℝ)
      ((∑ x ∈ S \ S1, ∑ y ∈ D.filter E, ipSign n x y : ℤ) : ℝ)
      ((stairSum n a b t S1 (D.filter E) : ℤ) : ℝ)
    push_cast at tri b3
    have hmul := mul_le_mul_of_nonneg_left hQ hk
    calc _ ≤ _ := tri
      _ ≤ ((k : ℝ) + 1) * Real.sqrt (N * s2 * d2) + Real.sqrt (N * s2 * d1) +
            ((k : ℝ) + 1) * Real.sqrt (N * s1 * d1) := by linarith
      _ ≤ ((k : ℝ) + 1 + 1) * Real.sqrt (N * (s1 + s2) * (d1 + d2)) := by linarith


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

theorem abs_weighted_le {m : ℕ} (c : Fin m → ℤ) (g : Fin m → ℤ)
    (hg : ∀ j, g j = 0 ∨ g j = 1) : |∑ j, c j * g j| ≤ ∑ j, |c j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rcases hg j with h | h <;> simp [h]

theorem discriminator_int (n m : ℕ) (c : Fin m → ℤ) (t0 : ℤ)
    (a b : Fin m → (Fin n → Bool) → ℤ) (t : Fin m → ℤ) (hn : 0 < n)
    (hip : ∀ x y : Fin n → Bool,
      (t0 ≤ ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0)) ↔
        (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1) :
    (2 : ℤ) ^ n * 2 ^ n ≤
      2 * (∑ j, |c j| *
        |∑ x, ∑ y, (if t j ≤ a j x + b j y then ipSign n x y else 0)|) +
      2 * (∑ j, |c j|) * 2 ^ n := by
  set C : ℤ := ∑ j, |c j| with hC
  set F : (Fin n → Bool) → (Fin n → Bool) → ℤ :=
    fun x y => ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0) with hF
  have hFabs : ∀ x y, |F x y| ≤ C := by
    intro x y
    refine abs_weighted_le c _ fun j => ?_
    by_cases h : t j ≤ a j x + b j y <;> simp [h]
  have ht0_lo : -C + 1 ≤ t0 := by
    have h := hip (fun _ => false) (fun _ => false)
    have h' : ¬ t0 ≤ F (fun _ => false) (fun _ => false) := by
      rw [hF]; rw [h]; simp
    have := (abs_le.mp (hFabs (fun _ => false) (fun _ => false))).1
    omega
  have ht0_hi : t0 ≤ C := by
    let e : Fin n → Bool := fun i => decide (i = ⟨0, hn⟩)
    have h := hip e e
    have hcard : (Finset.univ.filter (fun i : Fin n => e i = true ∧ e i = true)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨0, hn⟩, ?_⟩
      ext i
      simp [e]
    have h' : t0 ≤ F e e := by
      rw [hF]; rw [h, hcard]
    have := (abs_le.mp (hFabs e e)).2
    omega
  have hpt : ∀ x y : Fin n → Bool, ipSign n x y * (2 * F x y - 2 * t0 + 1) ≤ -1 := by
    intro x y
    have h := hip x y
    by_cases hodd : (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1
    · have hs : ipSign n x y = -1 := by
        unfold ipSign
        exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
      have : t0 ≤ F x y := h.mpr hodd
      rw [hs]; linarith
    · have hs : ipSign n x y = 1 := by
        unfold ipSign
        exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      have : ¬ t0 ≤ F x y := fun hh => hodd (h.mp hh)
      rw [hs]; omega
  have hsum : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      ipSign n x y * (2 * F x y - 2 * t0 + 1) ≤ -((2 : ℤ) ^ n * 2 ^ n) := by
    have h1 : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        ipSign n x y * (2 * F x y - 2 * t0 + 1) ≤
        ∑ _x : Fin n → Bool, ∑ _y : Fin n → Bool, (-1 : ℤ) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    refine h1.trans (le_of_eq ?_)
    simp
  have hexp : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      ipSign n x y * (2 * F x y - 2 * t0 + 1) =
      2 * (∑ j, c j * ∑ x, ∑ y, (if t j ≤ a j x + b j y then ipSign n x y else 0)) -
        (2 * t0 - 1) * 2 ^ n := by
    rw [← ipSign_total n]
    have h1 : ∀ x y : Fin n → Bool, ipSign n x y * (2 * F x y - 2 * t0 + 1) =
        2 * (∑ j, c j * (if t j ≤ a j x + b j y then ipSign n x y else 0)) -
          (2 * t0 - 1) * ipSign n x y := by
      intro x y
      have : ipSign n x y * F x y =
          ∑ j, c j * (if t j ≤ a j x + b j y then ipSign n x y else 0) := by
        rw [hF, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : t j ≤ a j x + b j y <;> simp [h, mul_comm]
      rw [← this]; ring
    have hsw : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        ∑ j, c j * (if t j ≤ a j x + b j y then ipSign n x y else 0) =
        ∑ j, c j * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (if t j ≤ a j x + b j y then ipSign n x y else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [← hsw]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp] at hsum
  have h2 : -(∑ j, c j * ∑ x, ∑ y, (if t j ≤ a j x + b j y then ipSign n x y else 0)) ≤
      ∑ j, |c j| * |∑ x, ∑ y, (if t j ≤ a j x + b j y then ipSign n x y else 0)| := by
    refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
  have hN : (0 : ℤ) < 2 ^ n := by positivity
  have h3 : (2 * t0 - 1) * 2 ^ n ≤ 2 * C * 2 ^ n :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  linarith

theorem discriminator (n m : ℕ) (c : Fin m → ℤ) (t0 : ℤ)
    (a b : Fin m → (Fin n → Bool) → ℤ) (t : Fin m → ℤ) (hn : 0 < n)
    (hip : ∀ x y : Fin n → Bool,
      (t0 ≤ ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0)) ↔
        (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1)
    (K : ℝ)
    (hK : ∀ j : Fin m, |((∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      (if t j ≤ a j x + b j y then ipSign n x y else 0) : ℤ) : ℝ)| ≤ K) :
    (2 : ℝ) ^ n * 2 ^ n ≤
      2 * (∑ j : Fin m, |(c j : ℝ)|) * K + 2 * (∑ j : Fin m, |(c j : ℝ)|) * 2 ^ n := by
  have h := discriminator_int n m c t0 a b t hn hip
  have h' : ((2 : ℝ)) ^ n * 2 ^ n ≤
      2 * (∑ j, |(c j : ℝ)| *
        |((∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (if t j ≤ a j x + b j y then ipSign n x y else 0) : ℤ) : ℝ)|) +
      2 * (∑ j, |(c j : ℝ)|) * 2 ^ n := by
    have := (Int.cast_le (R := ℝ)).mpr h
    push_cast at this
    push_cast
    exact this
  have h2 : (∑ j, |(c j : ℝ)| *
        |((∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (if t j ≤ a j x + b j y then ipSign n x y else 0) : ℤ) : ℝ)|) ≤
      (∑ j, |(c j : ℝ)|) * K := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hK j) (abs_nonneg _)
  linarith

theorem ip_bound_of_gate_bound (n m M : ℕ) (c : Fin m → ℤ) (t0 : ℤ)
    (a b : Fin m → (Fin n → Bool) → ℤ) (t : Fin m → ℤ) (hn : 0 < n)
    (hip : ∀ x y : Fin n → Bool,
      (t0 ≤ ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0)) ↔
        (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1)
    (hM : ∀ j : Fin m, |((∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      (if t j ≤ a j x + b j y then ipSign n x y else 0) : ℤ) : ℝ)| ≤
        (M : ℝ) * (Real.sqrt (2 ^ n)) ^ 3) :
    (2 : ℤ) ^ n ≤ (2 * (∑ j : Fin m, |c j|) * ((M : ℤ) + 1)) ^ 2 := by
  have h := discriminator n m c t0 a b t hn hip _ hM
  set r : ℝ := Real.sqrt (2 ^ n) with hr
  set C : ℝ := ∑ j : Fin m, |(c j : ℝ)| with hC
  have hr2 : r ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hr1 : 1 ≤ r := by
    rw [hr, Real.one_le_sqrt]
    exact one_le_pow₀ (by norm_num)
  have hr0 : 0 < r := by linarith
  rw [← hr2] at h
  have h3 : r ^ 2 ≤ r ^ 3 := by
    have : r ^ 2 * 1 ≤ r ^ 2 * r := mul_le_mul_of_nonneg_left hr1 (by positivity)
    calc r ^ 2 = r ^ 2 * 1 := by ring
      _ ≤ r ^ 2 * r := this
      _ = r ^ 3 := by ring
  have h4 : r * r ^ 3 ≤ (2 * C * ((M : ℝ) + 1)) * r ^ 3 := by
    have : 2 * C * r ^ 2 ≤ 2 * C * r ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc r * r ^ 3 = r ^ 2 * r ^ 2 := by ring
      _ ≤ 2 * C * ((M : ℝ) * r ^ 3) + 2 * C * r ^ 2 := h
      _ ≤ 2 * C * ((M : ℝ) * r ^ 3) + 2 * C * r ^ 3 := by linarith
      _ = (2 * C * ((M : ℝ) + 1)) * r ^ 3 := by ring
  have h5 : r ≤ 2 * C * ((M : ℝ) + 1) := le_of_mul_le_mul_right h4 (by positivity)
  have h6 : (2 : ℝ) ^ n ≤ (2 * C * ((M : ℝ) + 1)) ^ 2 := by
    rw [← hr2]
    exact pow_le_pow_left₀ hr0.le h5 2
  have h7 : (((2 : ℤ) ^ n : ℤ) : ℝ) ≤
      (((2 * (∑ j : Fin m, |c j|) * ((M : ℤ) + 1)) ^ 2 : ℤ) : ℝ) := by
    push_cast
    exact h6
  exact_mod_cast h7


theorem gate_stair_bound (n : ℕ) (a b : (Fin n → Bool) → ℤ) (t : ℤ) :
    |((∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
      (if t ≤ a x + b y then ipSign n x y else 0) : ℤ) : ℝ)| ≤
      ((n + 1 : ℕ) : ℝ) * (Real.sqrt (2 ^ n)) ^ 3 := by
  have h := stairSum_bound n a b t n univ univ (by simp)
  have hc : ((univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by simp
  rw [hc] at h
  have hs : Real.sqrt ((2 : ℝ) ^ n * 2 ^ n * 2 ^ n) = (Real.sqrt (2 ^ n)) ^ 3 := by
    have h0 : (0 : ℝ) ≤ 2 ^ n := by positivity
    have : (2 : ℝ) ^ n * 2 ^ n * 2 ^ n = ((Real.sqrt (2 ^ n)) ^ 3) ^ 2 := by
      have := Real.sq_sqrt h0
      calc (2 : ℝ) ^ n * 2 ^ n * 2 ^ n
          = (Real.sqrt (2 ^ n) ^ 2) * (Real.sqrt (2 ^ n) ^ 2) * (Real.sqrt (2 ^ n) ^ 2) := by
            rw [this]
        _ = ((Real.sqrt (2 ^ n)) ^ 3) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [hs] at h
  unfold stairSum at h
  push_cast
  push_cast at h
  exact h

theorem ip_top_weight_bound : ∀ (n m : ℕ) (c : Fin m → ℤ) (t0 : ℤ)
    (a b : Fin m → (Fin n → Bool) → ℤ) (t : Fin m → ℤ), 0 < n →
    (∀ x y : Fin n → Bool,
      (t0 ≤ ∑ j : Fin m, c j * (if t j ≤ a j x + b j y then 1 else 0)) ↔
        (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card % 2 = 1) →
    (2 : ℤ) ^ n ≤ (2 * (∑ j : Fin m, |c j|) * ((n : ℤ) + 2)) ^ 2 := by
  intro n m c t0 a b t hn hip
  have h := ip_bound_of_gate_bound n m (n + 1) c t0 a b t hn hip
    (fun j => gate_stair_bound n (a j) (b j) (t j))
  have e : (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 := by push_cast; ring
  rw [e] at h
  exact h

end helpers

abbrev Q (b c : ℕ) := Fin b × Bool × (Fin c → Bool)
abbrev V (b c : ℕ) := Bool ⊕ Q b c

def par {c : ℕ} (u v : Fin c → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun t => u t = true ∧ v t = true)).card)

def blk {b c : ℕ} (x : Fin (b * c) → Bool) (i : Fin b) : Fin c → Bool :=
  fun t => x (finProdFinEquiv (i, t))

def aok {b c : ℕ} (x : Fin (b * c) → Bool) (q : Q b c) : Prop :=
  blk x q.1 = q.2.2 ∧ (q.1.val = 0 → q.2.1 = false)

def eok {b c : ℕ} (y : Fin (b * c) → Bool) (q : Q b c) : Prop :=
  q.1.val + 1 = b → xor q.2.1 (par q.2.2 (blk y q.1)) = true

def link {b c : ℕ} (y : Fin (b * c) → Bool) (q r : Q b c) : Prop :=
  (r.1.val = q.1.val + 1 ∧ r.2.1 = xor q.2.1 (par q.2.2 (blk y q.1))) ∨
  (q.1.val = r.1.val + 1 ∧ q.2.1 = xor r.2.1 (par r.2.2 (blk y r.1))) ∨
  q.1.val + 2 ≤ r.1.val ∨ r.1.val + 2 ≤ q.1.val

def Adj {b c : ℕ} (x y : Fin (b * c) → Bool) : V b c → V b c → Prop
  | .inl a, .inl a' => a ≠ a'
  | .inl false, .inr q => aok x q
  | .inr q, .inl false => aok x q
  | .inl true, .inr q => eok y q
  | .inr q, .inl true => eok y q
  | .inr q, .inr r => link y q r

lemma adj_symm {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) :
    Adj x y v w → Adj x y w v := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;> simp only [Adj] <;> intro h <;>
    first
    | exact h
    | exact Ne.symm h
    | (unfold link at *; tauto)

lemma adj_indep {b c : ℕ} (v w : V b c) :
    (∀ x x' y : Fin (b * c) → Bool, Adj x y v w ↔ Adj x' y v w) ∨
    (∀ x y y' : Fin (b * c) → Bool, Adj x y v w ↔ Adj x y' v w) := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;>
    first
    | (left; intros; exact Iff.rfl)
    | (right; intros; exact Iff.rfl)

lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

lemma tri_lt {i j M : ℕ} (h : i < j) (hM : j < M) :
    j * (j - 1) / 2 + i < M * (M - 1) / 2 := by
  have h1 := Nat.triangle_succ j
  have h2 := tri_mono (show j + 1 ≤ M by omega)
  omega

lemma tri_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (he : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : j = j' ∧ i = i' := by
  rcases Nat.lt_trichotomy j j' with hl | hl | hl
  · have h1 := Nat.triangle_succ j
    have h2 := tri_mono (show j + 1 ≤ j' by omega)
    omega
  · subst hl; omega
  · have h1 := Nat.triangle_succ j'
    have h2 := tri_mono (show j' + 1 ≤ j by omega)
    omega

def enc {b c N : ℕ} (δ : Prop → Bool) (σ : Fin N ≃ V b c)
    (x y : Fin (b * c) → Bool) : List Bool :=
  List.ofFn (fun p : Fin (N.choose 2) => δ (∃ i j : Fin N,
    (i : ℕ) < (j : ℕ) ∧ (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p.val ∧ Adj x y (σ i) (σ j)))

lemma enc_length {b c N : ℕ} (δ : Prop → Bool) (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) :
    (enc δ σ x y).length = N.choose 2 := by simp [enc]

lemma enc_getD_lt {b c N : ℕ} (δ : Prop → Bool) (hδ : ∀ q : Prop, δ q = true ↔ q)
    (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (p : ℕ)
    (hp : p < N.choose 2) : (enc δ σ x y).getD p false = true ↔
      ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p ∧ Adj x y (σ i) (σ j) := by
  have h1 : (enc δ σ x y).getD p false = δ (∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
      (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p ∧ Adj x y (σ i) (σ j)) := by
    simp [enc, List.getD_eq_getElem?_getD, hp]
  rw [h1, hδ]

lemma enc_getD {b c N : ℕ} (δ : Prop → Bool) (hδ : ∀ q : Prop, δ q = true ↔ q)
    (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (i j : Fin N)
    (h : (i : ℕ) < (j : ℕ)) :
    (enc δ σ x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ↔
      Adj x y (σ i) (σ j) := by
  rw [enc_getD_lt δ hδ σ x y _ (by rw [Nat.choose_two_right]; exact tri_lt h j.isLt)]
  constructor
  · rintro ⟨i', j', h', he, ha⟩
    obtain ⟨hj, hi⟩ := tri_inj h' h he
    rw [Fin.ext hj, Fin.ext hi] at ha
    exact ha
  · intro ha
    exact ⟨i, j, h, rfl, ha⟩

lemma enc_indep {b c N : ℕ} (δ : Prop → Bool) (hδ : ∀ q : Prop, δ q = true ↔ q)
    (σ : Fin N ≃ V b c) (p : ℕ) :
    (∀ x x' y : Fin (b * c) → Bool, (enc δ σ x y).getD p false = (enc δ σ x' y).getD p false) ∨
    (∀ x y y' : Fin (b * c) → Bool, (enc δ σ x y).getD p false = (enc δ σ x y').getD p false) := by
  by_cases hp : p < N.choose 2
  · by_cases hex : ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p
    · obtain ⟨i, j, hij, rfl⟩ := hex
      rcases adj_indep (σ i) (σ j) with h | h
      · left; intro x x' y
        apply Bool.eq_iff_iff.2
        rw [enc_getD δ hδ σ _ _ _ _ hij, enc_getD δ hδ σ _ _ _ _ hij]
        exact h x x' y
      · right; intro x y y'
        apply Bool.eq_iff_iff.2
        rw [enc_getD δ hδ σ _ _ _ _ hij, enc_getD δ hδ σ _ _ _ _ hij]
        exact h x y y'
    · left; intro x x' y
      apply Bool.eq_iff_iff.2
      rw [enc_getD_lt δ hδ σ _ _ _ hp, enc_getD_lt δ hδ σ _ _ _ hp]
      constructor <;> rintro ⟨i, j, h1, h2, -⟩ <;> exact absurd ⟨i, j, h1, h2⟩ hex
  · left; intro x x' y
    rw [List.getD_eq_default _ _ (by rw [enc_length]; omega),
      List.getD_eq_default _ _ (by rw [enc_length]; omega)]

lemma clique_transfer {b c N : ℕ} (δ : Prop → Bool) (hδ : ∀ q : Prop, δ q = true ↔ q)
    (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (k : ℕ) :
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (enc δ σ x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    (∃ T : Finset (V b c), T.card = k ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) := by
  constructor
  · rintro ⟨S, hS, hadj⟩
    refine ⟨S.map σ.toEmbedding, by simp [hS], ?_⟩
    intro p hp q hq hpq
    rw [Finset.mem_map_equiv] at hp hq
    have hne : σ.symm p ≠ σ.symm q := fun h => hpq (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · have := hadj _ hp _ hq h
      rw [enc_getD δ hδ σ x y _ _ h] at this; simpa using this
    · have := hadj _ hq _ hp h
      rw [enc_getD δ hδ σ x y _ _ h] at this; simp at this; exact adj_symm _ _ _ _ this
  · rintro ⟨T, hT, hadj⟩
    refine ⟨T.map σ.symm.toEmbedding, by simp [hT], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_map_equiv] at hu hv
    simp only [Equiv.symm_symm] at hu hv
    rw [enc_getD δ hδ σ x y _ _ huv]
    exact hadj _ hu _ hv (fun h => (Fin.ne_of_lt huv) (σ.injective h))

lemma card_V (b c : ℕ) : Fintype.card (V b c) = 2 + b * 2 ^ (c + 1) := by
  simp only [V, Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, pow_succ]
  ring

section core
variable {b c : ℕ} (x y : Fin (b * c) → Bool)

def nb (i : Fin b) : ℕ := (Finset.univ.filter (fun t => blk x i t = true ∧ blk y i t = true)).card

def nb' (k : ℕ) : ℕ := if h : k < b then nb x y ⟨k, h⟩ else 0

def P (k : ℕ) : Bool := decide (Odd (∑ k' ∈ Finset.range k, nb' x y k'))

lemma total_eq : (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card =
    ∑ k ∈ Finset.range b, nb' x y k := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [nb', i.isLt, ↓reduceDIte, Fin.eta, nb]
  rw [Finset.card_filter]
  rfl

lemma P_zero : P x y 0 = false := by simp [P]

lemma P_succ (i : Fin b) :
    P x y (i.val + 1) = xor (P x y i.val) (par (blk x i) (blk y i)) := by
  unfold P
  have hj : nb' x y i.val = nb x y i := by
    simp only [nb', i.isLt, ↓reduceDIte, Fin.eta]
  have hp : par (blk x i) (blk y i) = decide (Odd (nb x y i)) := rfl
  rw [hp, Finset.sum_range_succ, hj]
  by_cases h1 : Odd (∑ k ∈ Finset.range i.val, nb' x y k) <;>
    by_cases h2 : Odd (nb x y i) <;> simp [h1, h2, Nat.odd_add, ← Nat.not_odd_iff_even]

lemma P_last : P x y b =
    decide (Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card) := by
  unfold P; rw [total_eq]

lemma core (hb : 0 < b) :
    (∃ T : Finset (V b c), T.card = b + 2 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) ↔
    Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card := by
  constructor
  · rintro ⟨T, hT, hadj⟩
    have hsum := Finset.card_toLeft_add_card_toRight (u := T)
    have hL : T.toLeft.card ≤ 2 := by simpa using Finset.card_le_univ T.toLeft
    have hinj : Set.InjOn (fun q : Q b c => q.1) T.toRight := by
      intro q hq r hr hqr
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_toRight] at hq hr
      have := hadj _ hq _ hr (fun h => hne (Sum.inr_injective h))
      simp only [Adj, link] at this
      have : q.1.val = r.1.val := congrArg Fin.val hqr
      omega
    have hR : T.toRight.card ≤ b := by
      simpa using Finset.card_le_card_of_injOn (fun q : Q b c => q.1)
        (t := (Finset.univ : Finset (Fin b))) (fun _ _ => Finset.mem_univ _) hinj
    have hL2 : T.toLeft = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    have hR2 : T.toRight.image (fun q : Q b c => q.1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj]; simp; omega)
    have hA : Sum.inl false ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hB : Sum.inl true ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hg : ∀ i : Fin b, ∃ q : Q b c, Sum.inr q ∈ T ∧ q.1 = i := by
      intro i
      have : i ∈ T.toRight.image (fun q : Q b c => q.1) := by rw [hR2]; exact Finset.mem_univ _
      obtain ⟨q, hq, hqi⟩ := Finset.mem_image.1 this
      exact ⟨q, Finset.mem_toRight.1 hq, hqi⟩
    choose g hgT hgi using hg
    have hgA : ∀ i, blk x i = (g i).2.2 ∧ (i.val = 0 → (g i).2.1 = false) := by
      intro i
      have := hadj _ hA _ (hgT i) (by simp)
      simp only [Adj, aok] at this
      rw [hgi] at this; exact this
    have hgB : ∀ i, (i.val + 1 = b → xor (g i).2.1 (par (g i).2.2 (blk y i)) = true) := by
      intro i
      have := hadj _ hB _ (hgT i) (by simp)
      simp only [Adj, eok] at this
      rw [hgi] at this; exact this
    have hs : ∀ k (hk : k < b), (g ⟨k, hk⟩).2.1 = P x y k := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [P_zero]
        exact (hgA _).2 rfl
      | succ k ih =>
        intro hk
        have hl := hadj _ (hgT ⟨k, by omega⟩) _ (hgT ⟨k + 1, hk⟩) (by
          intro h; have := congrArg (fun q => Fin.val q.1) (Sum.inr_injective h)
          simp only [hgi] at this; omega)
        simp only [Adj, link, hgi] at hl
        rcases hl with ⟨-, hl⟩ | ⟨h, -⟩ | h | h
        · rw [hl, ih, ← (hgA _).1]
          exact (P_succ x y ⟨k, by omega⟩).symm
        · omega
        · omega
        · omega
    have hlast := hgB ⟨b - 1, by omega⟩ (by simp; omega)
    have hps := P_succ x y ⟨b - 1, by omega⟩
    change P x y (b - 1 + 1) = _ at hps
    have e : b - 1 + 1 = b := by omega
    rw [e] at hps
    rw [hs, ← (hgA _).1, ← hps, P_last] at hlast
    simpa using hlast
  · intro hodd
    let f : Fin b → Q b c := fun i => (i, P x y i.val, blk x i)
    have finj : Function.Injective f := fun i j h => congrArg Prod.fst h
    refine ⟨(Finset.univ : Finset Bool).disjSum (Finset.univ.map ⟨f, finj⟩), ?_, ?_⟩
    · rw [Finset.card_disjSum]; simp; omega
    · have hA : ∀ i, aok x (f i) := by
        intro i
        refine ⟨rfl, fun h0 => ?_⟩
        show P x y i.val = false
        rw [h0, P_zero]
      have hE : ∀ i, eok y (f i) := by
        intro i hl
        show xor (P x y i.val) (par (blk x i) (blk y i)) = true
        rw [← P_succ, hl, P_last]; simpa using hodd
      intro p hp q hq hpq
      rcases p with a | p <;> rcases q with a' | q
      · exact fun h => hpq (congrArg _ h)
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hq
        obtain ⟨i, -, rfl⟩ := hq
        cases a
        · exact hA i
        · exact hE i
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp
        obtain ⟨i, -, rfl⟩ := hp
        cases a'
        · exact hA i
        · exact hE i
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp hq
        obtain ⟨i, -, rfl⟩ := hp
        obtain ⟨j, -, rfl⟩ := hq
        have hij : i.val ≠ j.val := fun h => hpq (by rw [Fin.ext h])
        show link y (f i) (f j)
        unfold link
        simp only [f]
        rcases Nat.lt_trichotomy (j.val) (i.val + 1) with h | h | h
        · rcases Nat.lt_trichotomy (i.val) (j.val + 1) with h' | h' | h'
          · omega
          · refine Or.inr (Or.inl ⟨h', ?_⟩)
            rw [h']; exact P_succ x y j
          · omega
        · refine Or.inl ⟨h, ?_⟩
          rw [h]; exact P_succ x y i
        · omega

end core



theorem gadget : ∀ b c : ℕ, 1 ≤ b → 1 ≤ c →
    ∃ e : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → List Bool,
    (∀ (x y : Fin (b * c) → Bool), (e x y).length = Nat.choose (2 + b * 2 ^ (c + 1)) 2) ∧
    (∀ p : ℕ, (∀ (x x' y : Fin (b * c) → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ (x y y' : Fin (b * c) → Bool), (e x y).getD p false = (e x y').getD p false)) ∧
    ∀ (x y : Fin (b * c) → Bool),
      ((∃ S : Finset (Fin (2 + b * 2 ^ (c + 1))), S.card = b + 2 ∧
          ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        Odd (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card) := by
  intro b c hb _
  let σ : Fin (2 + b * 2 ^ (c + 1)) ≃ V b c := (Fintype.equivFinOfCardEq (card_V b c)).symm
  have hδ : ∀ q : Prop, (@decide q (Classical.propDecidable q)) = true ↔ q :=
    fun q => @decide_eq_true_iff q (Classical.propDecidable q)
  refine ⟨enc (fun q => @decide q (Classical.propDecidable q)) σ,
    fun x y => enc_length _ σ x y, enc_indep _ hδ σ, fun x y => ?_⟩
  rw [clique_transfer _ hδ σ x y (b + 2)]
  exact core x y (by omega)

def padG (A B N : ℕ) (L : List Bool) : Fin N → Bool :=
  fun p => if (p : ℕ) < A then L.getD (p : ℕ) false else if (p : ℕ) < B then true else false

lemma tri_lt_conv {i j M : ℕ} (h : j * (j - 1) / 2 + i < M * (M - 1) / 2) : j < M := by
  by_contra hc
  have := tri_mono (show M ≤ j by omega)
  omega

lemma padG_edge (n0 u n : ℕ) (L : List Bool) (i j : Fin n)
    (h : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (padG (n0.choose 2) ((n0 + u).choose 2) (n.choose 2) L)).getD
      ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false =
    (if (j : ℕ) < n0 then L.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false
      else if (j : ℕ) < n0 + u then true else false) := by
  have hp : (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) < n.choose 2 := by
    rw [Nat.choose_two_right]; exact tri_lt h j.isLt
  have h1 : (List.ofFn (padG (n0.choose 2) ((n0 + u).choose 2) (n.choose 2) L)).getD
      ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false =
      padG (n0.choose 2) ((n0 + u).choose 2) (n.choose 2) L
        ⟨(j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ), hp⟩ := by
    simp [List.getD_eq_getElem?_getD, hp]
  rw [h1]
  simp only [padG, Nat.choose_two_right]
  by_cases h2 : (j : ℕ) < n0
  · rw [if_pos (tri_lt h h2), if_pos h2]
  · rw [if_neg (fun hh => h2 (tri_lt_conv hh)), if_neg h2]
    by_cases h3 : (j : ℕ) < n0 + u
    · rw [if_pos (tri_lt h h3), if_pos h3]
    · rw [if_neg (fun hh => h3 (tri_lt_conv hh)), if_neg h3]

theorem pad_clique (n0 u n k : ℕ) (hk : 2 ≤ k) (hn : n0 + u ≤ n) (L : List Bool) :
    (∃ S : Finset (Fin n), S.card = k + u ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn (padG (n0.choose 2) ((n0 + u).choose 2) (n.choose 2) L)).getD
          ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    (∃ S : Finset (Fin n0), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        L.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  have hn0 : n0 ≤ n := by omega
  constructor
  · rintro ⟨S, hS, hadj⟩
    have hbd : ∀ v ∈ S, (v : ℕ) < n0 + u := by
      intro v hv
      by_contra hge
      obtain ⟨z, hz, hzv⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) v
      rcases lt_or_gt_of_ne (fun h => hzv (Fin.ext h)) with h | h
      · have h4 := hadj z hz v hv h
        rw [padG_edge n0 u n L z v h, if_neg (by omega), if_neg hge] at h4
        exact Bool.false_ne_true h4
      · have h4 := hadj v hv z hz h
        rw [padG_edge n0 u n L v z h, if_neg (by omega), if_neg (by omega)] at h4
        exact Bool.false_ne_true h4
    have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun v : Fin n => (v : ℕ) < n0)
    have hhi : (S.filter (fun v : Fin n => ¬ (v : ℕ) < n0)).card ≤ u := by
      have h5 := Finset.card_le_card_of_injOn (fun v : Fin n => (v : ℕ))
        (s := S.filter (fun v : Fin n => ¬ (v : ℕ) < n0)) (t := Finset.Ico n0 (n0 + u))
        (by
          intro v hv
          have hv' := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
          exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hv'.2, hbd v hv'.1⟩))
        (fun a _ d _ h => Fin.ext h)
      rw [Nat.card_Ico] at h5
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (show k ≤ (S.filter (fun v : Fin n => (v : ℕ) < n0)).card by omega)
    have hTlt : ∀ v ∈ T, (v : ℕ) < n0 := fun v hv => (Finset.mem_filter.mp (hTsub hv)).2
    have hTS : ∀ v ∈ T, v ∈ S := fun v hv => (Finset.mem_filter.mp (hTsub hv)).1
    refine ⟨Finset.univ.filter (fun a : Fin n0 => Fin.castLE hn0 a ∈ T), ?_, ?_⟩
    · rw [← hTcard, ← Finset.card_map (Fin.castLEEmb hn0)]
      congr 1
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castLEEmb_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hv; exact ⟨⟨(v : ℕ), hTlt v hv⟩, hv, rfl⟩
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have h4 := hadj _ (hTS _ hi') _ (hTS _ hj') hij
      have hjlt : ((Fin.castLE hn0 j : Fin n) : ℕ) < n0 := j.isLt
      rw [padG_edge n0 u n L _ _ hij, if_pos hjlt] at h4
      exact h4
  · rintro ⟨S0, hS0, hadj⟩
    have finj : Function.Injective
        (fun v : Fin u => (⟨n0 + (v : ℕ), by have := v.isLt; omega⟩ : Fin n)) := by
      intro a d h
      have h6 := congrArg Fin.val h
      simp only at h6
      exact Fin.ext (by omega)
    refine ⟨S0.map (Fin.castLEEmb hn0) ∪ Finset.univ.map ⟨_, finj⟩, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, hS0,
        Finset.card_univ, Fintype.card_fin]
      rw [Finset.disjoint_left]
      intro v h7 h8
      rw [Finset.mem_map] at h7 h8
      obtain ⟨a, -, rfl⟩ := h7
      obtain ⟨d, -, hd⟩ := h8
      have h6 := congrArg Fin.val hd
      simp only [Function.Embedding.coeFn_mk, Fin.castLEEmb_apply, Fin.coe_castLE] at h6
      have := a.isLt
      omega
    · intro i hi j hj hij
      rw [padG_edge n0 u n L i j hij]
      rw [Finset.mem_union, Finset.mem_map, Finset.mem_map] at hi hj
      rcases hj with ⟨a, ha, rfl⟩ | ⟨d, -, rfl⟩
      · have hjlt : ((Fin.castLEEmb hn0 a : Fin n) : ℕ) < n0 := a.isLt
        rw [if_pos hjlt]
        rcases hi with ⟨a', ha', rfl⟩ | ⟨d', -, rfl⟩
        · exact hadj a' ha' a ha hij
        · exfalso
          simp only [Function.Embedding.coeFn_mk, Fin.castLEEmb_apply, Fin.coe_castLE] at hij
          have := a.isLt
          omega
      · have h9 : ¬ ((n0 + (d : ℕ) : ℕ) < n0) := by omega
        have h10 : (n0 + (d : ℕ) : ℕ) < n0 + u := by have := d.isLt; omega
        simp only [Function.Embedding.coeFn_mk]
        rw [if_neg h9, if_pos h10]

theorem split_exists {α : Type} (x0 : α) (e : α → α → List Bool)
    (hind : ∀ p : ℕ, (∀ x x' y : α, (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ x y y' : α, (e x y).getD p false = (e x y').getD p false))
    (A B N s : ℕ) (w : Fin s → Fin N → ℤ) :
    ∃ a b : Fin s → α → ℤ, ∀ (l : Fin s) (x y : α),
      ∑ p : Fin N, w l p * (if padG A B N (e x y) p = true then 1 else 0) = a l x + b l y := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Prop, ∀ p, D p ↔
      ∀ x x' y : α, (e x y).getD p false = (e x' y).getD p false := ⟨_, fun _ => Iff.rfl⟩
  refine ⟨fun l x => ∑ p : Fin N, (if (p : ℕ) < A ∧ ¬ D (p : ℕ) then
      w l p * (if (e x x0).getD (p : ℕ) false = true then 1 else 0) else 0),
    fun l y => ∑ p : Fin N, (if (p : ℕ) < A then
      (if D (p : ℕ) then w l p * (if (e x0 y).getD (p : ℕ) false = true then 1 else 0) else 0)
      else (if (p : ℕ) < B then w l p else 0)), ?_⟩
  intro l x y
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hA : (p : ℕ) < A
  · have hpad : padG A B N (e x y) p = (e x y).getD (p : ℕ) false := by simp [padG, hA]
    rw [hpad]
    by_cases hDp : D (p : ℕ)
    · rw [(hD _).mp hDp x x0 y]
      simp [hA, hDp]
    · have hy := (hind (p : ℕ)).resolve_left (fun h => hDp ((hD _).mpr h))
      rw [hy x y x0]
      simp [hA, hDp]
  · by_cases hB : (p : ℕ) < B
    · have hpad : padG A B N (e x y) p = true := by simp [padG, hA, hB]
      rw [hpad]
      simp [hA, hB]
    · have hpad : padG A B N (e x y) p = false := by simp [padG, hA, hB]
      rw [hpad]
      simp [hA, hB]

end PEqualNP.Outside.L_clb_865

open PEqualNP.Outside.L_clb_865 in
theorem PEqualNP.Outside.L_clb_865 : ∀ (b c u n s : ℕ) (w : Fin s → Fin (n.choose 2) → ℤ) (t : Fin s → ℤ) (top : Fin s → ℤ) (t0 : ℤ),
  1 ≤ b → 1 ≤ c → 2 + b * 2 ^ (c + 1) + u ≤ n →
  (∀ x : Fin (n.choose 2) → Bool,
    ((∃ S : Finset (Fin n), S.card = b + 2 + u ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      t0 ≤ ∑ l : Fin s, top l *
        (if t l ≤ ∑ e : Fin (n.choose 2), w l e * (if x e = true then 1 else 0) then 1 else 0))) →
  (2 : ℤ) ^ (b * c) ≤ (2 * (∑ l : Fin s, |top l|) * (((b * c : ℕ) : ℤ) + 2)) ^ 2 := by
  intro b c u n s w t top t0 hb hc hn H
  obtain ⟨e, -, hind, hcl⟩ := gadget b c hb hc
  obtain ⟨afun, bfun, hsplit⟩ := split_exists (fun _ : Fin (b * c) => false) e hind
    ((2 + b * 2 ^ (c + 1)).choose 2) ((2 + b * 2 ^ (c + 1) + u).choose 2) (n.choose 2) s w
  have hpos : 0 < b * c := Nat.mul_pos (by omega) (by omega)
  refine ip_top_weight_bound (b * c) s top t0 afun bfun t hpos (fun x y => ?_)
  have h1 := H (padG ((2 + b * 2 ^ (c + 1)).choose 2) ((2 + b * 2 ^ (c + 1) + u).choose 2)
    (n.choose 2) (e x y))
  rw [pad_clique (2 + b * 2 ^ (c + 1)) u n (b + 2) (by omega) hn (e x y), hcl x y,
    Nat.odd_iff] at h1
  simp only [hsplit] at h1
  exact h1.symm

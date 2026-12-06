import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2186

def stepFn (a c : Fin 3) : Int :=
  if (a.val + 1) % 3 = c.val then 1 else -1

def dstep (a c : Fin 3) : Int :=
  if (a.val + 1) % 3 = c.val then 0 else -1

def jumpZ (a : Fin 3 → Int) (r : Fin 3) : Int :=
  a r - a (r + 1) + (if r = 2 then 1 else 0)

def edgeZ (a c : Fin 3 → Int) (v : Int) : Prop :=
  ∀ r : Fin 3,
    c r - a r ≤ -v ∧
    a r - c (r - 1) ≤ v + (if r = 0 then 1 else 0)

def pickR (a : Fin 3 → Int) : Fin 3 :=
  if jumpZ a 0 = 1 then 0 else if jumpZ a 1 = 1 then 1 else 2

def zOfS (S : Int) (r : Fin 3) : Int :=
  if r = 0 then (S + 2) / 3
  else if r = 1 then (S + 1) / 3
  else S / 3

def seamFn (s b l : Nat) (w : Fin s × Fin s → Int) (x y : Nat) : Int :=
  ∑ q : Fin s × Fin s,
    if q.1.val * (b + l) + b + l ≤ x ∧ y = q.2.val * (b + l) + b then w q else 0

lemma fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  rcases r with ⟨r, hr⟩
  interval_cases r <;> simp

lemma one_add_two_mul_dstep (a c : Fin 3) :
    1 + 2 * dstep a c = stepFn a c := by
  fin_cases a <;> fin_cases c <;> decide

lemma dstep_four_cycle (a b c d : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hdc : d ≠ c) (had : a ≠ d) :
    dstep a b + dstep b c - dstep d c - dstep a d = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [dstep]

lemma pickR_spec (a : Fin 3 → Int)
    (ha : ∀ r : Fin 3, 0 ≤ jumpZ a r ∧ jumpZ a r ≤ 1) :
    jumpZ a (pickR a) = 1 := by
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have j01 : (0 : Fin 3) + 1 = 1 := rfl
  have j11 : (1 : Fin 3) + 1 = 2 := rfl
  have j21 : (2 : Fin 3) + 1 = 0 := rfl
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [jumpZ, j01, j11, j21, h02, h12, ↓reduceIte, add_zero] at h0 h1 h2
  dsimp only [pickR]
  split_ifs with hA hB
  · exact hA
  · exact hB
  · simp only [jumpZ, j01, j11, h02, h12, ↓reduceIte, add_zero] at hA hB
    simp only [jumpZ, j21, ↓reduceIte]
    omega

lemma edgeZ_pickR (a c : Fin 3 → Int) (v : Int) (n : Nat)
    (ha : ∀ r : Fin 3, 0 ≤ jumpZ a r ∧ jumpZ a r ≤ 1)
    (hc : ∀ r : Fin 3, 0 ≤ jumpZ c r ∧ jumpZ c r ≤ 1)
    (he : edgeZ a c v) :
    Fin.ofNat 3 (n + 2 * (pickR a).val) ≠ Fin.ofNat 3 (n + 1 + 2 * (pickR c).val) ∧
    stepFn (Fin.ofNat 3 (n + 2 * (pickR a).val)) (Fin.ofNat 3 (n + 1 + 2 * (pickR c).val)) =
      1 + 2 * ((c 0 + c 1 + c 2) - (a 0 + a 1 + a 2) + 3 * v) := by
  have j01 : (0 : Fin 3) + 1 = 1 := rfl
  have j11 : (1 : Fin 3) + 1 = 2 := rfl
  have j21 : (2 : Fin 3) + 1 = 0 := rfl
  have s01 : (0 : Fin 3) - 1 = 2 := rfl
  have s11 : (1 : Fin 3) - 1 = 0 := rfl
  have s21 : (2 : Fin 3) - 1 = 1 := rfl
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  simp only [jumpZ, j01, j11, j21, h02, h12, ↓reduceIte, add_zero] at ha0 ha1 ha2 hc0 hc1 hc2
  simp only [s01, s11, s21, h10, h20, ↓reduceIte, add_zero] at he0 he1 he2
  have hpa_spec := pickR_spec a ha
  have hpc_spec := pickR_spec c hc
  rcases fin3_cases (pickR a) with hpa | hpa | hpa <;>
    rcases fin3_cases (pickR c) with hpc | hpc | hpc <;>
    rw [hpa] at hpa_spec ⊢ <;>
    rw [hpc] at hpc_spec ⊢ <;>
    simp only [jumpZ, j01, j11, j21, h02, h12, ↓reduceIte, add_zero] at hpa_spec hpc_spec <;>
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, stepFn]
  all_goals
    have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hm with hm | hm | hm
  all_goals
    try (exfalso; omega)
  all_goals
    constructor
    · intro hfeq
      have hval := congrArg Fin.val hfeq
      simp only [Fin.val_ofNat] at hval
      omega
    · simp only [Fin.val_ofNat]
      split_ifs <;> omega

lemma floor_sub_le (x y : ℚ) (k : ℤ) (h : x - y ≤ (k : ℚ)) :
    Int.floor x - Int.floor y ≤ k := by
  have h1 : x ≤ y + (k : ℚ) := by linarith
  have h2 : Int.floor x ≤ Int.floor (y + (k : ℚ)) := Int.floor_mono h1
  rw [Int.floor_add_intCast] at h2
  omega

lemma floor_zero_le_sub (x y : ℚ) (k : ℤ) (h : 0 ≤ x - y + (k : ℚ)) :
    0 ≤ Int.floor x - Int.floor y + k := by
  have h1 : y ≤ x + (k : ℚ) := by linarith
  have h2 : Int.floor y ≤ Int.floor (x + (k : ℚ)) := Int.floor_mono h1
  rw [Int.floor_add_intCast] at h2
  omega

lemma zOfS_decomp (S : Int) :
    ∃ q m : Int, 0 ≤ m ∧ m < 3 ∧ S = 3 * q + m ∧
      zOfS S 0 = q + (if m = 0 then 0 else 1) ∧
      zOfS S 1 = q + (if m = 2 then 1 else 0) ∧
      zOfS S 2 = q := by
  refine ⟨S / 3, S % 3, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · simp only [zOfS, ↓reduceIte]; omega
  · have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [zOfS, h10, ↓reduceIte]; omega
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [zOfS, h20, h21, ↓reduceIte]

lemma jumpZ_zOfS (S : Int) (r : Fin 3) :
    0 ≤ jumpZ (zOfS S) r ∧
    (jumpZ (zOfS S) r = 1 ↔ (S + 2 * (r.val : Int) + 2) % 3 = 0) ∧
    jumpZ (zOfS S) r ≤ 1 := by
  rcases zOfS_decomp S with ⟨q, m, hm0, hm3, hS, h0, h1, h2⟩
  have j01 : (0 : Fin 3) + 1 = 1 := rfl
  have j11 : (1 : Fin 3) + 1 = 2 := rfl
  have j21 : (2 : Fin 3) + 1 = 0 := rfl
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases fin3_cases r with hr | hr | hr <;> rw [hr] <;>
    simp only [jumpZ, j01, j11, j21, h02, h12, ↓reduceIte, add_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
  · rw [h0, h1]
    rcases hm with rfl | rfl | rfl <;> simp at hS ⊢ <;> omega
  · rw [h1, h2]
    rcases hm with rfl | rfl | rfl <;> simp at hS ⊢ <;> omega
  · rw [h2, h0]
    rcases hm with rfl | rfl | rfl <;> simp at hS ⊢ <;> omega

lemma edgeZ_zOfS (Sa Sc v : Int) (h : Sc - Sa + 3 * v = 0 ∨ Sc - Sa + 3 * v = -1) :
    edgeZ (zOfS Sa) (zOfS Sc) v := by
  rcases zOfS_decomp Sa with ⟨qa, ma, hma0, hma3, hSa, ha0, ha1, ha2⟩
  rcases zOfS_decomp Sc with ⟨qc, mc, hmc0, hmc3, hSc, hc0, hc1, hc2⟩
  have s01 : (0 : Fin 3) - 1 = 2 := rfl
  have s11 : (1 : Fin 3) - 1 = 0 := rfl
  have s21 : (2 : Fin 3) - 1 = 1 := rfl
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  unfold edgeZ
  intro r
  rcases fin3_cases r with hr | hr | hr <;> rw [hr] <;>
    simp only [s01, s11, s21, h10, h20, ↓reduceIte, add_zero]
  · rw [hc0, ha0, hc2]; omega
  · rw [hc1, ha1, hc0]; omega
  · rw [hc2, ha2, hc1]; omega

lemma seamFn_step_eq (s b l : Nat) (hl : 2 ≤ l) (w : Fin s × Fin s → Int)
    (x y : Nat) (hmesh : x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) :
    seamFn s b l w (x + 1) y = seamFn s b l w x y := by
  unfold seamFn
  refine Finset.sum_congr rfl ?_
  intro q _
  by_cases hy : y = q.2.val * (b + l) + b
  · have hy1 : (y + 1) % (b + l) = b + 1 := by
      rw [hy]
      have h1 : q.2.val * (b + l) + b + 1 = (b + 1) + (b + l) * q.2.val := by ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hnoty : ¬ ((y + 1) % (b + l) ≤ b) := by omega
    have hxmesh : x % (b + l) ≤ b := hmesh.resolve_right hnoty
    have hneq : x + 1 ≠ q.1.val * (b + l) + b + l := by
      intro heq
      have hx : x = q.1.val * (b + l) + (b + l - 1) := by omega
      have hmod : x % (b + l) = b + l - 1 := by
        rw [hx]
        have h1 : q.1.val * (b + l) + (b + l - 1) = (b + l - 1) + (b + l) * q.1.val := by ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have hiff : q.1.val * (b + l) + b + l ≤ x + 1 ↔ q.1.val * (b + l) + b + l ≤ x := by omega
    simp only [hy, and_true, hiff]
  · simp only [hy, and_false, ↓reduceIte]

lemma seamFn_hole_diff (s b l : Nat) (hb : 0 < b) (hl : 2 ≤ l)
    (w : Fin s × Fin s → Int) (q : Fin s × Fin s) :
    ∑ i ∈ Finset.range l,
      (seamFn s b l w (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i) -
       seamFn s b l w (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i)) = w q := by
  have hlpos : 0 < l := by omega
  have hzero : ∀ i ∈ Finset.range l, i ≠ 0 →
      seamFn s b l w (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i) -
      seamFn s b l w (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i) = 0 := by
    intro i hi hi0
    rw [Finset.mem_range] at hi
    have h0 : ∀ x, seamFn s b l w x (q.2.val * (b + l) + b + i) = 0 := by
      intro x
      unfold seamFn
      apply Finset.sum_eq_zero
      intro q' _
      have hneq : q.2.val * (b + l) + b + i ≠ q'.2.val * (b + l) + b := by
        intro heq
        have hmod1 : (q.2.val * (b + l) + b + i) % (b + l) = b + i := by
          have h1 : q.2.val * (b + l) + b + i = (b + i) + (b + l) * q.2.val := by ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (q'.2.val * (b + l) + b) % (b + l) = b := by
          have h1 : q'.2.val * (b + l) + b = b + (b + l) * q'.2.val := by ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [heq, hmod2] at hmod1
        omega
      simp only [hneq, and_false, ↓reduceIte]
    rw [h0, h0, sub_self]
  rw [Finset.sum_eq_single 0 hzero (fun h => absurd (Finset.mem_range.mpr hlpos) h)]
  simp only [Nat.add_zero]
  unfold seamFn
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single q]
  · have h1 : q.1.val * (b + l) + b + l ≤ q.1.val * (b + l) + b + l := le_rfl
    have h2 : ¬ (q.1.val * (b + l) + b + l ≤ q.1.val * (b + l) + b) := by omega
    simp only [h1, h2, true_and, false_and, ↓reduceIte, sub_zero]
  · intro q' _ hne
    by_cases h2 : q.2.val * (b + l) + b = q'.2.val * (b + l) + b
    · have hq2 : q.2.val = q'.2.val := by
        have hmul : q.2.val * (b + l) = q'.2.val * (b + l) := by omega
        exact Nat.mul_right_cancel (by omega) hmul
      have hq1 : q.1.val ≠ q'.1.val := by
        intro h1
        apply hne
        ext <;> simp [h1, hq2]
      rcases lt_or_gt_of_ne hq1 with hlt | hgt
      · have ha : ¬ (q'.1.val * (b + l) + b + l ≤ q.1.val * (b + l) + b + l) := by
          have : q.1.val + 1 ≤ q'.1.val := hlt
          nlinarith
        have hb' : ¬ (q'.1.val * (b + l) + b + l ≤ q.1.val * (b + l) + b) := by
          have : q.1.val + 1 ≤ q'.1.val := hlt
          nlinarith
        simp only [ha, hb', false_and, ↓reduceIte, sub_self]
      · have ha : q'.1.val * (b + l) + b + l ≤ q.1.val * (b + l) + b + l := by
          have : q'.1.val + 1 ≤ q.1.val := hgt
          nlinarith
        have hb' : q'.1.val * (b + l) + b + l ≤ q.1.val * (b + l) + b := by
          have : q'.1.val + 1 ≤ q.1.val := hgt
          nlinarith
        simp only [ha, hb', h2, and_self, ↓reduceIte, sub_self]
    · simp only [h2, and_false, ↓reduceIte, sub_self]
  · intro h
    exact absurd (Finset.mem_univ q) h

lemma backward_dir (s b l : Nat) (_hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l)
    (A : Nat → Nat → Fin 3 → Bool) (w : Fin s × Fin s → Int)
    (z : Nat → Nat → Fin 3 → ℚ)
    (hz : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      (∀ r : Fin 3,
        0 ≤ z x y r - z x y (r + 1) + (if r = 2 then 1 else 0) ∧
        z x y r - z x y (r + 1) + (if r = 2 then 1 else 0) ≤
          (if A x y (Fin.ofNat 3 (x + y + 2 * r.val)) then 1 else 0)) ∧
      (x < s * (b + l) + b → (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b →
        ∀ r : Fin 3, z (x + 1) y r - z x y r ≤ 0 ∧
          z x y r - z (x + 1) y (r - 1) ≤ (if r = 0 then 1 else 0)) ∧
      (y < s * (b + l) + b → x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b →
        ∀ r : Fin 3, z x (y + 1) r - z x y r ≤ -(seamFn s b l w x y : ℚ) ∧
          z x y r - z x (y + 1) (r - 1) ≤
            (seamFn s b l w x y : ℚ) + (if r = 0 then 1 else 0))) :
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
        x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
        (x < s * (b + l) + b → (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b →
          f x y ≠ f (x + 1) y) ∧
        (y < s * (b + l) + b → x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b →
          f x y ≠ f x (y + 1))) ∧
      (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
        x % (b + l) ≤ b ∨ y % (b + l) ≤ b → A x y (f x y) = true) ∧
      ∀ q : Fin s × Fin s,
        ∑ i ∈ Finset.range l,
          (stepFn (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b))
             (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b)) +
           stepFn (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i))
             (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i + 1)) -
           stepFn (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b + l))
             (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b + l)) -
           stepFn (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i))
             (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i + 1))) = 6 * w q := by
  let Z : Nat → Nat → Fin 3 → Int := fun x y r => Int.floor (z x y r)
  let f : Nat → Nat → Fin 3 := fun x y => Fin.ofNat 3 (x + y + 2 * (pickR (Z x y)).val)
  have hZ_jump : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      ∀ r : Fin 3, 0 ≤ jumpZ (Z x y) r ∧
        jumpZ (Z x y) r ≤ (if A x y (Fin.ofNat 3 (x + y + 2 * r.val)) then 1 else 0) := by
    intro x hx y hy hm r
    have hzr := (hz x hx y hy hm).1 r
    refine ⟨?_, ?_⟩
    · refine floor_zero_le_sub (z x y r) (z x y (r + 1)) (if r = 2 then 1 else 0) ?_
      by_cases hr : r = 2
      · subst hr; simp only [↓reduceIte, Int.cast_one] at hzr ⊢; linarith [hzr.1]
      · simp only [hr, ↓reduceIte, Int.cast_zero] at hzr ⊢; linarith [hzr.1]
    · have hsub := floor_sub_le (z x y r) (z x y (r + 1))
        ((if A x y (Fin.ofNat 3 (x + y + 2 * r.val)) then (1 : Int) else 0) -
         (if r = 2 then (1 : Int) else 0)) ?_
      · dsimp only [jumpZ, Z]
        omega
      · by_cases hr : r = 2
        · subst hr
          by_cases hA : A x y (Fin.ofNat 3 (x + y + 2 * (2 : Fin 3).val)) = true
          · simp only [hA, ↓reduceIte, Int.cast_sub, Int.cast_one] at hzr ⊢; linarith [hzr.2]
          · simp only [hA, ↓reduceIte, Bool.false_eq_true, Int.cast_sub, Int.cast_one, Int.cast_zero] at hzr ⊢
            linarith [hzr.2]
        · by_cases hA : A x y (Fin.ofNat 3 (x + y + 2 * r.val)) = true
          · simp only [hr, hA, ↓reduceIte, Int.cast_sub, Int.cast_one, Int.cast_zero] at hzr ⊢
            linarith [hzr.2]
          · simp only [hr, hA, ↓reduceIte, Bool.false_eq_true, Int.cast_sub, Int.cast_zero] at hzr ⊢
            linarith [hzr.2]
  have hZ_jump01 : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      ∀ r : Fin 3, 0 ≤ jumpZ (Z x y) r ∧ jumpZ (Z x y) r ≤ 1 := by
    intro x hx y hy hm r
    have hzr := hZ_jump x hx y hy hm r
    refine ⟨hzr.1, ?_⟩
    split_ifs at hzr <;> omega
  have hZ_ex : ∀ x < s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      edgeZ (Z x y) (Z (x + 1) y) 0 := by
    intro x hx y hy hm1 hm2 r
    have he := (hz x (by omega) y hy hm1).2.1 hx hm2 r
    refine ⟨?_, ?_⟩
    · refine floor_sub_le (z (x + 1) y r) (z x y r) (-0) ?_
      simpa using he.1
    · simpa only [zero_add] using floor_sub_le (z x y r) (z (x + 1) y (r - 1)) (if r = 0 then 1 else 0) (by
        by_cases hr : r = 0
        · subst hr; simp only [↓reduceIte, Int.cast_one] at he ⊢; linarith [he.2]
        · simp only [hr, ↓reduceIte, Int.cast_zero] at he ⊢; linarith [he.2])
  have hZ_ey : ∀ x ≤ s * (b + l) + b, ∀ y < s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b →
      edgeZ (Z x y) (Z x (y + 1)) (seamFn s b l w x y) := by
    intro x hx y hy hm1 hm2 r
    have he := (hz x hx y (by omega) hm1).2.2 hy hm2 r
    refine ⟨?_, ?_⟩
    · refine floor_sub_le (z x (y + 1) r) (z x y r) (-(seamFn s b l w x y)) ?_
      push_cast
      linarith [he.1]
    · refine floor_sub_le (z x y r) (z x (y + 1) (r - 1))
        (seamFn s b l w x y + (if r = 0 then 1 else 0)) ?_
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte, Int.cast_add, Int.cast_one] at he ⊢; linarith [he.2]
      · simp only [hr, ↓reduceIte, Int.cast_add, Int.cast_zero] at he ⊢; linarith [he.2]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy hm
    refine ⟨?_, ?_⟩
    · intro hxlt hm'
      have h1 := edgeZ_pickR (Z x y) (Z (x + 1) y) 0 (x + y)
        (hZ_jump01 x hx y hy hm) (hZ_jump01 (x + 1) (by omega) y hy hm')
        (hZ_ex x hxlt y hy hm hm')
      simpa only [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h1.1
    · intro hylt hm'
      have h1 := edgeZ_pickR (Z x y) (Z x (y + 1)) (seamFn s b l w x y) (x + y)
        (hZ_jump01 x hx y hy hm) (hZ_jump01 x hx (y + 1) (by omega) hm')
        (hZ_ey x hx y hylt hm hm')
      simpa only [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h1.1
  · intro x hx y hy hm
    have hj := hZ_jump x hx y hy hm (pickR (Z x y))
    have hspec := pickR_spec (Z x y) (hZ_jump01 x hx y hy hm)
    rw [hspec] at hj
    by_cases hA : A x y (f x y) = true
    · exact hA
    · have hA' : A x y (Fin.ofNat 3 (x + y + 2 * (pickR (Z x y)).val)) = false := by
        simpa [f] using hA
      rw [hA'] at hj
      simp only [Bool.false_eq_true, ↓reduceIte] at hj
      omega
  · intro q
    let xq := q.1.val * (b + l) + b
    let yq := q.2.val * (b + l) + b
    let S : Nat → Nat → Int := fun x y => Z x y 0 + Z x y 1 + Z x y 2
    have hxq_le : xq + l ≤ s * (b + l) + b := by
      have hq1 : q.1.val + 1 ≤ s := q.1.isLt
      have h1 : xq + l = (q.1.val + 1) * (b + l) := by dsimp [xq]; ring
      have h2 : (q.1.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) hq1
      omega
    have hyq_le : yq + l ≤ s * (b + l) + b := by
      have hq2 : q.2.val + 1 ≤ s := q.2.isLt
      have h1 : yq + l = (q.2.val + 1) * (b + l) := by dsimp [yq]; ring
      have h2 : (q.2.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) hq2
      omega
    have hm_bot : ∀ i ≤ l, (xq + i) % (b + l) ≤ b ∨ yq % (b + l) ≤ b := by
      intro i _
      right
      have h1 : yq = b + (b + l) * q.2.val := by dsimp [yq]; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hm_top : ∀ i ≤ l, (xq + i) % (b + l) ≤ b ∨ (yq + l) % (b + l) ≤ b := by
      intro i _
      right
      have h1 : yq + l = (b + l) * (q.2.val + 1) := by dsimp [yq]; ring
      rw [h1, Nat.mul_mod_right]
      omega
    have hm_left : ∀ i ≤ l, xq % (b + l) ≤ b ∨ (yq + i) % (b + l) ≤ b := by
      intro i _
      left
      have h1 : xq = b + (b + l) * q.1.val := by dsimp [xq]; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hm_right : ∀ i ≤ l, (xq + l) % (b + l) ≤ b ∨ (yq + i) % (b + l) ≤ b := by
      intro i _
      left
      have h1 : xq + l = (b + l) * (q.1.val + 1) := by dsimp [xq]; ring
      rw [h1, Nat.mul_mod_right]
      omega
    have h_bot : ∀ i ∈ Finset.range l,
        stepFn (f (xq + i) yq) (f (xq + i + 1) yq) = 1 + 2 * (S (xq + i + 1) yq - S (xq + i) yq) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 := edgeZ_pickR (Z (xq + i) yq) (Z (xq + i + 1) yq) 0 (xq + i + yq)
        (hZ_jump01 (xq + i) (by omega) yq (by omega) (hm_bot i (by omega)))
        (hZ_jump01 (xq + i + 1) (by omega) yq (by omega) (hm_bot (i + 1) (by omega)))
        (hZ_ex (xq + i) (by omega) yq (by omega) (hm_bot i (by omega)) (hm_bot (i + 1) (by omega)))
      have heq : xq + i + yq + 1 = xq + i + 1 + yq := by ring
      simpa only [f, S, heq, mul_zero, add_zero] using h1.2
    have h_top : ∀ i ∈ Finset.range l,
        stepFn (f (xq + i) (yq + l)) (f (xq + i + 1) (yq + l)) =
          1 + 2 * (S (xq + i + 1) (yq + l) - S (xq + i) (yq + l)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 := edgeZ_pickR (Z (xq + i) (yq + l)) (Z (xq + i + 1) (yq + l)) 0 (xq + i + (yq + l))
        (hZ_jump01 (xq + i) (by omega) (yq + l) (by omega) (hm_top i (by omega)))
        (hZ_jump01 (xq + i + 1) (by omega) (yq + l) (by omega) (hm_top (i + 1) (by omega)))
        (hZ_ex (xq + i) (by omega) (yq + l) (by omega) (hm_top i (by omega)) (hm_top (i + 1) (by omega)))
      have heq : xq + i + (yq + l) + 1 = xq + i + 1 + (yq + l) := by ring
      simpa only [f, S, heq, mul_zero, add_zero] using h1.2
    have h_right : ∀ i ∈ Finset.range l,
        stepFn (f (xq + l) (yq + i)) (f (xq + l) (yq + i + 1)) =
          1 + 2 * (S (xq + l) (yq + i + 1) - S (xq + l) (yq + i) + 3 * seamFn s b l w (xq + l) (yq + i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 := edgeZ_pickR (Z (xq + l) (yq + i)) (Z (xq + l) (yq + i + 1)) (seamFn s b l w (xq + l) (yq + i))
        (xq + l + (yq + i))
        (hZ_jump01 (xq + l) (by omega) (yq + i) (by omega) (hm_right i (by omega)))
        (hZ_jump01 (xq + l) (by omega) (yq + i + 1) (by omega) (hm_right (i + 1) (by omega)))
        (hZ_ey (xq + l) (by omega) (yq + i) (by omega) (hm_right i (by omega)) (hm_right (i + 1) (by omega)))
      have heq : xq + l + (yq + i) + 1 = xq + l + (yq + i + 1) := by ring
      simpa only [f, S, heq] using h1.2
    have h_left : ∀ i ∈ Finset.range l,
        stepFn (f xq (yq + i)) (f xq (yq + i + 1)) =
          1 + 2 * (S xq (yq + i + 1) - S xq (yq + i) + 3 * seamFn s b l w xq (yq + i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 := edgeZ_pickR (Z xq (yq + i)) (Z xq (yq + i + 1)) (seamFn s b l w xq (yq + i))
        (xq + (yq + i))
        (hZ_jump01 xq (by omega) (yq + i) (by omega) (hm_left i (by omega)))
        (hZ_jump01 xq (by omega) (yq + i + 1) (by omega) (hm_left (i + 1) (by omega)))
        (hZ_ey xq (by omega) (yq + i) (by omega) (hm_left i (by omega)) (hm_left (i + 1) (by omega)))
      have heq : xq + (yq + i) + 1 = xq + (yq + i + 1) := by ring
      simpa only [f, S, heq] using h1.2
    have hsum : ∑ i ∈ Finset.range l,
        (stepFn (f (xq + i) yq) (f (xq + i + 1) yq) +
         stepFn (f (xq + l) (yq + i)) (f (xq + l) (yq + i + 1)) -
         stepFn (f (xq + i) (yq + l)) (f (xq + i + 1) (yq + l)) -
         stepFn (f xq (yq + i)) (f xq (yq + i + 1))) =
        ∑ i ∈ Finset.range l,
          ((1 + 2 * (S (xq + i + 1) yq - S (xq + i) yq)) +
           (1 + 2 * (S (xq + l) (yq + i + 1) - S (xq + l) (yq + i) + 3 * seamFn s b l w (xq + l) (yq + i))) -
           (1 + 2 * (S (xq + i + 1) (yq + l) - S (xq + i) (yq + l))) -
           (1 + 2 * (S xq (yq + i + 1) - S xq (yq + i) + 3 * seamFn s b l w xq (yq + i)))) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [h_bot i hi, h_right i hi, h_top i hi, h_left i hi]
    have hsplit : ∑ i ∈ Finset.range l,
          ((1 + 2 * (S (xq + i + 1) yq - S (xq + i) yq)) +
           (1 + 2 * (S (xq + l) (yq + i + 1) - S (xq + l) (yq + i) + 3 * seamFn s b l w (xq + l) (yq + i))) -
           (1 + 2 * (S (xq + i + 1) (yq + l) - S (xq + i) (yq + l))) -
           (1 + 2 * (S xq (yq + i + 1) - S xq (yq + i) + 3 * seamFn s b l w xq (yq + i)))) =
        2 * (∑ i ∈ Finset.range l, (S (xq + (i + 1)) yq - S (xq + i) yq)) +
        2 * (∑ i ∈ Finset.range l, (S (xq + l) (yq + (i + 1)) - S (xq + l) (yq + i))) -
        2 * (∑ i ∈ Finset.range l, (S (xq + (i + 1)) (yq + l) - S (xq + i) (yq + l))) -
        2 * (∑ i ∈ Finset.range l, (S xq (yq + (i + 1)) - S xq (yq + i))) +
        6 * (∑ i ∈ Finset.range l, (seamFn s b l w (xq + l) (yq + i) - seamFn s b l w xq (yq + i))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [Nat.add_assoc]
      ring
    rw [hsum, hsplit]
    rw [Finset.sum_range_sub (fun i => S (xq + i) yq) l]
    rw [Finset.sum_range_sub (fun i => S (xq + l) (yq + i)) l]
    rw [Finset.sum_range_sub (fun i => S (xq + i) (yq + l)) l]
    rw [Finset.sum_range_sub (fun i => S xq (yq + i)) l]
    rw [seamFn_hole_diff s b l hb hl w q]
    simp only [Nat.add_zero]
    ring

lemma forward_dir (s b l : Nat) (_hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l)
    (A : Nat → Nat → Fin 3 → Bool) (w : Fin s × Fin s → Int)
    (f : Nat → Nat → Fin 3)
    (hlegal : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      (x < s * (b + l) + b → (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b → f x y ≠ f (x + 1) y) ∧
      (y < s * (b + l) + b → x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b → f x y ≠ f x (y + 1)))
    (hallow : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b → A x y (f x y) = true)
    (hwound : ∀ q : Fin s × Fin s,
      ∑ i ∈ Finset.range l,
        (stepFn (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b))
           (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b)) +
         stepFn (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i))
           (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i + 1)) -
         stepFn (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b + l))
           (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b + l)) -
         stepFn (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i))
           (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i + 1))) = 6 * w q) :
    ∃ z : Nat → Nat → Fin 3 → ℚ,
      ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
        x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
        (∀ r : Fin 3,
          0 ≤ z x y r - z x y (r + 1) + (if r = 2 then 1 else 0) ∧
          z x y r - z x y (r + 1) + (if r = 2 then 1 else 0) ≤
            (if A x y (Fin.ofNat 3 (x + y + 2 * r.val)) then 1 else 0)) ∧
        (x < s * (b + l) + b → (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b →
          ∀ r : Fin 3, z (x + 1) y r - z x y r ≤ 0 ∧
            z x y r - z (x + 1) y (r - 1) ≤ (if r = 0 then 1 else 0)) ∧
        (y < s * (b + l) + b → x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b →
          ∀ r : Fin 3, z x (y + 1) r - z x y r ≤ -(seamFn s b l w x y : ℚ) ∧
            z x y r - z x (y + 1) (r - 1) ≤
              (seamFn s b l w x y : ℚ) + (if r = 0 then 1 else 0)) := by
  let dx : Nat → Nat → Int := fun x y => dstep (f x y) (f (x + 1) y)
  let dy : Nat → Nat → Int := fun x y => dstep (f x y) (f x (y + 1)) - 3 * seamFn s b l w x y
  let S0 : Int := if f 0 0 = 0 then 1 else if f 0 0 = 1 then 0 else 2
  let S1 : Nat → Nat → Int := fun x y =>
    S0 + (∑ j ∈ Finset.range y, dy 0 j) + (∑ i ∈ Finset.range x, dx i y)
  let S2 : Nat → Nat → Int := fun x y =>
    S0 + (∑ i ∈ Finset.range x, dx i 0) + (∑ j ∈ Finset.range y, dy x j)
  let Sfn : Nat → Nat → Int := fun x y => if y % (b + l) ≤ b then S1 x y else S2 x y
  have hcurl1 : ∀ x < s * (b + l) + b, ∀ y < s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b →
      (x + 1) % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b →
      dx x y + dy (x + 1) y - dx x (y + 1) - dy x y = 0 := by
    intro x hx y hy h00 h10 h01 h11
    have hab := (hlegal x (by omega) y (by omega) h00).1 hx h10
    have hbc := (hlegal (x + 1) (by omega) y (by omega) h10).2 hy h11
    have hdc := (hlegal x (by omega) (y + 1) (by omega) h01).1 hx h11
    have had := (hlegal x (by omega) y (by omega) h00).2 hy h01
    have hcyc := dstep_four_cycle (f x y) (f (x + 1) y) (f (x + 1) (y + 1)) (f x (y + 1))
      hab hbc hdc had
    have hseam := seamFn_step_eq s b l hl w x y h01
    dsimp only [dx, dy]
    linarith
  have hstep_x_S2 : ∀ x < s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b → (x + 1) % (b + l) ≤ b →
      dx x y - dx x 0 = ∑ j ∈ Finset.range y, (dy (x + 1) j - dy x j) := by
    intro x hx y hy hx0 hx1
    induction y with
    | zero => simp
    | succ y ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hc := hcurl1 x hx y (by omega) (Or.inl hx0) (Or.inl hx1) (Or.inl hx0) (Or.inl hx1)
      linarith
  have hstep_y_S1 : ∀ x ≤ s * (b + l) + b, ∀ y < s * (b + l) + b,
      y % (b + l) ≤ b → (y + 1) % (b + l) ≤ b →
      dy x y - dy 0 y = ∑ i ∈ Finset.range x, (dx i (y + 1) - dx i y) := by
    intro x hx y hy hy0 hy1
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hc := hcurl1 x (by omega) y hy (Or.inr hy0) (Or.inr hy0) (Or.inr hy1) (Or.inr hy1)
      linarith
  have hdiff_step_x : ∀ x < s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b → (x + 1) % (b + l) ≤ b →
      S1 (x + 1) y - S2 (x + 1) y = S1 x y - S2 x y := by
    intro x hx y hy hx0 hx1
    have hsum := hstep_x_S2 x hx y hy hx0 hx1
    dsimp only [S1, S2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_sub_distrib] at hsum
    linarith
  have hdiff_step_y : ∀ x ≤ s * (b + l) + b, ∀ y < s * (b + l) + b,
      y % (b + l) ≤ b → (y + 1) % (b + l) ≤ b →
      S1 x (y + 1) - S2 x (y + 1) = S1 x y - S2 x y := by
    intro x hx y hy hy0 hy1
    have hsum := hstep_y_S1 x hx y hy hy0 hy1
    dsimp only [S1, S2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_sub_distrib] at hsum
    linarith
  have hhole_curl : ∀ q : Fin s × Fin s,
      ∑ i ∈ Finset.range l,
        (dx (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b) +
         dy (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i) -
         dx (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b + l) -
         dy (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i)) = 0 := by
    intro q
    have h2 : 2 * ∑ i ∈ Finset.range l,
        (dx (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b) +
         dy (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i) -
         dx (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b + l) -
         dy (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i)) = 0 := by
      rw [Finset.mul_sum]
      have hrewrite : ∑ i ∈ Finset.range l,
          2 * (dx (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b) +
               dy (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i) -
               dx (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b + l) -
               dy (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i)) =
          (∑ i ∈ Finset.range l,
            (stepFn (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b))
               (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b)) +
             stepFn (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i))
               (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i + 1)) -
             stepFn (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b + l))
               (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b + l)) -
             stepFn (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i))
               (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i + 1)))) -
          6 * ∑ i ∈ Finset.range l,
            (seamFn s b l w (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i) -
             seamFn s b l w (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        have e1 := one_add_two_mul_dstep (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b))
          (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b))
        have e2 := one_add_two_mul_dstep (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i))
          (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i + 1))
        have e3 := one_add_two_mul_dstep (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b + l))
          (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b + l))
        have e4 := one_add_two_mul_dstep (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i))
          (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i + 1))
        dsimp only [dx, dy]
        linarith
      rw [hrewrite, hwound q, seamFn_hole_diff s b l hb hl w q]
      ring
    omega
  have hcol_diff : ∀ k < s, ∀ m ≤ s,
      S1 ((k + 1) * (b + l)) (m * (b + l)) - S2 ((k + 1) * (b + l)) (m * (b + l)) =
      S1 (k * (b + l) + b) (m * (b + l)) - S2 (k * (b + l) + b) (m * (b + l)) := by
    intro k hk m hm
    induction m with
    | zero =>
      dsimp only [S1, S2]
      simp only [Nat.zero_mul, Finset.range_zero, Finset.sum_empty, add_zero]
      ring
    | succ m ih =>
      have hmp_b : ∀ x ≤ s * (b + l) + b, ∀ r ≤ b,
          S1 x (m * (b + l) + r) - S2 x (m * (b + l) + r) =
          S1 x (m * (b + l)) - S2 x (m * (b + l)) := by
        intro x hx r hr
        induction r with
        | zero => simp
        | succ r ihr =>
          have hmp1 : (m + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) hm
          have hmp_eq : (m + 1) * (b + l) = m * (b + l) + (b + l) := by ring
          have hxr : m * (b + l) + r < s * (b + l) + b := by omega
          have hm0 : (m * (b + l) + r) % (b + l) ≤ b := by
            have h1 : m * (b + l) + r = r + (b + l) * m := by ring
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            omega
          have hm1 : (m * (b + l) + r + 1) % (b + l) ≤ b := by
            have h1 : m * (b + l) + r + 1 = (r + 1) + (b + l) * m := by ring
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [← Nat.add_assoc, hdiff_step_y x hx (m * (b + l) + r) hxr hm0 hm1, ihr (by omega)]
      have hkp1_le : (k + 1) * (b + l) ≤ s * (b + l) + b := by
        have h1 : (k + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) hk
        omega
      have hkpb_le : k * (b + l) + b ≤ s * (b + l) + b := by
        have h1 : (k + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) hk
        have h2 : (k + 1) * (b + l) = k * (b + l) + (b + l) := by ring
        omega
      have ha := hmp_b ((k + 1) * (b + l)) hkp1_le b le_rfl
      have hb' := hmp_b (k * (b + l) + b) hkpb_le b le_rfl
      have hc := ih (by omega)
      have hhole := hhole_curl ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
      have hkp1_eq : (k + 1) * (b + l) = k * (b + l) + b + l := by ring
      have hmp1_eq : (m + 1) * (b + l) = m * (b + l) + b + l := by ring
      let xk := k * (b + l) + b
      let ym := m * (b + l) + b
      have hdiff_id : (S1 (xk + l) (ym + l) - S2 (xk + l) (ym + l)) - (S1 xk (ym + l) - S2 xk (ym + l)) -
          ((S1 (xk + l) ym - S2 (xk + l) ym) - (S1 xk ym - S2 xk ym)) =
          - ∑ i ∈ Finset.range l,
            (dx (xk + i) ym + dy (xk + l) (ym + i) - dx (xk + i) (ym + l) - dy xk (ym + i)) := by
        dsimp only [S1, S2]
        rw [Finset.sum_range_add (fun i => dx i (ym + l)) xk l]
        rw [Finset.sum_range_add (fun i => dx i 0) xk l]
        rw [Finset.sum_range_add (fun i => dx i ym) xk l]
        rw [Finset.sum_range_add (fun j => dy (xk + l) j) ym l]
        rw [Finset.sum_range_add (fun j => dy xk j) ym l]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      change (S1 (xk + l) (ym + l) - S2 (xk + l) (ym + l)) - (S1 xk (ym + l) - S2 xk (ym + l)) -
          ((S1 (xk + l) ym - S2 (xk + l) ym) - (S1 xk ym - S2 xk ym)) =
          - ∑ i ∈ Finset.range l,
            (dx (xk + i) ym + dy (xk + l) (ym + i) - dx (xk + i) (ym + l) - dy xk (ym + i)) at hdiff_id
      dsimp only [Fin.val] at hhole
      rw [hhole, neg_zero] at hdiff_id
      rw [hkp1_eq] at ha hc ⊢
      rw [hmp1_eq]
      dsimp only [xk, ym] at hdiff_id
      linarith
  have hdiff_zero_m : ∀ m ≤ s, ∀ x ≤ s * (b + l) + b, x % (b + l) ≤ b →
      S1 x (m * (b + l)) = S2 x (m * (b + l)) := by
    intro m hm
    have hbase : ∀ k ≤ s, S1 (k * (b + l)) (m * (b + l)) = S2 (k * (b + l)) (m * (b + l)) := by
      intro k hk
      induction k with
      | zero =>
        dsimp only [S1, S2]
        simp only [Nat.zero_mul, Finset.range_zero, Finset.sum_empty, add_zero]
      | succ k ih =>
        have hmp_le : m * (b + l) ≤ s * (b + l) + b := by
          have h1 : m * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) hm
          omega
        have hkp_b : ∀ r ≤ b, S1 (k * (b + l) + r) (m * (b + l)) - S2 (k * (b + l) + r) (m * (b + l)) =
            S1 (k * (b + l)) (m * (b + l)) - S2 (k * (b + l)) (m * (b + l)) := by
          intro r hr
          induction r with
          | zero => simp
          | succ r ihr =>
            have hk1 : (k + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) hk
            have hk1_eq : (k + 1) * (b + l) = k * (b + l) + (b + l) := by ring
            have hkr : k * (b + l) + r < s * (b + l) + b := by omega
            have hm0 : (k * (b + l) + r) % (b + l) ≤ b := by
              have h1 : k * (b + l) + r = r + (b + l) * k := by ring
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
            have hm1 : (k * (b + l) + r + 1) % (b + l) ≤ b := by
              have h1 : k * (b + l) + r + 1 = (r + 1) + (b + l) * k := by ring
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
            rw [← Nat.add_assoc, hdiff_step_x (k * (b + l) + r) hkr (m * (b + l)) hmp_le hm0 hm1, ihr (by omega)]
        have h1 := hcol_diff k hk m hm
        have h2 := hkp_b b le_rfl
        have h3 := ih (by omega)
        linarith
    intro x hx hxm
    have hdiv_le : x / (b + l) ≤ s := by
      by_contra hgt
      have h1 : s + 1 ≤ x / (b + l) := by omega
      have h2 : (s + 1) * (b + l) ≤ (x / (b + l)) * (b + l) := Nat.mul_le_mul_right (b + l) h1
      have h3 : (x / (b + l)) * (b + l) ≤ x := Nat.div_mul_le_self x (b + l)
      have h4 : (s + 1) * (b + l) = s * (b + l) + b + l := by ring
      omega
    have hdecomp : x = (x / (b + l)) * (b + l) + (x % (b + l)) := by
      have := Nat.div_add_mod x (b + l)
      linarith
    have hmp_le : m * (b + l) ≤ s * (b + l) + b := by
      have h1 : m * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) hm
      omega
    have hstep_r : ∀ r ≤ x % (b + l),
        S1 ((x / (b + l)) * (b + l) + r) (m * (b + l)) - S2 ((x / (b + l)) * (b + l) + r) (m * (b + l)) =
        S1 ((x / (b + l)) * (b + l)) (m * (b + l)) - S2 ((x / (b + l)) * (b + l)) (m * (b + l)) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ihr =>
        have hxr : (x / (b + l)) * (b + l) + r < s * (b + l) + b := by omega
        have hm0 : ((x / (b + l)) * (b + l) + r) % (b + l) ≤ b := by
          have h1 : (x / (b + l)) * (b + l) + r = r + (b + l) * (x / (b + l)) := by ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
        have hm1 : ((x / (b + l)) * (b + l) + r + 1) % (b + l) ≤ b := by
          have h1 : (x / (b + l)) * (b + l) + r + 1 = (r + 1) + (b + l) * (x / (b + l)) := by ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [← Nat.add_assoc, hdiff_step_x ((x / (b + l)) * (b + l) + r) hxr (m * (b + l)) hmp_le hm0 hm1, ihr (by omega)]
    have h1 := hstep_r (x % (b + l)) le_rfl
    have h2 := hbase (x / (b + l)) hdiv_le
    rw [hdecomp]
    linarith
  have hdiff_zero : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b → y % (b + l) ≤ b → S1 x y = S2 x y := by
    intro x hx y hy hxm hym
    have hdiv_le : y / (b + l) ≤ s := by
      by_contra hgt
      have h1 : s + 1 ≤ y / (b + l) := by omega
      have h2 : (s + 1) * (b + l) ≤ (y / (b + l)) * (b + l) := Nat.mul_le_mul_right (b + l) h1
      have h3 : (y / (b + l)) * (b + l) ≤ y := Nat.div_mul_le_self y (b + l)
      have h4 : (s + 1) * (b + l) = s * (b + l) + b + l := by ring
      omega
    have hdecomp : y = (y / (b + l)) * (b + l) + (y % (b + l)) := by
      have := Nat.div_add_mod y (b + l)
      linarith
    have hstep_r : ∀ r ≤ y % (b + l),
        S1 x ((y / (b + l)) * (b + l) + r) - S2 x ((y / (b + l)) * (b + l) + r) =
        S1 x ((y / (b + l)) * (b + l)) - S2 x ((y / (b + l)) * (b + l)) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ihr =>
        have hyr : (y / (b + l)) * (b + l) + r < s * (b + l) + b := by omega
        have hm0 : ((y / (b + l)) * (b + l) + r) % (b + l) ≤ b := by
          have h1 : (y / (b + l)) * (b + l) + r = r + (b + l) * (y / (b + l)) := by ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
        have hm1 : ((y / (b + l)) * (b + l) + r + 1) % (b + l) ≤ b := by
          have h1 : (y / (b + l)) * (b + l) + r + 1 = (r + 1) + (b + l) * (y / (b + l)) := by ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [← Nat.add_assoc, hdiff_step_y x hx ((y / (b + l)) * (b + l) + r) hyr hm0 hm1, ihr (by omega)]
    have h1 := hstep_r (y % (b + l)) le_rfl
    have h2 := hdiff_zero_m (y / (b + l)) hdiv_le x hx hxm
    rw [hdecomp]
    linarith
  have hS_edge_x : ∀ x < s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b → (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      Sfn (x + 1) y - Sfn x y = dx x y := by
    intro x hx y hy hm1 hm2
    by_cases hyb : y % (b + l) ≤ b
    · dsimp only [Sfn]
      simp only [hyb, ↓reduceIte, S1]
      rw [Finset.sum_range_succ]
      ring
    · have hx0 : x % (b + l) ≤ b := hm1.resolve_right hyb
      have hx1 : (x + 1) % (b + l) ≤ b := hm2.resolve_right hyb
      dsimp only [Sfn]
      simp only [hyb, ↓reduceIte]
      have hsum := hstep_x_S2 x hx y hy hx0 hx1
      dsimp only [S2]
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_sub_distrib] at hsum
      linarith
  have hS_edge_y : ∀ x ≤ s * (b + l) + b, ∀ y < s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b → x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b →
      Sfn x (y + 1) - Sfn x y = dy x y := by
    intro x hx y hy hm1 hm2
    by_cases hy0 : y % (b + l) ≤ b <;> by_cases hy1 : (y + 1) % (b + l) ≤ b
    · dsimp only [Sfn]
      simp only [hy0, hy1, ↓reduceIte]
      have hsum := hstep_y_S1 x hx y hy hy0 hy1
      dsimp only [S1]
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_sub_distrib] at hsum
      linarith
    · have hxb : x % (b + l) ≤ b := hm2.resolve_right hy1
      dsimp only [Sfn]
      simp only [hy0, hy1, ↓reduceIte]
      rw [hdiff_zero x hx y (by omega) hxb hy0]
      dsimp only [S2]
      rw [Finset.sum_range_succ]
      ring
    · have hxb : x % (b + l) ≤ b := hm1.resolve_right hy0
      dsimp only [Sfn]
      simp only [hy0, hy1, ↓reduceIte]
      rw [hdiff_zero x hx (y + 1) (by omega) hxb hy1]
      dsimp only [S2]
      rw [Finset.sum_range_succ]
      ring
    · dsimp only [Sfn]
      simp only [hy0, hy1, ↓reduceIte, S2]
      rw [Finset.sum_range_succ]
      ring
  have hmod_step : ∀ (a c : Fin 3) (n : Nat) (Sa Sc v : Int),
      a ≠ c → (n + 2 * Sa + 1) % 3 = (a.val : Int) →
      Sc - Sa = dstep a c - 3 * v →
      ((n + 1 : Nat) + 2 * Sc + 1) % 3 = (c.val : Int) := by
    intro a c n Sa Sc v hne ha hdiff
    have heq : ((n + 1 : Nat) + 2 * Sc + 1 : Int) = (n + 2 * Sa + 1) + (1 + 2 * dstep a c) - 6 * v := by
      push_cast
      linarith
    rw [heq, one_add_two_mul_dstep a c]
    rcases fin3_cases a with ha' | ha' | ha' <;> rcases fin3_cases c with hc' | hc' | hc' <;>
      rw [ha'] at hne ha ⊢ <;> rw [hc'] at hne ⊢ <;>
      simp only [stepFn, Fin.val_zero, Fin.val_one, Fin.val_two] at * <;>
      norm_num at *
    all_goals omega
  have hS0_mod3 : (0 + 0 + 2 * S0 + 1 : Int) % 3 = ((f 0 0).val : Int) := by
    dsimp only [S0]
    rcases fin3_cases (f 0 0) with h | h | h <;> rw [h] <;> simp
  have hS1_0_mod3 : ∀ y ≤ s * (b + l) + b,
      ((y : Int) + 2 * S1 0 y + 1) % 3 = ((f 0 y).val : Int) := by
    intro y hy
    induction y with
    | zero =>
      dsimp only [S1]
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero]
      exact hS0_mod3
    | succ y ihy =>
      have h00 : (0 : Nat) % (b + l) ≤ b := by simp
      have hdiff : S1 0 (y + 1) - S1 0 y = dstep (f 0 y) (f 0 (y + 1)) - 3 * seamFn s b l w 0 y := by
        dsimp only [S1, dy]
        rw [Finset.sum_range_succ]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        ring
      have hne : f 0 y ≠ f 0 (y + 1) :=
        (hlegal 0 (by omega) y (by omega) (Or.inl h00)).2 (by omega) (Or.inl h00)
      exact hmod_step (f 0 y) (f 0 (y + 1)) y (S1 0 y) (S1 0 (y + 1)) (seamFn s b l w 0 y)
        hne (ihy (by omega)) hdiff
  have hS1_mod3 : ∀ y ≤ s * (b + l) + b, y % (b + l) ≤ b → ∀ x ≤ s * (b + l) + b,
      ((x : Int) + (y : Int) + 2 * S1 x y + 1) % 3 = ((f x y).val : Int) := by
    intro y hy hyb x hx
    induction x with
    | zero =>
      simpa using hS1_0_mod3 y hy
    | succ x ihx =>
      have hdiff : S1 (x + 1) y - S1 x y = dstep (f x y) (f (x + 1) y) - 3 * 0 := by
        dsimp only [S1, dx]
        rw [Finset.sum_range_succ]
        ring
      have hne : f x y ≠ f (x + 1) y :=
        (hlegal x (by omega) y hy (Or.inr hyb)).1 (by omega) (Or.inr hyb)
      have hm := hmod_step (f x y) (f (x + 1) y) (x + y) (S1 x y) (S1 (x + 1) y) 0
        hne (by simpa [Nat.cast_add] using ihx (by omega)) hdiff
      have hcast : ((x + 1 : Nat) : Int) + (y : Int) = ((x + y + 1 : Nat) : Int) := by push_cast; ring
      rw [hcast]
      exact hm
  have hS2_0_mod3 : ∀ x ≤ s * (b + l) + b,
      ((x : Int) + 2 * S2 x 0 + 1) % 3 = ((f x 0).val : Int) := by
    intro x hx
    induction x with
    | zero =>
      dsimp only [S2]
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero]
      exact hS0_mod3
    | succ x ihx =>
      have h00 : (0 : Nat) % (b + l) ≤ b := by simp
      have hdiff : S2 (x + 1) 0 - S2 x 0 = dstep (f x 0) (f (x + 1) 0) - 3 * 0 := by
        dsimp only [S2, dx]
        rw [Finset.sum_range_succ]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        ring
      have hne : f x 0 ≠ f (x + 1) 0 :=
        (hlegal x (by omega) 0 (by omega) (Or.inr h00)).1 (by omega) (Or.inr h00)
      exact hmod_step (f x 0) (f (x + 1) 0) x (S2 x 0) (S2 (x + 1) 0) 0
        hne (ihx (by omega)) hdiff
  have hS2_mod3 : ∀ x ≤ s * (b + l) + b, x % (b + l) ≤ b → ∀ y ≤ s * (b + l) + b,
      ((x : Int) + (y : Int) + 2 * S2 x y + 1) % 3 = ((f x y).val : Int) := by
    intro x hx hxb y hy
    induction y with
    | zero =>
      simpa using hS2_0_mod3 x hx
    | succ y ihy =>
      have hdiff : S2 x (y + 1) - S2 x y = dstep (f x y) (f x (y + 1)) - 3 * seamFn s b l w x y := by
        dsimp only [S2, dy]
        rw [Finset.sum_range_succ]
        ring
      have hne : f x y ≠ f x (y + 1) :=
        (hlegal x hx y (by omega) (Or.inl hxb)).2 (by omega) (Or.inl hxb)
      have hm := hmod_step (f x y) (f x (y + 1)) (x + y) (S2 x y) (S2 x (y + 1)) (seamFn s b l w x y)
        hne (by simpa [Nat.cast_add] using ihy (by omega)) hdiff
      have hcast : (x : Int) + ((y + 1 : Nat) : Int) = ((x + y + 1 : Nat) : Int) := by push_cast; ring
      rw [hcast]
      exact hm
  have hS_mod3 : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
      x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
      ((x : Int) + (y : Int) + 2 * Sfn x y + 1) % 3 = ((f x y).val : Int) := by
    intro x hx y hy hm
    by_cases hyb : y % (b + l) ≤ b
    · dsimp only [Sfn]; simp only [hyb, ↓reduceIte]
      exact hS1_mod3 y hy hyb x hx
    · have hxb := hm.resolve_right hyb
      dsimp only [Sfn]; simp only [hyb, ↓reduceIte]
      exact hS2_mod3 x hx hxb y hy
  let z : Nat → Nat → Fin 3 → ℚ := fun x y r => (zOfS (Sfn x y) r : ℚ)
  refine ⟨z, ?_⟩
  intro x hx y hy hm
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hj := jumpZ_zOfS (Sfn x y) r
    have hmod := hS_mod3 x hx y hy hm
    refine ⟨?_, ?_⟩
    · dsimp only [z]
      have hj1 := hj.1
      dsimp only [jumpZ] at hj1
      by_cases hr : r = 2
      · subst hr; simp only [↓reduceIte] at hj1 ⊢; exact_mod_cast hj1
      · simp only [hr, ↓reduceIte] at hj1 ⊢; exact_mod_cast hj1
    · dsimp only [z]
      by_cases hA : A x y (Fin.ofNat 3 (x + y + 2 * r.val)) = true
      · simp only [hA, ↓reduceIte]
        have hj2 := hj.2.2
        dsimp only [jumpZ] at hj2
        by_cases hr : r = 2
        · subst hr; simp only [↓reduceIte] at hj2 ⊢; exact_mod_cast hj2
        · simp only [hr, ↓reduceIte] at hj2 ⊢; exact_mod_cast hj2
      · simp only [hA, Bool.false_eq_true, ↓reduceIte]
        have hneq_col : Fin.ofNat 3 (x + y + 2 * r.val) ≠ f x y := by
          intro heq
          apply hA
          rw [heq]
          exact hallow x hx y hy hm
        have hj_not1 : jumpZ (zOfS (Sfn x y)) r ≠ 1 := by
          intro h1
          have hmod0 := hj.2.1.mp h1
          have heq_id : ((x + y + 2 * r.val : Nat) : Int) =
              ((x : Int) + (y : Int) + 2 * Sfn x y + 1) + (Sfn x y + 2 * (r.val : Int) + 2) - 3 * (Sfn x y + 1) := by
            push_cast; ring
          have hcol_int : ((x + y + 2 * r.val : Nat) : Int) % 3 = ((f x y).val : Int) := by
            rw [heq_id]
            omega
          apply hneq_col
          ext
          simp only [Fin.val_ofNat]
          omega
        have hj0 : jumpZ (zOfS (Sfn x y)) r = 0 := by
          have := hj.1
          have := hj.2.2
          omega
        dsimp only [jumpZ] at hj0
        by_cases hr : r = 2
        · subst hr; simp only [↓reduceIte] at hj0 ⊢; exact_mod_cast le_of_eq hj0
        · simp only [hr, ↓reduceIte] at hj0 ⊢; exact_mod_cast le_of_eq hj0
  · intro hxlt hm' r
    have hdiff := hS_edge_x x hxlt y hy hm hm'
    have hdstep : Sfn (x + 1) y - Sfn x y + 3 * 0 = 0 ∨ Sfn (x + 1) y - Sfn x y + 3 * 0 = -1 := by
      dsimp only [dx, dstep] at hdiff
      split_ifs at hdiff <;> omega
    have he := edgeZ_zOfS (Sfn x y) (Sfn (x + 1) y) 0 hdstep r
    dsimp only [z]
    refine ⟨?_, ?_⟩
    · exact_mod_cast he.1
    · by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte] at he ⊢; exact_mod_cast he.2
      · simp only [hr, ↓reduceIte] at he ⊢; exact_mod_cast he.2
  · intro hylt hm' r
    have hdiff := hS_edge_y x hx y hylt hm hm'
    have hdstep : Sfn x (y + 1) - Sfn x y + 3 * seamFn s b l w x y = 0 ∨
        Sfn x (y + 1) - Sfn x y + 3 * seamFn s b l w x y = -1 := by
      dsimp only [dy, dstep] at hdiff
      split_ifs at hdiff <;> omega
    have he := edgeZ_zOfS (Sfn x y) (Sfn x (y + 1)) (seamFn s b l w x y) hdstep r
    dsimp only [z]
    refine ⟨?_, ?_⟩
    · exact_mod_cast he.1
    · by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte] at he ⊢; exact_mod_cast he.2
      · simp only [hr, ↓reduceIte] at he ⊢; exact_mod_cast he.2

lemma stepFn_eq_ite (a c : Fin 3) (d : Decidable ((a.val + 1) % 3 = c.val)) :
    stepFn a c = @ite Int ((a.val + 1) % 3 = c.val) d 1 (-1) :=
  ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma seamFn_eq_sum (s b l : Nat) (w : Fin s × Fin s → Int) (x y : Nat)
    (d : ∀ q : Fin s × Fin s, Decidable (q.1.val * (b + l) + b + l ≤ x ∧ y = q.2.val * (b + l) + b)) :
    seamFn s b l w x y =
      ∑ q : Fin s × Fin s, @ite Int (q.1.val * (b + l) + b + l ≤ x ∧ y = q.2.val * (b + l) + b) (d q) (w q) 0 := by
  refine Finset.sum_congr rfl ?_
  intro q _
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end PEqualNP.Outside.L_lib_2186

theorem PEqualNP.Outside.L_lib_2186 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
    let p := b+l
    let D := s*p+b
    let F := Fin s × Fin s
    let C := Nat → Nat → Fin 3
    let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
    let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
    let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : Int) else -1
    let hx := fun (f : C) x y => step (f x y) (f (x+1) y)
    let vy := fun (f : C) x y => step (f x y) (f x (y+1))
    let wound := fun (f : C) (q : F) =>
      let x := q.1.val*p+b
      let y := q.2.val*p+b
      ∑ i ∈ Finset.range l,
        (hx f (x+i) y + vy f (x+l) (y+i) - hx f (x+i) (y+l) - vy f x (y+i))
    let fits := fun (A : Nat → Nat → Fin 3 → Bool) (w : F → Int) =>
      ∃ f : C, legal f ∧ (∀ x ≤ D, ∀ y ≤ D, mesh x y → A x y (f x y) = true) ∧
        ∀ q, wound f q = 6*w q
    ∀ (A : Nat → Nat → Fin 3 → Bool) (w : F → Int),
      let seam := fun (x y : Nat) => ∑ q : F,
        if q.1.val*p+b+l ≤ x ∧ y = q.2.val*p+b then w q else 0
      let edge := fun (a c : Fin 3 → ℚ) (v : Int) => ∀ r : Fin 3,
        c r - a r ≤ -(v : ℚ) ∧
        a r - c (r-1) ≤ (v : ℚ) + (if r = 0 then 1 else 0)
      fits A w ↔ ∃ z : Nat → Nat → Fin 3 → ℚ, ∀ x ≤ D, ∀ y ≤ D, mesh x y →
        (∀ r : Fin 3,
          let jump := z x y r - z x y (r+1) + (if r = 2 then 1 else 0)
          let color := Fin.ofNat 3 (x+y+2*r.val)
          0 ≤ jump ∧ jump ≤ (if A x y color then 1 else 0)) ∧
        (x < D → mesh (x+1) y → edge (z x y) (z (x+1) y) 0) ∧
        (y < D → mesh x (y+1) → edge (z x y) (z x (y+1)) (seam x y))
  ) := by
  intro s b l hs hb hl
  dsimp only
  intro A w
  constructor
  · rintro ⟨f, hlegal, hallow, hwound⟩
    have hwound' : ∀ q : Fin s × Fin s,
        ∑ i ∈ Finset.range l,
          (PEqualNP.Outside.L_lib_2186.stepFn (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b))
             (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b)) +
           PEqualNP.Outside.L_lib_2186.stepFn (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i))
             (f (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i + 1)) -
           PEqualNP.Outside.L_lib_2186.stepFn (f (q.1.val * (b + l) + b + i) (q.2.val * (b + l) + b + l))
             (f (q.1.val * (b + l) + b + i + 1) (q.2.val * (b + l) + b + l)) -
           PEqualNP.Outside.L_lib_2186.stepFn (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i))
             (f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i + 1))) = 6 * w q := by
      intro q
      rw [← hwound q]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [PEqualNP.Outside.L_lib_2186.stepFn_eq_ite _ _ (Classical.propDecidable _)]
    rcases PEqualNP.Outside.L_lib_2186.forward_dir s b l hs hb hl A w f hlegal hallow hwound' with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    intro x hx y hy hm
    have hzx := hz x hx y hy hm
    refine ⟨?_, ?_, ?_⟩
    · intro r
      have hzr := hzx.1 r
      refine ⟨?_, ?_⟩
      · convert hzr.1
      · convert hzr.2
    · intro hxlt hm' r
      have hze := hzx.2.1 hxlt hm' r
      refine ⟨hze.1, ?_⟩
      by_cases hr : r = 0 <;>
        simp only [hr, ↓reduceIte, Int.cast_zero, zero_add] at hze ⊢ <;>
        exact hze.2
    · intro hylt hm' r
      have hze := hzx.2.2 hylt hm' r
      have hseam := PEqualNP.Outside.L_lib_2186.seamFn_eq_sum s b l w x y (fun q => Classical.propDecidable _)
      rw [← hseam]
      refine ⟨hze.1, ?_⟩
      convert hze.2
  · rintro ⟨z, hz⟩
    have hz' : ∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
        x % (b + l) ≤ b ∨ y % (b + l) ≤ b →
        (∀ r : Fin 3,
          0 ≤ z x y r - z x y (r + 1) + (if r = 2 then 1 else 0) ∧
          z x y r - z x y (r + 1) + (if r = 2 then 1 else 0) ≤
            (if A x y (Fin.ofNat 3 (x + y + 2 * r.val)) then 1 else 0)) ∧
        (x < s * (b + l) + b → (x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b →
          ∀ r : Fin 3, z (x + 1) y r - z x y r ≤ 0 ∧
            z x y r - z (x + 1) y (r - 1) ≤ (if r = 0 then 1 else 0)) ∧
        (y < s * (b + l) + b → x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b →
          ∀ r : Fin 3, z x (y + 1) r - z x y r ≤ -(PEqualNP.Outside.L_lib_2186.seamFn s b l w x y : ℚ) ∧
            z x y r - z x (y + 1) (r - 1) ≤
              (PEqualNP.Outside.L_lib_2186.seamFn s b l w x y : ℚ) + (if r = 0 then 1 else 0)) := by
      intro x hx y hy hm
      have hzx := hz x hx y hy hm
      refine ⟨?_, ?_, ?_⟩
      · intro r
        have hzr := hzx.1 r
        refine ⟨?_, ?_⟩
        · convert hzr.1
        · convert hzr.2
      · intro hxlt hm' r
        have hze := hzx.2.1 hxlt hm' r
        refine ⟨hze.1, ?_⟩
        by_cases hr : r = 0 <;>
          simp only [hr, ↓reduceIte, Int.cast_zero, zero_add] at hze ⊢ <;>
          exact hze.2
      · intro hylt hm' r
        have hze := hzx.2.2 hylt hm' r
        have hseam := PEqualNP.Outside.L_lib_2186.seamFn_eq_sum s b l w x y (fun q => Classical.propDecidable _)
        rw [hseam]
        refine ⟨hze.1, ?_⟩
        convert hze.2
    rcases PEqualNP.Outside.L_lib_2186.backward_dir s b l hs hb hl A w z hz' with
      ⟨f, hlegal, hallow, hwound⟩
    refine ⟨f, hlegal, hallow, ?_⟩
    intro q
    rw [← hwound q]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [PEqualNP.Outside.L_lib_2186.stepFn_eq_ite _ _ (Classical.propDecidable _)]

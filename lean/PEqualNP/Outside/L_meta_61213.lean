import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61213_aux

open scoped BigOperators

section RootOfUnity

lemma zmod3_cases (u : ZMod 3) : u = 0 ∨ u = 1 ∨ u = 2 := by revert u; decide

noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma ω_sq : ω ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [sq]
  apply Complex.ext
  · simp [ω]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [ω]
    ring

lemma ω_cube : ω ^ 3 = 1 := by
  rw [pow_succ, ω_sq]
  apply Complex.ext
  · simp [ω]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [ω]
    ring

lemma one_add_ω_add_ω_sq : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_sq]
  apply Complex.ext
  · simp [ω]; ring
  · simp [ω]

lemma star_ω : starRingEnd ℂ ω = ω ^ 2 := by
  rw [ω_sq]
  apply Complex.ext
  · simp [ω]
  · simp [ω]

lemma norm_ω : ‖ω‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [ω]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith
  rw [h1, Real.sqrt_one]

noncomputable def χ (u : ZMod 3) : ℂ := ω ^ u.val

lemma χ_0 : χ 0 = 1 := by
  have h : (0 : ZMod 3).val = 0 := by decide
  simp [χ, h]

lemma χ_1 : χ 1 = ω := by
  have h : (1 : ZMod 3).val = 1 := by decide
  simp [χ, h]

lemma χ_2 : χ 2 = ω ^ 2 := by
  have h : (2 : ZMod 3).val = 2 := by decide
  simp [χ, h]

lemma χ_add (u v : ZMod 3) : χ (u + v) = χ u * χ v := by
  rcases zmod3_cases u with rfl | rfl | rfl <;> rcases zmod3_cases v with rfl | rfl | rfl
  · simp [χ_0]
  · simp [χ_0, χ_1]
  · simp [χ_0, χ_2]
  · simp [χ_0, χ_1]
  · rw [show (1 : ZMod 3) + 1 = 2 by decide, χ_1, χ_2]; ring
  · rw [show (1 : ZMod 3) + 2 = 0 by decide, χ_0, χ_1, χ_2]
    calc (1 : ℂ) = ω ^ 3 := ω_cube.symm
      _ = ω * ω ^ 2 := by ring
  · simp [χ_0, χ_2]
  · rw [show (2 : ZMod 3) + 1 = 0 by decide, χ_0, χ_1, χ_2]
    calc (1 : ℂ) = ω ^ 3 := ω_cube.symm
      _ = ω ^ 2 * ω := by ring
  · rw [show (2 : ZMod 3) + 2 = 1 by decide, χ_1, χ_2]
    calc ω = ω * 1 := (mul_one ω).symm
      _ = ω * ω ^ 3 := by rw [ω_cube]
      _ = ω ^ 2 * ω ^ 2 := by ring

lemma χ_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [χ_0]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, χ_add, ih]

lemma χ_neg (u : ZMod 3) : χ (-u) = starRingEnd ℂ (χ u) := by
  rcases zmod3_cases u with rfl | rfl | rfl
  · rw [show -(0 : ZMod 3) = 0 by decide, χ_0, map_one]
  · rw [show -(1 : ZMod 3) = 2 by decide, χ_1, χ_2, star_ω]
  · rw [show -(2 : ZMod 3) = 1 by decide, χ_1, χ_2, map_pow, star_ω]
    calc ω = ω * 1 := (mul_one ω).symm
      _ = ω * ω ^ 3 := by rw [ω_cube]
      _ = (ω ^ 2) ^ 2 := by ring

lemma χ_sub (u v : ZMod 3) : χ (u - v) = χ u * starRingEnd ℂ (χ v) := by
  rw [sub_eq_add_neg, χ_add, χ_neg]

lemma norm_χ (u : ZMod 3) : ‖χ u‖ = 1 := by
  simp [χ, norm_ω]

lemma χ_ne_one {u : ZMod 3} (hu : u ≠ 0) : χ u ≠ 1 := by
  rcases zmod3_cases u with rfl | rfl | rfl
  · exact absurd rfl hu
  · intro h
    rw [χ_1] at h
    have him := congr_arg Complex.im h
    simp [ω] at him
  · intro h
    rw [χ_2, ω_sq] at h
    have him := congr_arg Complex.im h
    simp at him

lemma univ_zmod3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide

lemma sum_zmod3 (f : ZMod 3 → ℂ) : ∑ u : ZMod 3, f u = f 0 + f 1 + f 2 := by
  rw [univ_zmod3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sum_zmod3_real (f : ZMod 3 → ℝ) : ∑ u : ZMod 3, f u = f 0 + f 1 + f 2 := by
  rw [univ_zmod3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sum_χ_mul (a : ZMod 3) : ∑ u : ZMod 3, χ (a * u) = if a = 0 then 3 else 0 := by
  rw [sum_zmod3]
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp [χ_0]; ring
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, one_mul, mul_zero, χ_0, χ_1, χ_2, one_add_ω_add_ω_sq]
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    simp only [h20, ↓reduceIte, mul_zero, mul_one, h22, χ_0, χ_1, χ_2]
    linear_combination one_add_ω_add_ω_sq

noncomputable def indCoeff (t : ZMod 3) : ℂ :=
  if t = 0 then (2 : ℂ) / 3 else -(1 : ℂ) / 3

lemma indCoeff_0 : indCoeff 0 = 2 / 3 := by simp [indCoeff]
lemma indCoeff_1 : indCoeff 1 = -(1 : ℂ) / 3 := by
  have h : (1 : ZMod 3) ≠ 0 := by decide
  simp [indCoeff, h]
lemma indCoeff_2 : indCoeff 2 = -(1 : ℂ) / 3 := by
  have h : (2 : ZMod 3) ≠ 0 := by decide
  simp [indCoeff, h]

lemma ind_ne_zero (u : ZMod 3) :
    (if u ≠ 0 then (1 : ℂ) else 0) = ∑ t : ZMod 3, indCoeff t * χ (t * u) := by
  rw [sum_zmod3, indCoeff_0, indCoeff_1, indCoeff_2]
  rcases zmod3_cases u with rfl | rfl | rfl
  · simp [χ_0]; ring
  · have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [ne_eq, h10, not_false_eq_true, ↓reduceIte, mul_one, χ_0, χ_1, χ_2]
    linear_combination (1 / 3 : ℂ) * one_add_ω_add_ω_sq
  · have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h22 : (2 : ZMod 3) * 2 = 1 := by decide
    simp only [ne_eq, h20, not_false_eq_true, ↓reduceIte, zero_mul, one_mul, h22, χ_0, χ_1, χ_2]
    linear_combination (1 / 3 : ℂ) * one_add_ω_add_ω_sq

lemma sum_norm_indCoeff : ∑ t : ZMod 3, ‖indCoeff t‖ = 4 / 3 := by
  rw [sum_zmod3_real, indCoeff_0, indCoeff_1, indCoeff_2]
  norm_num

noncomputable def qCoeff (β γ : ZMod 3) : ℂ :=
  (3 : ℂ)⁻¹ * ∑ u : ZMod 3, χ (β * u ^ 2 - γ * u)

lemma χ_sq_expand (β u : ZMod 3) :
    χ (β * u ^ 2) = ∑ γ : ZMod 3, qCoeff β γ * χ (γ * u) := by
  simp only [qCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrew : ∀ v : ZMod 3,
      ∑ γ : ZMod 3, (3 : ℂ)⁻¹ * χ (β * v ^ 2 - γ * v) * χ (γ * u) =
      (3 : ℂ)⁻¹ * χ (β * v ^ 2) * ∑ γ : ZMod 3, χ (γ * (u - v)) := by
    intro v
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    have hexp : β * v ^ 2 - γ * v + γ * u = β * v ^ 2 + γ * (u - v) := by ring
    calc
      (3 : ℂ)⁻¹ * χ (β * v ^ 2 - γ * v) * χ (γ * u)
          = (3 : ℂ)⁻¹ * (χ (β * v ^ 2 - γ * v) * χ (γ * u)) := by ring
      _ = (3 : ℂ)⁻¹ * χ (β * v ^ 2 - γ * v + γ * u) := by rw [← χ_add]
      _ = (3 : ℂ)⁻¹ * χ (β * v ^ 2 + γ * (u - v)) := by rw [hexp]
      _ = (3 : ℂ)⁻¹ * (χ (β * v ^ 2) * χ (γ * (u - v))) := by rw [χ_add]
      _ = (3 : ℂ)⁻¹ * χ (β * v ^ 2) * χ (γ * (u - v)) := by ring
  have hrew2 : ∀ v : ZMod 3,
      ∑ γ : ZMod 3, (3 : ℂ)⁻¹ * χ (β * v ^ 2 - γ * v) * χ (γ * u) =
      if v = u then χ (β * v ^ 2) else 0 := by
    intro v
    rw [hrew v]
    have hcomm : ∑ γ : ZMod 3, χ (γ * (u - v)) = ∑ γ : ZMod 3, χ ((u - v) * γ) := by
      apply Finset.sum_congr rfl; intro γ _; ring_nf
    rw [hcomm, sum_χ_mul]
    by_cases hvu : v = u
    · subst hvu
      simp only [sub_self, ↓reduceIte]
      ring
    · have huv : u - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvu)
      simp [hvu, huv]
  calc
    χ (β * u ^ 2) = ∑ v : ZMod 3, if v = u then χ (β * v ^ 2) else 0 := by simp
    _ = ∑ v : ZMod 3, ∑ γ : ZMod 3, (3 : ℂ)⁻¹ * χ (β * v ^ 2 - γ * v) * χ (γ * u) := by
          apply Finset.sum_congr rfl; intro v _; exact (hrew2 v).symm

lemma normSq_one_add_two_ω : Complex.normSq (1 + ω + ω) = 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [Complex.normSq_apply, ω]
  nlinarith

lemma normSq_two_add_ω_sq : Complex.normSq (1 + 1 + ω ^ 2) = 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [Complex.normSq_apply, ω_sq]
  nlinarith

lemma normSq_one_add_two_ω_sq : Complex.normSq (1 + ω ^ 2 + ω ^ 2) = 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [Complex.normSq_apply, ω_sq]
  nlinarith

lemma normSq_two_add_ω : Complex.normSq (1 + 1 + ω) = 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [Complex.normSq_apply, ω]
  nlinarith

lemma normSq_qCoeff_sum {β : ZMod 3} (hβ : β ≠ 0) (γ : ZMod 3) :
    Complex.normSq (∑ u : ZMod 3, χ (β * u ^ 2 - γ * u)) = 3 := by
  rw [sum_zmod3]
  rcases zmod3_cases β with rfl | rfl | rfl
  · exact absurd rfl hβ
  · rcases zmod3_cases γ with rfl | rfl | rfl
    · rw [show (1 : ZMod 3) * 0 ^ 2 - 0 * 0 = 0 by decide,
          show (1 : ZMod 3) * 1 ^ 2 - 0 * 1 = 1 by decide,
          show (1 : ZMod 3) * 2 ^ 2 - 0 * 2 = 1 by decide,
          χ_0, χ_1]
      exact normSq_one_add_two_ω
    · rw [show (1 : ZMod 3) * 0 ^ 2 - 1 * 0 = 0 by decide,
          show (1 : ZMod 3) * 1 ^ 2 - 1 * 1 = 0 by decide,
          show (1 : ZMod 3) * 2 ^ 2 - 1 * 2 = 2 by decide,
          χ_0, χ_2]
      exact normSq_two_add_ω_sq
    · rw [show (1 : ZMod 3) * 0 ^ 2 - 2 * 0 = 0 by decide,
          show (1 : ZMod 3) * 1 ^ 2 - 2 * 1 = 2 by decide,
          show (1 : ZMod 3) * 2 ^ 2 - 2 * 2 = 0 by decide,
          χ_0, χ_2, show (1 : ℂ) + ω ^ 2 + 1 = 1 + 1 + ω ^ 2 by ring]
      exact normSq_two_add_ω_sq
  · rcases zmod3_cases γ with rfl | rfl | rfl
    · rw [show (2 : ZMod 3) * 0 ^ 2 - 0 * 0 = 0 by decide,
          show (2 : ZMod 3) * 1 ^ 2 - 0 * 1 = 2 by decide,
          show (2 : ZMod 3) * 2 ^ 2 - 0 * 2 = 2 by decide,
          χ_0, χ_2]
      exact normSq_one_add_two_ω_sq
    · rw [show (2 : ZMod 3) * 0 ^ 2 - 1 * 0 = 0 by decide,
          show (2 : ZMod 3) * 1 ^ 2 - 1 * 1 = 1 by decide,
          show (2 : ZMod 3) * 2 ^ 2 - 1 * 2 = 0 by decide,
          χ_0, χ_1, show (1 : ℂ) + ω + 1 = 1 + 1 + ω by ring]
      exact normSq_two_add_ω
    · rw [show (2 : ZMod 3) * 0 ^ 2 - 2 * 0 = 0 by decide,
          show (2 : ZMod 3) * 1 ^ 2 - 2 * 1 = 0 by decide,
          show (2 : ZMod 3) * 2 ^ 2 - 2 * 2 = 1 by decide,
          χ_0, χ_1]
      exact normSq_two_add_ω

lemma norm_qCoeff {β : ZMod 3} (hβ : β ≠ 0) (γ : ZMod 3) :
    ‖qCoeff β γ‖ = (Real.sqrt 3)⁻¹ := by
  unfold qCoeff
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  have hns : ‖∑ u : ZMod 3, χ (β * u ^ 2 - γ * u)‖ = Real.sqrt 3 := by
    rw [Complex.norm_def, normSq_qCoeff_sum hβ γ]
  rw [hns]
  have hpos : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

lemma sum_norm_qCoeff {β : ZMod 3} (hβ : β ≠ 0) :
    ∑ γ : ZMod 3, ‖qCoeff β γ‖ = Real.sqrt 3 := by
  rw [sum_zmod3_real]
  simp only [norm_qCoeff hβ]
  have hpos : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

end RootOfUnity

section Helpers

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

lemma four_pow_sq (c : ℕ) : ((4 : ℝ) ^ c) ^ 2 = (16 : ℝ) ^ c := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

end Helpers

section UniformLowerBound

def red3 (k : ℕ) : Fin 3 :=
  if k = 0 then 0 else if k % 2 = 1 then 1 else 2

lemma red3_val_le (k : ℕ) : (red3 k).val ≤ k := by
  unfold red3
  split_ifs with h0 h1
  · simp
  · omega
  · omega

lemma zmod3_pow_red3 (u : ZMod 3) : ∀ k : ℕ, u ^ k = u ^ (red3 k).val := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      match k with
      | 0 => simp [red3]
      | 1 => simp [red3]
      | 2 => simp [red3]
      | k + 3 =>
          have h3 : u ^ 3 = u := by rcases zmod3_cases u with rfl | rfl | rfl <;> decide
          have hstep : u ^ (k + 3) = u ^ (k + 1) := by
            calc
              u ^ (k + 3) = u ^ k * u ^ 3 := by rw [pow_add]
              _ = u ^ k * u := by rw [h3]
              _ = u ^ (k + 1) := by rw [pow_succ]
          have hred : red3 (k + 3) = red3 (k + 1) := by
            unfold red3
            have hmod : (k + 3) % 2 = (k + 1) % 2 := by omega
            simp [hmod]
          rw [hstep, hred]
          exact ih (k + 1) (by omega)

def addExp {n : ℕ} (α β : Fin n → Fin 3) (i : Fin n) : Fin 3 :=
  red3 ((α i).val + (β i).val)

lemma addExp_sum_le {n : ℕ} (α β : Fin n → Fin 3) :
    ∑ i : Fin n, (addExp α β i).val ≤ (∑ i : Fin n, (α i).val) + ∑ i : Fin n, (β i).val := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact red3_val_le _

lemma prod_pow_mul_prod_pow {n : ℕ} (α β : Fin n → Fin 3) (x : Fin n → ZMod 3) :
    (∏ i : Fin n, (x i) ^ (α i).val) * (∏ i : Fin n, (x i) ^ (β i).val) =
    ∏ i : Fin n, (x i) ^ (addExp α β i).val := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add, zmod3_pow_red3]
  rfl

def evalPoly {n : ℕ} (C : (Fin n → Fin 3) → ZMod 3) (x : Fin n → ZMod 3) : ZMod 3 :=
  ∑ α : Fin n → Fin 3, C α * ∏ i : Fin n, (x i) ^ (α i).val

def DegLe {n : ℕ} (d : ℕ) (C : (Fin n → Fin 3) → ZMod 3) : Prop :=
  ∀ α, C α ≠ 0 → (∑ i : Fin n, (α i).val) ≤ d

def HasDegLe {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 3) → ZMod 3) : Prop :=
  ∃ C, DegLe d C ∧ ∀ x, f x = evalPoly C x

lemma hasDegLe_mono {n d1 d2 : ℕ} (hd : d1 ≤ d2) {f : (Fin n → ZMod 3) → ZMod 3}
    (hf : HasDegLe d1 f) : HasDegLe d2 f := by
  rcases hf with ⟨C, hC, hfeq⟩
  exact ⟨C, fun α hα => le_trans (hC α hα) hd, hfeq⟩

lemma hasDegLe_const {n : ℕ} (a : ZMod 3) : HasDegLe 0 (fun (_ : Fin n → ZMod 3) => a) := by
  classical
  refine ⟨fun α => if α = 0 then a else 0, ?_, ?_⟩
  · intro α hα
    have h0 : α = 0 := by by_contra h; simp [h] at hα
    subst h0
    simp
  · intro x
    simp [evalPoly]

lemma hasDegLe_coord {n : ℕ} (i0 : Fin n) :
    HasDegLe 1 (fun (x : Fin n → ZMod 3) => x i0) := by
  classical
  let α0 : Fin n → Fin 3 := fun i => if i = i0 then 1 else 0
  refine ⟨fun α => if α = α0 then 1 else 0, ?_, ?_⟩
  · intro α hα
    have h0 : α = α0 := by by_contra h; simp [h] at hα
    subst h0
    have hsum : ∑ i : Fin n, (α0 i).val = 1 := by
      rw [Finset.sum_eq_single i0]
      · simp [α0]
      · intro j _ hj; simp [α0, hj]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    omega
  · intro x
    simp only [evalPoly, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.prod_eq_single i0]
    · simp [α0]
    · intro j _ hj; simp [α0, hj]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem

lemma hasDegLe_coord_sq {n : ℕ} (i0 : Fin n) :
    HasDegLe 2 (fun (x : Fin n → ZMod 3) => (x i0) ^ 2) := by
  classical
  let α0 : Fin n → Fin 3 := fun i => if i = i0 then 2 else 0
  refine ⟨fun α => if α = α0 then 1 else 0, ?_, ?_⟩
  · intro α hα
    have h0 : α = α0 := by by_contra h; simp [h] at hα
    subst h0
    have hsum : ∑ i : Fin n, (α0 i).val = 2 := by
      rw [Finset.sum_eq_single i0]
      · simp [α0]
      · intro j _ hj; simp [α0, hj]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    omega
  · intro x
    simp only [evalPoly, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.prod_eq_single i0]
    · simp [α0]
    · intro j _ hj; simp [α0, hj]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem

lemma hasDegLe_add {n d : ℕ} {f g : (Fin n → ZMod 3) → ZMod 3}
    (hf : HasDegLe d f) (hg : HasDegLe d g) : HasDegLe d (fun x => f x + g x) := by
  rcases hf with ⟨C1, hC1, hf1⟩
  rcases hg with ⟨C2, hC2, hg2⟩
  refine ⟨fun α => C1 α + C2 α, ?_, ?_⟩
  · intro α hα
    by_cases h1 : C1 α = 0
    · simp [h1] at hα
      exact hC2 α hα
    · exact hC1 α h1
  · intro x
    simp only [hf1, hg2, evalPoly, add_mul, Finset.sum_add_distrib]

lemma hasDegLe_mul {n d1 d2 : ℕ} {f g : (Fin n → ZMod 3) → ZMod 3}
    (hf : HasDegLe d1 f) (hg : HasDegLe d2 g) : HasDegLe (d1 + d2) (fun x => f x * g x) := by
  classical
  rcases hf with ⟨C1, hC1, hf1⟩
  rcases hg with ⟨C2, hC2, hg2⟩
  let C : (Fin n → Fin 3) → ZMod 3 := fun γ =>
    ∑ α : Fin n → Fin 3, ∑ β : Fin n → Fin 3, if addExp α β = γ then C1 α * C2 β else 0
  refine ⟨C, ?_, ?_⟩
  · intro γ hγ
    have hex : ∃ α β, addExp α β = γ ∧ C1 α * C2 β ≠ 0 := by
      by_contra h
      push Not at h
      apply hγ
      dsimp only [C]
      apply Finset.sum_eq_zero
      intro α _
      apply Finset.sum_eq_zero
      intro β _
      split_ifs with heq
      · exact h α β heq
      · rfl
    rcases hex with ⟨α, β, rfl, hne⟩
    have h1 : C1 α ≠ 0 := left_ne_zero_of_mul hne
    have h2 : C2 β ≠ 0 := right_ne_zero_of_mul hne
    exact le_trans (addExp_sum_le α β) (Nat.add_le_add (hC1 α h1) (hC2 β h2))
  · intro x
    dsimp only
    rw [hf1 x, hg2 x]
    unfold evalPoly
    rw [Finset.sum_mul_sum]
    calc
      ∑ α, ∑ β, C1 α * (∏ i, x i ^ (α i).val) * (C2 β * ∏ i, x i ^ (β i).val)
          = ∑ α, ∑ β, (C1 α * C2 β) * ∏ i, x i ^ (addExp α β i).val := by
              apply Finset.sum_congr rfl; intro α _
              apply Finset.sum_congr rfl; intro β _
              rw [← prod_pow_mul_prod_pow]
              ring
      _ = ∑ α, ∑ β, ∑ γ, if addExp α β = γ then (C1 α * C2 β) * ∏ i, x i ^ (γ i).val else 0 := by
              apply Finset.sum_congr rfl; intro α _
              apply Finset.sum_congr rfl; intro β _
              simp
      _ = ∑ α, ∑ γ, ∑ β, if addExp α β = γ then (C1 α * C2 β) * ∏ i, x i ^ (γ i).val else 0 := by
              apply Finset.sum_congr rfl; intro α _
              rw [Finset.sum_comm]
      _ = ∑ γ, ∑ α, ∑ β, if addExp α β = γ then (C1 α * C2 β) * ∏ i, x i ^ (γ i).val else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ γ, (∑ α, ∑ β, if addExp α β = γ then C1 α * C2 β else 0) * ∏ i, x i ^ (γ i).val := by
              apply Finset.sum_congr rfl; intro γ _
              simp only [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro α _
              apply Finset.sum_congr rfl; intro β _
              split_ifs <;> ring

lemma hasDegLe_sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ZMod 3) → ZMod 3) (hf : ∀ i ∈ s, HasDegLe d (f i)) :
    HasDegLe d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasDegLe_mono (Nat.zero_le d) (hasDegLe_const 0)
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact hasDegLe_add (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma hasDegLe_prod {n d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ZMod 3) → ZMod 3) (hf : ∀ i ∈ s, HasDegLe d (f i)) :
    HasDegLe (s.card * d) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
      exact hasDegLe_const 1
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hmul := hasDegLe_mul (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      have hdeg : d + s.card * d = (s.card + 1) * d := by ring
      rw [hdeg] at hmul
      exact hmul

def wNum (d : ℕ) : ℕ := if d % 2 = 0 then 1 else 2

def wDen (d : ℕ) : ℕ := 3 ^ ((d + 1) / 2)

lemma quad_has_nonzero (a0 a1 a2 : ZMod 3) (ha2 : a2 ≠ 0) :
    1 ≤ (Finset.univ.filter (fun x : ZMod 3 => a0 + x * a1 + x ^ 2 * a2 ≠ 0)).card := by
  revert a0 a1 a2 ha2
  decide

lemma linear_has_two_nonzeros (a0 a1 : ZMod 3) (ha1 : a1 ≠ 0) :
    2 ≤ (Finset.univ.filter (fun x : ZMod 3 => a0 + x * a1 ≠ 0)).card := by
  revert a0 a1 ha1
  decide

lemma evalPoly_cons {n : ℕ} (C : (Fin (n + 1) → Fin 3) → ZMod 3)
    (x0 : ZMod 3) (x' : Fin n → ZMod 3) :
    evalPoly C (Fin.cons x0 x') =
      evalPoly (fun α' => C (Fin.cons 0 α')) x' +
      x0 * evalPoly (fun α' => C (Fin.cons 1 α')) x' +
      x0 ^ 2 * evalPoly (fun α' => C (Fin.cons 2 α')) x' := by
  unfold evalPoly
  let e : (Fin (n + 1) → Fin 3) ≃ Fin 3 × (Fin n → Fin 3) :=
    { toFun := fun α => (α 0, α ∘ Fin.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun α => by ext i; cases i using Fin.cases <;> rfl
      right_inv := fun p => by ext <;> rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Fin.sum_univ_three]
  simp only [e, Equiv.coe_fn_symm_mk]
  have hsplit : ∀ k : Fin 3,
      ∑ α' : Fin n → Fin 3, C (Fin.cons k α') *
        ∏ i : Fin (n + 1), (Fin.cons x0 x' i) ^ ((Fin.cons (α := fun _ => Fin 3) k α' i).val) =
      x0 ^ k.val * ∑ α' : Fin n → Fin 3, C (Fin.cons k α') * ∏ i : Fin n, (x' i) ^ (α' i).val := by
    intro k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α' _
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  rw [hsplit 0, hsplit 1, hsplit 2]
  simp [pow_zero, pow_one]

lemma evalPoly_nonzero_card :
    ∀ {n d : ℕ} {C : (Fin n → Fin 3) → ZMod 3},
      DegLe d C → (∃ x, evalPoly C x ≠ 0) →
      wNum d * 3 ^ n ≤ wDen d * (Finset.univ.filter (fun x => evalPoly C x ≠ 0)).card := by
  intro n
  induction n with
  | zero =>
      intro d C _ hx
      rcases hx with ⟨x0, hx0⟩
      have hcard : (Finset.univ.filter (fun x : Fin 0 → ZMod 3 => evalPoly C x ≠ 0)).card = 1 := by
        have hsub : Finset.univ.filter (fun x : Fin 0 → ZMod 3 => evalPoly C x ≠ 0) = Finset.univ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hxe : x = x0 := Subsingleton.elim x x0
          rwa [hxe]
        rw [hsub, Finset.card_univ]
        simp
      rw [hcard, pow_zero, mul_one, mul_one]
      unfold wNum wDen
      split_ifs with hpar
      · exact Nat.one_le_pow _ _ (by norm_num)
      · have hpos : 1 ≤ (d + 1) / 2 := by omega
        calc
          2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ ((d + 1) / 2) := Nat.pow_le_pow_right (by norm_num) hpos
  | succ n ih =>
      intro d C hDeg hx
      let C0 : (Fin n → Fin 3) → ZMod 3 := fun α' => C (Fin.cons 0 α')
      let C1 : (Fin n → Fin 3) → ZMod 3 := fun α' => C (Fin.cons 1 α')
      let C2 : (Fin n → Fin 3) → ZMod 3 := fun α' => C (Fin.cons 2 α')
      let N := (Finset.univ.filter (fun x : Fin (n + 1) → ZMod 3 => evalPoly C x ≠ 0)).card
      let eX : (Fin (n + 1) → ZMod 3) ≃ ZMod 3 × (Fin n → ZMod 3) :=
        { toFun := fun x => (x 0, x ∘ Fin.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun p => by ext <;> rfl }
      have hN_sum : N = ∑ x' : Fin n → ZMod 3,
          (Finset.univ.filter (fun x0 : ZMod 3 =>
            evalPoly C0 x' + x0 * evalPoly C1 x' + x0 ^ 2 * evalPoly C2 x' ≠ 0)).card := by
        dsimp only [N]
        rw [Finset.card_filter]
        rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl
        intro x' _
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro x0 _
        simp only [eX, Equiv.coe_fn_symm_mk, evalPoly_cons, C0, C1, C2]
      by_cases h2 : ∃ x', evalPoly C2 x' ≠ 0
      · have hd2 : 2 ≤ d ∧ DegLe (d - 2) C2 := by
          have hC2ne : ∃ α', C2 α' ≠ 0 := by
            rcases h2 with ⟨x', hx'⟩
            by_contra hall
            push Not at hall
            apply hx'
            simp [evalPoly, hall]
          rcases hC2ne with ⟨α0, hα0⟩
          have hle0 := hDeg (Fin.cons 2 α0) hα0
          rw [Fin.sum_univ_succ] at hle0
          simp only [Fin.cons_zero, Fin.cons_succ] at hle0
          constructor
          · omega
          · intro α' hα'
            have hle := hDeg (Fin.cons 2 α') hα'
            rw [Fin.sum_univ_succ] at hle
            simp only [Fin.cons_zero, Fin.cons_succ] at hle
            omega
        have hih := ih hd2.2 h2
        have hN_ge : (Finset.univ.filter (fun x' => evalPoly C2 x' ≠ 0)).card ≤ N := by
          rw [hN_sum, Finset.card_filter]
          apply Finset.sum_le_sum
          intro x' _
          split_ifs with hx'
          · exact quad_has_nonzero _ _ _ hx'
          · exact Nat.zero_le _
        have hnum : wNum (d - 2) = wNum d := by
          unfold wNum; have : (d - 2) % 2 = d % 2 := by omega
          simp [this]
        have hden : wDen d = 3 * wDen (d - 2) := by
          unfold wDen
          have hdiv : (d + 1) / 2 = (d - 2 + 1) / 2 + 1 := by omega
          rw [hdiv, pow_succ]
          ring
        calc
          wNum d * 3 ^ (n + 1) = 3 * (wNum (d - 2) * 3 ^ n) := by rw [hnum, pow_succ]; ring
          _ ≤ 3 * (wDen (d - 2) * (Finset.univ.filter (fun x' => evalPoly C2 x' ≠ 0)).card) :=
                Nat.mul_le_mul_left 3 hih
          _ = wDen d * (Finset.univ.filter (fun x' => evalPoly C2 x' ≠ 0)).card := by
                rw [hden]; ring
          _ ≤ wDen d * N := Nat.mul_le_mul_left _ hN_ge
      · push Not at h2
        by_cases h1 : ∃ x', evalPoly C1 x' ≠ 0
        · have hd1 : 1 ≤ d ∧ DegLe (d - 1) C1 := by
            have hC1ne : ∃ α', C1 α' ≠ 0 := by
              rcases h1 with ⟨x', hx'⟩
              by_contra hall
              push Not at hall
              apply hx'
              simp [evalPoly, hall]
            rcases hC1ne with ⟨α0, hα0⟩
            have hle0 := hDeg (Fin.cons 1 α0) hα0
            rw [Fin.sum_univ_succ] at hle0
            simp only [Fin.cons_zero, Fin.cons_succ] at hle0
            constructor
            · omega
            · intro α' hα'
              have hle := hDeg (Fin.cons 1 α') hα'
              rw [Fin.sum_univ_succ] at hle
              simp only [Fin.cons_zero, Fin.cons_succ] at hle
              omega
          have hih := ih hd1.2 h1
          have hN_ge : 2 * (Finset.univ.filter (fun x' => evalPoly C1 x' ≠ 0)).card ≤ N := by
            rw [hN_sum, Finset.card_filter, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro x' _
            rw [h2 x']
            simp only [mul_zero, add_zero]
            split_ifs with hx'
            · simp only [mul_one]
              exact linear_has_two_nonzeros _ _ hx'
            · simp
          by_cases hpar : d % 2 = 0
          · have hnum1 : wNum d = 1 := by simp [wNum, hpar]
            have hnum2 : wNum (d - 1) = 2 := by
              unfold wNum; have : (d - 1) % 2 = 1 := by omega
              simp [this]
            have hden : wDen (d - 1) = wDen d := by
              unfold wDen; congr 1; omega
            rw [hnum2, hden] at hih
            rw [hnum1]
            calc
              1 * 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
              _ ≤ 4 * 3 ^ n := by omega
              _ = 2 * (2 * 3 ^ n) := by ring
              _ ≤ 2 * (wDen d * (Finset.univ.filter (fun x' => evalPoly C1 x' ≠ 0)).card) :=
                    Nat.mul_le_mul_left 2 hih
              _ = wDen d * (2 * (Finset.univ.filter (fun x' => evalPoly C1 x' ≠ 0)).card) := by ring
              _ ≤ wDen d * N := Nat.mul_le_mul_left _ hN_ge
          · have hnum1 : wNum d = 2 := by simp [wNum, hpar]
            have hnum2 : wNum (d - 1) = 1 := by
              unfold wNum; have : (d - 1) % 2 = 0 := by omega
              simp [this]
            have hden : wDen d = 3 * wDen (d - 1) := by
              unfold wDen
              have hdiv : (d + 1) / 2 = (d - 1 + 1) / 2 + 1 := by omega
              rw [hdiv, pow_succ]; ring
            rw [hnum2] at hih
            rw [hnum1]
            calc
              2 * 3 ^ (n + 1) = 6 * (1 * 3 ^ n) := by rw [pow_succ]; ring
              _ ≤ 6 * (wDen (d - 1) * (Finset.univ.filter (fun x' => evalPoly C1 x' ≠ 0)).card) :=
                    Nat.mul_le_mul_left 6 hih
              _ = wDen d * (2 * (Finset.univ.filter (fun x' => evalPoly C1 x' ≠ 0)).card) := by
                    rw [hden]; ring
              _ ≤ wDen d * N := Nat.mul_le_mul_left _ hN_ge
        · push Not at h1
          have h0 : ∃ x', evalPoly C0 x' ≠ 0 := by
            rcases hx with ⟨x, hx⟩
            refine ⟨x ∘ Fin.succ, ?_⟩
            have heq : x = Fin.cons (x 0) (x ∘ Fin.succ) := by
              ext i; cases i using Fin.cases <;> rfl
            rw [heq, evalPoly_cons] at hx
            change evalPoly C0 (x ∘ Fin.succ) + x 0 * evalPoly C1 (x ∘ Fin.succ) +
              (x 0) ^ 2 * evalPoly C2 (x ∘ Fin.succ) ≠ 0 at hx
            rw [h1, h2] at hx
            simpa using hx
          have hDeg0 : DegLe d C0 := by
            intro α' hα'
            have hle := hDeg (Fin.cons 0 α') hα'
            rw [Fin.sum_univ_succ] at hle
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_add] at hle
            exact hle
          have hih := ih hDeg0 h0
          have hN_ge : 3 * (Finset.univ.filter (fun x' => evalPoly C0 x' ≠ 0)).card ≤ N := by
            rw [hN_sum, Finset.card_filter, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro x' _
            rw [h1 x', h2 x']
            simp only [mul_zero, add_zero]
            split_ifs with hx'
            · simp [hx']
            · simp
          calc
            wNum d * 3 ^ (n + 1) = 3 * (wNum d * 3 ^ n) := by rw [pow_succ]; ring
            _ ≤ 3 * (wDen d * (Finset.univ.filter (fun x' => evalPoly C0 x' ≠ 0)).card) :=
                  Nat.mul_le_mul_left 3 hih
            _ = wDen d * (3 * (Finset.univ.filter (fun x' => evalPoly C0 x' ≠ 0)).card) := by ring
            _ ≤ wDen d * N := Nat.mul_le_mul_left _ hN_ge

def shiftsU {h : ℕ} (T : Finset (Fin h)) (r : Fin h → ZMod 3) (i : Fin h) : ZMod 3 :=
  if i ∈ T then 1 + (r i) ^ 2 else r i

lemma zmod3_hit (u : ZMod 3) (hu : u ≠ 0) :
    1 + (if u = 1 then (0 : ZMod 3) else 1) ^ 2 = u := by
  rcases zmod3_cases u with rfl | rfl | rfl
  · exact absurd rfl hu
  · decide
  · decide

lemma uniform_passes_lower_bound (h c : ℕ) (T : Finset (Fin h))
    (a : Fin c → Fin h → ZMod 3) (b : Fin c → ZMod 3)
    (hz : ∃ z : Fin h → ZMod 3, (∀ i ∈ T, z i ≠ 0) ∧
      ∀ j : Fin c, b j + ∑ i : Fin h, a j i * z i ≠ 0) :
    3 ^ h ≤ 3 ^ c * (Finset.univ.filter (fun r : Fin h → ZMod 3 =>
      ∀ j : Fin c, b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0)).card := by
  classical
  let P : (Fin h → ZMod 3) → ZMod 3 := fun r =>
    ∏ j : Fin c, (b j + ∑ i : Fin h, a j i * shiftsU T r i)
  have hP_deg : HasDegLe (2 * c) P := by
    have hfac : ∀ j ∈ (Finset.univ : Finset (Fin c)),
        HasDegLe 2 (fun r => b j + ∑ i : Fin h, a j i * shiftsU T r i) := by
      intro j _
      apply hasDegLe_add (hasDegLe_mono (by norm_num) (hasDegLe_const (b j)))
      apply hasDegLe_sum Finset.univ
      intro i _
      have hsh : HasDegLe 2 (fun r => shiftsU T r i) := by
        unfold shiftsU
        by_cases hi : i ∈ T
        · simp only [hi, ↓reduceIte]
          exact hasDegLe_add (hasDegLe_mono (by norm_num) (hasDegLe_const 1)) (hasDegLe_coord_sq i)
        · simp only [hi, ↓reduceIte]
          exact hasDegLe_mono (by norm_num) (hasDegLe_coord i)
      have hmul := hasDegLe_mul (hasDegLe_const (a j i)) hsh
      simpa using hmul
    have hprod := hasDegLe_prod Finset.univ (fun j r => b j + ∑ i : Fin h, a j i * shiftsU T r i) hfac
    simpa [P, mul_comm] using hprod
  have hP_exists : ∃ r : Fin h → ZMod 3, P r ≠ 0 := by
    rcases hz with ⟨z, hzT, hzpass⟩
    let r0 : Fin h → ZMod 3 := fun i =>
      if i ∈ T then (if z i = 1 then 0 else 1) else z i
    refine ⟨r0, ?_⟩
    have hsh0 : shiftsU T r0 = z := by
      ext i
      unfold shiftsU
      dsimp only [r0]
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte]
        exact zmod3_hit (z i) (hzT i hi)
      · simp [hi]
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rw [hsh0]
    exact hzpass j
  rcases hP_deg with ⟨C, hCdeg, hCeq⟩
  have hCex : ∃ r, evalPoly C r ≠ 0 := by
    rcases hP_exists with ⟨r, hr⟩
    exact ⟨r, by rwa [← hCeq r]⟩
  have hbound := evalPoly_nonzero_card hCdeg hCex
  have hnum : wNum (2 * c) = 1 := by simp [wNum]
  have hden : wDen (2 * c) = 3 ^ c := by
    unfold wDen
    have hdiv : (2 * c + 1) / 2 = c := by omega
    rw [hdiv]
  rw [hnum, one_mul, hden] at hbound
  have hfilt : Finset.univ.filter (fun r : Fin h → ZMod 3 => evalPoly C r ≠ 0) =
      Finset.univ.filter (fun r : Fin h → ZMod 3 =>
        ∀ j : Fin c, b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hCeq r]
    dsimp only [P]
    rw [Finset.prod_ne_zero_iff]
    simp
  rwa [hfilt] at hbound

end UniformLowerBound

section SmallBias

def gen1 {K : Type} [Field K] (read : K →+ ZMod 3) (h : ℕ) (p : K × K) (i : Fin h) : ZMod 3 :=
  read (p.2 * p.1 ^ i.val)

noncomputable def E1 {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3) (h : ℕ)
    (f : (Fin h → ZMod 3) → ℂ) : ℂ :=
  ((Fintype.card K : ℂ) ^ 2)⁻¹ * ∑ p : K × K, f (gen1 read h p)

noncomputable def Es {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3) (h : ℕ)
    (f : (Fin h → ZMod 3) → ℂ) : ℂ :=
  ((Fintype.card K : ℂ) ^ 4)⁻¹ *
    ∑ s : K × K × K × K, f (fun i => read (s.2.1 * s.1 ^ i.val + s.2.2.2 * s.2.2.1 ^ i.val))

noncomputable def Eu (h : ℕ) (f : (Fin h → ZMod 3) → ℂ) : ℂ :=
  ((3 : ℂ) ^ h)⁻¹ * ∑ r : Fin h → ZMod 3, f r

lemma Es_sum {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3) (h : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → (Fin h → ZMod 3) → ℂ) :
    Es read h (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, Es read h (f i) := by
  unfold Es
  rw [Finset.sum_comm, Finset.mul_sum]

lemma Es_const_mul {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3) (h : ℕ)
    (a : ℂ) (f : (Fin h → ZMod 3) → ℂ) :
    Es read h (fun r => a * f r) = a * Es read h f := by
  unfold Es
  rw [← Finset.mul_sum, mul_left_comm]

lemma Eu_sum (h : ℕ) {ι : Type*} (s : Finset ι) (f : ι → (Fin h → ZMod 3) → ℂ) :
    Eu h (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, Eu h (f i) := by
  unfold Eu
  rw [Finset.sum_comm, Finset.mul_sum]

lemma Eu_const_mul (h : ℕ) (a : ℂ) (f : (Fin h → ZMod 3) → ℂ) :
    Eu h (fun r => a * f r) = a * Eu h f := by
  unfold Eu
  rw [← Finset.mul_sum, mul_left_comm]

lemma Es_eq_double_sum {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3) (h : ℕ)
    (f : (Fin h → ZMod 3) → ℂ) :
    Es read h f = ((Fintype.card K : ℂ) ^ 4)⁻¹ *
      ∑ p1 : K × K, ∑ p2 : K × K, f (fun i => gen1 read h p1 i + gen1 read h p2 i) := by
  unfold Es gen1
  congr 1
  let e : (K × K × K × K) ≃ (K × K) × (K × K) :=
    { toFun := fun s => ((s.1, s.2.1), (s.2.2.1, s.2.2.2))
      invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p1 _
  apply Finset.sum_congr rfl
  intro p2 _
  simp only [e, Equiv.coe_fn_symm_mk, map_add]

lemma sum_χ_read_mul_eq_zero {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3)
    (hread : read ≠ 0) {v : K} (hv : v ≠ 0) :
    ∑ y : K, χ (read (y * v)) = 0 := by
  have hex : ∃ k0 : K, read k0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hread
    ext k
    exact hall k
  rcases hex with ⟨k0, hk0⟩
  let a : K := k0 * v⁻¹
  have hav : a * v = k0 := by simp [a, mul_assoc, inv_mul_cancel₀ hv]
  let S : ℂ := ∑ y : K, χ (read (y * v))
  have hshift : S = χ (read k0) * S := by
    calc
      S = ∑ y : K, χ (read ((y + a) * v)) := by
            dsimp only [S]
            exact (Equiv.sum_comp (Equiv.addRight a) (fun y => χ (read (y * v)))).symm
      _ = ∑ y : K, χ (read (y * v)) * χ (read k0) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [add_mul, hav, map_add, χ_add]
      _ = χ (read k0) * S := by
            dsimp only [S]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            ring
  have hmul : (1 - χ (read k0)) * S = 0 := by linear_combination hshift
  have hne : 1 - χ (read k0) ≠ 0 := sub_ne_zero.mpr (Ne.symm (χ_ne_one hk0))
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma linear_combo_gen1 {K : Type} [Field K] (read : K →+ ZMod 3) (h : ℕ)
    (γ : Fin h → ZMod 3) (x y : K) :
    ∑ i : Fin h, γ i * gen1 read h (x, y) i =
      read (y * ∑ i : Fin h, ((γ i).val : K) * x ^ i.val) := by
  unfold gen1
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hns : ((γ i).val : K) * (y * x ^ i.val) = (γ i).val • (y * x ^ i.val) :=
    (nsmul_eq_mul _ _).symm
  have hcomm : y * (((γ i).val : K) * x ^ i.val) = ((γ i).val : K) * (y * x ^ i.val) := by ring
  rw [hcomm, hns, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

lemma norm_E1_linear_le {K : Type} [Field K] [Fintype K] [CharP K 3]
    (read : K →+ ZMod 3) (hread : read ≠ 0) (h : ℕ) (γ : Fin h → ZMod 3) (hγ : γ ≠ 0) :
    ‖E1 read h (fun r => χ (∑ i : Fin h, γ i * r i))‖ ≤ (h : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let P : Polynomial K := ∑ i : Fin h, Polynomial.C ((γ i).val : K) * Polynomial.X ^ i.val
  have hPeval : ∀ x : K, P.eval x = ∑ i : Fin h, ((γ i).val : K) * x ^ i.val := by
    intro x
    change Polynomial.evalRingHom x P = _
    simp [P, map_sum]
  have hPne : P ≠ 0 := by
    have hex : ∃ i0 : Fin h, γ i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hγ (funext hall)
    rcases hex with ⟨i0, hi0⟩
    intro hP0
    have hcoeff : P.coeff i0.val = ((γ i0).val : K) := by
      change (Polynomial.lcoeff K i0.val) P = _
      dsimp only [P]
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hj
        have hne : i0.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    have hzero : ((γ i0).val : K) = 0 := hcoeff.symm
    rw [CharP.cast_eq_zero_iff K 3] at hzero
    have hval0 : (γ i0).val = 0 := by
      have hlt : (γ i0).val < 3 := ZMod.val_lt (γ i0)
      omega
    apply hi0
    have := ZMod.natCast_zmod_val (γ i0)
    rw [hval0, Nat.cast_zero] at this
    exact this.symm
  have hPdeg_aux : ∀ s : Finset (Fin h),
      (∑ i ∈ s, Polynomial.C ((γ i).val : K) * Polynomial.X ^ i.val).natDegree ≤ h := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ih)
        exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.le_of_lt a.isLt)
  have hPdeg : P.natDegree ≤ h := hPdeg_aux Finset.univ
  have hroots_card : (Finset.univ.filter (fun x : K => P.eval x = 0)).card ≤ h := by
    have hsub : Finset.univ.filter (fun x : K => P.eval x = 0) ⊆ P.roots.toFinset := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hx
    calc
      (Finset.univ.filter (fun x : K => P.eval x = 0)).card
          ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ h := hPdeg
  have hsum : ∑ p : K × K, χ (∑ i : Fin h, γ i * gen1 read h p i) =
      (Fintype.card K : ℂ) * ((Finset.univ.filter (fun x : K => P.eval x = 0)).card : ℂ) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : K, ∑ y : K, χ (∑ i : Fin h, γ i * gen1 read h (x, y) i) =
        if P.eval x = 0 then (Fintype.card K : ℂ) else 0 := by
      intro x
      have hlin : ∀ y : K, χ (∑ i : Fin h, γ i * gen1 read h (x, y) i) =
          χ (read (y * P.eval x)) := by
        intro y
        rw [linear_combo_gen1, hPeval]
      simp_rw [hlin]
      by_cases hx : P.eval x = 0
      · simp [hx, χ_0]
      · simp only [hx, ↓reduceIte]
        exact sum_χ_read_mul_eq_zero read hread hx
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold E1
  rw [hsum]
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := K)
  have hKne : (Fintype.card K : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hKpos
  have hsimp : ((Fintype.card K : ℂ) ^ 2)⁻¹ *
      ((Fintype.card K : ℂ) * ((Finset.univ.filter (fun x : K => P.eval x = 0)).card : ℂ)) =
      ((Finset.univ.filter (fun x : K => P.eval x = 0)).card : ℂ) / (Fintype.card K : ℂ) := by
    field_simp
  rw [hsimp, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hroots_card) (le_of_lt hKpos)

lemma Es_linear {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3) (h : ℕ)
    (γ : Fin h → ZMod 3) :
    Es read h (fun r => χ (∑ i : Fin h, γ i * r i)) =
      (E1 read h (fun r => χ (∑ i : Fin h, γ i * r i))) ^ 2 := by
  rw [Es_eq_double_sum]
  unfold E1
  have h4 : ((Fintype.card K : ℂ) ^ 4)⁻¹ =
      ((Fintype.card K : ℂ) ^ 2)⁻¹ * ((Fintype.card K : ℂ) ^ 2)⁻¹ := by ring
  rw [sq, mul_mul_mul_comm, ← h4]
  congr 1
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p1 _
  apply Finset.sum_congr rfl
  intro p2 _
  rw [← χ_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma Eu_linear (h : ℕ) (γ : Fin h → ZMod 3) :
    Eu h (fun r => χ (∑ i : Fin h, γ i * r i)) = if γ = 0 then 1 else 0 := by
  unfold Eu
  have hprod : ∑ r : Fin h → ZMod 3, χ (∑ i : Fin h, γ i * r i) =
      ∏ i : Fin h, ∑ u : ZMod 3, χ (γ i * u) := by
    simp_rw [χ_sum]
    exact (Fintype.prod_sum (fun i u => χ (γ i * u))).symm
  rw [hprod]
  simp_rw [sum_χ_mul]
  by_cases hγ : γ = 0
  · subst hγ
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact inv_mul_cancel₀ (pow_ne_zero h (by norm_num : (3 : ℂ) ≠ 0))
  · simp only [hγ, ↓reduceIte]
    have hex : ∃ i0 : Fin h, γ i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hγ (funext hall)
    rcases hex with ⟨i0, hi0⟩
    have h0 : ∏ i : Fin h, (if γ i = 0 then (3 : ℂ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      simp [hi0]
    rw [h0, mul_zero]

lemma E1_const {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3) (h : ℕ) (a : ℂ) :
    E1 read h (fun _ => a) = a := by
  unfold E1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  have hKne : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  field_simp

lemma Es_const {K : Type} [Field K] [Fintype K] (read : K →+ ZMod 3) (h : ℕ) (a : ℂ) :
    Es read h (fun _ => a) = a := by
  rw [Es_eq_double_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  have hKne : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  field_simp

end SmallBias

section QuadraticPRG

def Q {h : ℕ} (α : Fin h → ZMod 3) (T : Finset (Fin h)) (r : Fin h → ZMod 3) : ZMod 3 :=
  ∑ i : Fin h, if i ∈ T then α i * (r i) ^ 2 else α i * r i

lemma norm_Es_sub_Eu_Q_caseA {K : Type} [Field K] [Fintype K] [CharP K 3]
    (read : K →+ ZMod 3) (hread : read ≠ 0) (h c : ℕ)
    (hK : 64 * (h + 1) * 16 ^ c ≤ Fintype.card K)
    (T : Finset (Fin h)) (α : Fin h → ZMod 3)
    (hm : 3 ^ (T.filter (fun i => α i ≠ 0)).card ≤ 64 * 16 ^ c) :
    ‖Es read h (fun r => χ (Q α T r)) - Eu h (fun r => χ (Q α T r))‖ ≤
      1 / (2 * (4 : ℝ) ^ c) := by
  classical
  let S : Finset (Fin h) := T.filter (fun i => α i ≠ 0)
  let m : ℕ := S.card
  let lin : Fin h → ZMod 3 := fun i => if i ∈ T then 0 else α i
  let extG : (S → ZMod 3) → Fin h → ZMod 3 := fun g i =>
    if hi : i ∈ S then g ⟨i, hi⟩ else lin i
  have hQ_decomp : ∀ r : Fin h → ZMod 3,
      Q α T r = (∑ i ∈ S, α i * (r i) ^ 2) + ∑ i : Fin h, lin i * r i := by
    intro r
    unfold Q
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ S)]
    have hSfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
    rw [hSfilt]
    have hpart1 : ∑ i ∈ S, (if i ∈ T then α i * (r i) ^ 2 else α i * r i) =
        ∑ i ∈ S, α i * (r i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiT : i ∈ T := (Finset.mem_filter.mp hi).1
      simp [hiT]
    have hpart2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
          (if i ∈ T then α i * (r i) ^ 2 else α i * r i) =
        ∑ i : Fin h, lin i * r i := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ S)
        (f := fun i => lin i * r i)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), lin i * r i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hiT : i ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).1
        simp [lin, hiT]
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      have hnotS : i ∉ S := (Finset.mem_filter.mp hi).2
      by_cases hiT : i ∈ T
      · have hα0 : α i = 0 := by
          by_contra hne
          exact hnotS (Finset.mem_filter.mpr ⟨hiT, hne⟩)
        simp [lin, hiT, hα0]
      · simp [lin, hiT]
    rw [hpart1, hpart2]
  have hχQ : ∀ r : Fin h → ZMod 3,
      χ (Q α T r) = ∑ g : S → ZMod 3,
        (∏ i : S, qCoeff (α i.1) (g i)) * χ (∑ i : Fin h, extG g i * r i) := by
    intro r
    rw [hQ_decomp r, χ_add, χ_sum]
    have hprod_expand : ∏ i ∈ S, χ (α i * (r i) ^ 2) =
        ∑ g : S → ZMod 3, ∏ i : S, (qCoeff (α i.1) (g i) * χ (g i * r i.1)) := by
      rw [← Finset.prod_coe_sort S]
      simp_rw [χ_sq_expand]
      exact Fintype.prod_sum (fun (i : S) (u : ZMod 3) => qCoeff (α i.1) u * χ (u * r i.1))
    rw [hprod_expand, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.prod_mul_distrib, mul_assoc, ← χ_sum, ← χ_add]
    congr 2
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ S)
      (f := fun i => extG g i * r i)]
    have hS1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), extG g i * r i =
        ∑ i : S, g i * r i.1 := by
      have hfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
      rw [hfilt, ← Finset.sum_coe_sort S]
      apply Finset.sum_congr rfl
      intro i _
      simp [extG, i.2]
    have hS2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S), extG g i * r i =
        ∑ i : Fin h, lin i * r i := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ S)
        (f := fun i => lin i * r i)]
      have hz0 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), lin i * r i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hiT : i ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).1
        simp [lin, hiT]
      rw [hz0, zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      have hnotS : i ∉ S := (Finset.mem_filter.mp hi).2
      simp [extG, hnotS]
    rw [hS1, hS2]
  have hdiff_eq : Es read h (fun r => χ (Q α T r)) - Eu h (fun r => χ (Q α T r)) =
      ∑ g : S → ZMod 3, (∏ i : S, qCoeff (α i.1) (g i)) *
        (Es read h (fun r => χ (∑ i : Fin h, extG g i * r i)) -
         Eu h (fun r => χ (∑ i : Fin h, extG g i * r i))) := by
    have hfun : (fun r => χ (Q α T r)) =
        fun r => ∑ g : S → ZMod 3,
          (∏ i : S, qCoeff (α i.1) (g i)) * χ (∑ i : Fin h, extG g i * r i) :=
      funext hχQ
    rw [hfun, Es_sum, Eu_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [Es_const_mul, Eu_const_mul, mul_sub]
  let ε : ℝ := (h : ℝ) / (Fintype.card K : ℝ)
  have hterm : ∀ g : S → ZMod 3,
      ‖Es read h (fun r => χ (∑ i : Fin h, extG g i * r i)) -
       Eu h (fun r => χ (∑ i : Fin h, extG g i * r i))‖ ≤ ε ^ 2 := by
    intro g
    by_cases h0 : extG g = 0
    · have h1 : (fun r : Fin h → ZMod 3 => χ (∑ i : Fin h, extG g i * r i)) = fun _ => 1 := by
        ext r; simp [h0, χ_0]
      rw [h1, Es_const]
      have h2 : Eu h (fun _ => 1) = 1 := by
        unfold Eu
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        exact inv_mul_cancel₀ (pow_ne_zero h (by norm_num : (3 : ℂ) ≠ 0))
      rw [h2, sub_self, norm_zero]
      exact sq_nonneg ε
    · rw [Es_linear, Eu_linear]
      simp only [h0, ↓reduceIte, sub_zero, norm_pow]
      have hb := norm_E1_linear_le read hread h (extG g) h0
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hnorm_sum : ‖Es read h (fun r => χ (Q α T r)) - Eu h (fun r => χ (Q α T r))‖ ≤
      (Real.sqrt 3) ^ m * ε ^ 2 := by
    rw [hdiff_eq]
    calc
      ‖∑ g : S → ZMod 3, (∏ i : S, qCoeff (α i.1) (g i)) *
          (Es read h (fun r => χ (∑ i : Fin h, extG g i * r i)) -
           Eu h (fun r => χ (∑ i : Fin h, extG g i * r i)))‖
          ≤ ∑ g : S → ZMod 3, ‖(∏ i : S, qCoeff (α i.1) (g i)) *
              (Es read h (fun r => χ (∑ i : Fin h, extG g i * r i)) -
               Eu h (fun r => χ (∑ i : Fin h, extG g i * r i)))‖ := norm_sum_le _ _
      _ ≤ ∑ g : S → ZMod 3, (∏ i : S, ‖qCoeff (α i.1) (g i)‖) * ε ^ 2 := by
            apply Finset.sum_le_sum
            intro g _
            rw [norm_mul, norm_prod]
            exact mul_le_mul_of_nonneg_left (hterm g) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      _ = (∑ g : S → ZMod 3, ∏ i : S, ‖qCoeff (α i.1) (g i)‖) * ε ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (∏ i : S, ∑ u : ZMod 3, ‖qCoeff (α i.1) u‖) * ε ^ 2 := by
            rw [Fintype.prod_sum]
      _ = (Real.sqrt 3) ^ m * ε ^ 2 := by
            congr 1
            have hfac : ∀ i : S, ∑ u : ZMod 3, ‖qCoeff (α i.1) u‖ = Real.sqrt 3 := fun i =>
              sum_norm_qCoeff (Finset.mem_filter.mp i.2).2
            simp [hfac, m]
  have hsqrt_bound : (Real.sqrt 3) ^ m ≤ 8 * (4 : ℝ) ^ c := by
    have hsq : ((Real.sqrt 3) ^ m) ^ 2 ≤ (8 * (4 : ℝ) ^ c) ^ 2 := by
      have hl : ((Real.sqrt 3) ^ m) ^ 2 = (3 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
      have hr : (8 * (4 : ℝ) ^ c) ^ 2 = 64 * (16 : ℝ) ^ c := by
        rw [mul_pow, four_pow_sq]; ring
      rw [hl, hr]
      exact_mod_cast hm
    nlinarith [pow_nonneg (Real.sqrt_nonneg 3) m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) c]
  have hε_bound : ε ≤ 1 / (64 * (16 : ℝ) ^ c) := by
    have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := K)
    have h16pos : (0 : ℝ) < 64 * (16 : ℝ) ^ c := by positivity
    rw [div_le_div_iff₀ hKpos h16pos]
    have hKreal : (64 * (h + 1) * 16 ^ c : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hK
    have h16nn : (0 : ℝ) ≤ (16 : ℝ) ^ c := by positivity
    nlinarith
  have hε_sq : ε ^ 2 ≤ 1 / (64 * (16 : ℝ) ^ c) ^ 2 := by
    have hε0 : 0 ≤ ε := div_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg _)
    calc
      ε ^ 2 ≤ (1 / (64 * (16 : ℝ) ^ c)) ^ 2 := pow_le_pow_left₀ hε0 hε_bound 2
      _ = 1 / (64 * (16 : ℝ) ^ c) ^ 2 := by rw [div_pow, one_pow]
  have hprod_le : (Real.sqrt 3) ^ m * ε ^ 2 ≤ 1 / (2 * (4 : ℝ) ^ c) := by
    have h1 : (Real.sqrt 3) ^ m * ε ^ 2 ≤ (8 * (4 : ℝ) ^ c) * (1 / (64 * (16 : ℝ) ^ c) ^ 2) :=
      mul_le_mul hsqrt_bound hε_sq (sq_nonneg ε) (by positivity)
    refine le_trans h1 ?_
    rw [← four_pow_sq c]
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ c := one_le_pow₀ (by norm_num)
    have hden_pos : (0 : ℝ) < (64 * ((4 : ℝ) ^ c) ^ 2) ^ 2 := by positivity
    have h2pos : (0 : ℝ) < 2 * (4 : ℝ) ^ c := by positivity
    rw [mul_one_div, div_le_div_iff₀ hden_pos h2pos]
    have hsq_ge : ((4 : ℝ) ^ c) ^ 2 ≤ ((4 : ℝ) ^ c) ^ 4 := by
      have : (1 : ℝ) ≤ ((4 : ℝ) ^ c) ^ 2 := one_le_pow₀ h4ge1
      nlinarith [sq_nonneg ((4 : ℝ) ^ c)]
    nlinarith [sq_nonneg ((4 : ℝ) ^ c)]
  exact le_trans hnorm_sum hprod_le

lemma norm_Eu_Q_le {h : ℕ} (T : Finset (Fin h)) (α : Fin h → ZMod 3) :
    ‖Eu h (fun r => χ (Q α T r))‖ ≤ ((Real.sqrt 3) ^ (T.filter (fun i => α i ≠ 0)).card)⁻¹ := by
  classical
  let S : Finset (Fin h) := T.filter (fun i => α i ≠ 0)
  have hprod : Eu h (fun r => χ (Q α T r)) =
      ∏ i : Fin h, ((3 : ℂ)⁻¹ * ∑ u : ZMod 3, χ (if i ∈ T then α i * u ^ 2 else α i * u)) := by
    unfold Eu Q
    simp_rw [χ_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      Fintype.prod_sum]
  rw [hprod, norm_prod]
  have hterm_le : ∀ i : Fin h,
      ‖(3 : ℂ)⁻¹ * ∑ u : ZMod 3, χ (if i ∈ T then α i * u ^ 2 else α i * u)‖ ≤
        if i ∈ S then (Real.sqrt 3)⁻¹ else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hiT : i ∈ T := (Finset.mem_filter.mp hi).1
      have hαi : α i ≠ 0 := (Finset.mem_filter.mp hi).2
      simp only [hiT, ↓reduceIte]
      have hq : (3 : ℂ)⁻¹ * ∑ u : ZMod 3, χ (α i * u ^ 2) = qCoeff (α i) 0 := by
        unfold qCoeff
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        simp
      rw [hq, norm_qCoeff hαi 0]
    · simp only [hi, ↓reduceIte]
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
      calc
        (3 : ℝ)⁻¹ * ‖∑ u : ZMod 3, χ (if i ∈ T then α i * u ^ 2 else α i * u)‖
            ≤ (3 : ℝ)⁻¹ * ∑ u : ZMod 3, ‖χ (if i ∈ T then α i * u ^ 2 else α i * u)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
        _ = (3 : ℝ)⁻¹ * 3 := by simp [norm_χ]
        _ = 1 := by norm_num
  calc
    ∏ i : Fin h, ‖(3 : ℂ)⁻¹ * ∑ u : ZMod 3, χ (if i ∈ T then α i * u ^ 2 else α i * u)‖
        ≤ ∏ i : Fin h, (if i ∈ S then (Real.sqrt 3)⁻¹ else 1) :=
          prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun i _ => hterm_le i)
    _ = ((Real.sqrt 3)⁻¹) ^ S.card := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          have hfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
          rw [hfilt]
    _ = ((Real.sqrt 3) ^ S.card)⁻¹ := inv_pow _ _

lemma collision_prob_le {K : Type} [Field K] [Fintype K] [CharP K 3]
    (read : K →+ ZMod 3) (hread : read ≠ 0) (h : ℕ) (S : Finset (Fin h)) :
    ((Fintype.card K : ℝ) ^ 4)⁻¹ *
      ∑ p2 : K × K, ∑ p2' : K × K,
        (if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℝ) else 0) ≤
      ((3 : ℝ) ^ S.card)⁻¹ + ((h : ℝ) / (Fintype.card K : ℝ)) ^ 2 := by
  classical
  let N : ℕ := Fintype.card K
  let extU : (S → ZMod 3) → Fin h → ZMod 3 := fun u i =>
    if hi : i ∈ S then u ⟨i, hi⟩ else 0
  have hind : ∀ r2 r2' : Fin h → ZMod 3,
      (if ∀ i ∈ S, r2 i = r2' i then (1 : ℂ) else 0) =
        ((3 : ℂ) ^ S.card)⁻¹ *
          ∑ u : S → ZMod 3, χ (∑ i : Fin h, extU u i * (r2 i - r2' i)) := by
    intro r2 r2'
    have h1 : (if ∀ i ∈ S, r2 i = r2' i then (1 : ℂ) else 0) =
        ∏ i ∈ S, (if r2 i - r2' i = 0 then (1 : ℂ) else 0) := by
      split_ifs with hall
      · symm
        apply Finset.prod_eq_one
        intro i hi
        simp [sub_eq_zero.mpr (hall i hi)]
      · push Not at hall
        rcases hall with ⟨i0, hi0, hne⟩
        symm
        apply Finset.prod_eq_zero hi0
        simp [sub_ne_zero.mpr hne]
    rw [h1]
    have h2 : ∀ i ∈ S, (if r2 i - r2' i = 0 then (1 : ℂ) else 0) =
        (3 : ℂ)⁻¹ * ∑ t : ZMod 3, χ (t * (r2 i - r2' i)) := by
      intro i _
      have hcomm : ∑ t : ZMod 3, χ (t * (r2 i - r2' i)) = ∑ t : ZMod 3, χ ((r2 i - r2' i) * t) := by
        apply Finset.sum_congr rfl; intro t _; ring_nf
      rw [hcomm, sum_χ_mul]
      split_ifs <;> simp
    rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
    congr 1
    rw [← Finset.prod_coe_sort S, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← χ_sum]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ S)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S), extU u i * (r2 i - r2' i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [extU, (Finset.mem_filter.mp hi).2]
    rw [hz, add_zero]
    have hfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
    rw [hfilt, ← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl
    intro i _
    simp [extU, i.2]
  have hcomplex :
      ((((N : ℝ) ^ 4)⁻¹ *
        ∑ p2 : K × K, ∑ p2' : K × K,
          (if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ((((3 : ℝ) ^ S.card)⁻¹ *
        ∑ u : S → ZMod 3, ‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hite : ∀ p2 p2' : K × K,
        ((if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℝ) else 0 : ℝ) : ℂ) =
        if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℂ) else 0 := by
      intro p2 p2'; split_ifs <;> simp
    simp_rw [hite, hind]
    have hswap3 :
        ((N : ℂ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
          ((3 : ℂ) ^ S.card)⁻¹ * ∑ u : S → ZMod 3,
            χ (∑ i : Fin h, extU u i * (gen1 read h p2 i - gen1 read h p2' i)) =
        ((3 : ℂ) ^ S.card)⁻¹ * ∑ u : S → ZMod 3,
          (((N : ℂ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
            χ (∑ i : Fin h, extU u i * (gen1 read h p2 i - gen1 read h p2' i))) := by
      have hp : ∀ p2 : K × K,
          ∑ p2' : K × K, ((3 : ℂ) ^ S.card)⁻¹ * ∑ u : S → ZMod 3,
            χ (∑ i : Fin h, extU u i * (gen1 read h p2 i - gen1 read h p2' i)) =
          ((3 : ℂ) ^ S.card)⁻¹ * ∑ u : S → ZMod 3, ∑ p2' : K × K,
            χ (∑ i : Fin h, extU u i * (gen1 read h p2 i - gen1 read h p2' i)) := by
        intro p2
        rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hp]
      rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
    rw [hswap3]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    have hconj : ((‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ : ℝ) : ℂ) ^ 2 =
        E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i)) *
          starRingEnd ℂ (E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))) := by
      rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hconj]
    unfold E1
    simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
    have hN : (Fintype.card K : ℂ) = (N : ℂ) := rfl
    rw [hN]
    have h4 : ((N : ℂ) ^ 4)⁻¹ = ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ := by ring
    rw [h4, mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro p2 _
    apply Finset.sum_congr rfl; intro p2' _
    rw [← χ_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  have hreal : ((N : ℝ) ^ 4)⁻¹ *
        ∑ p2 : K × K, ∑ p2' : K × K,
          (if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℝ) else 0) =
      ((3 : ℝ) ^ S.card)⁻¹ *
        ∑ u : S → ZMod 3, ‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ ^ 2 := by
    exact Complex.ofReal_injective hcomplex
  rw [hreal]
  let ε : ℝ := (h : ℝ) / (Fintype.card K : ℝ)
  have hsum_le : ∑ u : S → ZMod 3, ‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ ^ 2 ≤
      1 + (3 : ℝ) ^ S.card * ε ^ 2 := by
    have hsplit : ∑ u : S → ZMod 3, ‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ ^ 2 =
        ‖E1 read h (fun r => χ (∑ i : Fin h, extU 0 i * r i))‖ ^ 2 +
        ∑ u ∈ Finset.univ.erase (0 : S → ZMod 3),
          ‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ ^ 2 := by
      exact (Finset.add_sum_erase Finset.univ
        (fun u : S → ZMod 3 => ‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ ^ 2)
        (Finset.mem_univ (0 : S → ZMod 3))).symm
    rw [hsplit]
    have h0 : ‖E1 read h (fun r => χ (∑ i : Fin h, extU 0 i * r i))‖ ^ 2 = 1 := by
      have hfun : (fun r : Fin h → ZMod 3 => χ (∑ i : Fin h, extU 0 i * r i)) = fun _ => 1 := by
        ext r; simp [extU, χ_0]
      rw [hfun, E1_const]
      simp
    rw [h0]
    gcongr
    calc
      ∑ u ∈ Finset.univ.erase (0 : S → ZMod 3),
          ‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ ^ 2
          ≤ ∑ u ∈ Finset.univ.erase (0 : S → ZMod 3), ε ^ 2 := by
            apply Finset.sum_le_sum
            intro u hu
            have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
            have hext : extU u ≠ 0 := by
              intro hzero
              apply hu0
              ext i
              have := congr_fun hzero i.1
              simpa [extU, i.2] using this
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_E1_linear_le read hread h (extU u) hext) 2
      _ ≤ ∑ _u : S → ZMod 3, ε ^ 2 := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro _; exact sq_nonneg ε
      _ = (3 : ℝ) ^ S.card * ε ^ 2 := by
            simp [ZMod.card]
  calc
    ((3 : ℝ) ^ S.card)⁻¹ *
        ∑ u : S → ZMod 3, ‖E1 read h (fun r => χ (∑ i : Fin h, extU u i * r i))‖ ^ 2
        ≤ ((3 : ℝ) ^ S.card)⁻¹ * (1 + (3 : ℝ) ^ S.card * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((3 : ℝ) ^ S.card)⁻¹ + ε ^ 2 := by
          have h3ne : ((3 : ℝ) ^ S.card) ≠ 0 := by positivity
          field_simp

lemma norm_Es_Q_sq_le {K : Type} [Field K] [Fintype K] [CharP K 3]
    (read : K →+ ZMod 3) (hread : read ≠ 0) (h : ℕ)
    (T : Finset (Fin h)) (α : Fin h → ZMod 3) :
    ‖Es read h (fun r => χ (Q α T r))‖ ^ 2 ≤
      (h : ℝ) / (Fintype.card K : ℝ) +
      ((3 : ℝ) ^ (T.filter (fun i => α i ≠ 0)).card)⁻¹ +
      ((h : ℝ) / (Fintype.card K : ℝ)) ^ 2 := by
  classical
  let N : ℕ := Fintype.card K
  let S : Finset (Fin h) := T.filter (fun i => α i ≠ 0)
  let ε : ℝ := (h : ℝ) / (Fintype.card K : ℝ)
  let hIn : K × K → ℂ := fun p1 =>
    ((N : ℂ) ^ 2)⁻¹ * ∑ p2 : K × K, χ (Q α T (fun i => gen1 read h p1 i + gen1 read h p2 i))
  have hEs_eq : Es read h (fun r => χ (Q α T r)) = ((N : ℂ) ^ 2)⁻¹ * ∑ p1 : K × K, hIn p1 := by
    rw [Es_eq_double_sum]
    dsimp only [hIn]
    have h4 : ((N : ℂ) ^ 4)⁻¹ = ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ := by ring
    rw [← Finset.mul_sum, ← mul_assoc, ← h4]
  have hCS : ‖Es read h (fun r => χ (Q α T r))‖ ^ 2 ≤
      ((N : ℝ) ^ 2)⁻¹ * ∑ p1 : K × K, ‖hIn p1‖ ^ 2 := by
    rw [hEs_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
    have h1 : ‖∑ p1 : K × K, hIn p1‖ ^ 2 ≤ (∑ p1 : K × K, ‖hIn p1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have h2 : (∑ p1 : K × K, ‖hIn p1‖) ^ 2 ≤
        ((Finset.univ : Finset (K × K)).card : ℝ) * ∑ p1 : K × K, ‖hIn p1‖ ^ 2 :=
      finset_sq_sum_le_card_mul_sum_sq Finset.univ (fun p1 => ‖hIn p1‖)
    have hcard : ((Finset.univ : Finset (K × K)).card : ℝ) = (N : ℝ) ^ 2 := by
      simp [N, sq]
    rw [hcard] at h2
    have hle := le_trans h1 h2
    calc
      (((N : ℝ) ^ 2)⁻¹) ^ 2 * ‖∑ p1 : K × K, hIn p1‖ ^ 2
          ≤ (((N : ℝ) ^ 2)⁻¹) ^ 2 * ((N : ℝ) ^ 2 * ∑ p1 : K × K, ‖hIn p1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((N : ℝ) ^ 2)⁻¹ * ∑ p1 : K × K, ‖hIn p1‖ ^ 2 := by
            field_simp
  let γDiff : (K × K) → (K × K) → Fin h → ZMod 3 := fun p2 p2' i =>
    if i ∈ T then 2 * α i * (gen1 read h p2 i - gen1 read h p2' i) else 0
  have hQ_sub : ∀ (p1 p2 p2' : K × K),
      Q α T (fun i => gen1 read h p1 i + gen1 read h p2 i) -
      Q α T (fun i => gen1 read h p1 i + gen1 read h p2' i) =
      (Q α T (gen1 read h p2) - Q α T (gen1 read h p2')) +
      ∑ i : Fin h, γDiff p2 p2' i * gen1 read h p1 i := by
    intro p1 p2 p2'
    unfold Q γDiff
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  have hswap : ((((N : ℝ) ^ 2)⁻¹ * ∑ p1 : K × K, ‖hIn p1‖ ^ 2 : ℝ) : ℂ) =
      ((N : ℂ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
        χ (Q α T (gen1 read h p2) - Q α T (gen1 read h p2')) *
        E1 read h (fun r => χ (∑ i : Fin h, γDiff p2 p2' i * r i)) := by
    push_cast
    have hnormSq : ∀ p1 : K × K, ((‖hIn p1‖ : ℝ) : ℂ) ^ 2 =
        ((N : ℂ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
          χ (Q α T (gen1 read h p2) - Q α T (gen1 read h p2')) *
          χ (∑ i : Fin h, γDiff p2 p2' i * gen1 read h p1 i) := by
      intro p1
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [hIn]
      simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
      have h4 : ((N : ℂ) ^ 4)⁻¹ = ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ := by ring
      rw [mul_mul_mul_comm, ← h4, Finset.sum_mul_sum]
      apply congr_arg (((N : ℂ) ^ 4)⁻¹ * ·)
      apply Finset.sum_congr rfl; intro p2 _
      apply Finset.sum_congr rfl; intro p2' _
      rw [← χ_sub, hQ_sub, χ_add]
    simp_rw [hnormSq]
    unfold E1
    have hN : (Fintype.card K : ℂ) = (N : ℂ) := rfl
    rw [hN]
    rw [← Finset.mul_sum]
    calc
      ((N : ℂ) ^ 2)⁻¹ * (((N : ℂ) ^ 4)⁻¹ *
          ∑ p1 : K × K, ∑ p2 : K × K, ∑ p2' : K × K,
            χ (Q α T (gen1 read h p2) - Q α T (gen1 read h p2')) *
            χ (∑ i : Fin h, γDiff p2 p2' i * gen1 read h p1 i))
          = ((N : ℂ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
              ((N : ℂ) ^ 2)⁻¹ * ∑ p1 : K × K,
                χ (Q α T (gen1 read h p2) - Q α T (gen1 read h p2')) *
                χ (∑ i : Fin h, γDiff p2 p2' i * gen1 read h p1 i) := by
            rw [mul_left_comm]
            congr 1
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p2 _
            rw [Finset.sum_comm, Finset.mul_sum]
      _ = ((N : ℂ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
            χ (Q α T (gen1 read h p2) - Q α T (gen1 read h p2')) *
            (((N : ℂ) ^ 2)⁻¹ * ∑ p1 : K × K, χ (∑ i : Fin h, γDiff p2 p2' i * gen1 read h p1 i)) := by
            congr 1
            apply Finset.sum_congr rfl; intro p2 _
            apply Finset.sum_congr rfl; intro p2' _
            rw [← Finset.mul_sum]; ring
  have havg_nn : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ p1 : K × K, ‖hIn p1‖ ^ 2 := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have havg_le : ((N : ℝ) ^ 2)⁻¹ * ∑ p1 : K × K, ‖hIn p1‖ ^ 2 ≤
      ε + ((N : ℝ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
        (if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℝ) else 0) := by
    have hnorm_eq : ((N : ℝ) ^ 2)⁻¹ * ∑ p1 : K × K, ‖hIn p1‖ ^ 2 =
        ‖((((N : ℝ) ^ 2)⁻¹ * ∑ p1 : K × K, ‖hIn p1‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg havg_nn]
    rw [hnorm_eq, hswap, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hbound_inner : ∀ p2 p2' : K × K,
        ‖χ (Q α T (gen1 read h p2) - Q α T (gen1 read h p2')) *
          E1 read h (fun r => χ (∑ i : Fin h, γDiff p2 p2' i * r i))‖ ≤
        ε + (if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℝ) else 0) := by
      intro p2 p2'
      rw [norm_mul, norm_χ, one_mul]
      split_ifs with hall
      · have hle1 : ‖E1 read h (fun r => χ (∑ i : Fin h, γDiff p2 p2' i * r i))‖ ≤ 1 := by
          unfold E1
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
          have hNpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
            exact_mod_cast Fintype.card_pos (α := K)
          calc
            ((Fintype.card K : ℝ) ^ 2)⁻¹ * ‖∑ p : K × K, χ (∑ i : Fin h, γDiff p2 p2' i * gen1 read h p i)‖
                ≤ ((Fintype.card K : ℝ) ^ 2)⁻¹ * ∑ p : K × K, ‖χ (∑ i : Fin h, γDiff p2 p2' i * gen1 read h p i)‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ = ((Fintype.card K : ℝ) ^ 2)⁻¹ * ((Fintype.card K : ℝ) ^ 2) := by
                  simp only [norm_χ, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                    nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
            _ = 1 := inv_mul_cancel₀ (by positivity)
        have hε0 : 0 ≤ ε := div_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg _)
        linarith
      · rw [add_zero]
        push Not at hall
        rcases hall with ⟨i0, hi0, hne⟩
        have hγne : γDiff p2 p2' ≠ 0 := by
          intro hzero
          have hval := congr_fun hzero i0
          have hi0T : i0 ∈ T := (Finset.mem_filter.mp hi0).1
          have hα0 : α i0 ≠ 0 := (Finset.mem_filter.mp hi0).2
          simp only [γDiff, hi0T, ↓reduceIte, Pi.zero_apply] at hval
          have h2ne : (2 : ZMod 3) ≠ 0 := by decide
          have hsubne : gen1 read h p2 i0 - gen1 read h p2' i0 ≠ 0 := sub_ne_zero.mpr hne
          exact mul_ne_zero (mul_ne_zero h2ne hα0) hsubne hval
        exact norm_E1_linear_le read hread h (γDiff p2 p2') hγne
    calc
      ((N : ℝ) ^ 4)⁻¹ * ‖∑ p2 : K × K, ∑ p2' : K × K,
          χ (Q α T (gen1 read h p2) - Q α T (gen1 read h p2')) *
          E1 read h (fun r => χ (∑ i : Fin h, γDiff p2 p2' i * r i))‖
          ≤ ((N : ℝ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
              (ε + if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℝ) else 0) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine le_trans (norm_sum_le _ _) ?_
            apply Finset.sum_le_sum; intro p2 _
            refine le_trans (norm_sum_le _ _) ?_
            apply Finset.sum_le_sum; intro p2' _
            exact hbound_inner p2 p2'
      _ = ε + ((N : ℝ) ^ 4)⁻¹ * ∑ p2 : K × K, ∑ p2' : K × K,
            (if ∀ i ∈ S, gen1 read h p2 i = gen1 read h p2' i then (1 : ℝ) else 0) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_prod, nsmul_eq_mul, mul_add]
            have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
            have hconst : ((N : ℝ) ^ 4)⁻¹ * (↑(N * N) * (↑(N * N) * ε)) = ε := by
              push_cast
              field_simp
            rw [hconst]
  have hcoll := collision_prob_le read hread h S
  linarith

lemma norm_Es_sub_Eu_Q_caseB {K : Type} [Field K] [Fintype K] [CharP K 3]
    (read : K →+ ZMod 3) (hread : read ≠ 0) (h c : ℕ)
    (hK : 64 * (h + 1) * 16 ^ c ≤ Fintype.card K)
    (T : Finset (Fin h)) (α : Fin h → ZMod 3)
    (hm : 64 * 16 ^ c < 3 ^ (T.filter (fun i => α i ≠ 0)).card) :
    ‖Es read h (fun r => χ (Q α T r)) - Eu h (fun r => χ (Q α T r))‖ ≤
      1 / (2 * (4 : ℝ) ^ c) := by
  let S : Finset (Fin h) := T.filter (fun i => α i ≠ 0)
  let m : ℕ := S.card
  let ε : ℝ := (h : ℝ) / (Fintype.card K : ℝ)
  have hε_nn : 0 ≤ ε := div_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg _)
  have hε_le : ε ≤ 1 / (64 * (16 : ℝ) ^ c) := by
    have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := K)
    have h16pos : (0 : ℝ) < 64 * (16 : ℝ) ^ c := by positivity
    rw [div_le_div_iff₀ hKpos h16pos]
    have hKreal : (64 * (h + 1) * 16 ^ c : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hK
    have h16nn : (0 : ℝ) ≤ (16 : ℝ) ^ c := by positivity
    nlinarith
  have hε_le1 : ε ≤ 1 := by
    have h16ge1 : (1 : ℝ) ≤ (16 : ℝ) ^ c := one_le_pow₀ (by norm_num)
    have h1 : 1 / (64 * (16 : ℝ) ^ c) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact le_trans hε_le h1
  have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
  have h3m_inv : ((3 : ℝ) ^ m)⁻¹ ≤ 1 / (64 * (16 : ℝ) ^ c) := by
    rw [one_div]
    apply inv_anti₀ (by positivity)
    exact_mod_cast le_of_lt hm
  have hEu_le : ‖Eu h (fun r => χ (Q α T r))‖ ≤ 1 / (8 * (4 : ℝ) ^ c) := by
    refine le_trans (norm_Eu_Q_le T α) ?_
    rw [one_div]
    apply inv_anti₀ (by positivity)
    have hsq : (8 * (4 : ℝ) ^ c) ^ 2 ≤ ((Real.sqrt 3) ^ m) ^ 2 := by
      have hl : (8 * (4 : ℝ) ^ c) ^ 2 = 64 * (16 : ℝ) ^ c := by
        rw [mul_pow, four_pow_sq]; ring
      have hr : ((Real.sqrt 3) ^ m) ^ 2 = (3 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [hl, hr]
      exact_mod_cast le_of_lt hm
    nlinarith [pow_nonneg (Real.sqrt_nonneg 3) m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) c]
  have hEs_le : ‖Es read h (fun r => χ (Q α T r))‖ ≤ 3 / (8 * (4 : ℝ) ^ c) := by
    have hsq1 : ‖Es read h (fun r => χ (Q α T r))‖ ^ 2 ≤ ε + ((3 : ℝ) ^ m)⁻¹ + ε ^ 2 :=
      norm_Es_Q_sq_le read hread h T α
    have hsq2 : ‖Es read h (fun r => χ (Q α T r))‖ ^ 2 ≤ (3 / (8 * (4 : ℝ) ^ c)) ^ 2 := by
      have hrhs : (3 / (8 * (4 : ℝ) ^ c)) ^ 2 = 9 / (64 * (16 : ℝ) ^ c) := by
        rw [div_pow, mul_pow, four_pow_sq]; ring
      rw [hrhs]
      have hpos : (0 : ℝ) < 64 * (16 : ℝ) ^ c := by positivity
      have h3le9 : 3 / (64 * (16 : ℝ) ^ c) ≤ 9 / (64 * (16 : ℝ) ^ c) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hpos)
      have h3eq : 3 / (64 * (16 : ℝ) ^ c) = 3 * (1 / (64 * (16 : ℝ) ^ c)) := by ring
      linarith
    have hnn1 : 0 ≤ ‖Es read h (fun r => χ (Q α T r))‖ := norm_nonneg _
    have hnn2 : 0 ≤ 3 / (8 * (4 : ℝ) ^ c) := by positivity
    nlinarith
  calc
    ‖Es read h (fun r => χ (Q α T r)) - Eu h (fun r => χ (Q α T r))‖
        ≤ ‖Es read h (fun r => χ (Q α T r))‖ + ‖Eu h (fun r => χ (Q α T r))‖ :=
          norm_sub_le _ _
    _ ≤ 3 / (8 * (4 : ℝ) ^ c) + 1 / (8 * (4 : ℝ) ^ c) := add_le_add hEs_le hEu_le
    _ = 1 / (2 * (4 : ℝ) ^ c) := by ring

lemma norm_Es_sub_Eu_Q_le {K : Type} [Field K] [Fintype K] [CharP K 3]
    (read : K →+ ZMod 3) (hread : read ≠ 0) (h c : ℕ)
    (hK : 64 * (h + 1) * 16 ^ c ≤ Fintype.card K)
    (T : Finset (Fin h)) (α : Fin h → ZMod 3) :
    ‖Es read h (fun r => χ (Q α T r)) - Eu h (fun r => χ (Q α T r))‖ ≤
      1 / (2 * (4 : ℝ) ^ c) := by
  by_cases hm : 3 ^ (T.filter (fun i => α i ≠ 0)).card ≤ 64 * 16 ^ c
  · exact norm_Es_sub_Eu_Q_caseA read hread h c hK T α hm
  · exact norm_Es_sub_Eu_Q_caseB read hread h c hK T α (Nat.lt_of_not_ge hm)

end QuadraticPRG

section MainProof

lemma passes_indicator_expand (h c : ℕ) (T : Finset (Fin h))
    (a : Fin c → Fin h → ZMod 3) (b : Fin c → ZMod 3) (r : Fin h → ZMod 3) :
    (if ∀ j : Fin c, b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0 then (1 : ℂ) else 0) =
      ∑ t : Fin c → ZMod 3,
        (∏ j : Fin c, indCoeff (t j)) *
        χ (∑ j : Fin c, t j * b j) *
        χ (∑ i ∈ T, (∑ j : Fin c, t j * a j i)) *
        χ (Q (fun i => ∑ j : Fin c, t j * a j i) T r) := by
  classical
  have hprod : (if ∀ j : Fin c, b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0 then (1 : ℂ) else 0) =
      ∏ j : Fin c, (if b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0 then (1 : ℂ) else 0) := by
    by_cases hp : ∀ j : Fin c, b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      push Not at hp
      rcases hp with ⟨j0, hj0⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j0)
      simp [hj0]
  rw [hprod]
  simp_rw [ind_ne_zero]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, ← χ_sum, mul_assoc, mul_assoc, ← χ_add, ← χ_add]
  congr 2
  have h1 : ∑ j : Fin c, t j * (b j + ∑ i : Fin h, a j i * shiftsU T r i) =
      (∑ j : Fin c, t j * b j) + ∑ i : Fin h, (∑ j : Fin c, t j * a j i) * shiftsU T r i := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h1]
  congr 1
  unfold shiftsU Q
  have h2 : ∑ i : Fin h, (∑ j : Fin c, t j * a j i) * (if i ∈ T then 1 + (r i) ^ 2 else r i) =
      (∑ i : Fin h, if i ∈ T then ∑ j : Fin c, t j * a j i else 0) +
      ∑ i : Fin h, if i ∈ T then (∑ j : Fin c, t j * a j i) * (r i) ^ 2 else
        (∑ j : Fin c, t j * a j i) * r i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> ring
  rw [h2]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : Finset.univ.filter (fun i => i ∈ T) = T := by ext i; simp
  rw [hfilt]

lemma main_proof :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ h c : ℕ, ∀ (K : Type) [Field K] [Fintype K] [CharP K 3],
      64*(h+1)*16^c ≤ Fintype.card K → ∀ read : K →+ ZMod 3, read ≠ 0 →
      let F := ZMod 3
      let V := Fin h → F
      let key := K × K × K × K
      let seeds := (Finset.univ : Finset key)
      let probe := fun (s : key) (i : Fin h) =>
        read (s.2.1 * s.1^i.val + s.2.2.2 * s.2.2.1^i.val)
      ∀ (T : Finset (Fin h)) (a : Fin c → Fin h → F) (b : Fin c → F),
        let passes := fun z : V => ∀ j : Fin c, b j + (∑ i : Fin h, a j i * z i) ≠ 0
        let shifts := fun (s : key) (i : Fin h) =>
          if i ∈ T then 1 + (probe s i)^2 else probe s i
        (∃ z : V, (∀ i ∈ T, z i ≠ 0) ∧ passes z) →
          (Fintype.card K)^4 ≤ (2*3^c) * (seeds.filter (fun s => passes (shifts s))).card := by
  intro h c K _ _ _ hK read hread F V key seeds probe T a b passes shifts hz
  let ps : ℝ := ((seeds.filter (fun s => passes (shifts s))).card : ℝ) / ((Fintype.card K : ℝ) ^ 4)
  let pu : ℝ := ((Finset.univ.filter (fun r : Fin h → ZMod 3 =>
    ∀ j : Fin c, b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0)).card : ℝ) / ((3 : ℝ) ^ h)
  let indP : (Fin h → ZMod 3) → ℂ := fun r =>
    if ∀ j : Fin c, b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0 then 1 else 0
  have hEs_ind : Es read h indP = (ps : ℂ) := by
    unfold Es indP
    dsimp only [ps]
    push_cast
    rw [div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    have hsh : shifts s = shiftsU T (probe s) := by
      ext i
      unfold shiftsU
      dsimp only [shifts]
      by_cases hi : i ∈ T <;> simp [hi]
    change (if passes (shiftsU T (probe s)) then (1 : ℂ) else 0) =
      if passes (shifts s) then 1 else 0
    rw [hsh]
  have hEu_ind : Eu h indP = (pu : ℂ) := by
    unfold Eu indP
    dsimp only [pu]
    push_cast
    rw [div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> simp
  have hdiff : Es read h indP - Eu h indP =
      ∑ t : Fin c → ZMod 3,
        (∏ j : Fin c, indCoeff (t j)) *
        χ (∑ j : Fin c, t j * b j) *
        χ (∑ i ∈ T, (∑ j : Fin c, t j * a j i)) *
        (Es read h (fun r => χ (Q (fun i => ∑ j : Fin c, t j * a j i) T r)) -
         Eu h (fun r => χ (Q (fun i => ∑ j : Fin c, t j * a j i) T r))) := by
    have hexp : indP = fun r => ∑ t : Fin c → ZMod 3,
        (∏ j : Fin c, indCoeff (t j)) *
        χ (∑ j : Fin c, t j * b j) *
        χ (∑ i ∈ T, (∑ j : Fin c, t j * a j i)) *
        χ (Q (fun i => ∑ j : Fin c, t j * a j i) T r) := by
      ext r
      exact passes_indicator_expand h c T a b r
    rw [hexp, Es_sum, Eu_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [Es_const_mul, Eu_const_mul, mul_sub]
  have hnorm_diff : ‖Es read h indP - Eu h indP‖ ≤ 1 / (2 * (3 : ℝ) ^ c) := by
    rw [hdiff]
    calc
      ‖∑ t : Fin c → ZMod 3,
          (∏ j : Fin c, indCoeff (t j)) *
          χ (∑ j : Fin c, t j * b j) *
          χ (∑ i ∈ T, (∑ j : Fin c, t j * a j i)) *
          (Es read h (fun r => χ (Q (fun i => ∑ j : Fin c, t j * a j i) T r)) -
           Eu h (fun r => χ (Q (fun i => ∑ j : Fin c, t j * a j i) T r)))‖
          ≤ ∑ t : Fin c → ZMod 3,
              ‖(∏ j : Fin c, indCoeff (t j)) *
                χ (∑ j : Fin c, t j * b j) *
                χ (∑ i ∈ T, (∑ j : Fin c, t j * a j i)) *
                (Es read h (fun r => χ (Q (fun i => ∑ j : Fin c, t j * a j i) T r)) -
                 Eu h (fun r => χ (Q (fun i => ∑ j : Fin c, t j * a j i) T r)))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ t : Fin c → ZMod 3, (∏ j : Fin c, ‖indCoeff (t j)‖) * (1 / (2 * (4 : ℝ) ^ c)) := by
            apply Finset.sum_le_sum
            intro t _
            rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_χ, norm_χ, mul_one, mul_one]
            exact mul_le_mul_of_nonneg_left
              (norm_Es_sub_Eu_Q_le read hread h c hK T (fun i => ∑ j : Fin c, t j * a j i))
              (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      _ = (∑ t : Fin c → ZMod 3, ∏ j : Fin c, ‖indCoeff (t j)‖) * (1 / (2 * (4 : ℝ) ^ c)) :=
            (Finset.sum_mul _ _ _).symm
      _ = (4 / 3 : ℝ) ^ c * (1 / (2 * (4 : ℝ) ^ c)) := by
            congr 1
            rw [← Fintype.prod_sum (fun (_ : Fin c) (u : ZMod 3) => ‖indCoeff u‖)]
            simp [sum_norm_indCoeff, div_pow]
      _ = 1 / (2 * (3 : ℝ) ^ c) := by
            rw [div_pow]
            have h4ne : (4 : ℝ) ^ c ≠ 0 := by positivity
            have h3ne : (3 : ℝ) ^ c ≠ 0 := by positivity
            field_simp
  have habs : |ps - pu| ≤ 1 / (2 * (3 : ℝ) ^ c) := by
    have heq : ‖Es read h indP - Eu h indP‖ = |ps - pu| := by
      rw [hEs_ind, hEu_ind, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rwa [heq] at hnorm_diff
  have hpu : 1 / ((3 : ℝ) ^ c) ≤ pu := by
    have hunif := uniform_passes_lower_bound h c T a b hz
    have hreal : (3 : ℝ) ^ h ≤ (3 : ℝ) ^ c *
        ((Finset.univ.filter (fun r : Fin h → ZMod 3 =>
          ∀ j : Fin c, b j + ∑ i : Fin h, a j i * shiftsU T r i ≠ 0)).card : ℝ) := by
      exact_mod_cast hunif
    dsimp only [pu]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hps : 1 / (2 * (3 : ℝ) ^ c) ≤ ps := by
    have hlow := (abs_sub_le_iff.mp habs).2
    have hhalf : 1 / ((3 : ℝ) ^ c) - 1 / (2 * (3 : ℝ) ^ c) = 1 / (2 * (3 : ℝ) ^ c) := by ring
    linarith
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) ^ 4 := by
    have hpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
    positivity
  have hfinal_real : ((Fintype.card K : ℝ) ^ 4) ≤
      (2 * (3 : ℝ) ^ c) * ((seeds.filter (fun s => passes (shifts s))).card : ℝ) := by
    dsimp only [ps] at hps
    rw [div_le_div_iff₀ (by positivity) hKpos] at hps
    linarith
  have hfinal_nat : (Fintype.card K) ^ 4 ≤ (2 * 3 ^ c) * (seeds.filter (fun s => passes (shifts s))).card := by
    exact_mod_cast hfinal_real
  convert hfinal_nat using 2
  exact congr_arg Finset.card (Finset.filter_congr_decidable _ _ _)

end MainProof

end PEqualNP.Outside.L_meta_61213_aux

theorem PEqualNP.Outside.L_meta_61213 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ h c : ℕ, ∀ (K : Type) [Field K] [Fintype K] [CharP K 3],
    64*(h+1)*16^c ≤ Fintype.card K → ∀ read : K →+ ZMod 3, read ≠ 0 →
    let F := ZMod 3
    let V := Fin h → F
    let key := K × K × K × K
    let seeds := (Finset.univ : Finset key)
    let probe := fun (s : key) (i : Fin h) =>
      read (s.2.1 * s.1^i.val + s.2.2.2 * s.2.2.1^i.val)
    ∀ (T : Finset (Fin h)) (a : Fin c → Fin h → F) (b : Fin c → F),
      let passes := fun z : V => ∀ j : Fin c, b j + (∑ i : Fin h, a j i * z i) ≠ 0
      let shifts := fun (s : key) (i : Fin h) =>
        if i ∈ T then 1 + (probe s i)^2 else probe s i
      (∃ z : V, (∀ i ∈ T, z i ≠ 0) ∧ passes z) →
        (Fintype.card K)^4 ≤ (2*3^c) * (seeds.filter (fun s => passes (shifts s))).card
  ) := by
  exact PEqualNP.Outside.L_meta_61213_aux.main_proof

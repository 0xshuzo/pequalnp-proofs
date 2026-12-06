import Mathlib

namespace PEqualNP.Outside.L_lib_1869_aux

open Finset

private def Good (t : ℕ) (a : ℚ) (w : List Bool → ℚ) : Prop :=
  w [] = 1 ∧ (∀ z, 0 ≤ w z) ∧
  ∀ z : List Bool, z.length < t →
    w (false :: z) + w (true :: z) = w z ∧
    a * w z ≤ w (false :: z) ∧ a * w z ≤ w (true :: z)

private def disagreement (t : ℕ) (w v : List Bool → ℚ) : ℚ :=
  ∑ x : Fin t → Bool, w (List.ofFn x) * v ((List.ofFn x).map Bool.not)

private theorem disagreement_succ (t : ℕ) (w v : List Bool → ℚ) :
    disagreement (t + 1) w v =
      ∑ x : Fin t → Bool,
        (w (false :: List.ofFn x) * v (true :: (List.ofFn x).map Bool.not) +
          w (true :: List.ofFn x) * v (false :: (List.ofFn x).map Bool.not)) := by
  let e : ((Fin t → Bool) × Bool) ≃ (Fin (t + 1) → Bool) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Bool))
  calc
    _ = ∑ x : (Fin t → Bool) × Bool,
      w (List.ofFn (e x)) * v ((List.ofFn (e x)).map Bool.not) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      simp [e, Fin.consEquiv_apply, List.ofFn_succ, add_comm]

private theorem local_bound (a u₀ u₁ v₀ v₁ u v : ℚ)
    (hu : u₀ + u₁ = u) (hv : v₀ + v₁ = v)
    (hu₀ : a * u ≤ u₀) (hu₁ : a * u ≤ u₁)
    (hv₀ : a * v ≤ v₀) (hv₁ : a * v ≤ v₁) :
    2 * a * (1 - a) * (u * v) ≤ u₀ * v₁ + u₁ * v₀ := by
  calc
    _ ≤ 2 * a * (1 - a) * (u * v) +
        ((u₀ - a * u) * (v₁ - a * v) + (u₁ - a * u) * (v₀ - a * v)) :=
      le_add_of_nonneg_right (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hu₀) (sub_nonneg.mpr hv₁))
        (mul_nonneg (sub_nonneg.mpr hu₁) (sub_nonneg.mpr hv₀)))
    _ = _ := by rw [← hu, ← hv]; ring

private theorem lower_bound (a : ℚ) (ha : 0 ≤ a) (hlarge : a ≤ 1 / 2)
    (w v : List Bool → ℚ) (t : ℕ) (hw : Good t a w) (hv : Good t a v) :
    (2 * a * (1 - a)) ^ t ≤ disagreement t w v := by
  induction t with
  | zero =>
    simp [disagreement, hw.1, hv.1]
  | succ t ih =>
    have hw' : Good t a w :=
      ⟨hw.1, hw.2.1, fun z hz => hw.2.2 z (Nat.lt_succ_of_lt hz)⟩
    have hv' : Good t a v :=
      ⟨hv.1, hv.2.1, fun z hz => hv.2.2 z (Nat.lt_succ_of_lt hz)⟩
    have hfactor : 0 ≤ 2 * a * (1 - a) :=
      mul_nonneg (mul_nonneg (by norm_num) ha) (by linarith)
    calc
      _ = (2 * a * (1 - a)) * (2 * a * (1 - a)) ^ t := pow_succ' _ _
      _ ≤ (2 * a * (1 - a)) * disagreement t w v :=
        mul_le_mul_of_nonneg_left (ih hw' hv') hfactor
      _ = ∑ x : Fin t → Bool,
          (2 * a * (1 - a)) * (w (List.ofFn x) * v ((List.ofFn x).map Bool.not)) := by
        rw [disagreement, mul_sum]
      _ ≤ _ := by
        rw [disagreement_succ]
        apply sum_le_sum
        intro x _
        have h₁ := hw.2.2 (List.ofFn x) (by simp)
        have h₂ := hv.2.2 ((List.ofFn x).map Bool.not) (by simp)
        exact local_bound a _ _ _ _ _ _ h₁.1 h₂.1 h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2

private def mass (a : ℚ) : List Bool → ℚ
  | [] => 1
  | b :: z => (if b then 1 - a else a) * mass a z

private theorem mass_nonnegative (a : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ 1 - a) :
    ∀ z, 0 ≤ mass a z := by
  intro z
  induction z with
  | nil => norm_num [mass]
  | cons b z ih =>
    cases b
    · exact mul_nonneg ha ih
    · exact mul_nonneg hb ih

private theorem mass_good (a : ℚ) (ha : 0 ≤ a) (hb : a ≤ 1 / 2) (t : ℕ) :
    Good t a (mass a) := by
  have hn := mass_nonnegative a ha (by linarith)
  refine ⟨rfl, hn, ?_⟩
  intro z _
  change a * mass a z + (1 - a) * mass a z = mass a z ∧
    a * mass a z ≤ a * mass a z ∧ a * mass a z ≤ (1 - a) * mass a z
  exact ⟨by ring, le_rfl, mul_le_mul_of_nonneg_right (by linarith) (hn z)⟩

private theorem mass_attains (a : ℚ) (t : ℕ) :
    disagreement t (mass a) (mass a) = (2 * a * (1 - a)) ^ t := by
  induction t with
  | zero => simp [disagreement, mass]
  | succ t ih =>
    rw [disagreement_succ, pow_succ', ← ih, disagreement, mul_sum]
    apply sum_congr rfl
    intro x _
    change
      a * mass a (List.ofFn x) * ((1 - a) * mass a ((List.ofFn x).map Bool.not)) +
        (1 - a) * mass a (List.ofFn x) * (a * mass a ((List.ofFn x).map Bool.not)) =
        2 * a * (1 - a) * (mass a (List.ofFn x) * mass a ((List.ofFn x).map Bool.not))
    ring

theorem exact_bound (t : ℕ) (a : ℚ) (ha : 0 ≤ a) (hb : a ≤ 1 / 2) :
    (∀ w v, Good t a w → Good t a v → (2 * a * (1 - a)) ^ t ≤ disagreement t w v) ∧
      ∃ w, Good t a w ∧ disagreement t w w = (2 * a * (1 - a)) ^ t :=
  ⟨fun w v => lower_bound a ha hb w v t, ⟨mass a, mass_good a ha hb t, mass_attains a t⟩⟩

end PEqualNP.Outside.L_lib_1869_aux

theorem PEqualNP.Outside.L_lib_1869 :
  ∀ (t : ℕ) (a : ℚ), 0 ≤ a → a ≤ 1/2 →
    let good := fun (w : List Bool → ℚ) => w [] = 1 ∧ (∀ z, 0 ≤ w z) ∧
      ∀ z : List Bool, z.length < t →
        w (false :: z) + w (true :: z) = w z ∧
        a*w z ≤ w (false :: z) ∧ a*w z ≤ w (true :: z)
    let disagree := fun (w v : List Bool → ℚ) =>
      ∑ x : Fin t → Bool, w (List.ofFn x) * v ((List.ofFn x).map Bool.not)
    (∀ w v, good w → good v → (2*a*(1-a))^t ≤ disagree w v) ∧
      ∃ w, good w ∧ disagree w w = (2*a*(1-a))^t := by
  exact PEqualNP.Outside.L_lib_1869_aux.exact_bound

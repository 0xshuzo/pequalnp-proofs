import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_078_aux

open Matrix in
lemma eval_perm (n : ℕ) (y : Fin n × Fin n → ℂ) :
    MvPolynomial.eval y (PEqualNP.Gct.permPoly ℂ n) = (Matrix.of fun i j => y (i, j)).permanent := by
  simp [PEqualNP.Gct.permPoly, Matrix.permanent, Matrix.mvPolynomialX_apply]

def sw (k : ℕ) (j : Fin (2 * k)) : Fin (2 * k) :=
  if h : j.val < k then ⟨j.val + k, by omega⟩ else ⟨j.val - k, by omega⟩

lemma sw_invol (k : ℕ) : Function.Involutive (sw k) := by
  intro j
  apply Fin.ext
  unfold sw
  by_cases h : j.val < k
  · simp [h]
  · have : j.val - k < k := by omega
    simp [h, this]; omega

def half (k : ℕ) (j : Fin (2 * k)) : Fin k :=
  if h : j.val < k then ⟨j.val, h⟩ else ⟨j.val - k, by omega⟩

lemma half_sw (k : ℕ) (j : Fin (2 * k)) : half k (sw k j) = half k j := by
  apply Fin.ext
  unfold half sw
  by_cases h : j.val < k
  · simp [h]
  · have : j.val - k < k := by omega
    simp [h, this]

def sg (k : ℕ) (i j : Fin (2 * k)) : ℂ := if i.val = 0 ∧ k ≤ j.val then -1 else 1

lemma sg_ne (k : ℕ) (i j : Fin (2 * k)) : sg k i j ≠ 0 := by
  unfold sg; split_ifs <;> norm_num

lemma sg_sw (k : ℕ) (i j : Fin (2 * k)) :
    sg k i (sw k j) = (if i.val = 0 then -1 else 1) * sg k i j := by
  unfold sg sw
  by_cases h : j.val < k
  · by_cases hi : i.val = 0
    · have h2 : ¬ k ≤ j.val := by omega
      simp [h, hi, h2]
    · simp [hi]
  · by_cases hi : i.val = 0
    · have h2 : k ≤ j.val := by omega
      have h3 : ¬ k ≤ j.val - k := by omega
      simp [h, hi, h2, h3]
    · simp [hi]

def phi (k : ℕ) : (Fin (2 * k) × Fin k → ℂ) →ₗ[ℂ] (Fin (2 * k) × Fin (2 * k) → ℂ) where
  toFun u := fun c => sg k c.1 c.2 * u (c.1, half k c.2)
  map_add' u v := by funext c; simp [mul_add]
  map_smul' a u := by funext c; simp; ring

lemma phi_inj (k : ℕ) : Function.Injective (phi k) := by
  intro u v h
  funext c
  have h1 := congrFun h (c.1, ⟨c.2.val, by have := c.2.isLt; omega⟩)
  have hh : half k (⟨c.2.val, by have := c.2.isLt; omega⟩ : Fin (2 * k)) = c.2 := by
    apply Fin.ext; simp [half]
  have hs : sg k c.1 (⟨c.2.val, by have := c.2.isLt; omega⟩ : Fin (2 * k)) = 1 := by
    have := c.2.isLt
    unfold sg; rw [if_neg]; simp
  simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, hh, hs, one_mul] at h1
  exact h1

lemma perm_phi (k : ℕ) (hk : 1 ≤ k) (u : Fin (2 * k) × Fin k → ℂ) :
    (Matrix.of fun i j => phi k u (i, j)).permanent = 0 := by
  set M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ := Matrix.of fun i j => phi k u (i, j) with hM
  have e : M.submatrix id ((sw_invol k).toPerm (sw k)) =
      M.updateRow (⟨0, by omega⟩ : Fin (2 * k)) ((-1 : ℂ) • M ⟨0, by omega⟩) := by
    ext i j
    by_cases hi : i = (⟨0, by omega⟩ : Fin (2 * k))
    · subst hi
      simp [hM, phi, half_sw, sg_sw]
    · have hi' : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hM, phi, half_sw, sg_sw, Matrix.updateRow_ne hi, hi']
  have h1 := Matrix.permanent_permute_rows ((sw_invol k).toPerm (sw k)) M
  rw [e, Matrix.permanent_updateRow_smul, Matrix.updateRow_eq_self] at h1
  linear_combination (-1 / 2 : ℂ) * h1

end PEqualNP.Outside.L_gct_078_aux

open PEqualNP.Outside.L_gct_078_aux in
theorem PEqualNP.Outside.L_gct_078 : (∀ k : ℕ, 1 ≤ k → ∃ y : Fin (2 * k) × Fin (2 * k) → ℂ, (∀ c, y c ≠ 0) ∧ MvPolynomial.eval y (PEqualNP.Gct.permPoly ℂ (2 * k)) = 0 ∧ ∃ L : Submodule ℂ (Fin (2 * k) × Fin (2 * k) → ℂ), 2 * k ^ 2 ≤ Module.finrank ℂ L ∧ ∀ t ∈ L, MvPolynomial.eval (y + t) (PEqualNP.Gct.permPoly ℂ (2 * k)) = 0) := by
  intro k hk
  refine ⟨phi k (fun _ => 1), ?_, ?_, LinearMap.range (phi k), ?_, ?_⟩
  · intro c
    simp [phi, sg_ne]
  · rw [eval_perm]; exact perm_phi k hk _
  · rw [LinearMap.finrank_range_of_inj (phi_inj k)]
    simp [Module.finrank_fintype_fun_eq_card]
    ring_nf; rfl
  · rintro t ⟨u, rfl⟩
    rw [← map_add, eval_perm]; exact perm_phi k hk _

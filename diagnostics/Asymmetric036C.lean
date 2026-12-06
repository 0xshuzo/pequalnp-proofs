import PEqualNP.Defs

namespace Real036
open Finset
theorem sum_perm_succ {n : ℕ} (g : Equiv.Perm (Fin (n + 1)) → ℂ) :
    ∑ σ, g σ = ∑ a : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      g (Equiv.Perm.decomposeFin.symm (a, τ)) := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]

theorem sum_perm_four (z : Fin 4 × Fin 4 → ℂ) :
    ∑ σ : Equiv.Perm (Fin 4), ∏ i, z (σ i, i) =
      z (0, 0) * z (1, 1) * z (2, 2) * z (3, 3) +
      z (0, 0) * z (1, 1) * z (3, 2) * z (2, 3) +
      z (0, 0) * z (2, 1) * z (1, 2) * z (3, 3) +
      z (0, 0) * z (2, 1) * z (3, 2) * z (1, 3) +
      z (0, 0) * z (3, 1) * z (1, 2) * z (2, 3) +
      z (0, 0) * z (3, 1) * z (2, 2) * z (1, 3) +
      z (1, 0) * z (0, 1) * z (2, 2) * z (3, 3) +
      z (1, 0) * z (0, 1) * z (3, 2) * z (2, 3) +
      z (1, 0) * z (2, 1) * z (0, 2) * z (3, 3) +
      z (1, 0) * z (2, 1) * z (3, 2) * z (0, 3) +
      z (1, 0) * z (3, 1) * z (0, 2) * z (2, 3) +
      z (1, 0) * z (3, 1) * z (2, 2) * z (0, 3) +
      z (2, 0) * z (0, 1) * z (1, 2) * z (3, 3) +
      z (2, 0) * z (0, 1) * z (3, 2) * z (1, 3) +
      z (2, 0) * z (1, 1) * z (0, 2) * z (3, 3) +
      z (2, 0) * z (1, 1) * z (3, 2) * z (0, 3) +
      z (2, 0) * z (3, 1) * z (0, 2) * z (1, 3) +
      z (2, 0) * z (3, 1) * z (1, 2) * z (0, 3) +
      z (3, 0) * z (0, 1) * z (1, 2) * z (2, 3) +
      z (3, 0) * z (0, 1) * z (2, 2) * z (1, 3) +
      z (3, 0) * z (1, 1) * z (0, 2) * z (2, 3) +
      z (3, 0) * z (1, 1) * z (2, 2) * z (0, 3) +
      z (3, 0) * z (2, 1) * z (0, 2) * z (1, 3) +
      z (3, 0) * z (2, 1) * z (1, 2) * z (0, 3)
 := by
  rw [sum_perm_succ]
  simp only [sum_perm_succ (n := 2), sum_perm_succ (n := 1), sum_perm_succ (n := 0)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Fintype.sum_unique]
  simp (config := { decide := true }) [Equiv.swap_apply_def]
  ring

theorem eval_perm_four (z : Fin 4 × Fin 4 → ℂ) :
    MvPolynomial.eval z (PEqualNP.Gct.permPoly ℂ 4) =
      z (0, 0) * z (1, 1) * z (2, 2) * z (3, 3) +
      z (0, 0) * z (1, 1) * z (3, 2) * z (2, 3) +
      z (0, 0) * z (2, 1) * z (1, 2) * z (3, 3) +
      z (0, 0) * z (2, 1) * z (3, 2) * z (1, 3) +
      z (0, 0) * z (3, 1) * z (1, 2) * z (2, 3) +
      z (0, 0) * z (3, 1) * z (2, 2) * z (1, 3) +
      z (1, 0) * z (0, 1) * z (2, 2) * z (3, 3) +
      z (1, 0) * z (0, 1) * z (3, 2) * z (2, 3) +
      z (1, 0) * z (2, 1) * z (0, 2) * z (3, 3) +
      z (1, 0) * z (2, 1) * z (3, 2) * z (0, 3) +
      z (1, 0) * z (3, 1) * z (0, 2) * z (2, 3) +
      z (1, 0) * z (3, 1) * z (2, 2) * z (0, 3) +
      z (2, 0) * z (0, 1) * z (1, 2) * z (3, 3) +
      z (2, 0) * z (0, 1) * z (3, 2) * z (1, 3) +
      z (2, 0) * z (1, 1) * z (0, 2) * z (3, 3) +
      z (2, 0) * z (1, 1) * z (3, 2) * z (0, 3) +
      z (2, 0) * z (3, 1) * z (0, 2) * z (1, 3) +
      z (2, 0) * z (3, 1) * z (1, 2) * z (0, 3) +
      z (3, 0) * z (0, 1) * z (1, 2) * z (2, 3) +
      z (3, 0) * z (0, 1) * z (2, 2) * z (1, 3) +
      z (3, 0) * z (1, 1) * z (0, 2) * z (2, 3) +
      z (3, 0) * z (1, 1) * z (2, 2) * z (0, 3) +
      z (3, 0) * z (2, 1) * z (0, 2) * z (1, 3) +
      z (3, 0) * z (2, 1) * z (1, 2) * z (0, 3)
 := by
  rw [← sum_perm_four]
  simp [PEqualNP.Gct.permPoly, Matrix.permanent, Matrix.mvPolynomialX_apply]

noncomputable section
abbrev E := Fin 4 × Fin 4 → ℂ
def base : E := fun p => ![![2, 2, 2, 2], ![1, 1, 2, 2], ![1, 1, 3, 1], ![2, 1, 3, -6]] p.1 p.2
def f (v : E) : ℂ := MvPolynomial.eval (base+v) (PEqualNP.Gct.permPoly ℂ 4)
theorem origin : MvPolynomial.eval base (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
  rw [eval_perm_four]; norm_num [base]
def lin (v : E) : ℂ :=
  (-13) * v (0, 0) +
  (-5) * v (0, 1) +
  (-3) * v (0, 2) +
  (21) * v (0, 3) +
  (-28) * v (1, 0) +
  (-20) * v (1, 1) +
  (-12) * v (1, 2) +
  (36) * v (1, 3) +
  (-10) * v (2, 0) +
  (-2) * v (2, 1) +
  (-6) * v (2, 2) +
  (30) * v (2, 3) +
  (32) * v (3, 0) +
  (32) * v (3, 1) +
  (16) * v (3, 2) +
  (24) * v (3, 3)
def quad (v : E) : ℂ :=
  (-15) * v (0, 0) * v (1, 1) +
  (-5) * v (0, 0) * v (1, 2) +
  (6) * v (0, 0) * v (1, 3) +
  (-6) * v (0, 0) * v (2, 1) +
  (-4) * v (0, 0) * v (2, 2) +
  (5) * v (0, 0) * v (2, 3) +
  (8) * v (0, 0) * v (3, 1) +
  (3) * v (0, 0) * v (3, 2) +
  (5) * v (0, 0) * v (3, 3) +
  (-15) * v (0, 1) * v (1, 0) +
  (-4) * v (0, 1) * v (1, 2) +
  (9) * v (0, 1) * v (1, 3) +
  (-6) * v (0, 1) * v (2, 0) +
  (-2) * v (0, 1) * v (2, 2) +
  (7) * v (0, 1) * v (2, 3) +
  (8) * v (0, 1) * v (3, 0) +
  (3) * v (0, 1) * v (3, 2) +
  (5) * v (0, 1) * v (3, 3) +
  (-5) * v (0, 2) * v (1, 0) +
  (-4) * v (0, 2) * v (1, 1) +
  (3) * v (0, 2) * v (1, 3) +
  (-4) * v (0, 2) * v (2, 0) +
  (-2) * v (0, 2) * v (2, 1) +
  (3) * v (0, 2) * v (2, 3) +
  (3) * v (0, 2) * v (3, 0) +
  (3) * v (0, 2) * v (3, 1) +
  (2) * v (0, 2) * v (3, 3) +
  (6) * v (0, 3) * v (1, 0) +
  (9) * v (0, 3) * v (1, 1) +
  (3) * v (0, 3) * v (1, 2) +
  (5) * v (0, 3) * v (2, 0) +
  (7) * v (0, 3) * v (2, 1) +
  (3) * v (0, 3) * v (2, 2) +
  (5) * v (0, 3) * v (3, 0) +
  (5) * v (0, 3) * v (3, 1) +
  (2) * v (0, 3) * v (3, 2) +
  (-6) * v (1, 0) * v (2, 1) +
  (-10) * v (1, 0) * v (2, 2) +
  (8) * v (1, 0) * v (2, 3) +
  (8) * v (1, 0) * v (3, 1) +
  (4) * v (1, 0) * v (3, 2) +
  (8) * v (1, 0) * v (3, 3) +
  (-6) * v (1, 1) * v (2, 0) +
  (-8) * v (1, 1) * v (2, 2) +
  (10) * v (1, 1) * v (2, 3) +
  (8) * v (1, 1) * v (3, 0) +
  (4) * v (1, 1) * v (3, 2) +
  (8) * v (1, 1) * v (3, 3) +
  (-10) * v (1, 2) * v (2, 0) +
  (-8) * v (1, 2) * v (2, 1) +
  (6) * v (1, 2) * v (2, 3) +
  (4) * v (1, 2) * v (3, 0) +
  (4) * v (1, 2) * v (3, 1) +
  (4) * v (1, 2) * v (3, 3) +
  (8) * v (1, 3) * v (2, 0) +
  (10) * v (1, 3) * v (2, 1) +
  (6) * v (1, 3) * v (2, 2) +
  (8) * v (1, 3) * v (3, 0) +
  (8) * v (1, 3) * v (3, 1) +
  (4) * v (1, 3) * v (3, 2) +
  (8) * v (2, 0) * v (3, 1) +
  (6) * v (2, 0) * v (3, 2) +
  (6) * v (2, 0) * v (3, 3) +
  (8) * v (2, 1) * v (3, 0) +
  (6) * v (2, 1) * v (3, 2) +
  (6) * v (2, 1) * v (3, 3) +
  (6) * v (2, 2) * v (3, 0) +
  (6) * v (2, 2) * v (3, 1) +
  (4) * v (2, 2) * v (3, 3) +
  (6) * v (2, 3) * v (3, 0) +
  (6) * v (2, 3) * v (3, 1) +
  (4) * v (2, 3) * v (3, 2)
def cub (v : E) : ℂ :=
  (-6) * v (0, 0) * v (1, 1) * v (2, 2) +
  (3) * v (0, 0) * v (1, 1) * v (2, 3) +
  v (0, 0) * v (1, 1) * v (3, 2) +
  (3) * v (0, 0) * v (1, 1) * v (3, 3) +
  (-6) * v (0, 0) * v (1, 2) * v (2, 1) +
  v (0, 0) * v (1, 2) * v (2, 3) +
  v (0, 0) * v (1, 2) * v (3, 1) +
  v (0, 0) * v (1, 2) * v (3, 3) +
  (3) * v (0, 0) * v (1, 3) * v (2, 1) +
  v (0, 0) * v (1, 3) * v (2, 2) +
  (3) * v (0, 0) * v (1, 3) * v (3, 1) +
  v (0, 0) * v (1, 3) * v (3, 2) +
  (2) * v (0, 0) * v (2, 1) * v (3, 2) +
  (2) * v (0, 0) * v (2, 1) * v (3, 3) +
  (2) * v (0, 0) * v (2, 2) * v (3, 1) +
  v (0, 0) * v (2, 2) * v (3, 3) +
  (2) * v (0, 0) * v (2, 3) * v (3, 1) +
  v (0, 0) * v (2, 3) * v (3, 2) +
  (-6) * v (0, 1) * v (1, 0) * v (2, 2) +
  (3) * v (0, 1) * v (1, 0) * v (2, 3) +
  v (0, 1) * v (1, 0) * v (3, 2) +
  (3) * v (0, 1) * v (1, 0) * v (3, 3) +
  (-6) * v (0, 1) * v (1, 2) * v (2, 0) +
  (2) * v (0, 1) * v (1, 2) * v (2, 3) +
  v (0, 1) * v (1, 2) * v (3, 0) +
  v (0, 1) * v (1, 2) * v (3, 3) +
  (3) * v (0, 1) * v (1, 3) * v (2, 0) +
  (2) * v (0, 1) * v (1, 3) * v (2, 2) +
  (3) * v (0, 1) * v (1, 3) * v (3, 0) +
  v (0, 1) * v (1, 3) * v (3, 2) +
  (2) * v (0, 1) * v (2, 0) * v (3, 2) +
  (2) * v (0, 1) * v (2, 0) * v (3, 3) +
  (2) * v (0, 1) * v (2, 2) * v (3, 0) +
  v (0, 1) * v (2, 2) * v (3, 3) +
  (2) * v (0, 1) * v (2, 3) * v (3, 0) +
  v (0, 1) * v (2, 3) * v (3, 2) +
  (-6) * v (0, 2) * v (1, 0) * v (2, 1) +
  v (0, 2) * v (1, 0) * v (2, 3) +
  v (0, 2) * v (1, 0) * v (3, 1) +
  v (0, 2) * v (1, 0) * v (3, 3) +
  (-6) * v (0, 2) * v (1, 1) * v (2, 0) +
  (2) * v (0, 2) * v (1, 1) * v (2, 3) +
  v (0, 2) * v (1, 1) * v (3, 0) +
  v (0, 2) * v (1, 1) * v (3, 3) +
  v (0, 2) * v (1, 3) * v (2, 0) +
  (2) * v (0, 2) * v (1, 3) * v (2, 1) +
  v (0, 2) * v (1, 3) * v (3, 0) +
  v (0, 2) * v (1, 3) * v (3, 1) +
  (2) * v (0, 2) * v (2, 0) * v (3, 1) +
  v (0, 2) * v (2, 0) * v (3, 3) +
  (2) * v (0, 2) * v (2, 1) * v (3, 0) +
  v (0, 2) * v (2, 1) * v (3, 3) +
  v (0, 2) * v (2, 3) * v (3, 0) +
  v (0, 2) * v (2, 3) * v (3, 1) +
  (3) * v (0, 3) * v (1, 0) * v (2, 1) +
  v (0, 3) * v (1, 0) * v (2, 2) +
  (3) * v (0, 3) * v (1, 0) * v (3, 1) +
  v (0, 3) * v (1, 0) * v (3, 2) +
  (3) * v (0, 3) * v (1, 1) * v (2, 0) +
  (2) * v (0, 3) * v (1, 1) * v (2, 2) +
  (3) * v (0, 3) * v (1, 1) * v (3, 0) +
  v (0, 3) * v (1, 1) * v (3, 2) +
  v (0, 3) * v (1, 2) * v (2, 0) +
  (2) * v (0, 3) * v (1, 2) * v (2, 1) +
  v (0, 3) * v (1, 2) * v (3, 0) +
  v (0, 3) * v (1, 2) * v (3, 1) +
  (2) * v (0, 3) * v (2, 0) * v (3, 1) +
  v (0, 3) * v (2, 0) * v (3, 2) +
  (2) * v (0, 3) * v (2, 1) * v (3, 0) +
  v (0, 3) * v (2, 1) * v (3, 2) +
  v (0, 3) * v (2, 2) * v (3, 0) +
  v (0, 3) * v (2, 2) * v (3, 1) +
  (2) * v (1, 0) * v (2, 1) * v (3, 2) +
  (2) * v (1, 0) * v (2, 1) * v (3, 3) +
  (2) * v (1, 0) * v (2, 2) * v (3, 1) +
  (2) * v (1, 0) * v (2, 2) * v (3, 3) +
  (2) * v (1, 0) * v (2, 3) * v (3, 1) +
  (2) * v (1, 0) * v (2, 3) * v (3, 2) +
  (2) * v (1, 1) * v (2, 0) * v (3, 2) +
  (2) * v (1, 1) * v (2, 0) * v (3, 3) +
  (2) * v (1, 1) * v (2, 2) * v (3, 0) +
  (2) * v (1, 1) * v (2, 2) * v (3, 3) +
  (2) * v (1, 1) * v (2, 3) * v (3, 0) +
  (2) * v (1, 1) * v (2, 3) * v (3, 2) +
  (2) * v (1, 2) * v (2, 0) * v (3, 1) +
  (2) * v (1, 2) * v (2, 0) * v (3, 3) +
  (2) * v (1, 2) * v (2, 1) * v (3, 0) +
  (2) * v (1, 2) * v (2, 1) * v (3, 3) +
  (2) * v (1, 2) * v (2, 3) * v (3, 0) +
  (2) * v (1, 2) * v (2, 3) * v (3, 1) +
  (2) * v (1, 3) * v (2, 0) * v (3, 1) +
  (2) * v (1, 3) * v (2, 0) * v (3, 2) +
  (2) * v (1, 3) * v (2, 1) * v (3, 0) +
  (2) * v (1, 3) * v (2, 1) * v (3, 2) +
  (2) * v (1, 3) * v (2, 2) * v (3, 0) +
  (2) * v (1, 3) * v (2, 2) * v (3, 1)
def top4 (v : E) : ℂ :=
  v (0, 0) * v (1, 1) * v (2, 2) * v (3, 3) +
  v (0, 0) * v (1, 1) * v (2, 3) * v (3, 2) +
  v (0, 0) * v (1, 2) * v (2, 1) * v (3, 3) +
  v (0, 0) * v (1, 2) * v (2, 3) * v (3, 1) +
  v (0, 0) * v (1, 3) * v (2, 1) * v (3, 2) +
  v (0, 0) * v (1, 3) * v (2, 2) * v (3, 1) +
  v (0, 1) * v (1, 0) * v (2, 2) * v (3, 3) +
  v (0, 1) * v (1, 0) * v (2, 3) * v (3, 2) +
  v (0, 1) * v (1, 2) * v (2, 0) * v (3, 3) +
  v (0, 1) * v (1, 2) * v (2, 3) * v (3, 0) +
  v (0, 1) * v (1, 3) * v (2, 0) * v (3, 2) +
  v (0, 1) * v (1, 3) * v (2, 2) * v (3, 0) +
  v (0, 2) * v (1, 0) * v (2, 1) * v (3, 3) +
  v (0, 2) * v (1, 0) * v (2, 3) * v (3, 1) +
  v (0, 2) * v (1, 1) * v (2, 0) * v (3, 3) +
  v (0, 2) * v (1, 1) * v (2, 3) * v (3, 0) +
  v (0, 2) * v (1, 3) * v (2, 0) * v (3, 1) +
  v (0, 2) * v (1, 3) * v (2, 1) * v (3, 0) +
  v (0, 3) * v (1, 0) * v (2, 1) * v (3, 2) +
  v (0, 3) * v (1, 0) * v (2, 2) * v (3, 1) +
  v (0, 3) * v (1, 1) * v (2, 0) * v (3, 2) +
  v (0, 3) * v (1, 1) * v (2, 2) * v (3, 0) +
  v (0, 3) * v (1, 2) * v (2, 0) * v (3, 1) +
  v (0, 3) * v (1, 2) * v (2, 1) * v (3, 0)
theorem taylor (v : E) (c : ℂ) : f (c • v) =
    0 + c * lin v + c^2 * quad v + c^3 * cub v + c^4 * top4 v := by
  simp [f, eval_perm_four, base, lin, quad, cub, top4]
  <;> ring

theorem firstTwo (L : Submodule ℂ E) (h : ∀ v ∈ L, f v = 0) (v : E) (hv : v ∈ L) :
    lin v = 0 ∧ quad v = 0 := by
  have eqn (c : ℂ) := (taylor v c).symm.trans (h (c • v) (L.smul_mem c hv))
  have h1 := eqn 1
  have hm := eqn (-1)
  have h2 := eqn 2
  have hn := eqn (-2)
  constructor
  · linear_combination (8 * h1 - 8 * hm - h2 + hn) / 12
  · linear_combination (16 * h1 + 16 * hm - h2 - hn) / 24

def kern (p q : Fin 4 × Fin 4) : ℂ :=
  ![![![![0, 0, 0, 0], ![0, -15, -5, 6], ![0, -6, -4, 5], ![0, 8, 3, 5]] q.1 q.2, ![![0, 0, 0, 0], ![-15, 0, -4, 9], ![-6, 0, -2, 7], ![8, 0, 3, 5]] q.1 q.2, ![![0, 0, 0, 0], ![-5, -4, 0, 3], ![-4, -2, 0, 3], ![3, 3, 0, 2]] q.1 q.2, ![![0, 0, 0, 0], ![6, 9, 3, 0], ![5, 7, 3, 0], ![5, 5, 2, 0]] q.1 q.2], ![![![0, -15, -5, 6], ![0, 0, 0, 0], ![0, -6, -10, 8], ![0, 8, 4, 8]] q.1 q.2, ![![-15, 0, -4, 9], ![0, 0, 0, 0], ![-6, 0, -8, 10], ![8, 0, 4, 8]] q.1 q.2, ![![-5, -4, 0, 3], ![0, 0, 0, 0], ![-10, -8, 0, 6], ![4, 4, 0, 4]] q.1 q.2, ![![6, 9, 3, 0], ![0, 0, 0, 0], ![8, 10, 6, 0], ![8, 8, 4, 0]] q.1 q.2], ![![![0, -6, -4, 5], ![0, -6, -10, 8], ![0, 0, 0, 0], ![0, 8, 6, 6]] q.1 q.2, ![![-6, 0, -2, 7], ![-6, 0, -8, 10], ![0, 0, 0, 0], ![8, 0, 6, 6]] q.1 q.2, ![![-4, -2, 0, 3], ![-10, -8, 0, 6], ![0, 0, 0, 0], ![6, 6, 0, 4]] q.1 q.2, ![![5, 7, 3, 0], ![8, 10, 6, 0], ![0, 0, 0, 0], ![6, 6, 4, 0]] q.1 q.2], ![![![0, 8, 3, 5], ![0, 8, 4, 8], ![0, 8, 6, 6], ![0, 0, 0, 0]] q.1 q.2, ![![8, 0, 3, 5], ![8, 0, 4, 8], ![8, 0, 6, 6], ![0, 0, 0, 0]] q.1 q.2, ![![3, 3, 0, 2], ![4, 4, 0, 4], ![6, 6, 0, 4], ![0, 0, 0, 0]] q.1 q.2, ![![5, 5, 2, 0], ![8, 8, 4, 0], ![6, 6, 4, 0], ![0, 0, 0, 0]] q.1 q.2]] p.1 p.2
def polar : E →ₗ[ℂ] Module.Dual ℂ E :=
  LinearMap.mk₂ ℂ (fun t u => ∑ p, (∑ q, kern p q * t q) * u p)
    (fun x y z => by simp [mul_add, sum_add_distrib, add_mul])
    (fun c x y => by simp [mul_left_comm _ c, ← mul_sum, mul_assoc])
    (fun x y z => by simp [mul_add, sum_add_distrib])
    (fun c x y => by simp [mul_left_comm _ c, ← mul_sum])

theorem pol (v w : E) : polar v w = quad (v+w) - quad v - quad w := by
  change (∑ p, (∑ q, kern p q * v q) * w p) = _
  simp [quad, Fintype.sum_prod_type, Fin.sum_univ_four, kern]
  <;> ring

theorem euler (v : E) : polar v base = 3 * lin v := by
  change (∑ p, (∑ q, kern p q * v q) * base p) = _
  simp [base, lin, Fintype.sum_prod_type, Fin.sum_univ_four, kern]
  <;> ring

theorem polar_apply (v w : E) : polar v w = ∑ a, (∑ q, kern a q * v q) * w a := rfl

set_option maxHeartbeats 5000000 in
theorem nd : Function.Injective polar := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h (p : Fin 4 × Fin 4) : (∑ q, kern p q * v q) = 0 := by
    have hp : polar v (Pi.single p 1) = 0 := by rw [hv]; rfl
    rw [polar_apply] at hp
    simpa [Pi.single_apply] using hp

  have a0 := h (0, 0)
  have a1 := h (0, 1)
  have a2 := h (0, 2)
  have a3 := h (0, 3)
  have a4 := h (1, 0)
  have a5 := h (1, 1)
  have a6 := h (1, 2)
  have a7 := h (1, 3)
  have a8 := h (2, 0)
  have a9 := h (2, 1)
  have a10 := h (2, 2)
  have a11 := h (2, 3)
  have a12 := h (3, 0)
  have a13 := h (3, 1)
  have a14 := h (3, 2)
  have a15 := h (3, 3)
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, kern] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · change v (0, 0) = 0
    linear_combination ((-3190928) * a0 + (1562260) * a1 + (674260) * a2 + (-4051568) * a3 + (-577729) * a4 + (613133) * a5 + (-11036) * a6 + (629758) * a7 + (3176030) * a8 + (-2768020) * a9 + (1026918) * a10 + (1970108) * a11 + (-2479160) * a12 + (1289231) * a13 + (2173083) * a14 + (1251078) * a15) / 40076208
  · change v (0, 1) = 0
    linear_combination ((1562260) * a0 + (-5838440) * a1 + (14724952) * a2 + (-863948) * a3 + (2244851) * a4 + (-1760599) * a5 + (-1624772) * a6 + (968446) * a7 + (-4599916) * a8 + (6806234) * a9 + (-4670460) * a10 + (-1123066) * a11 + (1996360) * a12 + (-3257083) * a13 + (1460769) * a14 + (1820346) * a15) / 40076208
  · change v (0, 2) = 0
    linear_combination ((674260) * a0 + (14724952) * a1 + (-49478120) * a2 + (-5689484) * a3 + (-6152845) * a4 + (2782265) * a5 + (8840116) * a6 + (449014) * a7 + (7772660) * a8 + (-15213142) * a9 + (14551812) * a10 + (5377622) * a11 + (-1845944) * a12 + (3923789) * a13 + (-529815) * a14 + (-1304022) * a15) / 40076208
  · change v (0, 3) = 0
    linear_combination ((-4051568) * a0 + (-863948) * a1 + (-5689484) * a2 + (-6071120) * a3 + (-66001) * a4 + (993965) * a5 + (2141452) * a6 + (1956838) * a7 + (2617406) * a8 + (-1630180) * a9 + (3510918) * a10 + (2356556) * a11 + (-50840) * a12 + (1219271) * a13 + (3525747) * a14 + (-2795178) * a15) / 40076208
  · change v (1, 0) = 0
    linear_combination ((-1155458) * a0 + (4489702) * a1 + (-12305690) * a2 + (-132002) * a3 + (-6247120) * a4 + (4348976) * a5 + (2483956) * a6 + (-3099092) * a7 + (7708841) * a8 + (-8532415) * a9 + (4532733) * a10 + (3797915) * a11 + (-5196464) * a12 + (3721271) * a13 + (2925267) * a14 + (1129974) * a15) / 80152416
  · change v (1, 1) = 0
    linear_combination ((1226266) * a0 + (-3521198) * a1 + (5564530) * a2 + (1987930) * a3 + (4348976) * a4 + (-5132560) * a5 + (2623276) * a6 + (-78764) * a7 + (-6118021) * a8 + (8110979) * a9 + (-3959145) * a10 + (-1399855) * a11 + (3226564) * a12 + (-4920943) * a13 + (3195969) * a14 + (1241754) * a15) / 80152416
  · change v (1, 2) = 0
    linear_combination ((-5518) * a0 + (-812386) * a1 + (4420058) * a2 + (1070726) * a3 + (620989) * a4 + (655819) * a5 + (-2654392) * a6 + (-779614) * a7 + (-580343) * a8 + (191695) * a9 + (-503901) * a10 + (163843) * a11 + (777227) * a12 + (712393) * a13 + (-3020838) * a14 + (584346) * a15) / 20038104
  · change v (1, 3) = 0
    linear_combination ((629758) * a0 + (968446) * a1 + (449014) * a2 + (1956838) * a3 + (-1549546) * a4 + (-39382) * a5 + (-1559228) * a6 + (-3231128) * a7 + (1282613) * a8 + (-566239) * a9 + (1440261) * a10 + (1568423) * a11 + (135724) * a12 + (926237) * a13 + (1124709) * a14 + (-1052526) * a15) / 40076208
  · change v (2, 0) = 0
    linear_combination ((6352060) * a0 + (-9199832) * a1 + (15545320) * a2 + (5234812) * a3 + (7708841) * a4 + (-6118021) * a5 + (-2321372) * a6 + (2565226) * a7 + (-13948180) * a8 + (15430574) * a9 + (-7296804) * a10 + (-6861214) * a11 + (3297112) * a12 + (-3461905) * a13 + (107259) * a14 + (1261446) * a15) / 80152416
  · change v (2, 1) = 0
    linear_combination ((-5536040) * a0 + (13612468) * a1 + (-30426284) * a2 + (-3260360) * a3 + (-8532415) * a4 + (8110979) * a5 + (766780) * a6 + (-1132478) * a7 + (15430574) * a8 + (-20361328) * a9 + (12589830) * a10 + (4522904) * a11 + (-4057904) * a12 + (4253885) * a13 + (1261185) * a14 + (11130) * a15) / 80152416
  · change v (2, 2) = 0
    linear_combination ((76068) * a0 + (-345960) * a1 + (1077912) * a2 + (260068) * a3 + (167879) * a4 + (-146635) * a5 + (-74652) * a6 + (106686) * a7 + (-270252) * a8 + (466290) * a9 + (-463484) * a10 + (-349602) * a11 + (186112) * a12 + (-23791) * a13 + (-398763) * a14 + (173106) * a15) / 2968608
  · change v (2, 3) = 0
    linear_combination ((3940216) * a0 + (-2246132) * a1 + (10755244) * a2 + (4713112) * a3 + (3797915) * a4 + (-1399855) * a5 + (655372) * a6 + (3136846) * a7 + (-6861214) * a8 + (4522904) * a9 + (-9439254) * a10 + (-5654560) * a11 + (3614680) * a12 + (-108265) * a13 + (638259) * a14 + (-3987498) * a15) / 80152416
  · change v (3, 0) = 0
    linear_combination ((-1239580) * a0 + (998180) * a1 + (-922972) * a2 + (-25420) * a3 + (-1299116) * a4 + (806641) * a5 + (777227) * a6 + (67862) * a7 + (824278) * a8 + (-1014476) * a9 + (1256256) * a10 + (903670) * a11 + (-2217640) * a12 + (1014172) * a13 + (1715880) * a14 + (-652524) * a15) / 20038104
  · change v (3, 1) = 0
    linear_combination ((2578462) * a0 + (-6514166) * a1 + (7847578) * a2 + (2438542) * a3 + (3721271) * a4 + (-4920943) * a5 + (2849572) * a6 + (1852474) * a7 + (-3461905) * a8 + (4253885) * a9 + (-642357) * a10 + (-108265) * a11 + (4056688) * a12 + (-5497402) * a13 + (5037558) * a14 + (-3663876) * a15) / 80152416
  · change v (3, 2) = 0
    linear_combination ((1448722) * a0 + (973846) * a1 + (-353210) * a2 + (2350498) * a3 + (975089) * a4 + (1065323) * a5 + (-4027784) * a6 + (749806) * a7 + (35753) * a8 + (420395) * a9 + (-3588867) * a10 + (212753) * a11 + (2287840) * a12 + (1679186) * a13 + (-7772574) * a14 + (-2334108) * a15) / 26717472
  · change v (3, 3) = 0
    linear_combination ((417026) * a0 + (606782) * a1 + (-434674) * a2 + (-931726) * a3 + (188329) * a4 + (206959) * a5 + (389564) * a6 + (-350842) * a7 + (210241) * a8 + (1855) * a9 + (778977) * a10 + (-664583) * a11 + (-435016) * a12 + (-610646) * a13 + (-1167054) * a14 + (4398708) * a15) / 13358736

theorem upperEight (L : Submodule ℂ E) (h : ∀ t∈L,f t=0) : Module.finrank ℂ L ≤ 8 := by
  have orth (v : L) : polar v ∈ L.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).2
    intro w hw
    rw [pol,(firstTwo L h _ (L.add_mem v.2 hw)).2,(firstTwo L h _ v.2).2,(firstTwo L h _ hw).2]
    ring
  have inj : Function.Injective ((polar.domRestrict L).codRestrict L.dualAnnihilator orth) :=
    fun a b e => Subtype.ext (nd (congrArg Subtype.val e))
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have dimE : Module.finrank ℂ E=16 := by rw [Module.finrank_fintype_fun_eq_card];rfl
  omega

theorem ceiling : ∃ y : Fin 4 × Fin 4 → ℂ,
    MvPolynomial.eval y (PEqualNP.Gct.permPoly ℂ 4) = 0 ∧
    ∀ L : Submodule ℂ (Fin 4 × Fin 4 → ℂ),
      (∀ t ∈ L, MvPolynomial.eval (y+t) (PEqualNP.Gct.permPoly ℂ 4)=0) → Module.finrank ℂ L≤8 :=
  ⟨base,origin,upperEight⟩

abbrev U := Fin 10 → ℂ
set_option maxHeartbeats 3000000 in
def probe : U →ₗ[ℂ] E :=
  { toFun := fun x p=>![![(1)*x 2 + (-2)*x 4 + (-1)*x 6 + (2)*x 8 + (12)*x 9, (1)*x 0 + (-1)*x 2 + (-2)*x 5 + (2)*x 6 + (1)*x 7 + (-4)*x 9, (4)*x 7 + (-6)*x 8 + (6)*x 9, (-1)*x 1 + (1)*x 3 + (1)*x 4 + (-3)*x 8 + (-11)*x 9], ![(6)*x 9, (-1)*x 3 + (-1)*x 5 + (-1)*x 7, (-1)*x 2 + (1)*x 4 + (1)*x 5 + (2)*x 6 + (1)*x 7 + (-9)*x 9, (-1)*x 3 + (1)*x 4 + (1)*x 6 + (-1)*x 9], ![(-1)*x 3 + (-1)*x 4 + (-1)*x 5 + (-1)*x 6 + (-1)*x 7 + (3)*x 8 + (5)*x 9, (-1)*x 3 + (1)*x 5 + (1)*x 6 + (-3)*x 8 + (6)*x 9, (1)*x 0 + (1)*x 2 + (1)*x 3 + (-1)*x 4 + (-2)*x 6 + (1)*x 7 + (5)*x 8 + (2)*x 9, (-1)*x 4 + (-2)*x 6 + (-3)*x 7 + (1)*x 8 + (6)*x 9], ![(-1)*x 4 + (-1)*x 5 + (1)*x 8 + (10)*x 9, (-1)*x 5 + (-1)*x 6 + (-3)*x 7 + (-2)*x 8 + (-2)*x 9, (1)*x 1 + (2)*x 5 + (1)*x 6 + (2)*x 7 + (-5)*x 9, (-1)*x 4 + (3)*x 7 + (4)*x 8 + (9)*x 9]] p.1 p.2
    map_add' := by
      intro x y;funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [mul_add] <;> ring
    map_smul' := by
      intro c x;funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp <;> ring }

set_option maxHeartbeats 2000000 in
theorem negativeProbe (x : U) :
    quad (probe x) = -(2*(x 0)^2 + 2*(x 1)^2 + 1*(x 2)^2 + 4*(x 3)^2 + 4*(x 4)^2 + 12*(x 5)^2 + 1*(x 6)^2 + 6*(x 7)^2 + 38*(x 8)^2 + 56*(x 9)^2) := by
  simp [quad,probe] <;> ring

set_option maxHeartbeats 3000000 in
theorem probe_re (x : U) : probe (fun i=>((x i).re:ℂ)) = (fun p=>(((probe x) p).re:ℂ)) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [probe,Complex.mul_re,Complex.add_re] <;> push_cast <;> ring

set_option maxHeartbeats 3000000 in
theorem probe_im (x : U) : probe (fun i=>((x i).im:ℂ)) = (fun p=>(((probe x) p).im:ℂ)) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [probe,Complex.mul_im,Complex.add_im] <;> push_cast <;> ring

private theorem realZero (v : Fin 10 → ℝ) (h : quad (probe fun i=>(v i:ℂ))=0) : v=0 := by
  rw [negativeProbe] at h
  have hr : 2*(v 0)^2 + 2*(v 1)^2 + 1*(v 2)^2 + 4*(v 3)^2 + 4*(v 4)^2 + 12*(v 5)^2 + 1*(v 6)^2 + 6*(v 7)^2 + 38*(v 8)^2 + 56*(v 9)^2=0 := by
    exact_mod_cast neg_eq_zero.mp h
  funext i
  change v i=0
  have squares : ∀ k:Fin 10,0≤(v k)^2 := fun k=>sq_nonneg _
  fin_cases i
  · change v 0=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 1=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 2=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 3=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 4=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 5=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 6=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 7=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 8=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]
  · change v 9=0
    apply sq_eq_zero_iff.mp
    linarith only [hr,squares 0,squares 1,squares 2,squares 3,squares 4,squares 5,squares 6,squares 7,squares 8,squares 9]

theorem realForm (L : Submodule ℂ E) (zero : ∀ t∈L,f t=0)
    (realForm : ∀ x∈L,(fun p=>((x p).re:ℂ))∈L ∧ (fun p=>((x p).im:ℂ))∈L) :
    Module.finrank ℂ L≤6 := by
  have no (x : U) (hx : probe x∈L) : x=0 := by
    obtain ⟨r,i⟩:=realForm _ hx
    rw [←probe_re] at r
    rw [←probe_im] at i
    have hr:=realZero (fun k=>(x k).re) (firstTwo L zero _ r).2
    have hi:=realZero (fun k=>(x k).im) (firstTwo L zero _ i).2
    funext k
    exact Complex.ext (congrFun hr k) (congrFun hi k)
  have inj : Function.Injective probe := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply no x
    rw [hx]
    exact L.zero_mem
  have inf : L ⊓ LinearMap.range probe=⊥ := by
    refine le_antisymm ?_ bot_le
    rintro x ⟨hx,⟨v,rfl⟩⟩
    change probe v=0
    rw [no v hx,map_zero]
  have d:=Submodule.finrank_sup_add_finrank_inf_eq L (LinearMap.range probe)
  rw [inf,finrank_bot,LinearMap.finrank_range_of_inj inj] at d
  have u : Module.finrank ℂ U=10 := by simp [U]
  have e : Module.finrank ℂ E=16 := by rw [Module.finrank_fintype_fun_eq_card];rfl
  have lim:=Submodule.finrank_le (L ⊔ LinearMap.range probe)
  omega
def six : (Fin 6 → ℂ) →ₗ[ℂ] E :=
  { toFun := fun x p=>![![x 0, x 1, x 2, -((-13)*x 0+(-5)*x 1+(-3)*x 2)/(21)], ![(1)*x 3, (1)*x 3, (2)*x 3, (2)*x 3], ![(1)*x 4, (1)*x 4, (3)*x 4, (1)*x 4], ![(2)*x 5, (1)*x 5, (3)*x 5, (-6)*x 5]] p.1 p.2
    map_add' := by
      intro x y;funext ⟨i,j⟩;fin_cases i <;> fin_cases j <;> simp <;> ring
    map_smul' := by
      intro c x;funext ⟨i,j⟩;fin_cases i <;> fin_cases j <;> simp <;> ring }
theorem lowerSix : ∃ L : Submodule ℂ E, Module.finrank ℂ L=6 ∧ ∀ t∈L,f t=0 := by
  have inj : Function.Injective six := by
    intro x y eq
    funext k;fin_cases k
    · change x 0=y 0
      simpa [six] using congrFun eq (0,0)
    · change x 1=y 1
      simpa [six] using congrFun eq (0,1)
    · change x 2=y 2
      simpa [six] using congrFun eq (0,2)
    · change x 3=y 3
      simpa [six] using congrFun eq (1,0)
    · change x 4=y 4
      simpa [six] using congrFun eq (2,0)
    · change x 5=y 5
      simpa [six] using congrFun eq (3,1)
  let u : Fin 6 → ℂ := ![2,2,2,1,1,1]
  have hu : six u=base := by
    funext ⟨i,j⟩;fin_cases i <;> fin_cases j <;> norm_num [u,six,base]
  refine ⟨LinearMap.range six,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj];simp
  · rintro t ⟨v,rfl⟩
    change MvPolynomial.eval (base + six v) (PEqualNP.Gct.permPoly ℂ 4) = 0
    rw [←hu,←map_add,eval_perm_four]
    simp [six] <;> ring
end
end Real036

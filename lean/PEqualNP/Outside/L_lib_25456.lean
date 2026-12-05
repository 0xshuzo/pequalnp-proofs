import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25456 : ∀ (R : Type) [CommRing R] (k : ℕ) (x y v : Fin k → R),
  Matrix.det (Matrix.of (fun (i j : Fin k) =>
      (Finset.univ : Finset (Fin k)).sum (fun a : Fin k =>
        v a * x a ^ (2 * k - 2 - (i.val + j.val)) * y a ^ (i.val + j.val))))
  = (Finset.univ : Finset (Fin k)).prod (fun a : Fin k => v a) *
    ((Finset.univ : Finset (Fin k)).prod (fun a : Fin k =>
        (Finset.univ : Finset (Fin k)).prod (fun b : Fin k =>
          if a < b then x a * y b - x b * y a else (1 : R)))) ^ 2 := by
  intro R _ k x y v
  classical
  let V := Matrix.projVandermonde y x
  have he : Matrix.of (fun (i j : Fin k) =>
      (Finset.univ : Finset (Fin k)).sum (fun a : Fin k =>
        v a * x a ^ (2 * k - 2 - (i.val + j.val)) * y a ^ (i.val + j.val)))
      = V.transpose * Matrix.diagonal v * V := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, V,
      Matrix.projVandermonde_apply]
    have hx : 2 * k - 2 - (i.val + j.val) = i.rev.val + j.rev.val := by
      simp only [Fin.val_rev]
      have := i.isLt
      have := j.isLt
      omega
    rw [hx, pow_add, pow_add]
    ring
  have hv : V.det = (Finset.univ : Finset (Fin k)).prod (fun a =>
      (Finset.univ : Finset (Fin k)).prod (fun b =>
        if a < b then x a * y b - x b * y a else 1)) := by
    rw [Matrix.det_projVandermonde]
    apply Finset.prod_congr rfl
    intro a _
    rw [← Finset.prod_filter]
    apply Finset.prod_congr
    · ext b
      simp
    · intro b _
      ring
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hv]
  ring

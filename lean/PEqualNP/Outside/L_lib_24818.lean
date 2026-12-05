import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24818 : (∀ (k n : ℕ) (A : Matrix (Fin k) (Fin n) (ZMod 3)) (b : Fin k → ZMod 3),
  (∃ x : Fin n → ZMod 3, A.mulVec x = b) ↔
    (∀ lam : Fin k → ZMod 3, Matrix.vecMul lam A = 0 → dotProduct lam b = 0)) := by
  intro k n A b
  constructor
  · rintro ⟨x, rfl⟩ lam hlam
    rw [Matrix.dotProduct_mulVec, hlam, zero_dotProduct]
  · intro h
    have hmem : b ∈ LinearMap.range (Matrix.mulVecLin A) := by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro φ hφ
      let lam : Fin k → ZMod 3 := fun i => φ (fun j => if i = j then 1 else 0)
      have hφeq : ∀ v, φ v = dotProduct lam v := by
        intro v
        rw [LinearMap.pi_apply_eq_sum_univ φ v, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [smul_eq_mul, lam]
        ring
      have hz : ∀ x, dotProduct (Matrix.vecMul lam A) x = 0 := by
        intro x
        rw [← Matrix.dotProduct_mulVec, ← hφeq]
        exact ((Submodule.mem_dualAnnihilator φ).mp hφ) _ (LinearMap.mem_range.mpr ⟨x, rfl⟩)
      rw [hφeq]
      apply h
      ext j
      have := hz (Pi.single j 1)
      simpa [dotProduct_single] using this
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hmem
    exact ⟨x, hx⟩

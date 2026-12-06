import PEqualNP.Defs

namespace Control036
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
def base : E := fun p => ![![-2, -1, -1, 1], ![-1, 1, -2, 2], ![2, -1, 1, 2], ![-1, -1, -2, -1]] p.1 p.2

def encode : (Fin 8 → ℂ) →ₗ[ℂ] E :=
  { toFun := fun x p=>![![(1) * x 0, (1) * x 1, (1) * x 2, (1) * x 3], ![(1) * x 4, (1) * x 5, (1) * x 6, (1) * x 7], ![(-1) * x 6, (-1) * x 5, (-1) * x 4, (1) * x 7], ![(1) * x 2, (1) * x 1, (1) * x 0, (-1) * x 3]] p.1 p.2
    map_add' := by
      intro x y;funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [mul_add]
    map_smul' := by
      intro c x;funext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp [mul_left_comm] }
theorem injective : Function.Injective encode := by
  intro x y eq
  funext i
  fin_cases i
  · simpa [encode] using congrFun eq (0,0)
  · simpa [encode] using congrFun eq (0,1)
  · simpa [encode] using congrFun eq (0,2)
  · simpa [encode] using congrFun eq (0,3)
  · simpa [encode] using congrFun eq (1,0)
  · simpa [encode] using congrFun eq (1,1)
  · simpa [encode] using congrFun eq (1,2)
  · simpa [encode] using congrFun eq (1,3)

theorem vanish (x : Fin 8 → ℂ) : MvPolynomial.eval (encode x) (PEqualNP.Gct.permPoly ℂ 4)=0 := by
  rw [eval_perm_four];simp [encode] <;> ring
theorem witness :
    ∃ L : Submodule ℂ E, Module.finrank ℂ L=8 ∧
      ∀ t ∈ L, MvPolynomial.eval (base+t) (PEqualNP.Gct.permPoly ℂ 4)=0 := by
  let u : Fin 8 → ℂ := ![-2, -1, -1, 1, -1, 1, -2, 2]
  have hu : encode u=base := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [u,encode,base]
  refine ⟨LinearMap.range encode,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj injective];simp
  · rintro t ⟨v,rfl⟩
    rw [←hu,←map_add]
    exact vanish _
end
end Control036

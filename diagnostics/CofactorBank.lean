import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_232_aux
noncomputable section
abbrev E := Fin 4 × Fin 4 → ℂ

def level (P : E) := Matrix.permanent (Matrix.of fun (i j : Fin 4) => (1 : ℂ) + P (i,j))
def mon (P D : E) (σ : Equiv.Perm (Fin 4)) : ℂ :=
  let v : Fin 4 → ℂ := fun i => 1 + P (σ i,i)
  let d : Fin 4 → ℂ := fun i => D (σ i,i)
  d 0*v 1*v 2*v 3 + v 0*d 1*v 2*v 3 + v 0*v 1*d 2*v 3 + v 0*v 1*v 2*d 3

def cofactor (P : E) : E →ₗ[ℂ] ℂ where
  toFun D := ∑ σ : Equiv.Perm (Fin 4), mon P D σ
  map_add' A B := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    simp [mon]
    ring
  map_smul' t A := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp [mon]
    ring

theorem finiteDifference (P D : E) :
    12 * cofactor P D = level (P + (-2 : ℂ) • D) - 8*level (P + (-1 : ℂ) • D) +
      8*level (P + (1 : ℂ) • D) - level (P + (2 : ℂ) • D) := by
  change 12 * (∑ σ : Equiv.Perm (Fin 4), mon P D σ) = _
  unfold level Matrix.permanent
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp [mon,Fin.prod_univ_four]
  ring

theorem cofactor_zero (L : Submodule ℂ E) (h : ∀ D ∈ L, level D = 24)
    {P D : E} (hp : P ∈ L) (hd : D ∈ L) : cofactor P D = 0 := by
  have v (t : ℂ) : level (P + t • D) = 24 := h _ (L.add_mem hp (L.smul_mem t hd))
  have eqn := finiteDifference P D
  rw [v,v,v,v] at eqn
  linear_combination eqn / 12

def cofactorBank {n : ℕ} (bases : Fin n → E) : E →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun i => cofactor (bases i)

theorem level_le_bank_kernel {n : ℕ} (L : Submodule ℂ E) (h : ∀ D ∈ L, level D = 24)
    (bases : Fin n → E) (hb : ∀ i, bases i ∈ L) : L ≤ LinearMap.ker (cofactorBank bases) := by
  intro D hd
  apply LinearMap.mem_ker.mpr
  funext i
  exact cofactor_zero L h (hb i) hd

end
end PEqualNP.Outside.L_gct_232_aux

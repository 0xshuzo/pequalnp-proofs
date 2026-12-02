import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_231.RealRows
noncomputable section
open Finset
abbrev E := Fin 4 × Fin 4 → ℝ

def perm (A : E) (t : ℝ) : ℂ :=
  Matrix.permanent (Matrix.of fun (i j : Fin 4) => (1 : ℂ) + (t : ℂ) * (A (i,j) : ℂ))
def row (A : E) (i : Fin 4) := ∑ j : Fin 4, A (i,j)
def col (A : E) (j : Fin 4) := ∑ i : Fin 4, A (i,j)
def total (A : E) := ∑ i : Fin 4, row A i
def quad (A : E) := total A ^ 2 - (∑ i, row A i ^ 2) - (∑ j, col A j ^ 2) +
  ∑ i : Fin 4, ∑ j : Fin 4, A (i,j)^2

set_option maxHeartbeats 2600000 in
theorem physical_jets (A : E) :
    6 * (total A : ℂ) = (perm A (-2) - 8*perm A (-1) + 8*perm A 1 - perm A 2)/12 ∧
    (quad A : ℂ) = (-(perm A (-2)) + 16*perm A (-1) + 16*perm A 1 - perm A 2 - 720)/24 := by
  constructor <;> simp [perm, PEqualNP.Gct.Helpers.Sigma4Space.permanent_four, quad,
    total, row, col, Fin.sum_univ_four] <;> push_cast <;> ring

theorem level_jets (A : E) (h : ∀ t : ℝ, perm A t = 24) : total A = 0 ∧ quad A = 0 := by
  obtain ⟨hl,hq⟩ := physical_jets A
  simp only [h] at hl hq
  norm_num at hl hq
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hq⟩

theorem zero_of_rows (A : E) (sym : ∀ i j : Fin 4, A (i,j) = A (j,i))
    (h : ∀ t : ℝ, perm A t = 24) (r : ∀ i : Fin 4, row A i = 0) : A = 0 := by
  have c (j : Fin 4) : col A j = 0 := by
    calc
      col A j = row A j := Finset.sum_congr rfl fun i _ => sym i j
      _ = 0 := r j
  have z := (level_jets A h).2
  simp [quad, total, r, c] at z
  funext u
  obtain ⟨i,j⟩ := u
  have hz : (∑ j : Fin 4, A (i,j)^2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Finset.sum_nonneg (fun a _ => sq_nonneg (A (b,a))))).mp z i (by simp)
  have hentry : A (i,j)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (A (i,a)))).mp hz j (by simp)
  exact (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp hentry

def firstRows : E →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A i := row A i.castSucc
  map_add' A B := by funext i; simp [row, Finset.sum_add_distrib]
  map_smul' t A := by funext i; simp [row, Finset.mul_sum]

theorem real_bound (L : Submodule ℝ E)
    (sym : ∀ A ∈ L, ∀ i j : Fin 4, A (i,j) = A (j,i))
    (h : ∀ A ∈ L, perm A 1 = 24) : Module.finrank ℝ L ≤ 3 := by
  have hh (A : L) (t : ℝ) : perm A t = 24 := by
    simpa [perm, mul_assoc] using h (t • (A : E)) (L.smul_mem t A.2)
  have inj : Function.Injective (firstRows.domRestrict L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hz
    have R (i : Fin 3) : row A i.castSucc = 0 := congrFun hz i
    have r0 : row A 0 = 0 := R 0
    have r1 : row A 1 = 0 := R 1
    have r2 : row A 2 = 0 := R 2
    have r3 : row A 3 = 0 := by
      have z := (level_jets A (hh A)).1
      simpa [total, Fin.sum_univ_four, r0,r1,r2] using z
    apply Subtype.ext
    apply zero_of_rows A (sym A A.2) (hh A)
    intro i
    fin_cases i <;> assumption
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_fintype_fun_eq_card] using hi

end
end PEqualNP.Outside.L_gct_231.RealRows

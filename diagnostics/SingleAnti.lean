import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_231.SingleAnti
noncomputable section

def mat (x y z : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![x, 0, y, z],
    ![0, -x, -y, -z],
    ![y, -y, 0, 0],
    ![z, -z, 0, 0]]

def perm (M : Fin 4 → Fin 4 → ℂ) (t : ℂ) : ℂ :=
  Matrix.permanent (Matrix.of fun (i j : Fin 4) => 1 + t * M i j)

def q2 (x y z : ℂ) : ℂ := -2 * x ^ 2 - 8 * x * y - 8 * x * z - 8 * y * z
def q3 (x y z : ℂ) : ℂ := 0
def q4 (x y z : ℂ) : ℂ := 4 * y ^ 2 * z ^ 2

set_option maxHeartbeats 1500000 in
theorem expand (x y z t : ℂ) : perm (mat x y z) t =
    24 + t^2 * q2 x y z + t^3 * q3 x y z + t^4 * q4 x y z := by
  simp [perm, PEqualNP.Gct.Helpers.Sigma4Space.permanent_four, mat, q2, q3, q4]
  <;> ring

theorem coeffs {x y z : ℂ} (h : ∀ t : ℂ, perm (mat x y z) t = 24) :
    q2 x y z = 0 ∧ q3 x y z = 0 ∧ q4 x y z = 0 := by
  have E (t : ℂ) := (expand x y z t).symm.trans (h t)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(E (-2)) + 16 * E (-1) + 16 * E 1 - E 2) / 24
  · linear_combination (-(E (-1)) + E 1) / 2
  · linear_combination (E (-2) - 4 * E (-1) - 4 * E 1 + E 2) / 24

theorem four_rays {x y z : ℂ} (h : ∀ t : ℂ, perm (mat x y z) t = 24) :
    (z = 0 ∧ (x = 0 ∨ x = -4*y)) ∨ (y = 0 ∧ (x = 0 ∨ x = -4*z)) := by
  obtain ⟨h2, _, h4⟩ := coeffs h
  dsimp [q2,q4] at h2 h4
  have hz : y = 0 ∨ z = 0 := by
    rcases mul_eq_zero.mp (show y^2 * z^2 = 0 by linear_combination h4 / 4) with H | H
    · exact Or.inl ((pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp H)
    · exact Or.inr ((pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp H)
  rcases hz with hy | hz
  · subst y
    refine Or.inr ⟨rfl, ?_⟩
    have H : x*(x+4*z)=0 := by linear_combination -h2/2
    rcases mul_eq_zero.mp H with K | K
    · exact Or.inl K
    · exact Or.inr (by linear_combination K)
  · subst z
    refine Or.inl ⟨rfl, ?_⟩
    have H : x*(x+4*y)=0 := by linear_combination -h2/2
    rcases mul_eq_zero.mp H with K | K
    · exact Or.inl K
    · exact Or.inr (by linear_combination K)

end
end PEqualNP.Outside.L_gct_231.SingleAnti

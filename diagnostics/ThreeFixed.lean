import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_231.ThreeFixed
noncomputable section

def mat (x y z : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![-2 * x - 2 * y - z, x, x, y],
    ![x, -2 * x - 2 * y - z, x, y],
    ![x, x, -2 * x - 2 * y - z, y],
    ![y, y, y, 3 * z]]

def perm (M : Fin 4 → Fin 4 → ℂ) (t : ℂ) : ℂ :=
  Matrix.permanent (Matrix.of fun (i j : Fin 4) => 1 + t * M i j)

def q2 (x y z : ℂ) : ℂ := 18 * x ^ 2 + 24 * x * y + 12 * x * z - 6 * y ^ 2 - 36 * y * z - 12 * z ^ 2
def q3 (x y z : ℂ) : ℂ := -12 * x ^ 3 - 12 * x ^ 2 * y + 12 * x ^ 2 * z + 24 * x * y * z + 12 * x * z ^ 2 - 8 * y ^ 3 + 36 * y ^ 2 * z + 36 * y * z ^ 2 + 8 * z ^ 3
def q4 (x y z : ℂ) : ℂ := -36 * x ^ 3 * z + 9 * x ^ 2 * y ^ 2 - 90 * x ^ 2 * y * z - 45 * x ^ 2 * z ^ 2 + 12 * x * y ^ 3 - 66 * x * y ^ 2 * z - 72 * x * y * z ^ 2 - 18 * x * z ^ 3 + 12 * y ^ 4 - 12 * y ^ 3 * z - 33 * y ^ 2 * z ^ 2 - 18 * y * z ^ 3 - 3 * z ^ 4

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

set_option maxHeartbeats 1500000 in
theorem no_direction {x y z : ℂ} (h : ∀ t : ℂ, perm (mat x y z) t = 24) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨h2,h3,h4⟩ := coeffs h
  dsimp [q2,q3,q4] at h2 h3 h4
  have p0 : x^7=0 := by
    linear_combination ((3544128 * x ^ 5 - 4725504 * x ^ 4 * y - 2362752 * x ^ 4 * z + 7482048 * x ^ 3 * y ^ 2 + 13388928 * x ^ 3 * y * z + 3937920 * x ^ 3 * z ^ 2 + 2210838 * x ^ 2 * y ^ 3 + 67751334 * x ^ 2 * y ^ 2 * z + 79859682 * x ^ 2 * y * z ^ 2 + 20257734 * x ^ 2 * z ^ 3 - 33346956 * x * y ^ 4 - 17530866 * x * y ^ 3 * z + 346772358 * x * y ^ 2 * z ^ 2 + 292628658 * x * y * z ^ 3 + 59514066 * x * z ^ 4 + 17497540 * y ^ 5 - 126839702 * y ^ 4 * z + 177036652 * y ^ 3 * z ^ 2 + 382900004 * y ^ 2 * z ^ 3 + 185230244 * y * z ^ 4 + 27493982 * z ^ 5) * h2 + (20643105 * x * y ^ 3 + 151244793 * x * y ^ 2 * z + 366778035 * x * y * z ^ 2 + 113205057 * x * z ^ 3 - 69982887 * y ^ 4 + 11916879 * y ^ 3 * z + 490945131 * y ^ 2 * z ^ 2 + 370945695 * y * z ^ 3 + 71596776 * z ^ 4) * h3 + (-71303328 * x * y * z - 25505928 * x * z ^ 2 - 37906488 * y ^ 3 + 169059528 * y ^ 2 * z + 291808224 * y * z ^ 2 + 80948808 * z ^ 3) * h4) / 63794304
  have p1 : y^7=0 := by
    linear_combination ((-6617226 * x ^ 2 * y ^ 3 + 2138346 * x ^ 2 * y ^ 2 * z + 149437386 * x ^ 2 * y * z ^ 2 + 121790466 * x ^ 2 * z ^ 3 - 1890636 * x * y ^ 4 - 9974170 * x * y ^ 3 * z + 216066706 * x * y ^ 2 * z ^ 2 + 282899442 * x * y * z ^ 3 + 86304438 * x * z ^ 4 - 2095292 * y ^ 5 - 26507134 * y ^ 4 * z + 77723312 * y ^ 3 * z ^ 2 + 275288080 * y ^ 2 * z ^ 3 + 187876776 * y * z ^ 4 + 36386082 * z ^ 5) * h2 + (-9925839 * x * y ^ 3 + 3207519 * x * y ^ 2 * z + 47888751 * x * y * z ^ 2 + 18691323 * x * z ^ 3 - 6144567 * y ^ 4 + 23747565 * y ^ 3 * z + 146700195 * y ^ 2 * z ^ 2 + 203293161 * y * z ^ 3 + 55730940 * z ^ 4) * h3 + (58755776 * x * y * z + 54664792 * x * z ^ 2 - 3371960 * y ^ 3 + 11354008 * y ^ 2 * z + 4317216 * y * z ^ 2 + 3071512 * z ^ 3) * h4) / 21264768
  have p2 : z^7=0 := by
    linear_combination ((10761204930 * x ^ 2 * y ^ 3 + 4763534454 * x ^ 2 * y ^ 2 * z - 195403954662 * x ^ 2 * y * z ^ 2 - 162615977622 * x ^ 2 * z ^ 3 + 3074629980 * x * y ^ 4 + 27135102338 * x * y ^ 3 * z - 266946769946 * x * y ^ 2 * z ^ 2 - 367644938262 * x * y * z ^ 3 - 113886053226 * x * z ^ 4 + 2254728652 * y ^ 5 + 41972024942 * y ^ 4 * z - 81014443996 * y ^ 3 * z ^ 2 - 348437759648 * y ^ 2 * z ^ 3 - 244689111276 * y * z ^ 4 - 47909987010 * z ^ 5) * h2 + (16141807395 * x * y ^ 3 + 7145301681 * x * y ^ 2 * z - 51393416289 * x * y * z ^ 2 - 21810157761 * x * z ^ 3 + 9992547435 * y ^ 4 - 13807883715 * y ^ 3 * z - 168242063511 * y ^ 2 * z ^ 2 - 258434908821 * y * z ^ 3 - 72501281526 * z ^ 4) * h3 + (-80570838568 * x * y * z - 74037936224 * x * z ^ 2 + 7789062616 * y ^ 3 - 3643637072 * y ^ 2 * z + 4724499768 * y * z ^ 2 - 1703890952 * z ^ 3) * h4) / 21264768
  exact ⟨(pow_eq_zero_iff (by decide : (7:ℕ) ≠ 0)).mp p0, (pow_eq_zero_iff (by decide : (7:ℕ) ≠ 0)).mp p1, (pow_eq_zero_iff (by decide : (7:ℕ) ≠ 0)).mp p2⟩

end
end PEqualNP.Outside.L_gct_231.ThreeFixed

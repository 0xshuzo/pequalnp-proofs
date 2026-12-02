import PEqualNP.Gct.Helpers.Sigma4Space

namespace PEqualNP.Outside.L_gct_231.Fourier
noncomputable section
abbrev E := Fin 4 × Fin 4 → ℂ

def form (a b c d e f p q r : ℂ) : E := fun v =>
  (![![a + b + c + 2 * d + 2 * e + 2 * f + 2 * p + 2 * q + 2 * r,a - b - c - 2 * f + 2 * p,-a + b - c - 2 * e + 2 * q,-a - b + c - 2 * d + 2 * r],![a - b - c - 2 * f + 2 * p,a + b + c - 2 * d - 2 * e + 2 * f + 2 * p - 2 * q - 2 * r,-a - b + c + 2 * d - 2 * r,-a + b - c + 2 * e - 2 * q],![-a + b - c - 2 * e + 2 * q,-a - b + c + 2 * d - 2 * r,a + b + c - 2 * d + 2 * e - 2 * f - 2 * p + 2 * q - 2 * r,a - b - c + 2 * f - 2 * p],![-a - b + c - 2 * d + 2 * r,-a + b - c + 2 * e - 2 * q,a - b - c + 2 * f - 2 * p,a + b + c + 2 * d - 2 * e - 2 * f - 2 * p - 2 * q + 2 * r]] : Fin 4 → Fin 4 → ℂ) v.1 v.2

def perm (t : E) := Matrix.permanent (Matrix.of fun (i j : Fin 4) => (1 : ℂ)+ t (i,j))
def Q2 (a b c d e f p q r : ℂ) : ℂ :=
  a^2 + b^2 + c^2 + 2 * d^2 + 2 * e^2 + 2 * f^2 - 6 * p^2 - 6 * q^2 - 6 * r^2

def Q3 (a b c d e f p q r : ℂ) : ℂ :=
  a * b * c - 2 * a * d * r - 2 * a * e * q + a * f^2 + a * p^2 - 2 * b * d * r + b * e^2 - 2 * b * f * p + b * q^2 + c * d^2 - 2 * c * e * q - 2 * c * f * p + c * r^2 + 2 * d * e * f - 2 * d * e * p - 2 * d * f * q + 2 * d * p * q - 2 * e * f * r + 2 * e * p * r + 2 * f * q * r + 6 * p * q * r

def Q4 (a b c d e f p q r : ℂ) : ℂ :=
  3 * a^4 + 2 * a^2 * b^2 + 2 * a^2 * c^2 - 12 * a^2 * d^2 - 12 * a^2 * e^2 + 4 * a^2 * f^2 - 12 * a^2 * p^2 + 4 * a^2 * q^2 + 4 * a^2 * r^2 + 8 * a * b * d^2 - 16 * a * b * e * q - 16 * a * b * f * p + 8 * a * b * r^2 - 16 * a * c * d * r + 8 * a * c * e^2 - 16 * a * c * f * p + 8 * a * c * q^2 + 16 * a * d * e * f + 48 * a * d * e * p - 16 * a * d * f * q + 16 * a * d * p * q - 16 * a * e * f * r + 16 * a * e * p * r + 16 * a * f * q * r - 16 * a * p * q * r + 3 * b^4 + 2 * b^2 * c^2 - 12 * b^2 * d^2 + 4 * b^2 * e^2 - 12 * b^2 * f^2 + 4 * b^2 * p^2 - 12 * b^2 * q^2 + 4 * b^2 * r^2 - 16 * b * c * d * r - 16 * b * c * e * q + 8 * b * c * f^2 + 8 * b * c * p^2 + 16 * b * d * e * f - 16 * b * d * e * p + 48 * b * d * f * q + 16 * b * d * p * q - 16 * b * e * f * r + 16 * b * e * p * r + 16 * b * f * q * r - 16 * b * p * q * r + 3 * c^4 + 4 * c^2 * d^2 - 12 * c^2 * e^2 - 12 * c^2 * f^2 + 4 * c^2 * p^2 + 4 * c^2 * q^2 - 12 * c^2 * r^2 + 16 * c * d * e * f - 16 * c * d * e * p - 16 * c * d * f * q + 16 * c * d * p * q + 48 * c * e * f * r + 16 * c * e * p * r + 16 * c * f * q * r - 16 * c * p * q * r + 8 * d^4 - 8 * d^2 * e^2 - 16 * d^2 * e * q - 8 * d^2 * f^2 - 16 * d^2 * f * p - 8 * d^2 * p^2 - 8 * d^2 * q^2 + 16 * d^2 * r^2 - 16 * d * e^2 * r + 32 * d * e * q * r - 16 * d * f^2 * r + 32 * d * f * p * r - 16 * d * p^2 * r - 16 * d * q^2 * r + 8 * e^4 - 8 * e^2 * f^2 - 16 * e^2 * f * p - 8 * e^2 * p^2 + 16 * e^2 * q^2 - 8 * e^2 * r^2 - 16 * e * f^2 * q + 32 * e * f * p * q - 16 * e * p^2 * q - 16 * e * q * r^2 + 8 * f^4 + 16 * f^2 * p^2 - 8 * f^2 * q^2 - 8 * f^2 * r^2 - 16 * f * p * q^2 - 16 * f * p * r^2 + 8 * p^4 - 8 * p^2 * q^2 - 8 * p^2 * r^2 + 8 * q^4 - 8 * q^2 * r^2 + 8 * r^4

set_option maxHeartbeats 3000000 in
theorem powerSeries (a b c d e f p q r z : ℂ) :
    perm (z • form a b c d e f p q r) = 24 + 16*z^2*Q2 a b c d e f p q r +
    64*z^3*Q3 a b c d e f p q r + 8*z^4*Q4 a b c d e f p q r := by
  simp [perm,PEqualNP.Gct.Helpers.Sigma4Space.permanent_four,form,Q2,Q3,Q4]
  <;> ring

theorem equations (a b c d e f p q r : ℂ) (level : ∀ z : ℂ, perm (z • form a b c d e f p q r) = 24) :
    Q2 a b c d e f p q r = 0 ∧ Q3 a b c d e f p q r = 0 ∧ Q4 a b c d e f p q r = 0 := by
  have ev (z : ℂ) := (powerSeries a b c d e f p q r z).symm.trans (level z)
  refine ⟨?_,?_,?_⟩
  · linear_combination (16 * ev 1 + 16 * ev (-1) - ev 2 - ev (-2)) / 384
  · linear_combination (ev 2 - ev (-2) - 2 * ev 1 + 2 * ev (-1)) / 768
  · linear_combination (ev 2 + ev (-2) - 4 * ev 1 - 4 * ev (-1)) / 192

def tangent (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : E := fun v =>
  (![![x0, x1, x2, x3], ![x1, x4, x5, x6], ![x2, x5, x7, x8], ![x3, x6, x8, -x0 - 2 * x1 - 2 * x2 - 2 * x3 - x4 - 2 * x5 - 2 * x6 - x7 - 2 * x8]] : Fin 4 → Fin 4 → ℂ) v.1 v.2
def c0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (-4 * x2 - 4 * x3 - 4 * x5 - 4 * x6) / 16
def c1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (-4 * x1 - 4 * x3 - 4 * x5 - 4 * x8) / 16
def c2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (-4 * x1 - 4 * x2 - 4 * x6 - 4 * x8) / 16
def c3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (-2 * x1 - 2 * x2 - 4 * x3 - 2 * x4 - 2 * x6 - 2 * x7 - 2 * x8) / 16
def c4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (2 * x0 + 2 * x1 + 2 * x3 + 2 * x5 + 4 * x6 + 2 * x7 + 2 * x8) / 16
def c5 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (2 * x0 + 2 * x2 + 2 * x3 + 2 * x4 + 2 * x5 + 2 * x6 + 4 * x8) / 16
def c6 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (2 * x0 + 4 * x1 + 2 * x2 + 2 * x3 + 2 * x4 + 2 * x5 + 2 * x6) / 16
def c7 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (2 * x0 + 2 * x1 + 4 * x2 + 2 * x3 + 2 * x5 + 2 * x7 + 2 * x8) / 16
def c8 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : ℂ := (-2 * x1 - 2 * x2 - 2 * x4 - 4 * x5 - 2 * x6 - 2 * x7 - 2 * x8) / 16

set_option maxHeartbeats 1300000 in
theorem tangent_chart (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) : tangent x0 x1 x2 x3 x4 x5 x6 x7 x8 =
    form (c0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c1 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c2 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c3 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c4 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c5 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c6 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c7 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c8 x0 x1 x2 x3 x4 x5 x6 x7 x8) := by
  funext v
  obtain ⟨i,j⟩ := v
  fin_cases i <;> fin_cases j <;> simp [tangent, form, c0, c1, c2, c3, c4, c5, c6, c7, c8] <;> ring

theorem physical_equations (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℂ) (h : ∀ t : ℂ, perm (t • tangent x0 x1 x2 x3 x4 x5 x6 x7 x8)=24) :
    Q2 (c0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c1 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c2 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c3 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c4 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c5 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c6 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c7 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c8 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 0 ∧ Q3 (c0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c1 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c2 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c3 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c4 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c5 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c6 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c7 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c8 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 0 ∧ Q4 (c0 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c1 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c2 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c3 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c4 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c5 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c6 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c7 x0 x1 x2 x3 x4 x5 x6 x7 x8) (c8 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 0 := by
  apply equations
  simpa only [← tangent_chart] using h

def rawTotal (A : E) := ∑ i : Fin 4, ∑ j : Fin 4, A (i,j)

set_option maxHeartbeats 2600000 in
theorem level_tangent (A : E) (h : ∀ t : ℂ, perm (t • A)=24) : rawTotal A = 0 := by
  have E : 6*rawTotal A = (perm ((-2 : ℂ) • A) - 8*perm ((-1 : ℂ) • A) + 8*perm ((1 : ℂ) • A) - perm ((2 : ℂ) • A))/12 := by
    simp [perm, PEqualNP.Gct.Helpers.Sigma4Space.permanent_four, rawTotal, Fin.sum_univ_four] <;> ring
  simp only [h] at E
  linear_combination E / 6


theorem physical_chart (A : E) (sym : ∀ i j : Fin 4, A (i,j)=A (j,i))
    (h : ∀ t : ℂ, perm (t • A)=24) : tangent (A (0,0)) (A (0,1)) (A (0,2)) (A (0,3)) (A (1,1)) (A (1,2)) (A (1,3)) (A (2,2)) (A (2,3)) = A := by
  have e := level_tangent A h
  simp only [rawTotal, Fin.sum_univ_four] at e
  have s10 := sym 1 0
  have s20 := sym 2 0
  have s21 := sym 2 1
  have s30 := sym 3 0
  have s31 := sym 3 1
  have s32 := sym 3 2
  rw [s10,s20,s21,s30,s31,s32] at e
  funext v
  obtain ⟨i,j⟩ := v
  fin_cases i <;> fin_cases j <;> simp [tangent] <;> first | exact (sym _ _) | linear_combination -e

end
end PEqualNP.Outside.L_gct_231.Fourier

import Mathlib
namespace SharpMixed239
open Polynomial
noncomputable section
def p : ℝ[X] := 33*(X^16-X^9-X^7+1)
def q : ℝ[X] := 63*(X^15-X^12-X^4+X)
def t : ℝ[X] := X^10-2*X^9+2*X^7-X^6
def F := p^3-q^3+t^3
def Q : ℝ[X] :=
  (35937)*X^39 +
  (323433)*X^38 +
  (1617165)*X^37 +
  (5679558)*X^36 +
  (15538392)*X^35 +
  (34998804)*X^34 +
  (67411197)*X^33 +
  (114124788)*X^32 +
  (173484747)*X^31 +
  (240801147)*X^30 +
  (309288213)*X^29 +
  (371542626)*X^28 +
  (420949953)*X^27 +
  (452228589)*X^26 +
  (460998864)*X^25 +
  (442943235)*X^24 +
  (394125183)*X^23 +
  (312785712)*X^22 +
  (201795436)*X^21 +
  (69799323)*X^20 +
  (-69799317)*X^19 +
  (-201795434)*X^18 +
  (-312785712)*X^17 +
  (-394125183)*X^16 +
  (-442943235)*X^15 +
  (-460998864)*X^14 +
  (-452228589)*X^13 +
  (-420949953)*X^12 +
  (-371542626)*X^11 +
  (-309288213)*X^10 +
  (-240801147)*X^9 +
  (-173484747)*X^8 +
  (-114124788)*X^7 +
  (-67411197)*X^6 +
  (-34998804)*X^5 +
  (-15538392)*X^4 +
  (-5679558)*X^3 +
  (-1617165)*X^2 +
  (-323433)*X^1 +
  (-35937)*X^0
theorem factor : F=(X-C 1)^9*Q := by simp [F,p,q,t,Q] <;> ring
theorem value : Q.eval 1 = (8 : ℝ) := by norm_num [Q]
theorem checked : F≠0 ∧ rootMultiplicity 1 F=9 := by
  classical
  have unit : ¬Q.IsRoot 1 := by change Q.eval 1≠0; rw [value]; norm_num
  have qnz : Q≠0 := fun z => unit (by simp [z])
  have px : (X-C (1:ℝ))≠0 := X_sub_C_ne_zero 1
  have stage (n : ℕ) : rootMultiplicity (1:ℝ) ((X-C 1)^n)=n := by
    induction n with
    | zero => simp [rootMultiplicity_eq_zero]
    | succ n ih =>
      rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n px) px),ih,rootMultiplicity_X_sub_C]
      simp
  have nonz := mul_ne_zero (pow_ne_zero 9 px) qnz
  rw [factor]
  exact ⟨nonz,by rw [rootMultiplicity_mul nonz,stage,rootMultiplicity_eq_zero unit,Nat.add_zero]⟩

end
end SharpMixed239

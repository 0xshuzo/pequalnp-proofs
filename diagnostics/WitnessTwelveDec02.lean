import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace L237Witness
open Polynomial
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def three (a b c : ℕ) (α β γ : ℝ) : ℝ[X] :=
  C α*X^a+C β*X^b+C γ*X^c
theorem sparse (r : ℝ) (a b c : ℕ) (α β γ : ℝ) :
    (C r*three a b c α β γ).support.card≤3 := by
  classical
  let S : Finset ℕ := {a,b,c}
  have sub : (C r*three a b c α β γ).support⊆S := by
    intro k hk
    by_contra nn
    have ne : k≠a ∧ k≠b ∧ k≠c := by simpa [S] using nn
    have h := Polynomial.mem_support_iff.mp hk
    apply h
    rw [coeff_C_mul]
    simp [three,coeff_add,coeff_C_mul_X_pow,ne.1,ne.2.1,ne.2.2]
  have ca := Finset.card_insert_le a ({b,c}:Finset ℕ)
  have cb := Finset.card_insert_le b ({c}:Finset ℕ)
  have sm := Finset.card_le_card sub
  change _≤(insert a (insert b {c}):Finset ℕ).card at sm
  simp only [Finset.card_singleton] at cb
  omega
def f0 : ℝ[X] := three 0 11 13 (-2) 13 (-11)
def f1 : ℝ[X] := three 1 8 15 (-7) 14 (-7)
def f2 : ℝ[X] := three 3 5 16 (-11) 13 (-2)
def F : ℝ[X] := (40353607)*f0^3+(-5848414)*f1^3+(40353607)*f2^3
def Q : ℝ[X] := (-322828856)*X^36+
  (-3873946272)*X^35+
  (-25180650768)*X^34+
  (-115503697582)*X^33+
  (-416589316416)*X^32+
  (-1253647974852)*X^31+
  (-3265143737128)*X^30+
  (-7535507320614)*X^29+
  (-15637816377456)*X^28+
  (-29449715023925)*X^27+
  (-50684331612264)*X^26+
  (-80252999272173)*X^25+
  (-117689827600072)*X^24+
  (-160858974220518)*X^23+
  (-206070898380228)*X^22+
  (-248600083399122)*X^21+
  (-283478890376136)*X^20+
  (-306374523165165)*X^19+
  (-314351686886692)*X^18+
  (-306374523165165)*X^17+
  (-283478890376136)*X^16+
  (-248600083399122)*X^15+
  (-206070898380228)*X^14+
  (-160858974220518)*X^13+
  (-117689827600072)*X^12+
  (-80252999272173)*X^11+
  (-50684331612264)*X^10+
  (-29449715023925)*X^9+
  (-15637816377456)*X^8+
  (-7535507320614)*X^7+
  (-3265143737128)*X^6+
  (-1253647974852)*X^5+
  (-416589316416)*X^4+
  (-115503697582)*X^3+
  (-25180650768)*X^2+
  (-3873946272)*X^1+
  (-322828856)*X^0

theorem factor : F=(X-C 1)^12*Q := by
  have n2 : (C (2:ℝ) : ℝ[X])=2 := Polynomial.C_eq_natCast 2
  have n7 : (C (7:ℝ) : ℝ[X])=7 := Polynomial.C_eq_natCast 7
  have n11 : (C (11:ℝ) : ℝ[X])=11 := Polynomial.C_eq_natCast 11
  have n13 : (C (13:ℝ) : ℝ[X])=13 := Polynomial.C_eq_natCast 13
  have n14 : (C (14:ℝ) : ℝ[X])=14 := Polynomial.C_eq_natCast 14
  simp [F,Q,f0,f1,f2,three,n2,n7,n11,n13,n14] <;> ring

theorem value : Q.eval 1 = (-3337779344685786 : ℝ) := by norm_num [Q]

theorem checked : F≠0 ∧ rootMultiplicity 1 F=12 := by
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
  have nonz := mul_ne_zero (pow_ne_zero 12 px) qnz
  rw [factor]
  exact ⟨nonz,by rw [rootMultiplicity_mul nonz,stage,rootMultiplicity_eq_zero unit,Nat.add_zero]⟩

theorem example12 :
    ∃ (s : Fin 3 → ℝ) (g : Fin 3 → ℝ[X]),
      (∀ i,s i=1 ∨ s i= -1) ∧ (∀i,(g i).support.card≤3) ∧
      (∑i,C (s i)*g i^3)≠0 ∧ rootMultiplicity 1 (∑i,C (s i)*g i^3)=12 := by
  have cube (w : ℝ) (hw : 0≤w) : ∃r:ℝ,r^3=w := by
    refine ⟨w ^ ((1:ℝ)/3),?_⟩
    rw [← Real.rpow_natCast,← Real.rpow_mul hw]
    norm_num
  obtain ⟨r0,hr0⟩ := cube 40353607 (by norm_num)
  obtain ⟨r1,hr1⟩ := cube 5848414 (by norm_num)
  obtain ⟨r2,hr2⟩ := cube 40353607 (by norm_num)
  let s : Fin 3 → ℝ := ![1,-1,1]
  let g : Fin 3 → ℝ[X] := ![C r0*f0,C r1*f1,C r2*f2]
  refine ⟨s,g,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [s]
  · intro i
    fin_cases i <;> apply sparse
  · have same : (∑i,C (s i)*g i^3)=F := by
      have n5848414 : (C (5848414:ℝ) : ℝ[X])=5848414 := Polynomial.C_eq_natCast 5848414
      have n40353607 : (C (40353607:ℝ) : ℝ[X])=40353607 := Polynomial.C_eq_natCast 40353607
      simp [Fin.sum_univ_three,s,g,F,mul_pow,←map_pow,hr0,hr1,hr2,n5848414,n40353607] <;> ring
    rw [same]
    exact checked
end
end L237Witness

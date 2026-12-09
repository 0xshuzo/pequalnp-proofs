import Mathlib
namespace MatchingRectangleFloor.HalfExtrema
open Finset
variable {I : Type} [Fintype I]
def quad (P : I→I→ℚ) (f : I→ℚ) := ∑i,∑j,P i j*f i*f j
def half (s : I→ℚ) := fun x => (1+s x)/2
def Signs (s : I→ℚ) := ∀i,s i=1 ∨ s i= -1

theorem center (P : I→I→ℚ) (s : I→ℚ) (r : ℚ) (row : ∀i,(∑j,P i j)=r)
    (sym : ∀ i j,P i j=P j i) (bal : (∑i,s i)=0) :
    4*quad P (half s) = quad P (fun _ => 1)+quad P s := by
  have col (j : I) : (∑i,P i j)=r := by rw [←row j];apply sum_congr rfl;intro i _;exact sym i j
  have a : (∑i,∑j,P i j*s i)=0 := by simp only [←sum_mul,row,←mul_sum,bal,mul_zero]
  have b : (∑i,∑j,P i j*s j)=0 := by rw [sum_comm];simp only [←sum_mul,col,←mul_sum,bal,mul_zero]
  have exp (i j : I) : 4*(P i j*half s i*half s j)=P i j+P i j*s i+P i j*s j+P i j*s i*s j := by unfold half;ring
  simp only [quad,mul_sum,exp,sum_add_distrib,mul_one] at *
  linarith only [a,b]

theorem maximal (P : I→I→ℚ) (s c : I→ℚ) (hs : Signs s) (hc : Signs c)
    (pos : ∀i j,0<P i j*c i*c j) :
    quad P s ≤ quad P c ∧ (quad P s=quad P c → s=c ∨ s=fun i => -c i) := by
  classical
  let Z := fun i j => P i j*c i*c j-P i j*s i*s j
  have nn (i j : I) : 0≤Z i j := by
    have e := pos i j
    rcases hs i with si|si <;> rcases hs j with sj|sj <;> rcases hc i with ci|ci <;> rcases hc j with cj|cj <;>
      simp only [Z,si,sj,ci,cj,mul_neg,mul_one,neg_neg] at * <;> linarith
  have total : quad P c-quad P s=∑i,∑j,Z i j := by simp only [Z,quad,sum_sub_distrib]
  have cap : 0≤∑i,∑j,Z i j := sum_nonneg (fun i _ => sum_nonneg (fun j _ => nn i j))
  refine ⟨by linarith,?_⟩
  intro eq
  have zero (i j : I) : Z i j=0 := by
    have a := single_le_sum (s:=univ) (fun z _ => nn i z) (mem_univ j)
    have b := single_le_sum (s:=univ) (fun z _ => sum_nonneg (fun w _ => nn z w)) (mem_univ i)
    linarith only [nn i j,a,b,total,eq]
  have pairwise (i j : I) : s i*s j=c i*c j := by
    have eq := zero i j
    have p := pos i j
    have ne : P i j≠0 := by rintro h;rw [h,zero_mul,zero_mul] at p;exact (lt_irrefl _ p)
    apply mul_left_cancel₀ ne
    dsimp only [Z] at eq
    linarith only [show P i j*(c i*c j)-P i j*(s i*s j)=0 by simpa only [mul_assoc] using eq]
  by_cases empty : IsEmpty I
  · exact Or.inl (funext (fun i => empty.false i |>.elim))
  · obtain ⟨i⟩ := not_isEmpty_iff.mp empty
    have all (j : I) : s i*s j=c i*c j := pairwise i j
    rcases hs i with a|a <;> rcases hc i with b|b
    · exact Or.inl (funext (fun j => by simpa [a,b] using all j))
    · exact Or.inr (funext (fun j => by simpa [a,b] using all j))
    · exact Or.inr (funext (fun j => by have q := all j;simp [a,b] at q;linarith))
    · exact Or.inl (funext (fun j => by simpa [a,b] using all j))

theorem half_maximal (P : I→I→ℚ) (s c : I→ℚ) (hs : Signs s) (hc : Signs c)
    (ps : ∀i j,0<P i j*c i*c j) (r : ℚ) (row : ∀i,(∑j,P i j)=r)
    (sym : ∀ i j,P i j=P j i) (bs : (∑i,s i)=0) (bc : (∑i,c i)=0) :
    quad P (half s) ≤ quad P (half c) ∧
    (quad P (half s)=quad P (half c) → s=c ∨ s=fun i => -c i) := by
  have h := maximal P s c hs hc ps
  have a := center P s r row sym bs
  have b := center P c r row sym bc
  exact ⟨by linarith only [h.1,a,b], fun eq => h.2 (by linarith only [a,b,eq])⟩
end MatchingRectangleFloor.HalfExtrema

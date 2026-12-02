import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_236.AtomSigns
open Polynomial
abbrev Slot := Option (Fin 3 × Fin 3)
def exponent (d : Fin 3 → ℕ) : Slot → ℕ
  | none => d 0 + d 1 + d 2
  | some (i,j) => d i + d i + d j
noncomputable def weight (a : Fin 3 → ℝ) : Slot → ℝ
  | none => 6*(a 0*a 1*a 2)
  | some (i,j) => (if i=j then 1 else 3) * (a i)^2 * a j

theorem expand (d : Fin 3 → ℕ) (a : Fin 3 → ℝ) :
    (∑ i,C (a i)*X^(d i))^3 = ∑ t:Slot,C (weight a t)*X^(exponent d t) := by
  simp [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_three,weight,exponent,
    pow_add,map_mul,map_pow]
  <;> ring

def flag (b : Fin 3 → Bool) : Slot → Bool
  | none => (b 0 ^^ b 1) ^^ b 2
  | some (_,j) => b j
def consistent (b : Bool) (r : ℝ) : Prop := if b then r≤0 else 0≤r

theorem times {x y : ℝ} {b c : Bool} (h : consistent b x) (k : consistent c y) :
    consistent (b ^^ c) (x*y) := by
  cases b <;> cases c <;> simp [consistent] at *
  · exact mul_nonneg h k
  · exact mul_nonpos_of_nonneg_of_nonpos h k
  · exact mul_nonpos_of_nonpos_of_nonneg h k
  · exact mul_nonneg_of_nonpos_of_nonpos h k

theorem slotSigns (a : Fin 3 → ℝ) (b : Fin 3 → Bool) (h : ∀i,consistent (b i) (a i))
    (t : Slot) : consistent (flag b t) (weight a t) := by
  cases t with
  | none =>
    have base : consistent false (6:ℝ) := by norm_num [consistent]
    exact times base (times (times (h 0) (h 1)) (h 2))
  | some v =>
    obtain ⟨i,j⟩ := v
    have pos : consistent false ((if i=j then (1:ℝ) else 3) * (a i)^2) := by
      unfold consistent
      split_ifs <;> positivity
    simpa [weight,flag] using times pos (h j)

def count (b : Fin 3 → Bool) (v : Bool) : ℕ :=
  (Finset.univ.filter (fun t : Slot => flag b t = v)).card

theorem counts (b : Fin 3 → Bool) :
    count b true + count b false = 10 ∧ ∃ k≤5,count b true=2*k := by
  have eqn : b = ![b 0,b 1,b 2] := by funext i; fin_cases i <;> rfl
  have all : ∀ a c d : Bool, count ![a,c,d] true + count ![a,c,d] false = 10 ∧
      (count ![a,c,d] true=0 ∨ count ![a,c,d] true=4 ∨
       count ![a,c,d] true=6 ∨ count ![a,c,d] true=10) := by decide +kernel
  have row := all (b 0) (b 1) (b 2)
  rw [←eqn] at row
  refine ⟨row.1,?_⟩
  rcases row.2 with z|z|z|z
  · exact ⟨0,by decide,by omega⟩
  · exact ⟨2,by decide,by omega⟩
  · exact ⟨3,by decide,by omega⟩
  · exact ⟨5,by decide,by omega⟩

theorem minorityFlag (b : Fin 3 → Fin 3 → Bool) : ∃ v : Bool, (∑ i,count (b i) v) ≤ 14 := by
  obtain ⟨h0,k0,_,e0⟩ := counts (b 0)
  obtain ⟨h1,k1,_,e1⟩ := counts (b 1)
  obtain ⟨h2,k2,_,e2⟩ := counts (b 2)
  by_cases h : (∑ i,count (b i) true) ≤ 14
  · exact ⟨true,h⟩
  · refine ⟨false,?_⟩
    simp only [Fin.sum_univ_three] at h ⊢
    omega
end PEqualNP.Outside.L_gct_236.AtomSigns

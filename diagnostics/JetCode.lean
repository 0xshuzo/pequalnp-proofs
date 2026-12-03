import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238_Frobenius
open scoped BigOperators

theorem repeatCode {K : Type*} [CommRing K] (three : (3:K)=0) (x : Fin 9 → K)
    (m0 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8=0)
    (m1 : x 1 + (2) * x 2 + x 4 + (2) * x 5 + x 7 + (2) * x 8=0)
    (m2 : x 2 + x 5 + x 8=0)
    (m3 : x 3 + x 4 + x 5 + (2) * x 6 + (2) * x 7 + (2) * x 8=0)
    (m4 : x 4 + (2) * x 5 + (2) * x 7 + x 8=0)
    (m5 : x 5 + (2) * x 8=0)
    (m6 : x 6 + x 7 + x 8=0)
    : (∀ j : Fin 3, x ⟨j.val,by omega⟩ = x ⟨j.val+3,by omega⟩ ∧ x ⟨j.val+3,by omega⟩ = x ⟨j.val+6,by omega⟩) ∧ x 0+x 1+x 2=0 := by
  constructor
  · intro j; fin_cases j
    · constructor
      · change x 0 = x 3
        linear_combination m0 + (-1) * m1 + m2 + m3 + (-1) * m4 + m5 + ((-1) * x 3 + (-1) * x 6 + (-1) * x 8) * three
      · change x 3 = x 6
        linear_combination m3 + (-1) * m4 + m5 + ((-1) * x 6 + (-1) * x 8) * three
    · constructor
      · change x 1 = x 4
        linear_combination m1 + m2 + m4 + m5 + ((-1) * x 2 + (-1) * x 4 + (-2) * x 5 + (-1) * x 7 + (-2) * x 8) * three
      · change x 4 = x 7
        linear_combination m4 + m5 + ((-1) * x 5 + (-1) * x 7 + (-1) * x 8) * three
    · constructor
      · change x 2 = x 5
        linear_combination m2 + m5 + ((-1) * x 5 + (-1) * x 8) * three
      · change x 5 = x 8
        linear_combination m5 + ((-1) * x 8) * three
  · linear_combination m0 + (-1) * m3 + m6 + (0) * three


def periodicSupport (S : Finset (Fin 9)) : Nat :=
  ((Finset.univ : Finset (Fin 3)).filter (fun j=>
    (⟨j.val,by omega⟩ : Fin 9)∈S ∧ (⟨j.val+3,by omega⟩ : Fin 9)∈S ∧
      (⟨j.val+6,by omega⟩ : Fin 9)∈S)).card

theorem fivePins : ∀ S ∈ (Finset.univ : Finset (Fin 9)).powerset, S.card ≤ 5 → periodicSupport S ≤ 1 := by
  decide +kernel

theorem supportSix {K : Type*} [CommRing K] [DecidableEq K] (x : Fin 9 → K)
    (rep : ∀ j : Fin 3, x ⟨j.val,by omega⟩ = x ⟨j.val+3,by omega⟩ ∧ x ⟨j.val+3,by omega⟩ = x ⟨j.val+6,by omega⟩)
    (sum : x 0+x 1+x 2=0) (bare : (Finset.univ.filter (fun i=>x i ≠ 0)).card ≤ 5) :
    ∀ i, x i=0 := by
  classical
  let S := Finset.univ.filter (fun i=>x i≠0)
  have hs := fivePins S (Finset.mem_powerset.mpr (Finset.subset_univ _)) bare
  let T := (Finset.univ : Finset (Fin 3)).filter (fun j=>
    (⟨j.val,by omega⟩ : Fin 9)∈S ∧ (⟨j.val+3,by omega⟩ : Fin 9)∈S ∧ (⟨j.val+6,by omega⟩ : Fin 9)∈S)
  have small : T.card ≤ 1 := hs
  have mem (j : Fin 3) (h : x ⟨j.val,by omega⟩ ≠ 0) : j∈T := by
    have r := rep j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [S,←r.1,←r.2] using h⟩
  have unique (i j : Fin 3) (hi : x ⟨i.val,by omega⟩ ≠ 0) (hj : x ⟨j.val,by omega⟩ ≠ 0) : i=j :=
    Finset.card_le_one.mp small i (mem i hi) j (mem j hj)
  have a : x 0=0 := by
    by_contra ha
    have b : x 1=0 := by by_contra hb; exact (by decide : (0:Fin 3)≠1) (unique 0 1 ha hb)
    have c : x 2=0 := by by_contra hc; exact (by decide : (0:Fin 3)≠2) (unique 0 2 ha hc)
    simpa [b,c] using sum
  have b : x 1=0 := by
    by_contra hb
    have c : x 2=0 := by by_contra hc; exact (by decide : (1:Fin 3)≠2) (unique 1 2 hb hc)
    simpa [a,c] using sum
  have c : x 2=0 := by simpa [a,b] using sum
  have r0 := rep 0
  have r1 := rep 1
  have r2 := rep 2
  change x 0=x 3 ∧ x 3=x 6 at r0
  change x 1=x 4 ∧ x 4=x 7 at r1
  change x 2=x 5 ∧ x 5=x 8 at r2
  intro i
  fin_cases i <;> grind

end PEqualNP.Outside.L_gct_238_Frobenius
namespace PEqualNP.Outside.L_gct_238_Frobenius
open scoped BigOperators
abbrev F := ZMod 3
def obs (k : Fin 21) (r : Fin 3) (d : Fin 9) : F := ((3*d.val+r.val).choose k.val : Nat)
def row (t : Fin 7) (d : Fin 9) : F := if t.val<6 then
  (if d.val=t.val then 1 else 0) - (if d.val=t.val+3 then 1 else 0)
  else if d.val<3 then 1 else 0
def weights : Array F := #[1,2,1,2,1,2,1,2,1,1,2,1,2,1,2,1,2,1,0,0,0,0,0,0,1,2,1,1,2,1,0,0,0,1,2,1,1,2,1,0,0,0,0,0,0,0,0,0,1,2,1,0,0,0,0,0,0,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,2,1,2,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,0,0,0,1,2,1,0,0,0,0,0,0,2,1,2,0,0,0,0,0,0,1,2,1,0,1,1,0,2,2,0,1,1,0,1,1,0,2,2,0,1,1,0,0,0,0,0,0,0,1,1,0,1,1,0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,2,2,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,1,1,0,0,1,0,0,2,0,0,1,0,0,1,0,0,2,0,0,1,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,1]
def w (r : Fin 3) (t : Fin 7) (k : Fin 21) : F := weights[147*r.val+21*t.val+k.val]?.getD 0
set_option maxRecDepth 4096
theorem verified : ∀ r t a d, ∑ k : Fin 21, w r t k * obs k a d =
    if r=a then row t d else 0 := by decide +kernel

theorem decode (x : Fin 3 → Fin 9 → F)
    (eqs : ∀ k : Fin 21, (∑ z : Fin 3 × Fin 9, obs k z.1 z.2 * x z.1 z.2)=0) :
    ∀ r t, (∑ d, row t d*x r d)=0 := by
  intro r t
  have h : (∑ z : Fin 3 × Fin 9, (if r=z.1 then row t z.2 else 0)*x z.1 z.2)=0 := by
    calc
      _ = ∑ z : Fin 3 × Fin 9, (∑ k : Fin 21, w r t k*obs k z.1 z.2)*x z.1 z.2 := by
        simp only [verified]
      _ = ∑ k : Fin 21, ∑ z : Fin 3 × Fin 9, (w r t k*obs k z.1 z.2)*x z.1 z.2 := by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ k : Fin 21, w r t k * (∑ z : Fin 3 × Fin 9, obs k z.1 z.2*x z.1 z.2) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = 0 := by simp [eqs]
  rw [Fintype.sum_prod_type] at h
  simpa [ite_mul,Finset.sum_ite_irrel] using h

theorem separated (x : Fin 3 → Fin 9 → F)
    (eqs : ∀ k : Fin 21, (∑ z : Fin 3 × Fin 9, obs k z.1 z.2 * x z.1 z.2)=0)
    (sparse : ∀ r, (Finset.univ.filter (fun d=>x r d≠0)).card ≤ 5) : ∀ r d, x r d=0 := by
  intro r
  have balance := decode x eqs r
  have e0 := balance 0
  norm_num [Fin.sum_univ_succ,row] at e0
  have e1 := balance 1
  norm_num [Fin.sum_univ_succ,row] at e1
  have e2 := balance 2
  norm_num [Fin.sum_univ_succ,row] at e2
  have e3 := balance 3
  norm_num [Fin.sum_univ_succ,row] at e3
  have e4 := balance 4
  norm_num [Fin.sum_univ_succ,row] at e4
  have e5 := balance 5
  norm_num [Fin.sum_univ_succ,row] at e5
  have e6 := balance 6
  norm_num [Fin.sum_univ_succ,row] at e6
  apply supportSix (x r) _ _ (sparse r)
  · intro j; fin_cases j
    · exact ⟨by linear_combination e0,by linear_combination e3⟩
    · exact ⟨by linear_combination e1,by linear_combination e4⟩
    · exact ⟨by linear_combination e2,by linear_combination e5⟩
  · linear_combination e6

theorem jump (n : Nat) : ∀ k : Nat, k<27 → (((n+27).choose k : Nat) : F)=(n.choose k : Nat) := by
  induction n with
  | zero =>
    intro k hk
    have base : ∀ k : Fin 27, ((27.choose k.val : Nat) : F)=(0.choose k.val : Nat) := by decide +kernel
    exact base ⟨k,hk⟩
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      rw [show n+1+27=(n+27)+1 by omega, Nat.choose_succ_succ,Nat.choose_succ_succ]
      push_cast
      rw [ih k (by omega),ih (k+1) hk]

theorem period (n : Nat) (k : Fin 21) : (n.choose k.val : F)=((n%27).choose k.val : Nat) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases lt : n<27
    · rw [Nat.mod_eq_of_lt lt]
    · obtain ⟨a,ha⟩ : ∃ a, n=a+27 := ⟨n-27,by omega⟩
      have mod : n%27=a%27 := by omega
      rw [mod,ha,jump a k.val (by have:=k.isLt;omega)]
      exact ih a (by omega)

end PEqualNP.Outside.L_gct_238_Frobenius

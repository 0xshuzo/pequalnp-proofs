import Mathlib
namespace PEqualNP.Outside.L_gct_236.MixedJets
open Finset
open scoped BigOperators
set_option maxHeartbeats 0

def simpleM (e b d : ℝ) : Nat → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | n+3 => e*simpleM e b d (n+2) + b*simpleM e b d (n+1) + (d-e*b)*simpleM e b d n

def complete (a b c : ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => a
  | 2 => a*a-b
  | n+3 => a*complete a b c (n+2)-b*complete a b c (n+1)+c*complete a b c n

def moment3 (w e : Fin 3 → ℝ) (n : Nat) : ℝ := ∑ i,w i*(e i)^n
def sym1 (e : Fin 3 → ℝ) := e 0+e 1+e 2
def sym2 (e : Fin 3 → ℝ) := e 0*e 1+e 0*e 2+e 1*e 2
def sym3 (e : Fin 3 → ℝ) := e 0*e 1*e 2

theorem nodeRec (w e : Fin 3 → ℝ) (n : Nat) :
    moment3 w e (n+3) = sym1 e*moment3 w e (n+2)-sym2 e*moment3 w e (n+1)+sym3 e*moment3 w e n := by
  simp only [moment3,sym1,sym2,sym3,Fin.sum_univ_three,pow_add]
  ring

theorem simplePhysical (w e : Fin 3 → ℝ) (z : moment3 w e 0=0)
    (one : moment3 w e 1=1) (two : moment3 w e 2=0) :
    ∀ n,moment3 w e n=simpleM (sym1 e) (moment3 w e 3) (moment3 w e 4) n := by
  have at0 := nodeRec w e 0
  have at1 := nodeRec w e 1
  change moment3 w e 3 = sym1 e*moment3 w e 2 - sym2 e*moment3 w e 1 + sym3 e*moment3 w e 0 at at0
  change moment3 w e 4 = sym1 e*moment3 w e 3 - sym2 e*moment3 w e 2 + sym3 e*moment3 w e 1 at at1
  rw [z,one,two] at at0
  rw [one,two] at at1
  have e2 : sym2 e = -moment3 w e 3 := by linarith
  have e3 : sym3 e = moment3 w e 4-sym1 e*moment3 w e 3 := by linarith
  let S := simpleM (sym1 e) (moment3 w e 3) (moment3 w e 4)
  have all3 (n : Nat) : moment3 w e n=S n ∧ moment3 w e (n+1)=S (n+1) ∧ moment3 w e (n+2)=S (n+2) := by
    induction n with
    | zero => exact ⟨z,one,two⟩
    | succ n ih =>
      refine ⟨ih.2.1,ih.2.2,?_⟩
      change moment3 w e (n+3) = sym1 e*S (n+2)+moment3 w e 3*S (n+1)+(moment3 w e 4-sym1 e*moment3 w e 3)*S n
      rw [nodeRec w e n,e2,e3,ih.1,ih.2.1,ih.2.2]
      ring
  exact fun n => (all3 n).1

theorem doublePhysical (w e : Fin 3 → ℝ) (z : moment3 w e 0=0)
    (one : moment3 w e 1=0) (two : moment3 w e 2=2) :
    ∀n,moment3 w e (n+2) = 2*complete (sym1 e) (sym2 e) (sym3 e) n := by
  let C := complete (sym1 e) (sym2 e) (sym3 e)
  have m3 : moment3 w e 3=2*sym1 e := by
    have h := nodeRec w e 0
    change moment3 w e 3 = sym1 e*moment3 w e 2-sym2 e*moment3 w e 1+sym3 e*moment3 w e 0 at h
    rw [z,one,two] at h
    linarith
  have m4 : moment3 w e 4=2*(sym1 e*sym1 e-sym2 e) := by
    have h := nodeRec w e 1
    change moment3 w e 4 = sym1 e*moment3 w e 3-sym2 e*moment3 w e 2+sym3 e*moment3 w e 1 at h
    rw [one,two,m3] at h
    linarith
  have all3 (n : Nat) : moment3 w e (n+2)=2*C n ∧ moment3 w e (n+3)=2*C (n+1) ∧ moment3 w e (n+4)=2*C (n+2) := by
    induction n with
    | zero => exact ⟨by simpa [C,complete] using two,m3,m4⟩
    | succ n ih =>
      refine ⟨ih.2.1,ih.2.2,?_⟩
      change moment3 w e (n+2+3) = 2*(sym1 e*C (n+2)-sym2 e*C (n+1)+sym3 e*C n)
      rw [nodeRec w e (n+2),ih.1,ih.2.1,ih.2.2]
      ring
  exact fun n => (all3 n).1
end PEqualNP.Outside.L_gct_236.MixedJets

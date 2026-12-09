import Mathlib

namespace MatchingRectangleFloor.TournamentFiber
open Finset
abbrev I := Fin 3
abbrev R := Fin 6
def p : R → I → I := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
def evenRow : I → R := ![0,3,4]
def fires (A : Finset R) (r : R) (d k : I) : Bool := decide (∃ s∈A,p s d=p r k)
def alternating (A : Finset R) : Bool := decide
  (∀ r∈A,∀ d k : I,d≠k → fires A r d k ≠ fires A r k d)

theorem even_count : ∀ A : Finset R,alternating A=true →
    ∀ i : I,evenRow i ∈ A → (univ.filter (fun t => evenRow t∈A)).card=2 := by decide

theorem impossible {L : Type} [DecidableEq L] (label : R → L) :
    ¬ ∀ r : R,alternating (univ.filter (fun s => label s=label r))=true := by
  intro h
  let f := fun i : I => label (evenRow i)
  have two (i : I) : (univ.filter (fun t => f t=f i)).card=2 := by
    have a := even_count _ (h (evenRow i)) i (by simp)
    simpa [f] using a
  have other : ∃ i,f i≠f 0 := by
    by_contra! same
    have eq : (univ.filter (fun t => f t=f 0))=univ := by ext t; simp [same]
    have h0 := two 0
    rw [eq,card_univ,Fintype.card_fin] at h0
    omega
  obtain ⟨i,ne⟩ := other
  let A := univ.filter (fun t => f t=f 0)
  let B := univ.filter (fun t => f t=f i)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro t ha hb
    exact ne ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
  have cap := card_le_univ (A∪B)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at cap
  have ha : A.card=2 := two 0
  have hb : B.card=2 := two i
  omega

theorem transpositions (F : I → I → I → Bool)
    (row : ∀ i d k,i≠d → i≠k → d≠k → F i d k≠F k d i)
    (col : ∀ i d k,i≠d → i≠k → d≠k → F i d k≠F d i k)
    (i d k : I) (a : i≠d) (b : i≠k) (c : d≠k) : F i d k ≠ F i k d := by
  have h1 := row i d k a b c
  have h2 := col k d i (Ne.symm c) (Ne.symm b) (Ne.symm a)
  have h3 := row d k i c (Ne.symm a) (Ne.symm b)
  revert h1 h2 h3
  generalize F i d k=X;generalize F k d i=Y;generalize F d k i=Z;generalize F i k d=W
  cases X <;> cases Y <;> cases Z <;> cases W <;> decide

end MatchingRectangleFloor.TournamentFiber

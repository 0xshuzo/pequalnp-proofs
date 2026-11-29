import PEqualNP.Defs
namespace Lpcx178BranchCut
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

theorem resolve_branch {V : Type} [DecidableEq V] {D H R : LinClause V}
    (a : V → Bool) {f : Finset V}
    (rr : R = D.erase (f, false) ∪ H.erase (f, true))
    (fr : ¬ LinClauseSat a R) :
    if Odd (f.filter (fun x => a x = true)).card
    then ¬ LinClauseSat a D else ¬ LinClauseSat a H := by
  subst R
  by_cases h : Odd (f.filter (fun x => a x = true)).card
  · rw [ite_eq_left h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat
  · rw [ite_eq_right h]
    rintro ⟨q, hq, sat⟩
    apply fr
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), sat⟩
    rintro rfl
    simp [LinEqSat, h] at sat

def phase (f : Finset V) (x : V → Bool) := Odd (f.filter (fun i => x i=true)).card

def Split (F : Set (LinClause V)) (π : List (LinClause V)) (P : (V → Bool) → Prop) : Prop :=
  ∃ (pre suf : List (LinClause V)) (C D R : LinClause V) (f : Finset V),
    π=pre++R::suf ∧ IsLinDerivation F suf ∧ C∈suf ∧ D∈suf ∧
    (f,false)∈C ∧ (f,true)∈D ∧ R=C.erase (f,false) ∪ D.erase (f,true) ∧
    (∃x,P x ∧ phase f x) ∧ (∃x,P x ∧ ¬phase f x) ∧ ∀x,P x → ¬LinClauseSat x R

theorem later {F : Set (LinClause V)} {π P} (K : LinClause V) :
    Split F π P → Split F (K::π) P := by
  rintro ⟨pre,suf,C,D,R,f,rfl,rest⟩
  exact ⟨K::pre,suf,C,D,R,f,rfl,rest⟩

theorem physicalSplit {F : Set (LinClause V)} {π : List (LinClause V)}
    (d : IsLinDerivation F π) (P : (V → Bool) → Prop)
    (raw : ∀ C∈F, ∃x,P x ∧ LinClauseSat x C) :
    ∀ K∈π, (∀x,P x → ¬LinClauseSat x K) → Split F π P := by
  classical
  induction d with
  | nil => simp
  | @ax tail C before ax ih =>
    intro K mem fail
    rcases List.mem_cons.mp mem with rfl|hm
    · obtain ⟨x,hx,sat⟩ := raw _ ax
      exact False.elim (fail x hx sat)
    · exact later _ (ih K hm fail)
  | @weak tail C D before hc weaken ih =>
    intro K mem fail
    rcases List.mem_cons.mp mem with rfl|hm
    · exact later _ (ih C hc (fun x hx sat => fail x hx (weaken x sat)))
    · exact later _ (ih K hm fail)
  | @res tail C D R before hc hd rule ih =>
    intro K mem fail
    rcases List.mem_cons.mp mem with rfl|hm
    · obtain ⟨f,fc,fd,eq⟩ := rule
      by_cases pos : ∃x,P x ∧ phase f x
      · by_cases neg : ∃x,P x ∧ ¬phase f x
        · exact ⟨[],tail,C,D,_,f,rfl,before,hc,hd,fc,fd,eq,pos,neg,fail⟩
        · apply later _ (ih C hc ?_)
          intro x hx
          have ph : phase f x := by by_contra hn; exact neg ⟨x,hx,hn⟩
          simpa only [if_pos (show Odd _ from ph)] using resolve_branch x eq (fail x hx)
      · apply later _ (ih D hd ?_)
        intro x hx
        have ph : ¬phase f x := fun yes => pos ⟨x,hx,yes⟩
        simpa only [if_neg (show ¬Odd _ from ph)] using resolve_branch x eq (fail x hx)
    · exact later _ (ih K hm fail)
end Lpcx178BranchCut

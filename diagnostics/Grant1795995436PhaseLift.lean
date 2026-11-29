import PEqualNP.Defs

namespace PEqualNP.Outside.PaidPhaseLift
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def coat (q : LinEq V) (b : Bool) (A : LinClause V) : LinClause V :=
  if b then insert q A else A
theorem weakening {q : LinEq V} {A B : LinClause V} :
    (∀ x, LinClauseSat x A → LinClauseSat x (insert q B)) ↔
    (∀ x, ¬LinEqSat x q → LinClauseSat x A → LinClauseSat x B) := by
  constructor
  · intro h x no yes
    obtain ⟨p,mem,sat⟩:=h x yes
    rcases Finset.mem_insert.mp mem with eq | hi
    · subst p
      exact False.elim (no sat)
    · exact ⟨p,hi,sat⟩
  · intro h x yes
    by_cases ok : LinEqSat x q
    · exact ⟨q,Finset.mem_insert_self _ _,ok⟩
    · obtain ⟨p,mem,sat⟩:=h x ok yes
      exact ⟨p,Finset.mem_insert_of_mem mem,sat⟩

theorem merge {q : LinEq V} {A B D : LinClause V} {u : Finset V}
    (a b : Bool) (fresh : q.1 ≠ u) (ha : (u,false)∈A) (hb : (u,true)∈B)
    (eq : D = A.erase (u,false) ∪ B.erase (u,true)) :
    IsLinResolvent (coat q a A) (coat q b B) (coat q (a || b) D) := by
  classical
  have q0 : q ≠ (u,false) := fun e => fresh (congrArg Prod.fst e)
  have q1 : q ≠ (u,true) := fun e => fresh (congrArg Prod.fst e)
  refine ⟨u,?_,?_,?_⟩
  · cases a <;> simp [coat,ha]
  · cases b <;> simp [coat,hb]
  · rw [eq]
    ext x
    cases a <;> cases b <;> simp only [coat,Bool.false_or,Bool.true_or,if_false,if_true,
      Bool.false_eq_true,Finset.mem_insert,Finset.mem_union,Finset.mem_erase] <;> grind

/-- R is a mixed ordered computation on the two charts. Unguarded entries
remain in the common bank, while only the branch-dependent entries carry q. -/
inductive Program (q : LinEq V) (base : List (LinClause V)) : List (LinClause V) → Prop where
  | start : Program q base base
  | pay {L A B} : Program q base L → A∈L →
      (∀x,¬LinEqSat x q → LinClauseSat x A → LinClauseSat x B) →
      Program q base (coat q true B :: L)
  | join {L A B D u a b} : Program q base L →
      coat q a A∈L → coat q b B∈L → q.1 ≠ u → (u,false)∈A → (u,true)∈B →
      D=A.erase (u,false) ∪ B.erase (u,true) →
      Program q base (coat q (a || b) D :: L)

theorem compile {F : Set (LinClause V)} {q : LinEq V} {base L : List (LinClause V)}
    (h : Program q base L) (initial : IsLinDerivation F base) : IsLinDerivation F L := by
  induction h with
  | start => exact initial
  | pay old mem why ih =>
    simpa [coat] using IsLinDerivation.weak ih mem (weakening.mpr why)
  | join old ma mb ne ha hb eq ih => exact IsLinDerivation.res ih ma mb (merge _ _ ne ha hb eq)

theorem meet {F : Set (LinClause V)} (q : Finset V) {L : List (LinClause V)}
    (proof : IsLinDerivation F L) (left : {(q,false)}∈L) (right : {(q,true)}∈L) :
    IsLinDerivation F ((∅ : LinClause V)::L) := by
  apply IsLinDerivation.res proof left right
  exact ⟨q,by simp,by simp,by simp⟩
end PEqualNP.Outside.PaidPhaseLift

import PEqualNP.Defs

namespace PEqualNP.Outside.Lpcx177BankCuts

open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

/-- Inductive certificate for the clauses reachable after deleting some allowed labels. -/
structure Closed (F : Set (LinClause V)) (allowed mark : LinClause V → Prop) : Prop where
  ax : ∀ C, C ∈ F → allowed C → mark C
  weak : ∀ C D, mark C → allowed D →
    (∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D) → mark D
  res : ∀ C D R, mark C → mark D → allowed R → IsLinResolvent C D R → mark R

theorem propagate {F : Set (LinClause V)} {allowed mark : LinClause V → Prop}
    (cert : Closed F allowed mark) {π : List (LinClause V)}
    (d : IsLinDerivation F π) (bank : ∀ C ∈ π, allowed C) :
    ∀ C ∈ π, mark C := by
  induction d with
  | nil => simp
  | @ax tail C before h ih =>
    intro K hk
    rcases List.mem_cons.mp hk with rfl | hm
    · exact cert.ax _ h (bank _ (by simp))
    · exact ih (fun c hc => bank _ (List.mem_cons_of_mem _ hc)) K hm
  | @weak tail C D before hc imp ih =>
    have ht := ih (fun c hm => bank _ (List.mem_cons_of_mem _ hm))
    intro K hk
    rcases List.mem_cons.mp hk with rfl | hm
    · exact cert.weak _ _ (ht _ hc) (bank _ (by simp)) imp
    · exact ht _ hm
  | @res tail C D R before hc hd rule ih =>
    have ht := ih (fun c hm => bank _ (List.mem_cons_of_mem _ hm))
    intro K hk
    rcases List.mem_cons.mp hk with rfl | hm
    · exact cert.res _ _ _ (ht _ hc) (ht _ hd) (bank _ (by simp)) rule
    · exact ht _ hm

/-- Each disjoint class of deleted labels whose removal separates the empty clause
from the available axioms costs at least one physical line, with arbitrary reuse. -/
theorem physicalCuts {F : Set (Clause V)} {π : List (LinClause V)}
    (refute : IsLinRefutation F π) (B : LinClause V → Prop)
    (bank : ∀ C ∈ π, B C) {n : Nat}
    (cut mark : Fin n → LinClause V → Prop)
    (cert : ∀ i, Closed (linOfClause '' F) (fun C => B C ∧ ¬ cut i C) (mark i))
    (stop : ∀ i, ¬ mark i ∅)
    (disjoint : ∀ i j C, cut i C → cut j C → i = j) :
    n ≤ π.length := by
  classical
  have hit : ∀ i, ∃ C ∈ π, cut i C := by
    intro i
    by_contra none
    apply stop i
    apply propagate (cert i) refute.1 _ ∅ refute.2
    exact fun C hC => ⟨bank C hC, fun h => none ⟨C,hC,h⟩⟩
  choose C mem owner using hit
  let f (i : Fin n) : {v // v ∈ π.toFinset} := ⟨C i, by simpa using mem i⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same : C i = C j := congrArg Subtype.val eq
    exact disjoint i j (C j) (same ▸ owner i) (owner j)
  have card := Fintype.card_le_of_injective f inj
  have h : n ≤ π.toFinset.card := by simpa using card
  exact h.trans (List.toFinset_card_le _)

end PEqualNP.Outside.Lpcx177BankCuts


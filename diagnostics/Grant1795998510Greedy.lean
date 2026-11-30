import Mathlib

namespace MatchingExchange.Search
open Finset
variable {E F : Type} [DecidableEq E] [DecidableEq F]

def neighbors (A : Finset E) (r : E → F → Bool) (S : Finset F) :=
  A.filter fun a => ∃ b ∈ S, r a b = true

def deficient (A : Finset E) (r : E → F → Bool) (S : Finset F) : Bool :=
  decide ((neighbors A r S).card < S.card)

def candidate (order : List F) (A : Finset E) (r : E → F → Bool) (S : Finset F) :=
  order.find? (fun b => decide (b ∈ S) && deficient A r (S.erase b))

def peel (order : List F) (A : Finset E) (r : E → F → Bool) : Nat → Finset F → Finset F
  | 0,S => S
  | n+1,S => match candidate order A r S with
    | none => S
    | some b => peel order A r n (S.erase b)

lemma peeled (order : List F) (A : Finset E) (r : E → F → Bool)
    (n : Nat) (S : Finset F) (enough : S.card ≤ n) (bad : deficient A r S = true)
    (total : ∀ b∈S, b∈order) :
    let P := peel order A r n S
    P ⊆ S ∧ deficient A r P = true ∧ ∀ b∈P, deficient A r (P.erase b) = false := by
  induction n generalizing S with
  | zero =>
    have h := of_decide_eq_true bad
    change (neighbors A r S).card < S.card at h
    omega
  | succ n ih =>
    cases e : candidate order A r S with
    | none =>
      simp only [peel,e]
      refine ⟨fun _ h => h,bad,?_⟩
      intro b hb
      have ee : order.find? (fun z => decide (z ∈ S) && deficient A r (S.erase z)) = none := e
      have stop := List.find?_eq_none.mp ee b (total b hb)
      cases y : deficient A r (S.erase b) <;> simp_all
    | some b =>
      have hm := List.find?_some (p:=fun z => decide (z∈S) && deficient A r (S.erase z)) e
      change (decide (b ∈ S) && deficient A r (S.erase b)) = true at hm
      obtain ⟨hb,holds⟩ := Bool.and_eq_true_iff.mp hm
      have hb' := of_decide_eq_true hb
      have cut := card_erase_add_one hb'
      obtain ⟨sub,valid,stop⟩ := ih (S.erase b) (by omega) holds
        (fun z hz => total z (mem_of_mem_erase hz))
      simp only [peel,e]
      exact ⟨sub.trans (erase_subset _ _),valid,stop⟩

theorem fromLarger (order : List F) (A : Finset E) (B : Finset F) (r : E → F → Bool)
    (more : A.card<B.card) (total : ∀ b∈B, b∈order) :
    let S := peel order A r B.card B
    S ⊆ B ∧ (neighbors A r S).card < S.card ∧
    ∀ b∈S, (S.erase b).card ≤ (neighbors A r (S.erase b)).card := by
  have small := lt_of_le_of_lt (card_le_card (filter_subset (fun a => ∃ b ∈ B, r a b=true) A)) more
  have bad : deficient A r B=true := decide_eq_true small
  obtain ⟨sub,holds,endP⟩ := peeled order A r B.card B (le_refl _) bad total
  refine ⟨sub,of_decide_eq_true holds,?_⟩
  intro b hb
  have stop := endP b hb
  simpa [deficient] using stop

end MatchingExchange.Search

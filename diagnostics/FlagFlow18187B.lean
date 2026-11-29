import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18187
namespace Paid17719

inductive Reach {α : Type} (op : Bool → α → α → α) (goal : α) : Nat → Set α → Prop
  | out {k S} (h : goal ∈ S) : Reach op goal k S
  | gate {k S a b} (d : Bool) (ha : a ∈ S) (hb : b ∈ S)
      (h : Reach op goal k (insert (op d a b) S)) : Reach op goal (k+1) S

end Paid17719
end PEqualNP.Outside.L_meta_18187
namespace PEqualNP.Outside.L_meta_18187.Flow
open Paid17719

variable {α : Type} [DecidableEq α]
variable (op : Bool → α → α → α) (fire : Bool → α → α → Bool) (g : α)

inductive Seen : Bool → Nat → Set α → Prop
  | done {k S} : g∈S → Seen true k S
  | gate {seen k S a b} (d : Bool) : a∈S → b∈S →
      Seen (seen || fire d a b) k (insert (op d a b) S) → Seen seen (k+1) S

inductive Uses : Bool → Nat → Finset α → Prop
  | done : Uses true 0 {g}
  | gate {seen k a b r} (d : Bool) (hn : op d a b ∉ insert a (insert b r)) :
      Uses (seen || fire d a b) k (insert (op d a b) r) →
      Uses seen (k+1) (insert a (insert b r))

variable {op fire g}

theorem unroll {seen k s} (h : Uses op fire g seen k s) {S : Set α} (hs : ∀ x∈s, x∈S) :
    Reach op g k S := by
  induction h generalizing S with
  | done => exact .out (hs g (by simp))
  | @gate seen k a b r d hn tail ih =>
    refine .gate d (hs a (by simp)) (hs b (by simp)) (ih ?_)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|old
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs _ (by simp [old]))

theorem cardinal {seen k s} (h : Uses op fire g seen k s) : s.card≤k+1 := by
  induction h with
  | done => simp
  | @gate seen k a b r d hn tail ih =>
    have hn' : op d a b ∉ r := fun h => hn (by simp [h])
    rw [Finset.card_insert_of_notMem hn'] at ih
    have h1 := Finset.card_insert_le a (insert b r)
    have h2 := Finset.card_insert_le b r
    omega

theorem extract {seen k S} (h : Seen op fire g seen k S) :
    (∃ u<k, Reach op g u S) ∨ (∃ s : Finset α, (∀ x∈s, x∈S) ∧ Uses op fire g seen k s) := by
  classical
  induction h with
  | @done k S hg =>
    cases k with
    | zero => exact Or.inr ⟨{g},by simpa,.done⟩
    | succ k => exact Or.inl ⟨0,by omega,.out hg⟩
  | @gate seen k S a b d ha hb tail ih =>
    rcases ih with ⟨u,hu,run⟩|⟨t,ht,cont⟩
    · exact Or.inl ⟨u+1,by omega,.gate d ha hb run⟩
    · by_cases sub : ∀ x∈t, x∈S
      · exact Or.inl ⟨k,by omega,unroll cont sub⟩
      · let z := op d a b
        have hz : z∈t := by
          by_contra miss
          apply sub
          intro x hx
          rcases Set.mem_insert_iff.mp (ht x hx) with eq | old
          · change x=z at eq
            exact False.elim (miss (eq ▸ hx))
          · exact old
        have hout : z∉S := by
          intro x
          apply sub
          intro w hw
          exact (Set.mem_insert_iff.mp (ht _ hw)).elim (fun e => e.symm ▸ x) id
        let r := t.erase z
        have hr : ∀ x∈r, x∈S := by
          intro x hx
          obtain ⟨neq,hm⟩ := Finset.mem_erase.mp hx
          exact (Set.mem_insert_iff.mp (ht _ hm)).resolve_left neq
        have source : ∀ x∈insert a (insert b r), x∈S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact ha
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact hb
          · exact hr _ hx
        refine Or.inr ⟨_, source,Uses.gate d (fun h => hout (source _ h)) ?_⟩
        change Uses op fire g (seen || fire d a b) k (insert z (t.erase z))
        rw [Finset.insert_erase hz]
        exact cont

end PEqualNP.Outside.L_meta_18187.Flow

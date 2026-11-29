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
namespace PEqualNP.Outside.L_meta_18187.Flow
open Paid17719

section Contract

variable {α β : Type} [DecidableEq α]
variable {op : Bool → α → α → α} {mix : Bool → β → β → β}
variable {fire : Bool → α → α → Bool} {g : α}
variable (image : α → β) (cost : α → Nat) (consts : Set β)

theorem contract {seen k s} (h : Uses op fire g seen k s)
    (unit : ∀ a, cost a ≤ 1) (target : cost g=0)
    (closed : ∀ d a b, cost a=1 → cost b=1 → cost (op d a b)=1)
    (cheap : ∀ d a b, (cost a=1 ∨ cost b=1) →
      image (op d a b)=image a ∨ image (op d a b)=image b ∨ image (op d a b)∈consts)
    (hom : ∀ d a b, image (op d a b)=mix d (image a) (image b)) {T : Set β}
    (hc : consts ⊆ T) (av : ∀ a∈s, image a∈T) :
    ∃ n, Reach mix (image g) n T ∧ n + ∑ a∈s, cost a ≤ k := by
  classical
  induction h generalizing T with
  | done => exact ⟨0,.out (av g (by simp)),by simp [target]⟩
  | @gate seen k a b r d hn tail ih =>
    let z := op d a b
    have hz : z∉r := fun hm => hn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have ha : image a∈T := av _ (by simp)
    have hb : image b∈T := av _ (by simp)
    have hr : ∀ v∈r, image v∈T := fun v mem => av _ (by simp [mem])
    have si (x : α) (A : Finset α) :
        (∑ u∈insert x A,cost u) ≤ cost x+∑u∈A,cost u := by
      by_cases hm : x∈A
      · rw [Finset.insert_eq_of_mem hm]; omega
      · rw [Finset.sum_insert hm]
    have c₁ := si a (insert b r)
    have c₂ := si b r
    by_cases cut : cost a=1 ∨ cost b=1
    · have vz : image z∈T := by
        rcases cheap d a b cut with x|x|x
        · exact x.symm ▸ ha
        · exact x.symm ▸ hb
        · exact hc x
      obtain ⟨n,hnn,bd⟩ := ih hc (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|old
        · exact vz
        · exact hr _ old)
      change n + ∑ u∈insert z r, cost u ≤ k at bd
      rw [Finset.sum_insert hz] at bd
      have dc : cost a + cost b ≤ 1+cost z := by
        have ba := unit a
        have bb := unit b
        by_cases oneA : cost a=1 <;> by_cases oneB : cost b=1
        · have both := closed d a b oneA oneB
          change cost z=1 at both
          omega
        all_goals omega
      exact ⟨n,hnn,by omega⟩
    · have ca : cost a = 0 := by have := unit a; omega
      have cb : cost b = 0 := by have := unit b; omega
      let Z := mix d (image a) (image b)
      have new : image z=Z := hom d a b
      obtain ⟨n,hnn,bd⟩ := ih (T:=insert Z T) (Set.Subset.trans hc (Set.subset_insert _ _)) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|old
        · exact new.symm ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hr _ old))
      change n + ∑ u∈insert z r, cost u ≤ k at bd
      rw [Finset.sum_insert hz] at bd
      exact ⟨n+1,.gate d ha hb hnn,by omega⟩
end Contract
end PEqualNP.Outside.L_meta_18187.Flow

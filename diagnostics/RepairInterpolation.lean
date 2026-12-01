import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.MedianRepair

variable {X I : Type}
def Rising (q : Set I → Prop) := ∀ u v, u ⊆ v → q u → q v

theorem interpolate (always possible target : X → Prop) (features : X → Set I) :
    (∃ q : Set I → Prop, Rising q ∧ ∀ x,
        (always x ∨ (possible x ∧ q (features x))) ↔ target x) ↔
      (∀ x, always x → target x) ∧ (∀ x, target x → always x ∨ possible x) ∧
      (∀ p n, target p → ¬always p → possible n → ¬target n → ¬features p ⊆ features n) := by
  classical
  constructor
  · rintro ⟨q,up,ok⟩
    refine ⟨fun x a => (ok x).mp (Or.inl a),?_,?_⟩
    · intro x t
      rcases (ok x).mpr t with a|⟨b,_⟩
      · exact Or.inl a
      · exact Or.inr b
    · intro p n tp ap bn tn le
      have yes := ((ok p).mpr tp).resolve_left ap
      exact tn ((ok n).mp (Or.inr ⟨bn,up _ _ le yes.2⟩))
  · rintro ⟨sound,live,sep⟩
    let q : Set I → Prop := fun u => ∃ p, target p ∧ ¬always p ∧ features p ⊆ u
    refine ⟨q,?_,?_⟩
    · rintro u v le ⟨p,t,a,h⟩
      exact ⟨p,t,a,h.trans le⟩
    · intro x
      constructor
      · rintro (a|⟨b,p,t,a,h⟩)
        · exact sound _ a
        · by_contra bad
          exact sep p x t a b bad h
      · intro t
        by_cases a : always x
        · exact Or.inl a
        · exact Or.inr ⟨(live x t).resolve_left a,x,t,a,Set.Subset.rfl⟩

def clauseFamily (clauses : Set (Set I)) (input : Set I) :=
  ∀ c ∈ clauses, ∃ i ∈ c, i ∈ input

theorem rawCNF (clauses : Set (Set I)) (edges : Set (I × I)) (reject : Set (Set I)) :
    ((∀ e ∈ edges,clauseFamily clauses {e.1,e.2}) ∧
      (∀ n ∈ reject,¬clauseFamily clauses n)) ↔
    ((∀ c ∈ clauses,∀ e ∈ edges, e.1 ∈ c ∨ e.2 ∈ c) ∧
      (∀ n ∈ reject, ∃ c ∈ clauses, ∀ i ∈ c, i ∉ n)) := by
  classical
  constructor
  · rintro ⟨pos,neg⟩
    constructor
    · intro c hc e he
      obtain ⟨i,hi,mem⟩ := pos e he c hc
      have alt : i=e.1 ∨ i=e.2 := by simpa using mem
      rcases alt with a|b
      · exact Or.inl (a ▸ hi)
      · exact Or.inr (b ▸ hi)
    · intro n hn
      simpa [clauseFamily] using neg n hn
  · rintro ⟨covers,misses⟩
    constructor
    · intro e he c hc
      rcases covers c hc e he with a|b
      · exact ⟨e.1,a,by simp⟩
      · exact ⟨e.2,b,by simp⟩
    · intro n hn ok
      obtain ⟨c,hc,miss⟩ := misses n hn
      obtain ⟨i,hi,yes⟩ := ok c hc
      exact miss i hi yes

end PEqualNP.Outside.L_meta_9743.MedianRepair

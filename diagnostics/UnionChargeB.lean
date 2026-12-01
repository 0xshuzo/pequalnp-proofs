import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.UnionCharge
variable {V : Type} [DecidableEq V]
abbrev Support (V : Type) := Finset V
inductive Run (F : Set (Support V)) : List (Support V) → Prop where
  | start : Run F []
  | add {p A B} : Run F p → (A∈F ∨ A∈p) → (B∈F ∨ B∈p) → Run F ((A∪B)::p)
def touches (Q : Finset (Support V)) (v : V) := ∃ S∈Q,v∈S

theorem batch {F : Set (Support V)} {p} (d : Run F p) :
    ∀ Q : Finset (Support V), (∀ S∈Q,S∈F ∨ S∈p) →
      ∃ U : Finset (Support V), (∀ S∈U,S∈F) ∧ U.card ≤ Q.card+p.length ∧
        ∀ v, touches U v ↔ touches Q v := by
  induction d with
  | start =>
    intro Q ok
    exact ⟨Q,fun S h => by simpa using ok S h,by simp,fun _ => Iff.rfl⟩
  | @add p A B _ a b ih =>
    intro Q ok
    by_cases wanted : A∪B ∈ Q
    · let Z := insert A (insert B (Q.erase (A∪B)))
      have allowed : ∀ S∈Z,S∈F ∨ S∈p := by
        intro S h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact a
        rcases Finset.mem_insert.mp h with rfl|h
        · exact b
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
        rcases ok S mem with f|m
        · exact Or.inl f
        · exact Or.inr ((List.mem_cons.mp m).resolve_left ne)
      have same (v : V) : touches Z v ↔ touches Q v := by
        constructor
        · rintro ⟨S,h,vs⟩
          rcases Finset.mem_insert.mp h with rfl|h
          · exact ⟨_,wanted,Finset.mem_union_left _ vs⟩
          rcases Finset.mem_insert.mp h with rfl|h
          · exact ⟨_,wanted,Finset.mem_union_right _ vs⟩
          · exact ⟨_,(Finset.mem_erase.mp h).2,vs⟩
        · rintro ⟨S,h,vs⟩
          by_cases eq : S=A∪B
          · rw [eq] at vs
            rcases Finset.mem_union.mp vs with av|bv
            · exact ⟨A,Finset.mem_insert_self _ _,av⟩
            · exact ⟨B,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),bv⟩
          · exact ⟨S,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq,h⟩)),vs⟩
      obtain ⟨U,src,sz,cover⟩ := ih Z allowed
      have h1 := Finset.card_insert_le A (insert B (Q.erase (A∪B)))
      have h2 := Finset.card_insert_le B (Q.erase (A∪B))
      have h3 := Finset.card_erase_of_mem wanted
      have positive : 0 < Q.card := Finset.card_pos.mpr ⟨_,wanted⟩
      change U.card≤(insert A (insert B (Q.erase (A∪B)))).card+p.length at sz
      refine ⟨U,src,?_,fun v => (cover v).trans (same v)⟩
      simp only [List.length_cons]; omega
    · have allowed : ∀ S∈Q,S∈F ∨ S∈p := by
        intro S h
        rcases ok S h with f|m
        · exact Or.inl f
        · rcases List.mem_cons.mp m with rfl|member
          · exact (wanted h).elim
          · exact Or.inr member
      obtain ⟨U,src,sz,cover⟩ := ih Q allowed
      exact ⟨U,src,by simp only [List.length_cons]; omega,cover⟩

theorem single {F : Set (Support V)} {p} (d : Run F p) {T} (ready : T∈F ∨ T∈p) :
    ∃ U : Finset (Support V), (∀ S∈U,S∈F ∧ S⊆T) ∧ U.card≤p.length+1 ∧
      ∀ v∈T,∃ S∈U,v∈S := by
  obtain ⟨U,src,sz,same⟩ := batch d {T} (by simpa using ready)
  have eq (v : V) : touches U v ↔ v∈T := by simpa [touches] using same v
  refine ⟨U,?_,by simpa [Nat.add_comm] using sz,fun v h => (eq v).mpr h⟩
  intro S s
  exact ⟨src S s,fun v hv => (eq v).mp ⟨S,s,hv⟩⟩

end PEqualNP.Outside.L_meta_9743.UnionCharge

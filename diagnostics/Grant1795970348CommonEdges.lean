import PEqualNP.Defs

namespace CommonEdges9743
variable {V : Type} [DecidableEq V]

def Linked (E : Finset (V×V)) (S : Finset V) := ∀ c : V→Bool,
  (∀ e∈E, e.1∈S → e.2∈S → c e.1=c e.2) → ∀ u∈S, ∀ v∈S,c u=c v

inductive UnionProgram (V : Type) [DecidableEq V] : List (Finset V) → Nat → Prop
  | start {xs} : (∀ S∈xs,∃ v,S={v}) → UnionProgram V xs 0
  | add {xs k A B} : UnionProgram V xs k → A∈xs → B∈xs → UnionProgram V ((A∪B)::xs) (k+1)

theorem survives {E F : Finset (V×V)} {S : Finset V} (inc : E⊆F) (ln : Linked E S) : Linked F S := by
  intro c good
  exact ln c (fun e he=>good e (inc he))

theorem joined {E : Finset (V×V)} {A B : Finset V} {a b : V} (ha : a∈A) (hb : b∈B)
    (ca : Linked E A) (cb : Linked E B) : Linked (insert (a,b) E) (A∪B) := by
  intro c agree u hu v hv
  have la := ca c (fun e he x y=>agree e (Finset.mem_insert_of_mem he)
    (Finset.mem_union_left _ x) (Finset.mem_union_left _ y))
  have lb := cb c (fun e he x y=>agree e (Finset.mem_insert_of_mem he)
    (Finset.mem_union_right _ x) (Finset.mem_union_right _ y))
  have eq : c a=c b := agree (a,b) (Finset.mem_insert_self _ _)
    (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb)
  rcases Finset.mem_union.mp hu with au|bu <;> rcases Finset.mem_union.mp hv with av|bv
  · exact la _ au _ av
  · exact (la _ au _ ha).trans (eq.trans (lb _ hb _ bv))
  · exact (lb _ bu _ hb).trans (eq.symm.trans (la _ ha _ av))
  · exact lb _ bu _ bv

theorem common {xs : List (Finset V)} {k : Nat} (H : UnionProgram V xs k) :
    ∃ E : Finset (V×V), E.card≤k ∧ ∀ S∈xs, S.Nonempty ∧ Linked E S := by
  classical
  induction H with
  | start singles =>
    refine ⟨∅,by simp,?_⟩
    intro S h
    obtain ⟨v,rfl⟩:=singles S h
    refine ⟨⟨v,by simp⟩,?_⟩
    intro c _ u hu w hw
    rw [Finset.mem_singleton.mp hu,Finset.mem_singleton.mp hw]
  | @add xs k A B old ha hb ih =>
    obtain ⟨E,sz,ln⟩:=ih
    obtain ⟨⟨a,am⟩,ca⟩:=ln A ha
    obtain ⟨⟨b,bm⟩,cb⟩:=ln B hb
    refine ⟨insert (a,b) E,?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right sz 1)
    · intro S mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨⟨a,Finset.mem_union_left _ am⟩,joined am bm ca cb⟩
      · exact ⟨(ln _ m).1,survives (Finset.subset_insert _ _) (ln _ m).2⟩

theorem separates {E : Finset (V×V)} {S : Finset V} (ln : Linked E S) (c : V→Bool)
    {u v : V} (hu : u∈S) (hv : v∈S) (diff : c u≠c v) :
    ∃ e∈E,e.1∈S ∧ e.2∈S ∧ c e.1≠c e.2 := by
  classical
  by_contra! no
  exact diff (ln c (fun e m a b=>no e m a b) _ hu _ hv)
end CommonEdges9743

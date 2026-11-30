import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18963.Geom
open PEqualNP.TopForm
variable {n:Nat} {G:SimpleGraph (Fin n)} [DecidableRel G.Adj]
def rowSafe (G:SimpleGraph (Fin n)) (A B:Finset (Fin n)) (t:Fin n) :=
  ∀ a∈A,∀ b∈B,G.Adj a b ∨ G.Adj t a ∨ G.Adj t b
def rowFires (A B:Finset (Fin n)) (u v:Fin n) :=
  (u∈A ∨ v∈A) ∧ (u∈B ∨ v∈B)
def completeTo (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B:Finset (Fin n)) :=
  A.filter (fun u=>∀b∈B,G.Adj u b)
lemma priceOne (nc:NoFourCycle G) (A B:Finset (Fin n)) (b:2≤B.card) :
 (completeTo G A B).card≤1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  by_contra ne
  have sub : B ⊆ Finset.univ.filter (fun z=>G.Adj u z ∧ G.Adj v z) :=
    fun z hz=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2 z hz,(Finset.mem_filter.mp hv).2 z hz⟩
  have h: B.card≤1:=(Finset.card_le_card sub).trans (nc u v ne)
  omega
lemma rawCover (nc:NoFourCycle G) (color:Fin n → Bool) (bip:∀u v,G.Adj u v → color u≠color v)
    (A B:Finset (Fin n)) :
 ∃ K:Finset (Fin n), K.card≤2 ∧ ∀u v,rowSafe G A B u → rowFires A B u v → u∈K ∨ v∈K := by
  classical
  by_cases a:A.card≤1
  · exact ⟨A,by omega,fun _ _ _ h=>h.1⟩
  by_cases b:B.card≤1
  · exact ⟨B,by omega,fun _ _ _ h=>h.2⟩
  let O:=A∩B
  have os {u o:Fin n} (safe:rowSafe G A B u) (ho:o∈O) : G.Adj u o := by
    have h:=safe o (Finset.mem_inter.mp ho).1 o (Finset.mem_inter.mp ho).2
    rcases h with h|h|h
    · exact False.elim (G.irrefl _ h)
    · exact h
    · exact h
  by_cases large:1<O.card
  · obtain ⟨s,hs,t,ht,st⟩:=Finset.one_lt_card.mp large
    refine ⟨Finset.univ.filter (fun z=>G.Adj s z ∧ G.Adj t z),(nc s t st).trans (by decide),?_⟩
    intro u v safe _
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(os safe hs).symm,(os safe ht).symm⟩)
  let P:=completeTo G A B
  let Q:=completeTo G B A
  have pc:P.card≤1:=priceOne nc _ _ (by omega)
  have qc:Q.card≤1:=priceOne nc _ _ (by omega)
  have core : ∀u v,rowSafe G A B u → rowFires A B u v → u∈P∪Q ∨ v∈O := by
    intro u v safe fires
    by_cases ua:u∈A
    · left
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨ua,?_⟩
      intro y hy
      rcases safe u ua y hy with h|h|h
      · exact h
      · exact False.elim (G.irrefl _ h)
      · exact h
    by_cases ub:u∈B
    · left
      apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨ub,?_⟩
      intro x hx
      rcases safe x hx u ub with h|h|h
      · exact h.symm
      · exact h
      · exact False.elim (G.irrefl _ h)
    exact Or.inr (Finset.mem_inter.mpr ⟨fires.1.resolve_left ua,fires.2.resolve_left ub⟩)
  refine ⟨(P∪Q)∪O,?_,fun u v h f=> (core u v h f).imp (Finset.mem_union_left _) (Finset.mem_union_right _)⟩
  have count:=Finset.card_union_le (P∪Q) O
  have pq:=Finset.card_union_le P Q
  by_cases empty:O=∅
  · have z:O.card=0:=by rw [empty,Finset.card_empty]
    omega
  obtain ⟨o,ho⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  have hl:P=∅ ∨ Q=∅ := by
    by_contra! ne
    obtain ⟨p,hp⟩:=Finset.nonempty_iff_ne_empty.mpr ne.1
    obtain ⟨q,hq⟩:=Finset.nonempty_iff_ne_empty.mpr ne.2
    have hpq := bip p q ((Finset.mem_filter.mp hp).2 q (Finset.mem_filter.mp hq).1)
    have hpo := bip p o ((Finset.mem_filter.mp hp).2 o (Finset.mem_inter.mp ho).2)
    have hqo := bip q o ((Finset.mem_filter.mp hq).2 o (Finset.mem_inter.mp ho).1)
    exact hpq ((Bool.eq_not_of_ne hpo).trans (Bool.eq_not_of_ne hqo).symm)
  rcases hl with h|h
  · have z:P.card=0:=by rw [h,Finset.card_empty]
    omega
  · have z:Q.card=0:=by rw [h,Finset.card_empty]
    omega
end PEqualNP.Outside.L_meta_18963.Geom

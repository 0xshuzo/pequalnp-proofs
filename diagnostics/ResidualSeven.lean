import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10007.Gaps
open Finset
abbrev V := Fin 31
abbrev Box := Finset V × Finset V
theorem saturate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (r : α → β → Prop) (A : Finset α) (B : Finset β)
    (cov : ∀ a b, r a b → a ∈ A ∨ b ∈ B)
    (minimal : ∀ (X : Finset α) (Y : Finset β),
      (∀ a b, r a b → a ∈ X ∨ b ∈ Y) → A.card+B.card ≤ X.card+Y.card) :
    ∃ f : A → β, Function.Injective f ∧ ∀ a : A, r a (f a) ∧ f a ∉ B := by
  classical
  let adj (a : A) := Finset.univ.filter fun b => r a b ∧ b ∉ B
  have hall (s : Finset A) : s.card ≤ (s.biUnion adj).card := by
    let X : Finset α := s.map (Function.Embedding.subtype _)
    let Y := s.biUnion adj
    have Xsub : X ⊆ A := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      exact i.property
    have replacement : ∀ a b, r a b → a ∈ A \ X ∨ b ∈ B ∪ Y := by
      intro a b h
      by_cases hb : b ∈ B
      · exact Or.inr (Finset.mem_union_left _ hb)
      have ha := (cov a b h).resolve_right hb
      by_cases hx : a ∈ X
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hb⟩⟩))
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha,hx⟩)
    have bound := minimal _ _ replacement
    have card := Finset.card_sdiff_add_card_eq_card Xsub
    have union := Finset.card_union_le B Y
    have sizeX : X.card = s.card := Finset.card_map _
    change s.card ≤ Y.card
    omega
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  exact ⟨f,inj,fun a => (Finset.mem_filter.mp (mem a)).2⟩

theorem matchingCover (n m : ℕ) (E : Finset (Fin n × Fin m)) :
    ∃ (M : Finset (Fin n × Fin m)) (A : Finset (Fin n)) (B : Finset (Fin m)),
      M ⊆ E ∧ Set.InjOn Prod.fst (M : Set (Fin n × Fin m)) ∧
      Set.InjOn Prod.snd (M : Set (Fin n × Fin m)) ∧
      (∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B) ∧ A.card+B.card ≤ M.card := by
  classical
  let cover (A : Finset (Fin n)) (B : Finset (Fin m)) :=
    ∀ a b, (a,b) ∈ E → a ∈ A ∨ b ∈ B
  have has : ∃ k, ∃ A B, cover A B ∧ A.card+B.card = k :=
    ⟨_,Finset.univ,∅,fun a _ _ => Or.inl (Finset.mem_univ a),rfl⟩
  obtain ⟨A,B,cov,least⟩ := Nat.find_spec has
  have minAB (X Y) (h : cover X Y) : A.card+B.card ≤ X.card+Y.card := by
    rw [least]
    exact Nat.find_min' has ⟨X,Y,h,rfl⟩
  obtain ⟨f,fi,hf⟩ := saturate (fun (a : Fin n) (b : Fin m) => (a,b) ∈ E) A B cov minAB
  obtain ⟨g,gi,hg⟩ := saturate (fun (b : Fin m) (a : Fin n) => (a,b) ∈ E) B A
    (fun b a h => (cov a b h).symm) (fun Y X h => by
      simpa only [Nat.add_comm] using minAB X Y (fun a b he => (h b a he).symm))
  let pair : A ⊕ B → Fin n × Fin m := Sum.elim (fun a => (a.val,f a)) (fun b => (g b,b.val))
  have first : Function.Injective (Prod.fst ∘ pair) := by
    intro i j eq
    cases i with
    | inl a =>
      cases j with
      | inl a' => exact congrArg Sum.inl (Subtype.ext eq)
      | inr b => exact False.elim ((hg b).2 ((show a.val = g b from eq) ▸ a.property))
    | inr b =>
      cases j with
      | inl a => exact False.elim ((hg b).2 ((show a.val = g b from eq.symm) ▸ a.property))
      | inr b' => exact congrArg Sum.inr (gi eq)
  have second : Function.Injective (Prod.snd ∘ pair) := by
    intro i j eq
    cases i with
    | inl a =>
      cases j with
      | inl a' => exact congrArg Sum.inl (fi eq)
      | inr b => exact False.elim ((hf a).2 ((show b.val = f a from eq.symm) ▸ b.property))
    | inr b =>
      cases j with
      | inl a => exact False.elim ((hf a).2 ((show b.val = f a from eq) ▸ b.property))
      | inr b' => exact congrArg Sum.inr (Subtype.ext eq)
  let M := Finset.univ.image pair
  refine ⟨M,A,B,?_,?_,?_,fun e he => cov _ _ he,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    cases i with
    | inl a => exact (hf a).1
    | inr b => exact (hg b).1
  · intro e he e' he' eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
    exact congrArg pair (first eq)
  · intro e he e' he' eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he'
    exact congrArg pair (second eq)
  · simp [M,Finset.card_image_of_injective _ (Function.Injective.of_comp first)]



/-- If each six-vertex crop still misses an entry, any eleven-slot candidate has
seven missed cells with both coordinates pairwise distinct. -/
theorem sevenGaps (M : V → V → Bool) (L : List Box)
    (crops : ∀ X Y : Finset V, X.card+Y.card=6 →
      ∃ i ∉ X, ∃ j ∉ Y, M i j=false ∧ ¬∃ r∈L, i∈r.1 ∧ j∈r.2) :
    ∃ gaps : Finset (V × V), 7 ≤ gaps.card ∧
      Set.InjOn Prod.fst (gaps : Set (V × V)) ∧ Set.InjOn Prod.snd (gaps : Set (V × V)) ∧
      ∀ p ∈ gaps, M p.1 p.2=false ∧ ¬∃ r∈L, p.1∈r.1 ∧ p.2∈r.2 := by
  classical
  let E := (univ : Finset (V × V)).filter (fun p =>
    M p.1 p.2=false ∧ ¬∃ r∈L, p.1∈r.1 ∧ p.2∈r.2)
  obtain ⟨gaps,X,Y,within,first,second,cover,small⟩ := matchingCover 31 31 E
  have large : 7 ≤ X.card+Y.card := by
    by_contra! few
    have cap : X.card≤31 := by simpa using card_le_univ X
    have rem : (univ \ X).card = 31-X.card := by
      have eq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
      have total : (Finset.univ : Finset V).card = 31 := by decide
      omega
    obtain ⟨D,sub,num⟩ := Finset.exists_subset_card_eq (s := univ \ X)
      (show 6-(X.card+Y.card) ≤ (univ \ X).card by omega)
    have dis : Disjoint X D := Finset.disjoint_left.mpr fun i ix d => (Finset.mem_sdiff.mp (sub d)).2 ix
    have sz := Finset.card_union_of_disjoint dis
    obtain ⟨i,ix,j,jy,h⟩ := crops (X∪D) Y (by omega)
    exact (cover (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
      (fun g => ix (mem_union_left _ g)) jy
  exact ⟨gaps,large.trans small,first,second,fun p hp => (mem_filter.mp (within hp)).2⟩
end PEqualNP.Outside.L_meta_10007.Gaps

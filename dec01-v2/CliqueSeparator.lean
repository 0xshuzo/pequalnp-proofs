import Mathlib

namespace CliqueSeparator

private theorem completeMap {A B : Type} [Fintype B] (f g : A → B)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : Equiv.Perm B, ∀ u, e (f u) = g u := by
  classical
  let q := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  let r : ↥((Set.range f)ᶜ) ≃ ↥((Set.range g)ᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr q])
  let e := (Equiv.Set.sumCompl (Set.range f)).symm.trans
    ((q.sumCongr r).trans (Equiv.Set.sumCompl (Set.range g)))
  refine ⟨e, fun u => ?_⟩
  have hf' := Equiv.Set.sumCompl_apply_inl (Set.range f) (Equiv.ofInjective f hf u)
  have h : (Equiv.Set.sumCompl (Set.range f)).symm (f u) =
      Sum.inl ((Equiv.ofInjective f hf) u) :=
    (Equiv.symm_apply_eq _).mpr hf'.symm
  change (Equiv.Set.sumCompl (Set.range g)) ((q.sumCongr r)
    ((Equiv.Set.sumCompl (Set.range f)).symm (f u))) = g u
  rw [h]
  change (q ((Equiv.ofInjective f hf) u)).val = g u
  simp [q]

/-- If every edge belongs to one of two induced subgraphs and their common
vertices form a clique, colourability of the pieces suffices for colourability
of the union. The palette may be any finite type. -/
theorem colorable_iff {V K : Type} [Fintype K] (G : SimpleGraph V) (L R : Set V)
    (cover : ∀ x, x ∈ L ∨ x ∈ R)
    (edges : ∀ {u v}, G.Adj u v → (u ∈ L ∧ v ∈ L) ∨ (u ∈ R ∧ v ∈ R))
    (clique : G.IsClique (L ∩ R)) :
    Nonempty (G.Coloring K) ↔
      Nonempty ((G.induce L).Coloring K) ∧ Nonempty ((G.induce R).Coloring K) := by
  classical
  constructor
  · intro ⟨c⟩
    let restrict (s : Set V) : (G.induce s).Coloring K :=
      { toFun := fun x => c x.val, map_rel' := fun h => c.map_rel h }
    exact ⟨⟨restrict L⟩, ⟨restrict R⟩⟩
  · rintro ⟨⟨lc⟩, ⟨rc⟩⟩
    let lf (x : ↥(L ∩ R)) : K := lc ⟨x.val,x.property.1⟩
    let rf (x : ↥(L ∩ R)) : K := rc ⟨x.val,x.property.2⟩
    have li : Function.Injective lf := by
      intro x y h
      apply Subtype.ext
      by_contra hn
      exact lc.valid (show (G.induce L).Adj ⟨x.val,x.property.1⟩ ⟨y.val,y.property.1⟩ from
        clique x.property y.property hn) h
    have ri : Function.Injective rf := by
      intro x y h
      apply Subtype.ext
      by_contra hn
      exact rc.valid (show (G.induce R).Adj ⟨x.val,x.property.2⟩ ⟨y.val,y.property.2⟩ from
        clique x.property y.property hn) h
    obtain ⟨p,agree⟩ := completeMap rf lf ri li
    let color (x : V) : K := if h : x ∈ L then lc ⟨x,h⟩ else
      p (rc ⟨x,(cover x).resolve_left h⟩)
    have onL {x : V} (hx : x ∈ L) : color x = lc ⟨x,hx⟩ := by simp [color,hx]
    have onR {x : V} (hx : x ∈ R) : color x = p (rc ⟨x,hx⟩) := by
      by_cases hl : x ∈ L
      · simpa only [color,dif_pos hl,lf,rf] using (agree ⟨x,hl,hx⟩).symm
      · simp [color,hl]
    refine ⟨{toFun := color, map_rel' := ?_}⟩
    intro u v h
    change color u ≠ color v
    rcases edges h with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · rw [onL hu,onL hv]
      exact lc.valid (show (G.induce L).Adj ⟨u,hu⟩ ⟨v,hv⟩ from h)
    · rw [onR hu,onR hv]
      exact p.injective.ne (rc.valid (show (G.induce R).Adj ⟨u,hu⟩ ⟨v,hv⟩ from h))

end CliqueSeparator

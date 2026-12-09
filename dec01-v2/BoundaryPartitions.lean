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


/-- Two palette maps can be aligned by a single permutation precisely when
they give the same partition of their domain into colour classes. -/
theorem permutation_iff {I K : Type} [Fintype K] (f g : I → K) :
    (∃ p : Equiv.Perm K, ∀ i, p (f i) = g i) ↔
      ∀ i j, f i = f j ↔ g i = g j := by
  classical
  constructor
  · rintro ⟨p,h⟩ i j
    rw [← h i, ← h j, p.injective.eq_iff]
  · intro kernels
    let representative (x : Set.range f) : I := x.property.choose
    have eqRep (x : Set.range f) : f (representative x) = x.val := x.property.choose_spec
    let paired (x : Set.range f) : K := g (representative x)
    have inj : Function.Injective paired := by
      intro x y e
      apply Subtype.ext
      exact (eqRep x).symm.trans (((kernels _ _).mpr e).trans (eqRep y))
    obtain ⟨p,hp⟩ := completeMap (fun x : Set.range f => x.val) paired Subtype.val_injective inj
    refine ⟨p, fun i => ?_⟩
    let x : Set.range f := ⟨f i,⟨i,rfl⟩⟩
    exact (hp x).trans ((kernels _ _).mp (eqRep x))

/-- The two induced subgraphs can be glued if and only if there are proper
local colourings that induce exactly the same partition of the overlap.
This criterion also applies to separators that are not cliques. -/
theorem colorable_iff_compatible {V K : Type} [Fintype K] (G : SimpleGraph V) (L R : Set V)
    (cover : ∀ x, x ∈ L ∨ x ∈ R)
    (edges : ∀ {u v}, G.Adj u v → (u ∈ L ∧ v ∈ L) ∨ (u ∈ R ∧ v ∈ R)) :
    Nonempty (G.Coloring K) ↔
      ∃ (lc : (G.induce L).Coloring K) (rc : (G.induce R).Coloring K),
        ∀ x y : ↥(L ∩ R), lc ⟨x.val,x.property.1⟩ = lc ⟨y.val,y.property.1⟩ ↔
          rc ⟨x.val,x.property.2⟩ = rc ⟨y.val,y.property.2⟩ := by
  classical
  constructor
  · intro ⟨c⟩
    let restrict (s : Set V) : (G.induce s).Coloring K :=
      { toFun := fun x => c x.val, map_rel' := fun h => c.map_rel h }
    exact ⟨restrict L, restrict R, fun _ _ => Iff.rfl⟩
  · rintro ⟨lc, rc, kernels⟩
    let lf (x : ↥(L ∩ R)) : K := lc ⟨x.val,x.property.1⟩
    let rf (x : ↥(L ∩ R)) : K := rc ⟨x.val,x.property.2⟩
    obtain ⟨p,agree⟩ := (permutation_iff rf lf).mpr (fun x y => (kernels x y).symm)
    let color (x : V) : K := if h : x ∈ L then lc ⟨x,h⟩ else
      p (rc ⟨x,(cover x).resolve_left h⟩)
    have onL {x : V} (hx : x ∈ L) : color x = lc ⟨x,hx⟩ := by simp [color,hx]
    have onR {x : V} (hx : x ∈ R) : color x = p (rc ⟨x,hx⟩) := by
      by_cases hl : x ∈ L
      · simpa only [color,dite_eq_left hl,lf,rf] using (agree ⟨x,hl,hx⟩).symm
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

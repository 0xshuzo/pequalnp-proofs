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

private theorem fiberSum {X I : Type} [Fintype X] [Fintype I] (f : X → I)
    [∀ i, Fintype {x // f x = i}] :
    Fintype.card X = ∑ i, Fintype.card {x // f x = i} := by
  simpa only [Fintype.card_sigma] using (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm

private theorem productCount {P A B S : Type} [Fintype P] [Fintype A] [Fintype B] [Fintype S]
    (left : P → A) (tag : A → S) (label : B → S)
    (compatible : ∀ a, {p // left p = a} ≃ {b // label b = tag a})
    (move : ∀ i j, {b // label b = i} ≃ {b // label b = j}) :
    Fintype.card P * Fintype.card S = Fintype.card A * Fintype.card B := by
  classical
  cases isEmpty_or_nonempty S with
  | inl he =>
    letI : IsEmpty B := ⟨fun b => he.false (label b)⟩
    simp
  | inr hn =>
    obtain ⟨s⟩ := hn
    let k := Fintype.card {b // label b = s}
    have hc (i : S) : Fintype.card {b // label b = i} = k := Fintype.card_congr (move i s)
    have hP : Fintype.card P = Fintype.card A * k := by
      rw [fiberSum left]
      simp_rw [fun a => (Fintype.card_congr (compatible a)).trans (hc (tag a))]
      simp
    have hB : Fintype.card B = Fintype.card S * k := by
      rw [fiberSum label]
      simp_rw [hc]
      simp
    rw [hP,hB]
    ring

private def restrict {V K : Type} {G : SimpleGraph V} (s : Set V) (c : G.Coloring K) :
    (G.induce s).Coloring K :=
  { toFun := fun x => c x.val, map_rel' := fun h => c.map_rel h }

private def paint {V K : Type} {G : SimpleGraph V} (p : Equiv.Perm K) (c : G.Coloring K) :
    G.Coloring K := { toFun := fun x => p (c x), map_rel' := fun h => p.injective.ne (c.valid h) }

private def boundary {V K : Type} {G : SimpleGraph V} {s : Set V} {i : Set V} (incl : i ⊆ s)
    (clique : G.IsClique i) (c : (G.induce s).Coloring K) : i ↪ K where
  toFun x := c ⟨x.val,incl x.property⟩
  inj' := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    exact c.valid (show (G.induce s).Adj ⟨x.val,incl x.property⟩ ⟨y.val,incl y.property⟩ from
      clique x.property y.property hn) he

private noncomputable def boundaryMove {V K : Type} [Fintype K] {G : SimpleGraph V} {s i : Set V}
    (incl : i ⊆ s) (clique : G.IsClique i) (a b : i ↪ K) :
    {c : (G.induce s).Coloring K // boundary incl clique c = a} ≃
      {c : (G.induce s).Coloring K // boundary incl clique c = b} := by
  classical
  let p := (completeMap a b a.injective b.injective).choose
  have hp (x : i) : p (a x) = b x := (completeMap a b a.injective b.injective).choose_spec x
  refine {
    toFun := fun c => ⟨paint p c.val,?_⟩
    invFun := fun c => ⟨paint p.symm c.val,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · ext x
    have h := DFunLike.congr_fun c.property x
    change p (boundary incl clique c.val x) = b x
    rw [h,hp]
  · ext x
    have h := DFunLike.congr_fun c.property x
    change p.symm (boundary incl clique c.val x) = a x
    rw [h, ← hp, p.symm_apply_apply]
  · intro c
    apply Subtype.ext
    ext x
    exact p.symm_apply_apply _
  · intro c
    apply Subtype.ext
    ext x
    exact p.apply_symm_apply _

private noncomputable def joinFiber {V K : Type} (G : SimpleGraph V) (L R : Set V)
    (cover : ∀ x, x ∈ L ∨ x ∈ R)
    (edges : ∀ {u v}, G.Adj u v → (u ∈ L ∧ v ∈ L) ∨ (u ∈ R ∧ v ∈ R))
    (clique : G.IsClique (L ∩ R)) (l : (G.induce L).Coloring K) :
    {c : G.Coloring K // restrict L c = l} ≃ {r : (G.induce R).Coloring K //
      boundary Set.inter_subset_right clique r = boundary Set.inter_subset_left clique l} := by
  classical
  let merge (r : (G.induce R).Coloring K) (ok : boundary Set.inter_subset_right clique r =
      boundary Set.inter_subset_left clique l) : G.Coloring K := by
    let f (x : V) : K := if h : x ∈ L then l ⟨x,h⟩ else r ⟨x,(cover x).resolve_left h⟩
    have leftRule {x : V} (hx : x ∈ L) : f x = l ⟨x,hx⟩ := dif_pos hx
    have rightRule {x : V} (hx : x ∈ R) : f x = r ⟨x,hx⟩ := by
      by_cases hl : x ∈ L
      · rw [leftRule hl]
        exact (DFunLike.congr_fun ok (⟨x,hl,hx⟩ : ↥(L ∩ R))).symm
      · simp [f,hl]
    refine { toFun := f, map_rel' := ?_ }
    intro u v e
    change f u ≠ f v
    rcases edges e with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · rw [leftRule hu,leftRule hv]
      exact l.valid (show (G.induce L).Adj ⟨u,hu⟩ ⟨v,hv⟩ from e)
    · rw [rightRule hu,rightRule hv]
      exact r.valid (show (G.induce R).Adj ⟨u,hu⟩ ⟨v,hv⟩ from e)
  refine {
    toFun := fun c => ⟨restrict R c.val,?_⟩
    invFun := fun r => ⟨merge r.val r.property,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · ext x
    exact DFunLike.congr_fun c.property (⟨x.val,x.property.1⟩ : L)
  · ext x
    change (if h : x.val ∈ L then _ else _) = _
    rw [dif_pos x.property]
  · intro c
    apply Subtype.ext
    ext x
    change (if h : x ∈ L then _ else _) = _
    by_cases h : x ∈ L
    · rw [dif_pos h]
      exact (DFunLike.congr_fun c.property (⟨x,h⟩ : L)).symm
    · rw [dif_neg h]
      rfl
  · intro r
    apply Subtype.ext
    ext x
    change (if h : x.val ∈ L then _ else _) = _
    by_cases h : x.val ∈ L
    · rw [dif_pos h]
      exact (DFunLike.congr_fun r.property (⟨x.val,h,x.property⟩ : ↥(L ∩ R))).symm
    · rw [dif_neg h]

/-- Number of global proper colourings times the number of injective palettes
on the common clique equals the product of the two local colouring counts. -/
theorem coloring_count {V K : Type} [Fintype V] [Fintype K] (G : SimpleGraph V) (L R : Set V)
    (cover : ∀ x, x ∈ L ∨ x ∈ R)
    (edges : ∀ {u v}, G.Adj u v → (u ∈ L ∧ v ∈ L) ∨ (u ∈ R ∧ v ∈ R))
    (clique : G.IsClique (L ∩ R)) :
    Nat.card (G.Coloring K) * Nat.card (↥(L ∩ R) ↪ K) =
      Nat.card ((G.induce L).Coloring K) * Nat.card ((G.induce R).Coloring K) := by
  classical
  letI : Fintype (G.Coloring K) := Fintype.ofInjective DFunLike.coe DFunLike.coe_injective
  letI : Fintype ((G.induce L).Coloring K) := Fintype.ofInjective DFunLike.coe DFunLike.coe_injective
  letI : Fintype ((G.induce R).Coloring K) := Fintype.ofInjective DFunLike.coe DFunLike.coe_injective
  simpa only [Nat.card_eq_fintype_card] using
    (productCount (restrict L) (boundary Set.inter_subset_left clique)
      (boundary Set.inter_subset_right clique) (joinFiber G L R cover edges clique)
      (boundaryMove Set.inter_subset_right clique))

end CliqueSeparator

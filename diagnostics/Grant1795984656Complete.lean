import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60340

def adjS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x y : Fin v) : Prop :=
  x ∉ S ∧ y ∉ S ∧ x ≠ y ∧ ∃ e ∈ F, x ∈ e ∧ y ∈ e

noncomputable def compsS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : Finset (Finset (Fin v)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let alive := Finset.univ \ S
  let adj := fun x y : Fin v => x ∈ alive ∧ y ∈ alive ∧ x ≠ y ∧ ∃ e ∈ F, x ∈ e ∧ y ∈ e
  alive.image (fun x => alive.filter (fun y => Relation.ReflTransGen adj x y))

noncomputable def isoS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((compsS v F S).filter (fun T => T.card = 1)).card

noncomputable def oddS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((compsS v F S).filter (fun T => 3 ≤ T.card ∧ T.card % 2 = 1)).card

noncomputable def defectS (v : ℕ) (F : Finset (Finset (Fin v))) (d : ℕ) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ : Finset (Finset (Fin v))).sup (fun S =>
    d * isoS v F S + (d % 2) * oddS v F S - d * S.card)

noncomputable def nuS (v : ℕ) (F : Finset (Finset (Fin v))) (d : ℕ) : ℕ := (d * v - defectS v F d) / 2

theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

section comps
variable {v : ℕ} {F : Finset (Finset (Fin v))} {S : Finset (Fin v)}

theorem adjS_symm {x y : Fin v} (h : adjS v F S x y) : adjS v F S y x := by
  obtain ⟨hx, hy, hne, e, he, hxe, hye⟩ := h
  exact ⟨hy, hx, fun h => hne h.symm, e, he, hye, hxe⟩

theorem R_symm {x y : Fin v} (h : Relation.ReflTransGen (adjS v F S) x y) :
    Relation.ReflTransGen (adjS v F S) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adjS_symm hab) ih

theorem R_alive {x y : Fin v} (h : Relation.ReflTransGen (adjS v F S) x y) (hx : x ∉ S) :
    y ∉ S := by
  induction h with
  | refl => exact hx
  | tail _ hab _ => exact hab.2.1

theorem mem_compsS {T : Finset (Fin v)} : T ∈ compsS v F S ↔
    ∃ x, x ∉ S ∧ ∀ y, y ∈ T ↔ (y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y) := by
  classical
  unfold compsS
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact Iff.rfl
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, Finset.ext fun y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact (h y).symm

open Classical in
noncomputable def clsS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x : Fin v) :
    Finset (Fin v) :=
  Finset.univ.filter (fun y => y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y)

theorem mem_clsS {x y : Fin v} :
    y ∈ clsS v F S x ↔ y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y := by
  classical
  unfold clsS; simp

theorem clsS_mem {x : Fin v} (hx : x ∉ S) : clsS v F S x ∈ compsS v F S :=
  mem_compsS.mpr ⟨x, hx, fun _ => mem_clsS⟩

theorem self_mem_clsS {x : Fin v} (hx : x ∉ S) : x ∈ clsS v F S x :=
  mem_clsS.mpr ⟨hx, Relation.ReflTransGen.refl⟩

theorem eq_clsS {T : Finset (Fin v)} (hT : T ∈ compsS v F S) {y : Fin v} (hy : y ∈ T) :
    T = clsS v F S y := by
  obtain ⟨x, hx, h⟩ := mem_compsS.mp hT
  obtain ⟨_, hxy⟩ := (h y).mp hy
  ext z
  rw [h z, mem_clsS]
  constructor
  · rintro ⟨hz, hxz⟩; exact ⟨hz, (R_symm hxy).trans hxz⟩
  · rintro ⟨hz, hyz⟩; exact ⟨hz, hxy.trans hyz⟩

theorem mem_comps_alive {T : Finset (Fin v)} (hT : T ∈ compsS v F S) {y : Fin v} (hy : y ∈ T) :
    y ∉ S := by
  obtain ⟨x, _, h⟩ := mem_compsS.mp hT
  exact ((h y).mp hy).1

theorem comps_eq_of_mem {T T' : Finset (Fin v)} (hT : T ∈ compsS v F S) (hT' : T' ∈ compsS v F S)
    {y : Fin v} (hy : y ∈ T) (hy' : y ∈ T') : T = T' :=
  (eq_clsS hT hy).trans (eq_clsS hT' hy').symm

theorem clsS_eq_iff {x y : Fin v} (hx : x ∉ S) :
    clsS v F S x = clsS v F S y ↔ (y ∉ S ∧ Relation.ReflTransGen (adjS v F S) x y) := by
  constructor
  · intro h
    by_cases hy : y ∈ S
    · exfalso
      have := self_mem_clsS (F := F) hx
      rw [h, mem_clsS] at this
      exact R_alive (R_symm this.2) this.1 hy
    · have := self_mem_clsS (F := F) hy
      rw [← h, mem_clsS] at this
      exact this
  · rintro ⟨hy, hxy⟩
    exact eq_clsS (clsS_mem hx) (mem_clsS.mpr ⟨hy, hxy⟩)

theorem sum_comps (g : Fin v → ℕ) :
    ∑ y ∈ Finset.univ \ S, g y = ∑ T ∈ compsS v F S, ∑ y ∈ T, g y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ \ S) (t := compsS v F S)
    (g := clsS v F S) (fun y hy => clsS_mem (Finset.mem_sdiff.mp hy).2)]
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext y
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hy, rfl⟩; exact self_mem_clsS hy
  · intro hy; exact ⟨mem_comps_alive hT hy, (eq_clsS hT hy).symm⟩

def isolS (v : ℕ) (F : Finset (Finset (Fin v))) (S : Finset (Fin v)) (x : Fin v) : Prop :=
  x ∉ S ∧ ∀ y, ¬ adjS v F S x y

theorem R_of_isol {x y : Fin v} (hx : isolS v F S x) (h : Relation.ReflTransGen (adjS v F S) x y) :
    y = x := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, _⟩
  · exact h.symm
  · exact absurd hz (hx.2 z)

theorem clsS_isol {x : Fin v} (hx : isolS v F S x) : clsS v F S x = {x} := by
  ext y
  rw [mem_clsS, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩; exact R_of_isol hx h
  · rintro rfl; exact ⟨hx.1, Relation.ReflTransGen.refl⟩

theorem card_clsS_of_not_isol {x : Fin v} (hx : x ∉ S) (hni : ¬ isolS v F S x) :
    2 ≤ (clsS v F S x).card := by
  have : ∃ y, adjS v F S x y := by
    by_contra h
    push Not at h
    exact hni ⟨hx, h⟩
  obtain ⟨y, hy⟩ := this
  have h1 : x ∈ clsS v F S x := self_mem_clsS hx
  have h2 : y ∈ clsS v F S x := mem_clsS.mpr ⟨hy.2.1, Relation.ReflTransGen.single hy⟩
  have : ({x, y} : Finset (Fin v)) ⊆ clsS v F S x := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rw [Finset.card_pair hy.2.2.1] at this
  exact this

theorem card_one_iff {T : Finset (Fin v)} (hT : T ∈ compsS v F S) :
    T.card = 1 ↔ ∃ x, isolS v F S x ∧ T = {x} := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨x, ⟨mem_comps_alive hT (Finset.mem_singleton_self x), fun y hy => ?_⟩, rfl⟩
    have := eq_clsS hT (Finset.mem_singleton_self x)
    have hy' : y ∈ clsS v F S x := mem_clsS.mpr ⟨hy.2.1, Relation.ReflTransGen.single hy⟩
    rw [← this, Finset.mem_singleton] at hy'
    exact hy.2.2.1 hy'.symm
  · rintro ⟨x, _, rfl⟩; exact Finset.card_singleton x

open Classical in
theorem isoS_eq : isoS v F S = (Finset.univ.filter (fun x => isolS v F S x)).card := by
  unfold isoS
  symm
  apply Finset.card_bij (fun x _ => ({x} : Finset (Fin v)))
  · intro x hx
    have hx' : isolS v F S x := (Finset.mem_filter.mp hx).2
    have := clsS_isol hx'
    rw [mem_filter', ← this]
    exact ⟨clsS_mem hx'.1, by rw [this]; exact Finset.card_singleton x⟩
  · intro x _ y _ h
    exact Finset.singleton_injective h
  · intro T hT
    obtain ⟨hT, h1⟩ := mem_filter'.mp hT
    obtain ⟨x, hx, rfl⟩ := (card_one_iff hT).mp h1
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

end comps

open SimpleGraph

section TB
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def aug (H : SimpleGraph Y) (K : ℕ) : SimpleGraph (Y ⊕ Fin K) where
  Adj p q := p ≠ q ∧ ∀ a b, p = Sum.inl a → q = Sum.inl b → H.Adj a b
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨fun h => h1 h.symm, fun a b hp hq => (h2 b a hq hp).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem aug_case1 (H : SimpleGraph Y) (K : ℕ) (hpar : Even (Fintype.card Y + K))
    (u : Set (Y ⊕ Fin K)) (r : Fin K) (hr : Sum.inr r ∉ u) :
    ((⊤ : (aug H K).Subgraph).deleteVerts u).coe.oddComponents.ncard ≤ u.ncard := by
  set G' := ((⊤ : (aug H K).Subgraph).deleteVerts u).coe
  let z0 : ((⊤ : (aug H K).Subgraph).deleteVerts u).verts := ⟨Sum.inr r, by simp [hr]⟩
  have hall : ∀ c : G'.ConnectedComponent, c = G'.connectedComponentMk z0 := by
    intro c
    induction c using ConnectedComponent.ind with
    | h z =>
      by_cases hz : z = z0
      · rw [hz]
      · apply ConnectedComponent.sound
        apply Adj.reachable
        rw [Subgraph.coe_adj]
        refine (Subgraph.deleteVerts_adj).mpr ⟨by simp, z.2.2, by simp, (by simpa using hr), ?_⟩
        rw [Subgraph.top_adj]
        exact ⟨fun h => hz (Subtype.ext h), fun a b _ hb => absurd hb Sum.inr_ne_inl⟩
  have hle : G'.oddComponents.ncard ≤ 1 := by
    calc G'.oddComponents.ncard ≤ ({G'.connectedComponentMk z0} : Set _).ncard := by
          apply Set.ncard_le_ncard
          · intro c _; simp [hall c]
          · exact Set.toFinite _
      _ = 1 := Set.ncard_singleton _
  by_cases hu : u.ncard = 0
  · have hu' : u = ∅ := (Set.ncard_eq_zero (Set.toFinite u)).mp hu
    have hev : ¬ Odd G'.oddComponents.ncard := by
      rw [odd_ncard_oddComponents]
      subst hu'
      rw [Nat.not_odd_iff_even]
      have : Nat.card (((⊤ : (aug H K).Subgraph).deleteVerts (∅ : Set (Y ⊕ Fin K))).verts) =
          Fintype.card Y + K := by
        rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_empty, Nat.card_univ,
          Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
      rw [this]; exact hpar
    rw [hu]
    rcases Nat.lt_or_ge G'.oddComponents.ncard 1 with h | h
    · omega
    · exact absurd (by rw [show G'.oddComponents.ncard = 1 by omega]; exact odd_one) hev
  · omega

omit [DecidableEq Y] in
theorem aug_case2 (H : SimpleGraph Y) (K : ℕ)
    (u : Set (Y ⊕ Fin K)) (hr : ∀ r : Fin K, Sum.inr r ∈ u) :
    ((⊤ : (aug H K).Subgraph).deleteVerts u).coe.oddComponents.ncard =
      ((⊤ : H.Subgraph).deleteVerts (Sum.inl ⁻¹' u)).coe.oddComponents.ncard ∧
    u.ncard = (Sum.inl ⁻¹' u).ncard + K := by
  set U : Set Y := Sum.inl ⁻¹' u
  set G' := ((⊤ : (aug H K).Subgraph).deleteVerts u).coe
  set H' := ((⊤ : H.Subgraph).deleteVerts U).coe
  let f : ((⊤ : H.Subgraph).deleteVerts U).verts → ((⊤ : (aug H K).Subgraph).deleteVerts u).verts :=
    fun x => ⟨Sum.inl x.1, by
      have := x.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and] at this ⊢
      exact this⟩
  have fb : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      have := congrArg Subtype.val h
      exact Sum.inl_injective this
    · intro z
      rcases z with ⟨p, hp⟩
      have hp' : p ∉ u := by
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and] at hp
        exact hp
      cases p with
      | inl a =>
        refine ⟨⟨a, ?_⟩, rfl⟩
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and, U, Set.mem_preimage]
        exact hp'
      | inr r => exact absurd (hr r) hp'
  let φ : H' ≃g G' :=
    { toEquiv := Equiv.ofBijective f fb
      map_rel_iff' := by
        intro x y
        simp only [Equiv.ofBijective_apply, H', G', Subgraph.coe_adj, Subgraph.deleteVerts_adj,
          Subgraph.top_adj, Subgraph.verts_top, Set.mem_univ, true_and, f]
        constructor
        · rintro ⟨_, _, h⟩
          refine ⟨?_, ?_, h.2 _ _ rfl rfl⟩
          · have := x.2
            simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
              true_and] at this
            exact this
          · have := y.2
            simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
              true_and] at this
            exact this
        · rintro ⟨hx, hy, h⟩
          refine ⟨hx, hy, fun he => ?_, ?_⟩
          · exact h.ne (Sum.inl_injective he)
          · intro a b ha hb
            rw [Sum.inl_injective ha, Sum.inl_injective hb] at h
            exact h }
  constructor
  · let e := φ.connectedComponentEquiv
    have himg : G'.oddComponents = e '' H'.oddComponents := by
      ext c
      constructor
      · intro hc
        refine ⟨e.symm c, ?_, by simp⟩
        have h1 := Nat.card_coe_set_eq (e.symm c).supp
        have h2 := Nat.card_coe_set_eq (e (e.symm c)).supp
        have h3 := Nat.card_congr (ConnectedComponent.isoEquivSupp φ (e.symm c))
        simp only [Set.mem_ofPred_eq] at hc ⊢
        rw [← h1, h3, h2]
        simpa using hc
      · rintro ⟨c', hc', rfl⟩
        have h1 := Nat.card_coe_set_eq c'.supp
        have h2 := Nat.card_coe_set_eq (e c').supp
        have h3 := Nat.card_congr (ConnectedComponent.isoEquivSupp φ c')
        simp only [Set.mem_ofPred_eq] at hc' ⊢
        rw [← h2, ← h3, h1]
        exact hc'
    rw [himg, Set.ncard_image_of_injective _ e.injective]
  · have hu : u = Sum.inl '' U ∪ Set.range Sum.inr := by
      ext p
      cases p with
      | inl a => simp [U]
      | inr r => simp [hr r]
    rw [hu, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨r, hr'⟩
      exact Sum.inr_ne_inl hr'

theorem aug_tutte (H : SimpleGraph Y) (K : ℕ) (hpar : Even (Fintype.card Y + K))
    (hH : ∀ U : Set Y, ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + K) :
    ∃ M : (aug H K).Subgraph, M.IsPerfectMatching := by
  rw [tutte]
  intro u hu
  unfold IsTutteViolator at hu
  by_cases h : ∃ r : Fin K, Sum.inr r ∉ u
  · obtain ⟨r, hr⟩ := h
    have := aug_case1 H K hpar u r hr
    omega
  · push Not at h
    obtain ⟨h1, h2⟩ := aug_case2 H K u h
    have := hH (Sum.inl ⁻¹' u)
    omega

theorem aug_extract (H : SimpleGraph Y) (K : ℕ) (M : (aug H K).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ (A : Finset Y) (π : Y → Y), (∀ a ∈ A, π a ∈ A ∧ π (π a) = a ∧ H.Adj a (π a)) ∧
      Fintype.card Y ≤ A.card + K := by
  classical
  have hex : ∀ x, ∃! y, M.Adj x y := fun x => hM.1 (hM.2 x)
  let p : Y ⊕ Fin K → Y ⊕ Fin K := fun x => (hex x).exists.choose
  have hp : ∀ x, M.Adj x (p x) := fun x => (hex x).exists.choose_spec
  have huniq : ∀ x y, M.Adj x y → y = p x := fun x y h => (hex x).unique h (hp x)
  let A : Finset Y := Finset.univ.filter (fun a => ∃ b, p (Sum.inl a) = Sum.inl b)
  let π : Y → Y := fun a => Sum.elim id (fun _ => a) (p (Sum.inl a))
  refine ⟨A, π, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
    have hπ : π a = b := by simp only [π, hb, Sum.elim_inl, id]
    have hadj : M.Adj (Sum.inl a) (Sum.inl b) := hb ▸ hp _
    have hba : p (Sum.inl b) = Sum.inl a := (huniq _ _ hadj.symm).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hπ]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hba⟩
    · rw [hπ]; simp only [π, hba, Sum.elim_inl, id]
    · rw [hπ]
      exact (M.adj_sub hadj).2 a b rfl rfl
  · have hc : (Finset.univ \ A).card ≤ K := by
      have : ∀ a ∈ Finset.univ \ A, ∃ r, p (Sum.inl a) = Sum.inr r := by
        intro a ha
        have hna : ¬ ∃ b, p (Sum.inl a) = Sum.inl b := by
          simpa [A] using ha
        cases hq : p (Sum.inl a) with
        | inl b => exact absurd ⟨b, hq⟩ hna
        | inr r => exact ⟨r, rfl⟩
      let g : Y → ℕ := fun a =>
        Sum.elim (fun _ => 0) (fun r : Fin K => r.val) (p (Sum.inl a))
      calc (Finset.univ \ A).card ≤ (Finset.range K).card := by
            apply Finset.card_le_card_of_injOn g
            · intro a ha
              obtain ⟨r, hr⟩ := this a ha
              simp only [Finset.coe_range, Set.mem_Iio, g, hr, Sum.elim_inr]
              exact r.2
            intro a ha a' ha' hg
            obtain ⟨r, hr⟩ := this a ha
            obtain ⟨r', hr'⟩ := this a' ha'
            have hgr : g a = r := by simp only [g, hr, Sum.elim_inr]
            have hgr' : g a' = r' := by simp only [g, hr', Sum.elim_inr]
            have hrr : r = r' := Fin.ext (hgr.symm.trans (hg.trans hgr'))
            have h1 : M.Adj (Sum.inr r) (Sum.inl a) := (hr ▸ hp (Sum.inl a)).symm
            have h2 : M.Adj (Sum.inr r) (Sum.inl a') := hrr ▸ (hr' ▸ hp (Sum.inl a')).symm
            have := (huniq _ _ h1).trans (huniq _ _ h2).symm
            exact Sum.inl_injective this
        _ = K := by simp
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ] at this
    omega

end TB

def blow (v d : ℕ) (F : Finset (Finset (Fin v))) : SimpleGraph (Fin v × Fin d) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ e ∈ F, a.1 ∈ e ∧ b.1 ∈ e
  symm := ⟨fun _ _ ⟨h1, e, he, ha, hb⟩ => ⟨fun h => h1 h.symm, e, he, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section blowT
open SimpleGraph
variable {v d : ℕ} {F : Finset (Finset (Fin v))}

theorem mem_dv {U : Set (Fin v × Fin d)} (z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) :
    z.val ∉ U := by
  have := z.2
  simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
    true_and] at this
  exact this

theorem dv_adj {U : Set (Fin v × Fin d)} (z z' : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Adj z z' ↔ (blow v d F).Adj z.val z'.val := by
  rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj]
  constructor
  · rintro ⟨_, _, _, _, h⟩; exact h
  · intro h; exact ⟨by simp, mem_dv z, by simp, mem_dv z', h⟩

theorem dv_proj {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U)
    {z z' : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts}
    (h : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Reachable z z') :
    Relation.ReflTransGen (adjS v F S) z.val.1 z'.val.1 := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    rename_i a b _
    rw [dv_adj] at hab
    obtain ⟨hne, e, he, ha, hb⟩ := hab
    refine ih.tail ⟨fun hs => mem_dv a (hS _ hs a.val.2), fun hs => mem_dv b (hS _ hs b.val.2),
      hne, e, he, ha, hb⟩

theorem dv_reach {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U)
    {z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts}
    (hz : ¬ isolS v F S z.val.1) (hzS : z.val.1 ∉ S)
    {y : Fin v} (hy : Relation.ReflTransGen (adjS v F S) z.val.1 y) (j : Fin d)
    (hj : (y, j) ∉ U) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Reachable z
      ⟨(y, j), by simp [hj]⟩ := by
  have step : ∀ (x y : Fin v) (i j : Fin d) (hi : (x, i) ∉ U) (hj : (y, j) ∉ U),
      adjS v F S x y →
      ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.Adj ⟨(x, i), by simp [hi]⟩
        ⟨(y, j), by simp [hj]⟩ := by
    intro x y i j hi hj h
    rw [dv_adj]
    exact ⟨h.2.2.1, h.2.2.2⟩
  induction hy generalizing j with
  | refl =>
    have : ∃ w, adjS v F S z.val.1 w := by
      by_contra h
      push Not at h
      exact hz ⟨hzS, h⟩
    obtain ⟨w, hw⟩ := this
    obtain ⟨k, hk⟩ := hS w hw.2.1
    have h1 := step z.val.1 w z.val.2 k (mem_dv z) hk hw
    have h2 := step w z.val.1 k j hk hj (adjS_symm hw)
    have hzz : (⟨(z.val.1, z.val.2), by simp [mem_dv z]⟩ :
        ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts) = z := rfl
    rw [hzz] at h1
    exact h1.reachable.trans h2.reachable
  | tail _ hab ih =>
    rename_i b c _
    obtain ⟨k, hk⟩ := hS b hab.1
    exact (ih k hk).trans (step b c k j hk hj hab).reachable

theorem dv_supp {U : Set (Fin v × Fin d)} {S : Finset (Fin v)}
    (hS1 : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U) (hS2 : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U)
    (c : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.ConnectedComponent)
    (z : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts)
    (hzc : ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.connectedComponentMk z = c)
    (hz : ¬ isolS v F S z.val.1)
    (hT : ∀ x ∈ clsS v F S z.val.1, ∀ i, (x, i) ∉ U) :
    c.supp.ncard = (clsS v F S z.val.1).card * d := by
  classical
  have hzS : z.val.1 ∉ S := fun h => mem_dv z (hS1 _ h z.val.2)
  have hsupp : c.supp = {w | w.val.1 ∈ clsS v F S z.val.1} := by
    ext w
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq, mem_clsS]
    rw [← hzc, ConnectedComponent.eq]
    constructor
    · intro h
      exact ⟨fun hs => mem_dv w (hS1 _ hs w.val.2), dv_proj hS1 h.symm⟩
    · rintro ⟨_, h⟩
      exact (dv_reach hS2 hz hzS h w.val.2 (mem_dv w)).symm
  rw [hsupp]
  have himg : Subtype.val '' {w : ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts |
      w.val.1 ∈ clsS v F S z.val.1} = ↑(clsS v F S z.val.1 ×ˢ (Finset.univ : Finset (Fin d))) := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_product, Finset.coe_univ,
      Set.mem_prod, Set.mem_univ, and_true, Finset.mem_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hp
      exact ⟨⟨p, by simpa using hT p.1 hp p.2⟩, hp, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset,
    Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem blow_tutte (K : ℕ) (hK : defectS v F d ≤ K) (U : Set (Fin v × Fin d)) :
    ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + K := by
  classical
  set Gd := ((⊤ : (blow v d F).Subgraph).deleteVerts U).coe
  let S : Finset (Fin v) := Finset.univ.filter (fun x => ∀ i, (x, i) ∈ U)
  have hS1 : ∀ x, x ∈ S → ∀ i, (x, i) ∈ U := fun x hx => (Finset.mem_filter.mp hx).2
  have hS2 : ∀ x, x ∉ S → ∃ i, (x, i) ∉ U := by
    intro x hx
    by_contra h
    push Not at h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  let rep : Gd.ConnectedComponent → ((⊤ : (blow v d F).Subgraph).deleteVerts U).verts :=
    fun c => c.exists_rep.choose
  have hrep : ∀ c, Gd.connectedComponentMk (rep c) = c := fun c => c.exists_rep.choose_spec
  have hrepS : ∀ c, (rep c).val.1 ∉ S := fun c h => mem_dv (rep c) (hS1 _ h (rep c).val.2)
  let P1 : Finset (Fin v × Fin d) := Finset.univ.filter (fun p => p ∉ U ∧ isolS v F S p.1)
  let N1 : Finset (Fin v) := Finset.univ.filter (fun x => x ∉ S ∧ ¬ isolS v F S x ∧ ∃ i, (x, i) ∈ U)
  let Q1 : Finset (Finset (Fin v)) := (compsS v F S).filter
    (fun T => 2 ≤ T.card ∧ ∃ x ∈ T, ∃ i, (x, i) ∈ U)
  let Q2 : Finset (Finset (Fin v)) := (compsS v F S).filter
    (fun T => 2 ≤ T.card ∧ d % 2 = 1 ∧ T.card % 2 = 1)

  have hsplit : Gd.oddComponents ⊆ {c | c ∈ Gd.oddComponents ∧ isolS v F S (rep c).val.1} ∪
      {c | c ∈ Gd.oddComponents ∧ ¬ isolS v F S (rep c).val.1} := by
    intro c hc
    by_cases h : isolS v F S (rep c).val.1
    · exact Or.inl ⟨hc, h⟩
    · exact Or.inr ⟨hc, h⟩
  have hO1 : {c | c ∈ Gd.oddComponents ∧ isolS v F S (rep c).val.1}.ncard ≤ P1.card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun c => (rep c).val)
    · rintro c ⟨_, hc⟩
      simp only [P1, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨mem_dv _, hc⟩
    · intro c _ c' _ h
      have : rep c = rep c' := Subtype.ext h
      rw [← hrep c, ← hrep c', this]
  have hO2 : {c | c ∈ Gd.oddComponents ∧ ¬ isolS v F S (rep c).val.1}.ncard ≤ (Q1 ∪ Q2).card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun c => clsS v F S (rep c).val.1)
    · rintro c ⟨hodd, hc⟩
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Q1, Q2, Finset.mem_filter]
      have hmem := clsS_mem (F := F) (hrepS c)
      have h2 := card_clsS_of_not_isol (hrepS c) hc
      by_cases hp : ∃ x ∈ clsS v F S (rep c).val.1, ∃ i, (x, i) ∈ U
      · exact Or.inl ⟨hmem, h2, hp⟩
      · push Not at hp
        have hn := dv_supp hS1 hS2 c (rep c) (hrep c) hc hp
        have hodd' : Odd c.supp.ncard := hodd
        rw [hn, Nat.odd_mul] at hodd'
        exact Or.inr ⟨hmem, h2, Nat.odd_iff.mp hodd'.2, Nat.odd_iff.mp hodd'.1⟩
    · rintro c ⟨_, hc⟩ c' _ h
      simp only at h
      obtain ⟨_, hR⟩ := (clsS_eq_iff (hrepS c)).mp h
      have := dv_reach hS2 hc (hrepS c) hR (rep c').val.2 (mem_dv _)
      rw [← hrep c, ← hrep c']
      exact ConnectedComponent.sound this
  have hQ1 : Q1.card ≤ N1.card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun T x => x ∈ T)
    · intro T hT
      obtain ⟨hT, h2, x, hx, i, hi⟩ := Finset.mem_filter.mp hT
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_comps_alive hT hx, ?_, i, hi⟩, hx⟩
      intro hiso
      have := eq_clsS hT hx
      rw [clsS_isol hiso] at this
      rw [this, Finset.card_singleton] at h2
      omega
    · intro x _ T hT T' hT'
      exact comps_eq_of_mem (Finset.mem_filter.mp hT.1).1 (Finset.mem_filter.mp hT'.1).1 hT.2 hT'.2
  have hQ2 : Q2.card ≤ (d % 2) * oddS v F S := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have : Q2 = ∅ := by
        apply Finset.filter_false_of_mem
        intro T _ hT
        omega
      rw [this, h]; simp
    · rw [h, one_mul]
      unfold oddS
      apply Finset.card_le_card
      intro T hT
      obtain ⟨hT, h2, _, ho⟩ := Finset.mem_filter.mp hT
      refine mem_filter'.mpr ⟨hT, ?_, ho⟩
      omega
  have hcount : P1.card + N1.card + d * S.card ≤ d * isoS v F S + U.ncard := by
    have e1 : U.ncard = ∑ x : Fin v, ∑ i : Fin d, if (x, i) ∈ U then 1 else 0 := by
      rw [Set.ncard_eq_toFinset_card', ← Fintype.sum_prod_type', ← Finset.card_filter]
      congr 1; ext p; simp
    have e2 : P1.card = ∑ x : Fin v, ∑ i : Fin d, if ((x, i) ∉ U ∧ isolS v F S x) then 1 else 0 := by
      rw [← Fintype.sum_prod_type', ← Finset.card_filter]
    have e3 : N1.card = ∑ x : Fin v,
        if (x ∉ S ∧ ¬ isolS v F S x ∧ ∃ i, (x, i) ∈ U) then 1 else 0 := by
      rw [← Finset.card_filter]
    have e4 : S.card = ∑ x : Fin v, if x ∈ S then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext x; simp
    have e5 : isoS v F S = ∑ x : Fin v, if isolS v F S x then 1 else 0 := by
      rw [isoS_eq, ← Finset.card_filter]
    rw [e1, e2, e3, e4, e5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hsplit : (∑ i : Fin d, if (x, i) ∉ U then 1 else 0) +
        (∑ i : Fin d, if (x, i) ∈ U then 1 else 0) = d := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin d, ((if (x, i) ∉ U then 1 else 0) + (if (x, i) ∈ U then 1 else 0) : ℕ) = 1 := by
        intro i; by_cases h : (x, i) ∈ U <;> simp [h]
      rw [Finset.sum_congr rfl (fun i _ => this i)]; simp
    by_cases hiso : isolS v F S x
    · have hxS : x ∉ S := hiso.1
      simp only [hiso, and_true, hxS, not_true_eq_false, false_and, and_false, ite_false,
        ite_true, mul_zero, mul_one, add_zero, not_false_eq_true, true_and]
      omega
    · simp only [hiso, and_false, ite_false, Finset.sum_const_zero, zero_add, mul_zero,
        not_false_eq_true, true_and]
      by_cases hxS : x ∈ S
      · have hall := hS1 x hxS
        simp only [hxS, not_true_eq_false, false_and, ite_false, ite_true, mul_one, zero_add, hall,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      · simp only [hxS, not_false_eq_true, true_and, ite_false, mul_zero, add_zero]
        split_ifs with hex
        · obtain ⟨i, hi⟩ := hex
          have := Finset.single_le_sum (f := fun i : Fin d => if (x, i) ∈ U then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [hi, ite_true] at this
          exact this
        · exact Nat.zero_le _
  have hdef : d * isoS v F S + (d % 2) * oddS v F S - d * S.card ≤ K := by
    refine le_trans ?_ hK
    unfold defectS
    exact Finset.le_sup (f := fun S => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
      (Finset.mem_univ S)
  have h1 := (Set.ncard_le_ncard hsplit).trans (Set.ncard_union_le _ _)
  have h2 := Finset.card_union_le Q1 Q2
  omega

end blowT

def degM {v : ℕ} (F : Finset (Finset (Fin v))) (m : Finset (Fin v) → ℕ) (u : Fin v) : ℕ :=
  ∑ e ∈ F, if u ∈ e then m e else 0

theorem pair_eq_of_card {v : ℕ} {e : Finset (Fin v)} (he : e.card = 2) {x y : Fin v}
    (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) : ({x, y} : Finset (Fin v)) = e := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [he, Finset.card_pair hxy]

theorem exists_dmatch {v d : ℕ} (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) :
    ∃ M : Finset (Fin v) → ℕ, (∀ u, degM F M u ≤ d) ∧ nuS v F d ≤ F.sum M := by
  classical
  set N := d * v with hN
  set K := defectS v F d + (N + defectS v F d) % 2 with hK
  have hpar : Even (Fintype.card (Fin v × Fin d) + K) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.even_iff, mul_comm, ← hN]
    omega
  obtain ⟨Mt, hMt⟩ := aug_tutte (blow v d F) K hpar (blow_tutte K (by omega))
  obtain ⟨A, π, hA, hcard⟩ := aug_extract (blow v d F) K Mt hMt
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, ← hN] at hcard
  have hne : ∀ a ∈ A, a.1 ≠ (π a).1 := fun a ha => (hA a ha).2.2.1
  have hinF : ∀ a ∈ A, ({a.1, (π a).1} : Finset (Fin v)) ∈ F := by
    intro a ha
    obtain ⟨hne, e, he, h1, h2⟩ := (hA a ha).2.2
    rw [pair_eq_of_card (hF e he) hne h1 h2]; exact he
  let A' := A.filter (fun a => a.1 < (π a).1)
  let f : Fin v × Fin d → Finset (Fin v) := fun a => {a.1, (π a).1}
  let M : Finset (Fin v) → ℕ := fun e => (A'.filter (fun a => f a = e)).card
  refine ⟨M, ?_, ?_⟩
  · intro u
    have hdeg : degM F M u = (A'.filter (fun a => u ∈ f a)).card := by
      unfold degM
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := F)]
      · apply Finset.sum_congr rfl
        intro e _
        split_ifs with hu
        · simp only [M]; congr 1; ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, rfl⟩; exact ⟨⟨ha, hu⟩, rfl⟩
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨ha, rfl⟩
        · symm; rw [Finset.card_eq_zero]; ext a
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨_, hua⟩ rfl; exact hu hua
      · intro a ha
        exact hinF a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    rw [hdeg]
    calc (A'.filter (fun a => u ∈ f a)).card ≤ (Finset.univ : Finset (Fin d)).card := by
          apply Finset.card_le_card_of_injOn (fun a => if a.1 = u then a.2 else (π a).2)
          · intro _ _; simp
          · intro a ha a' ha' h
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter, A', f,
              Finset.mem_insert, Finset.mem_singleton] at ha ha'
            obtain ⟨⟨haA, hlt⟩, hua⟩ := ha
            obtain ⟨⟨haA', hlt'⟩, hua'⟩ := ha'
            have pa := hA a haA
            have pa' := hA a' haA'
            simp only at h
            split_ifs at h with h1 h2 h2
            · exact Prod.ext (h1.trans h2.symm) h
            · exfalso
              have hu' : (π a').1 = u := by rcases hua' with h | h; exact absurd h.symm h2; exact h.symm
              have : a = π a' := Prod.ext (h1.trans hu'.symm) h
              rw [this, pa'.2.1] at hlt
              rw [this] at h1
              omega
            · exfalso
              have hu : (π a).1 = u := by rcases hua with h | h; exact absurd h.symm h1; exact h.symm
              have : π a = a' := Prod.ext (hu.trans h2.symm) h
              rw [← this, pa.2.1] at hlt'
              rw [← this] at h2
              omega
            · have hu : (π a).1 = u := by rcases hua with h | h; exact absurd h.symm h1; exact h.symm
              have hu' : (π a').1 = u := by rcases hua' with h | h; exact absurd h.symm h2; exact h.symm
              have : π a = π a' := Prod.ext (hu.trans hu'.symm) h
              have := congrArg π this
              rwa [pa.2.1, pa'.2.1] at this
      _ = d := by simp
  · have hsum : F.sum M = A'.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := F)]
      intro a ha
      exact hinF a (Finset.mem_filter.mp ha).1
    let A'' := A.filter (fun a => (π a).1 < a.1)
    have hc2 : A''.card = A'.card := by
      apply Finset.card_nbij' π π
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A'', A'] at ha ⊢
        obtain ⟨haA, hlt⟩ := ha
        rw [(hA a haA).2.1]
        exact ⟨(hA a haA).1, hlt⟩
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, A'', A'] at ha ⊢
        obtain ⟨haA, hlt⟩ := ha
        rw [(hA a haA).2.1]
        exact ⟨(hA a haA).1, hlt⟩
      · intro a ha
        exact (hA a (Finset.mem_filter.mp ha).1).2.1
      · intro a ha
        exact (hA a (Finset.mem_filter.mp ha).1).2.1
    have hunion : A'.card + A''.card = A.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext a
        simp only [Finset.mem_union, Finset.mem_filter, A', A'']
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (hne a h)) with h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr ⟨h, h'⟩
      · rw [Finset.disjoint_left]
        intro a h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    unfold nuS
    rw [← hN, hsum]
    omega

def valM {v : ℕ} (F : Finset (Finset (Fin v))) (d : ℕ) (m : Finset (Fin v) → ℕ) : ℕ :=
  ∑ u, min (degM F m u) d

section valsec
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem sum_degM (hF : ∀ e ∈ F, e.card = 2) (m : Finset (Fin v) → ℕ) :
    ∑ u, degM F m u = 2 * F.sum m := by
  unfold degM
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hF e he]

theorem valM_le_two (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ 2 * F.sum m := by
  rw [← sum_degM hF]
  exact Finset.sum_le_sum (fun u _ => min_le_left _ _)

theorem degM_isol (hF : ∀ e ∈ F, e.card = 2) (m : Finset (Fin v) → ℕ) {u : Fin v}
    (hu : isolS v F ∅ u) : degM F m u = 0 := by
  unfold degM
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with hue
  · exfalso
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by rw [hF e he]; norm_num) u
    exact hu.2 y ⟨Finset.notMem_empty u, Finset.notMem_empty y, hne.symm, e, he, hue, hy⟩
  · rfl

theorem exists_edge_of_not_isol {u : Fin v} (hu : ¬ isolS v F ∅ u) : ∃ e ∈ F, u ∈ e := by
  by_contra h
  push Not at h
  exact hu ⟨Finset.notMem_empty u, fun y hy => h _ hy.2.2.2.choose_spec.1 hy.2.2.2.choose_spec.2.1⟩

open Classical in
theorem card_nonisol :
    (∑ u : Fin v, if isolS v F ∅ u then 0 else 1) = v - isoS v F ∅ := by
  classical
  rw [isoS_eq]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
    (p := fun x => isolS v F ∅ x)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [show (∑ u : Fin v, if isolS v F ∅ u then 0 else 1) =
      (Finset.univ.filter (fun x => ¬ isolS v F ∅ x)).card by
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> simp_all]
  omega

open Classical in
theorem valM_le_iso (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ d * (v - isoS v F ∅) := by
  rw [← card_nonisol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  split_ifs with h
  · rw [degM_isol hF m h]; simp
  · simp

open Classical in
theorem le_valM_of_sat (d : ℕ) (m : Finset (Fin v) → ℕ)
    (h : ∀ u, ¬ isolS v F ∅ u → d ≤ degM F m u) :
    d * (v - isoS v F ∅) ≤ valM F d m := by
  rw [← card_nonisol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  split_ifs with hu
  · simp
  · simpa using h u hu

theorem degM_update (m : Finset (Fin v) → ℕ) {e : Finset (Fin v)} (he : e ∈ F) (w : Fin v) :
    degM F (Function.update m e (m e + 1)) w = degM F m w + if w ∈ e then 1 else 0 := by
  classical
  unfold degM
  rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ _ he]
  have : ∑ x ∈ F.erase e, (if w ∈ x then Function.update m e (m e + 1) x else 0) =
      ∑ x ∈ F.erase e, (if w ∈ x then m x else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  simp only [Function.update_self]
  split_ifs <;> omega

theorem sum_update (m : Finset (Fin v) → ℕ) {e : Finset (Fin v)} (he : e ∈ F) :
    F.sum (Function.update m e (m e + 1)) = F.sum m + 1 := by
  classical
  rw [← Finset.add_sum_erase F _ he, ← Finset.add_sum_erase F m he]
  have : ∑ x ∈ F.erase e, Function.update m e (m e + 1) x = ∑ x ∈ F.erase e, m x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  omega

theorem exists_sub_sum {α : Type*} [DecidableEq α] (s : Finset α) (M : α → ℕ) (t : ℕ)
    (ht : t ≤ s.sum M) : ∃ m : α → ℕ, (∀ a, m a ≤ M a) ∧ s.sum m = t := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp at ht ⊢; omega⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at ht
    by_cases h : t ≤ ∑ x ∈ s, M x
    · obtain ⟨m, hm, hs⟩ := ih t h
      refine ⟨Function.update m a 0, fun b => ?_, ?_⟩
      · by_cases hb : b = a
        · subst hb; simp
        · rw [Function.update_of_ne hb]; exact hm b
      · rw [Finset.sum_insert ha, Function.update_self, zero_add]
        rw [← hs]
        apply Finset.sum_congr rfl
        intro b hb
        rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hb))]
    · refine ⟨Function.update M a (t - ∑ x ∈ s, M x), fun b => ?_, ?_⟩
      · by_cases hb : b = a
        · subst hb; simp only [Function.update_self]; omega
        · rw [Function.update_of_ne hb]
      · rw [Finset.sum_insert ha, Function.update_self]
        have : ∑ x ∈ s, Function.update M a (t - ∑ x ∈ s, M x) x = ∑ x ∈ s, M x := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hb))]
        rw [this]; omega

theorem degM_mono {m m' : Finset (Fin v) → ℕ} (h : ∀ e, m e ≤ m' e) (u : Fin v) :
    degM F m u ≤ degM F m' u := by
  unfold degM
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · exact h e
  · rfl

theorem valM_of_dmatch (hF : ∀ e ∈ F, e.card = 2) {d : ℕ} {m : Finset (Fin v) → ℕ}
    (h : ∀ u, degM F m u ≤ d) : valM F d m = 2 * F.sum m := by
  rw [← sum_degM hF]
  unfold valM
  apply Finset.sum_congr rfl
  intro u _
  exact min_eq_left (h u)

theorem cover_lower (hF : ∀ e ∈ F, e.card = 2) (d t : ℕ) (hne : 0 < t → F.Nonempty) :
    ∃ m : Finset (Fin v) → ℕ, F.sum m = t ∧
      min (2 * t) (min (t + nuS v F d) (d * (v - isoS v F ∅))) ≤ valM F d m := by
  classical
  obtain ⟨M, hMd, hMnu⟩ := exists_dmatch (d := d) F hF
  by_cases ht : t ≤ F.sum M
  · obtain ⟨m, hm, hs⟩ := exists_sub_sum F M t ht
    refine ⟨m, hs, ?_⟩
    rw [valM_of_dmatch hF (fun u => (degM_mono hm u).trans (hMd u)), hs]
    exact min_le_left _ _
  · push Not at ht
    have key : ∀ j, ∃ m : Finset (Fin v) → ℕ, F.sum m = F.sum M + j ∧
        min (2 * F.sum M + j) (d * (v - isoS v F ∅)) ≤ valM F d m := by
      intro j
      induction j with
      | zero =>
        refine ⟨M, by simp, ?_⟩
        rw [valM_of_dmatch hF hMd]
        exact min_le_left _ _
      | succ j ih =>
        obtain ⟨m, hs, hv⟩ := ih
        obtain ⟨e0, he0⟩ := hne (by omega)
        by_cases hsat : d * (v - isoS v F ∅) ≤ valM F d m
        · refine ⟨Function.update m e0 (m e0 + 1), by rw [sum_update m he0, hs]; ring, ?_⟩
          refine (min_le_right _ _).trans (hsat.trans ?_)
          unfold valM
          apply Finset.sum_le_sum
          intro u _
          rw [degM_update m he0]
          omega
        · have : ∃ u, ¬ isolS v F ∅ u ∧ degM F m u < d := by
            by_contra hc
            push Not at hc
            exact hsat (le_valM_of_sat d m hc)
          obtain ⟨u, hu, hdu⟩ := this
          obtain ⟨e, he, hue⟩ := exists_edge_of_not_isol hu
          refine ⟨Function.update m e (m e + 1), by rw [sum_update m he, hs]; ring, ?_⟩
          have hinc : valM F d m + 1 ≤ valM F d (Function.update m e (m e + 1)) := by
            unfold valM
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
              ← Finset.add_sum_erase _ (fun w => min (degM F (Function.update m e (m e + 1)) w) d)
                (Finset.mem_univ u)]
            have h1 : min (degM F m u) d + 1 ≤
                min (degM F (Function.update m e (m e + 1)) u) d := by
              rw [degM_update m he]; simp only [hue, ↓reduceIte]; omega
            have h2 : ∑ x ∈ Finset.univ.erase u, min (degM F m x) d ≤
                ∑ x ∈ Finset.univ.erase u, min (degM F (Function.update m e (m e + 1)) x) d := by
              apply Finset.sum_le_sum
              intro w _
              rw [degM_update m he]
              omega
            omega
          omega
    obtain ⟨m, hs, hv⟩ := key (t - F.sum M)
    refine ⟨m, by rw [hs]; omega, ?_⟩
    refine le_trans ?_ hv
    have : t + nuS v F d ≤ 2 * F.sum M + (t - F.sum M) := by omega
    exact (min_le_right _ _).trans (min_le_min_right _ this)

end valsec

section weak
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem comp_bound (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ)
    (S T : Finset (Fin v)) :
    2 * (∑ u ∈ T, min (degM F m u) d) + (if T.card = 1 then d else 0) +
      (if 3 ≤ T.card ∧ T.card % 2 = 1 then d % 2 else 0) ≤
    2 * (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) + d * T.card := by
  classical
  set E := ∑ e ∈ F, if (T.filter (· ∈ e)).card = 2 then m e else 0
  set X := ∑ e ∈ F, if (T.filter (· ∈ e)).card = 1 then m e else 0
  have hc2 : ∀ e ∈ F, (T.filter (· ∈ e)).card ≤ 2 := by
    intro e he
    rw [← hF e he]
    apply Finset.card_le_card
    intro x hx; exact (Finset.mem_filter.mp hx).2
  have hdeg : ∑ u ∈ T, degM F m u = 2 * E + X := by
    unfold degM
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have := hc2 e he
    interval_cases h : (T.filter (· ∈ e)).card <;> simp
  have hy : (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) = E + X := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have := hc2 e he
    interval_cases h : (T.filter (· ∈ e)).card <;> simp
  rw [hy]
  have hf1 : ∑ u ∈ T, min (degM F m u) d ≤ 2 * E + X := by
    rw [← hdeg]; exact Finset.sum_le_sum (fun u _ => min_le_left _ _)
  have hf2 : ∑ u ∈ T, min (degM F m u) d ≤ d * T.card := by
    calc ∑ u ∈ T, min (degM F m u) d ≤ ∑ u ∈ T, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  split_ifs with h1 h2 h2
  · omega
  · have hE : E = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      have : (T.filter (· ∈ e)).card ≤ 1 := h1 ▸ Finset.card_le_card (Finset.filter_subset _ _)
      simp only [show ¬ ((T.filter (· ∈ e)).card = 2) by omega, ↓reduceIte]
    have : d * T.card = d := by rw [h1, mul_one]
    omega
  · rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · omega
    · have hP : d * T.card % 2 = 1 := by rw [Nat.mul_mod, hd, h2.2]
      set P := d * T.card
      omega
  · omega

theorem weak_main (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ)
    (S : Finset (Fin v)) :
    2 * valM F d m + d * isoS v F S + (d % 2) * oddS v F S ≤
      2 * F.sum m + d * v + d * S.card := by
  classical

  have hmeet : ∑ T ∈ compsS v F S, (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0) ≤
      F.sum m := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e he
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have : ((compsS v F S).filter (fun T => 0 < (T.filter (· ∈ e)).card)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro T hT T' hT'
      obtain ⟨hT, hx⟩ := Finset.mem_filter.mp hT
      obtain ⟨hT', hy⟩ := Finset.mem_filter.mp hT'
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hx
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hy
      rw [Finset.mem_filter] at hx hy
      by_cases hxy : x = y
      · subst hxy; exact comps_eq_of_mem hT hT' hx.1 hy.1
      · have hxS := mem_comps_alive hT hx.1
        have hyS := mem_comps_alive hT' hy.1
        have hyT : y ∈ T := by
          rw [eq_clsS hT hx.1, mem_clsS]
          exact ⟨hyS, Relation.ReflTransGen.single ⟨hxS, hyS, hxy, e, he, hx.2, hy.2⟩⟩
        exact comps_eq_of_mem hT hT' hyT hy.1
    calc _ ≤ 1 * m e := Nat.mul_le_mul_right _ this
      _ = m e := one_mul _
  have hiso : d * isoS v F S = ∑ T ∈ compsS v F S, if T.card = 1 then d else 0 := by
    unfold isoS
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> simp_all
  have hodd : (d % 2) * oddS v F S =
      ∑ T ∈ compsS v F S, if 3 ≤ T.card ∧ T.card % 2 = 1 then d % 2 else 0 := by
    unfold oddS
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> simp_all
  have hcard : ∑ T ∈ compsS v F S, d * T.card = d * (v - S.card) := by
    rw [← Finset.mul_sum]
    congr 1
    have := sum_comps (F := F) (S := S) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    rw [← this, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]
  have hval : valM F d m ≤ d * S.card + ∑ T ∈ compsS v F S, ∑ u ∈ T, min (degM F m u) d := by
    unfold valM
    rw [← Finset.sum_sdiff (Finset.subset_univ S), sum_comps, add_comm]
    apply Nat.add_le_add_right
    calc ∑ u ∈ S, min (degM F m u) d ≤ ∑ u ∈ S, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomp : 2 * (∑ T ∈ compsS v F S, ∑ u ∈ T, min (degM F m u) d) + d * isoS v F S +
      (d % 2) * oddS v F S ≤
      2 * (∑ T ∈ compsS v F S, (∑ e ∈ F, if 0 < (T.filter (· ∈ e)).card then m e else 0)) +
      d * (v - S.card) := by
    rw [hiso, hodd, ← hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun T _ => comp_bound hF d m S T)
  have hSv : S.card ≤ v := by
    have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
  have : d * (v - S.card) + d * S.card = d * v := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hSv]
  omega

theorem cover_upper (hF : ∀ e ∈ F, e.card = 2) (d : ℕ) (m : Finset (Fin v) → ℕ) :
    valM F d m ≤ F.sum m + nuS v F d := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin v)))
    Finset.univ_nonempty (fun S => d * isoS v F S + (d % 2) * oddS v F S - d * S.card)
  have hdef : defectS v F d = d * isoS v F S + (d % 2) * oddS v F S - d * S.card := by
    unfold defectS; exact hS
  have hw := weak_main hF d m S
  have h2 := valM_le_two hF d m
  have hdv : valM F d m ≤ d * v := by
    unfold valM
    calc ∑ u, min (degM F m u) d ≤ ∑ _u : Fin v, d := Finset.sum_le_sum (fun u _ => min_le_right _ _)
      _ = d * v := by simp [mul_comm]
  unfold nuS
  rw [hdef]
  set N := d * v
  omega

end weak

theorem mem_union' {α : Type*} {inst : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @max (Finset α) (@Finset.instMax α inst) s t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

theorem mem_insert' {α : Type*} {inst : DecidableEq α} {s : Finset α} {a b : α} :
    a ∈ @Insert.insert _ _ (@Finset.instInsert α inst) b s ↔ a = b ∨ a ∈ s := Finset.mem_insert

theorem mem_image' {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b := Finset.mem_image

theorem mem_sdiff' {α : Type*} {inst : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ @SDiff.sdiff _ (@Finset.instSDiff α inst) s t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff

noncomputable def keepsS (n : ℕ) (A : Finset (Finset (Fin n))) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p

noncomputable def validS (n : ℕ) (D : ℕ) (w : Finset (Fin n) → ℕ) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < D →
      keepsS n (Finset.univ.filter (fun x => lost x < w x))

theorem inner_congr {n : ℕ} (L L' : List (Finset (Fin n) → Bool)) (hL : L = L')
    (X X' : Finset (Finset (Fin n) → Bool)) (hX : ∀ f, f ∈ X ↔ f ∈ X')
    (A A' : Finset (Finset (Fin n))) (hA : ∀ u, u ∈ A ↔ u ∈ A') (Q Q' : Prop) (hQ : Q ↔ Q')
    (p : ℕ) :
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ X, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔ Q) ↔
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L'.length C ∧
      C.output < L'.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ X', ∃ j < L'.length+C.size,
        ∀ x ∈ A', (C.wires (L'.map (fun g => g x))).getD j false = f x) ↔ Q') := by
  subst hL
  simp only [hX, hA, hQ]

theorem dec_mem_c {n : ℕ} (a : Fin n) (x : Finset (Fin n)) :
    @decide (a ∈ x) (Classical.propDecidable _) = decide (a ∈ x) := by
  by_cases h : a ∈ x <;> simp [h]

theorem bit_fun_eq {n : ℕ} (a : Fin n) {dec : ∀ x : Finset (Fin n), Decidable (a ∈ x)} :
    (fun x : Finset (Fin n) => @decide (a ∈ x) (dec x)) = (fun u => decide (a ∈ u)) := by
  funext x; by_cases h : a ∈ x <;> simp [h]

theorem neg_fun_eq {n : ℕ} (a : Fin n) {dec : ∀ x : Finset (Fin n), Decidable (a ∈ x)} :
    (fun x : Finset (Fin n) => !(@decide (a ∈ x) (dec x))) = (fun u => decide (a ∉ u)) := by
  funext x; by_cases h : a ∈ x <;> simp [h]

theorem pair_le {n : ℕ} (w : Finset (Fin n) → ℕ) (j : Fin n) (P : Finset (Fin n) → Prop)
    [DecidablePred P] (hP : ∀ u, j ∉ u → P u ∨ P (insert j u)) :
    ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u)) ≤
      ∑ x ∈ (Finset.univ.filter (fun u => 0 < w u)).filter P, w x := by
  classical
  let φ : Finset (Fin n) → Finset (Fin n) := fun u => if P u then u else insert j u
  have hφP : ∀ u, j ∉ u → P (φ u) := by
    intro u hu
    by_cases h : P u
    · simp only [φ, h, ↓reduceIte]
    · simp only [φ, h, ↓reduceIte]; exact (hP u hu).resolve_left h
  have hφinj : Set.InjOn φ ((Finset.univ.filter (fun u : Finset (Fin n) => j ∉ u) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro u hu u' hu' h
    have hu : j ∉ u := (Finset.mem_filter.mp hu).2
    have hu' : j ∉ u' := (Finset.mem_filter.mp hu').2
    have key : ∀ x, j ∉ x → (φ x).erase j = x := by
      intro x hx
      by_cases h : P x
      · simp only [φ, h, ↓reduceIte]; exact Finset.erase_eq_of_notMem hx
      · simp only [φ, h, ↓reduceIte]; exact Finset.erase_insert hx
    rw [← key u hu, ← key u' hu', h]
  calc ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u))
      ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), w (φ u) := by
        apply Finset.sum_le_sum
        intro u _
        by_cases h : P u
        · simp only [φ, h, ↓reduceIte]; exact min_le_left _ _
        · simp only [φ, h, ↓reduceIte]; exact min_le_right _ _
    _ = ∑ x ∈ (Finset.univ.filter (fun u => j ∉ u)).image φ, w x := (Finset.sum_image hφinj).symm
    _ ≤ ∑ x ∈ Finset.univ.filter P, w x := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφP u (Finset.mem_filter.mp hu).2⟩
    _ = ∑ x ∈ (Finset.univ.filter (fun u => 0 < w u)).filter P, w x := by
        apply (Finset.sum_subset _ _).symm
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        · intro x hx hx'
          by_contra hw
          exact hx' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.pos_of_ne_zero hw⟩, (Finset.mem_filter.mp hx).2⟩)

theorem valid_iff (n D : ℕ) (hD : 0 < D) (w : Finset (Fin n) → ℕ) :
    validS n D w ↔ ∀ j : Fin n, D ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u),
      min (w u) (w (insert j u)) := by
  have hc := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp)
    (by intro V; simp) (Finset.univ.filter (fun u => 0 < w u)) w (D-1)
    (fun u hu => (Finset.mem_filter.mp hu).2)
  dsimp only at hc
  refine Iff.trans ?_ (hc.trans ?_)
  · unfold validS keepsS
    dsimp only
    constructor
    · intro h lost hlost S p
      have h2 := h (fun x => if 0 < w x then lost x else 0) ?_ S p
      · refine (inner_congr _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ p).mp h2
        · congr 1; ext f
          simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
            true_and, Finset.notMem_empty, false_and, exists_false, or_false, dec_mem_c, decide_not]
        · intro f
          simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
            true_and, Finset.notMem_empty, false_and, exists_false, or_false, dec_mem_c]
          constructor
          · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
        · intro u
          simp only [mem_filter', Finset.mem_univ, true_and]
          split_ifs with h <;> omega
        · simp
      · rw [Finset.sum_filter] at hlost; omega
    · intro h lost hlost S p
      have h2 := h lost ?_ S p
      · refine (inner_congr _ _ ?_ _ _ ?_ _ _ ?_ _ _ ?_ p).mpr h2
        · congr 1; ext f
          simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
            true_and, Finset.notMem_empty, false_and, exists_false, or_false, dec_mem_c, decide_not]
        · intro f
          simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
            true_and, Finset.notMem_empty, false_and, exists_false, or_false, dec_mem_c]
          constructor
          · rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
        · intro u
          simp only [mem_filter', Finset.mem_univ, true_and]
          omega
        · simp
      · have h1 : (Finset.univ.filter (fun u => 0 < w u)).sum lost ≤ Finset.univ.sum lost :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h2 : Finset.univ.sum lost < D := hlost
        omega
  · have hblock : ∀ j : Fin n, Finset.univ.filter (fun i => id i = j) = {j} := by
      intro j; ext i; simp
    have hpair : ∀ j : Fin n,
        ∑ u ∈ (Finset.univ.filter (fun u => 0 < w u)).filter
          (fun u => Disjoint u (Finset.univ.filter (fun i => id i = j)) ∧
            u ∪ Finset.univ.filter (fun i => id i = j) ∈ Finset.univ.filter (fun u => 0 < w u)),
          min (w u) (w (u ∪ Finset.univ.filter (fun i => id i = j))) =
        ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u)) := by
      intro j
      simp only [hblock, Finset.disjoint_singleton_right]
      have hins : ∀ u : Finset (Fin n), u ∪ {j} = insert j u := by
        intro u; rw [Finset.insert_eq, Finset.union_comm]
      simp only [hins]
      apply Finset.sum_subset
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2.1
      · intro u hu hu'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu hu'
        by_cases h1 : 0 < w u
        · have := hu' h1 hu
          simp only [not_lt, Nat.le_zero] at this
          rw [this]; simp
        · simp only [not_lt, Nat.le_zero] at h1
          rw [h1]; simp
    simp only [hpair]
    constructor
    · rintro ⟨h, _, _⟩ j
      have := h j; omega
    · intro h
      refine ⟨fun j => by have := h j; omega, ?_, ?_⟩
      · intro f hf g hg hfg
        simp only [mem_union', mem_image', Finset.mem_univ, true_and, Finset.notMem_empty,
          false_and, exists_false, or_false] at hf hg
        obtain ⟨i, rfl⟩ := hf
        obtain ⟨i', rfl⟩ := hg
        have hii : i ≠ i' := fun h => hfg (by rw [h])
        have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ !decide (i' ∈ u)) (by
          intro u hu
          by_cases h' : i' ∈ u
          · left; simp [hu, h']
          · right; simp [h', Ne.symm hii])
        have := h i
        simp only at *
        omega
      · intro f hf g hg
        simp only [mem_union', mem_insert', mem_image', Finset.mem_singleton, Finset.mem_univ,
          true_and, Finset.notMem_empty, false_and, exists_false, or_false] at hf hg
        obtain ⟨i, rfl⟩ := hf
        have hi := h i
        rcases hg with (rfl | rfl) | ⟨i', rfl⟩
        · have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ false) (by
            intro u hu; left; simp [hu])
          simp only at *
          omega
        · have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ true) (by
            intro u hu; right; simp)
          simp only at *
          omega
        · by_cases hii : i = i'
          · subst hii
            have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ decide (i ∈ u)) (by
              intro u hu; left; simp [hu])
            simp only at *
            omega
          · have := pair_le w i (fun u => (!decide (i ∈ u)) ≠ decide (i' ∈ u)) (by
              intro u hu
              by_cases h' : i' ∈ u
              · right; simp [h']
              · left; simp [hu, h'])
            simp only at *
            omega

theorem valid_iff' (n D : ℕ) (w : Finset (Fin n) → ℕ) :
    validS n D w ↔ ∀ j : Fin n, D ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u),
      min (w u) (w (insert j u)) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · constructor
    · intro _ j; exact Nat.zero_le _
    · intro _; unfold validS; intro lost h; omega
  · exact valid_iff n D hD w

theorem split_sum {n : ℕ} (j b : Fin n) (hjb : j ≠ b) (G : Finset (Fin n) → ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), G u =
      ∑ u ∈ Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u), G u +
      ∑ u ∈ Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u), G (insert b u) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => b ∉ u)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u; simp
  · rw [← Finset.sum_image (f := G) (g := insert b)]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image]
      constructor
      · rintro ⟨hj, hb⟩
        refine ⟨u.erase b, ⟨?_, Finset.notMem_erase b u⟩, Finset.insert_erase hb⟩
        intro h; exact hj (Finset.mem_of_mem_erase h)
      · rintro ⟨x, ⟨hj, _⟩, rfl⟩
        refine ⟨?_, Finset.mem_insert_self b x⟩
        rw [Finset.mem_insert]; push Not; exact ⟨hjb, hj⟩
    · intro x hx y hy h
      have hx : b ∉ x := (Finset.mem_filter.mp hx).2.2
      have hy : b ∉ y := (Finset.mem_filter.mp hy).2.2
      rw [← Finset.erase_insert hx, ← Finset.erase_insert hy]
      exact congrArg (fun z => Finset.erase z b) h

theorem flip_crit {n : ℕ} (b : Fin n) (K D : ℕ) (w : Finset (Fin n) → ℕ)
    (hw : ∀ u, b ∉ u → w u + w (insert b u) = K) :
    (∀ j : Fin n, D ≤ ∑ u ∈ Finset.univ.filter (fun u => j ∉ u), min (w u) (w (insert j u))) ↔
      D ≤ ∑ u ∈ Finset.univ.filter (fun u => b ∉ u), min (w u) (w (insert b u)) := by
  constructor
  · intro h; exact h b
  · intro h j
    by_cases hjb : j = b
    · subst hjb; exact h
    refine h.trans ?_
    rw [split_sum j b hjb, split_sum b j (Ne.symm hjb), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have hZ : Finset.univ.filter (fun u : Finset (Fin n) => b ∉ u ∧ j ∉ u) =
        Finset.univ.filter (fun u => j ∉ u ∧ b ∉ u) := by
      ext u; simp [and_comm]
    rw [hZ]
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨hj, hb⟩ := (Finset.mem_filter.mp hu).2
    have h1 := hw u hb
    have h2 := hw (insert j u) (by rw [Finset.mem_insert]; push Not; exact ⟨Ne.symm hjb, hb⟩)
    rw [show insert j (insert b u) = insert b (insert j u) from Finset.insert_comm _ _ _]
    omega

noncomputable def blockS (n : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (s : Finset (Fin (2^(n-1)))) : Finset (Finset (Fin n)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let lo := fun i : Fin (2^(n-1)) => (row i).val
  let hi := fun i : Fin (2^(n-1)) => insert b (lo i)
  s.image lo ∪ (Finset.univ \ s).image hi

noncomputable def realS (n v : ℕ) (e : Finset (Fin v)) : Finset (Fin (2^(n-1))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun i : Fin (2^(n-1)) => ∃ u ∈ e, u.val = i.val)

noncomputable def guardS (n v : ℕ) : Finset (Fin (2^(n-1))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun i : Fin (2^(n-1)) => v ≤ i.val)

noncomputable def typesS (n v : ℕ) (F : Finset (Finset (Fin v))) : Finset (Finset (Fin (2^(n-1)))) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  F.image (realS n v) ∪ {Finset.univ, guardS n v}

noncomputable def worksS (n v : ℕ) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (K D : ℕ) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∃ a : Finset (Fin (2^(n-1))) → Nat, (typesS n v F).sum a = K ∧
    validS n D (fun x => (typesS n v F).sum (fun s => if x ∈ blockS n b row s then a s else 0))

theorem insert_inj' {α : Type*} {i1 i2 : DecidableEq α} {b : α} {x y : Finset α}
    (hx : b ∉ x) (hy : b ∉ y)
    (h : @Insert.insert _ _ (@Finset.instInsert α i1) b x =
      @Insert.insert _ _ (@Finset.instInsert α i2) b y) : x = y := by
  ext z
  have := congrArg (z ∈ ·) h
  simp only [mem_insert', eq_iff_iff] at this
  by_cases hz : z = b
  · subst hz; simp [hx, hy]
  · simpa [hz] using this

section blk
variable {n : ℕ} {b : Fin n} {row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}}

theorem lo_mem_block (i : Fin (2^(n-1))) (s : Finset (Fin (2^(n-1)))) :
    (row i).val ∈ blockS n b row s ↔ i ∈ s := by
  unfold blockS
  simp only [mem_union', mem_image', mem_sdiff', Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i', hi', h⟩ | ⟨i', _, h⟩)
    · have : i' = i := row.injective (Subtype.ext h)
      rwa [← this]
    · exfalso
      have hb : b ∈ (row i).val := by rw [← h]; exact mem_insert'.mpr (Or.inl rfl)
      exact (row i).2 hb
  · intro h; exact Or.inl ⟨i, h, rfl⟩

theorem hi_mem_block (i : Fin (2^(n-1))) (s : Finset (Fin (2^(n-1)))) :
    insert b (row i).val ∈ blockS n b row s ↔ i ∉ s := by
  unfold blockS
  simp only [mem_union', mem_image', mem_sdiff', Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i', _, h⟩ | ⟨i', hi', h⟩)
    · exfalso
      have hb : b ∈ (row i').val := by rw [h]; exact Finset.mem_insert_self _ _
      exact (row i').2 hb
    · have := insert_inj' (row i').2 (row i).2 h
      have : i' = i := row.injective (Subtype.ext this)
      rwa [← this]
  · intro h
    refine Or.inr ⟨i, h, ?_⟩
    ext z; simp only [mem_insert']

theorem sum_filter_b (G : Finset (Fin n) → ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u => b ∉ u), G u = ∑ i, G (row i).val := by
  rw [Finset.sum_subtype (p := fun u => b ∉ u) _ (fun x => by simp)]
  exact (Equiv.sum_comp row (fun x => G x.val)).symm

theorem works_iff1 (v : ℕ) (F : Finset (Finset (Fin v))) (K D : ℕ) :
    worksS n v b row F K D ↔ ∃ a : Finset (Fin (2^(n-1))) → ℕ, (typesS n v F).sum a = K ∧
      D ≤ ∑ i, min (∑ s ∈ typesS n v F, if i ∈ s then a s else 0)
        (∑ s ∈ typesS n v F, if i ∉ s then a s else 0) := by
  unfold worksS
  apply exists_congr
  intro a
  apply and_congr_right
  intro hK
  rw [valid_iff']
  rw [flip_crit b K D]
  · rw [sum_filter_b (row := row)]
    apply iff_of_eq; congr 1
    apply Finset.sum_congr rfl; intro i _
    congr 1
    · apply Finset.sum_congr rfl; intro s _
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((lo_mem_block i s).mp h1) h2
      · exact absurd ((lo_mem_block i s).mpr h2) h1
      · rfl
    · apply Finset.sum_congr rfl; intro s _
      split_ifs with h1 h2 h2
      · exact absurd h2 ((hi_mem_block i s).mp h1)
      · rfl
      · rfl
      · exact absurd ((hi_mem_block i s).mpr h2) h1
  · intro u hu
    obtain ⟨i, hi⟩ := row.surjective ⟨u, hu⟩
    have hu' : u = (row i).val := by rw [hi]
    subst hu'
    rw [← hK, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with h1 h2 h2
    · exact absurd ((hi_mem_block i s).mp h2) (not_not.mpr ((lo_mem_block i s).mp h1))
    · simp
    · simp
    · exact absurd ((hi_mem_block i s).mpr (fun h => h1 ((lo_mem_block i s).mpr h))) h2

end blk

section reparam
variable {n v : ℕ}

theorem mem_realS {e : Finset (Fin v)} {i : Fin (2^(n-1))} :
    i ∈ realS n v e ↔ ∃ u ∈ e, u.val = i.val := by
  unfold realS
  simp only [mem_filter', Finset.mem_univ, true_and]

theorem mem_guardS {i : Fin (2^(n-1))} : i ∈ guardS n v ↔ v ≤ i.val := by
  unfold guardS
  simp only [mem_filter', Finset.mem_univ, true_and]

theorem realS_inj (hvP : v < 2^(n-1)) {e e' : Finset (Fin v)}
    (h : realS n v e = realS n v e') : e = e' := by
  ext u
  have := congrArg (fun s => (⟨u.val, by omega⟩ : Fin (2^(n-1))) ∈ s) h
  simp only [mem_realS, eq_iff_iff] at this
  constructor
  · intro hu
    obtain ⟨u', hu', h'⟩ := this.mp ⟨u, hu, rfl⟩
    have : u' = u := Fin.ext h'
    rwa [← this]
  · intro hu
    obtain ⟨u', hu', h'⟩ := this.mpr ⟨u, hu, rfl⟩
    have : u' = u := Fin.ext h'
    rwa [← this]

theorem not_mem_realS_v (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    (⟨v, hvP⟩ : Fin (2^(n-1))) ∉ realS n v e := by
  rw [mem_realS]
  rintro ⟨u, _, h⟩
  have := u.isLt
  simp only at h
  omega

theorem realS_ne_univ (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    realS n v e ≠ Finset.univ := by
  intro h
  exact not_mem_realS_v hvP e (h ▸ Finset.mem_univ _)

theorem realS_ne_guard (hvP : v < 2^(n-1)) (e : Finset (Fin v)) :
    realS n v e ≠ guardS n v := by
  intro h
  apply not_mem_realS_v hvP e
  rw [h, mem_guardS]

theorem univ_ne_guard (hv : 0 < v) (hvP : v < 2^(n-1)) :
    (Finset.univ : Finset (Fin (2^(n-1)))) ≠ guardS n v := by
  intro h
  have : (⟨0, by omega⟩ : Fin (2^(n-1))) ∈ guardS n v := h ▸ Finset.mem_univ _
  rw [mem_guardS] at this
  simp only at this
  omega

theorem typesS_eq (F : Finset (Finset (Fin v))) :
    typesS n v F = F.image (realS n v) ∪ {Finset.univ, guardS n v} := by
  ext s
  unfold typesS
  simp only [mem_union', mem_image', mem_insert', Finset.mem_singleton]

theorem sum_types (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (g : Finset (Fin (2^(n-1))) → ℕ) :
    ∑ s ∈ typesS n v F, g s = ∑ e ∈ F, g (realS n v e) + (g Finset.univ + g (guardS n v)) := by
  rw [typesS_eq, Finset.sum_union, Finset.sum_image, Finset.sum_pair (univ_ne_guard hv hvP)]
  · intro x _ y _ h; exact realS_inj hvP h
  · rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    rcases Finset.mem_insert.mp hs' with h | h
    · exact realS_ne_univ hvP e h
    · exact realS_ne_guard hvP e (Finset.mem_singleton.mp h)

theorem c_lo (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (i : Fin (2^(n-1))) (hi : i.val < v) :
    ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) =
      A Finset.univ + degM F (fun e => A (realS n v e)) ⟨i.val, hi⟩ := by
  rw [sum_types hv hvP]
  have h1 : i ∉ guardS n v := by rw [mem_guardS]; omega
  rw [if_pos (Finset.mem_univ _), if_neg h1]
  unfold degM
  have : ∀ e ∈ F, (if i ∈ realS n v e then A (realS n v e) else 0) =
      (if (⟨i.val, hi⟩ : Fin v) ∈ e then A (realS n v e) else 0) := by
    intro e _
    have hiff : i ∈ realS n v e ↔ (⟨i.val, hi⟩ : Fin v) ∈ e := by
      rw [mem_realS]
      constructor
      · rintro ⟨u, hu, h⟩
        have : u = ⟨i.val, hi⟩ := Fin.ext h
        rwa [← this]
      · intro h; exact ⟨_, h, rfl⟩
    by_cases h : (⟨i.val, hi⟩ : Fin v) ∈ e
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [Finset.sum_congr rfl this]
  beta_reduce
  omega

theorem c_hi (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (i : Fin (2^(n-1))) (hi : v ≤ i.val) :
    ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) = A Finset.univ + A (guardS n v) := by
  rw [sum_types hv hvP]
  have h1 : i ∈ guardS n v := by rw [mem_guardS]; omega
  rw [if_pos (Finset.mem_univ _), if_pos h1]
  have : ∑ e ∈ F, (if i ∈ realS n v e then A (realS n v e) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    rw [mem_realS]
    rintro ⟨u, _, h⟩
    have := u.isLt
    omega
  rw [this]
  omega

theorem c_compl (F : Finset (Finset (Fin v))) (A : Finset (Fin (2^(n-1))) → ℕ) (K : ℕ)
    (hK : (typesS n v F).sum A = K) (i : Fin (2^(n-1))) :
    ∑ s ∈ typesS n v F, (if i ∉ s then A s else 0) =
      K - ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) := by
  have : ∑ s ∈ typesS n v F, (if i ∈ s then A s else 0) +
      ∑ s ∈ typesS n v F, (if i ∉ s then A s else 0) = K := by
    rw [← hK, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : i ∈ s <;> simp [h]
  omega

theorem sum_split (hvP : v < 2^(n-1)) (f : Fin (2^(n-1)) → ℕ) (C : ℕ)
    (hC : ∀ i : Fin (2^(n-1)), v ≤ i.val → f i = C) :
    ∑ i, f i = ∑ u : Fin v, f ⟨u.val, by omega⟩ + (2^(n-1) - v) * C := by
  let G : ℕ → ℕ := fun j => if h : j < 2^(n-1) then f ⟨j, h⟩ else 0
  have e1 : ∑ i, f i = ∑ i : Fin (2^(n-1)), G i.val := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [G, dif_pos i.isLt]
  rw [e1, Fin.sum_univ_eq_sum_range G, ← Finset.sum_range_add_sum_Ico _ hvP.le,
    Finset.sum_range]
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    have : u.val < 2^(n-1) := by omega
    simp only [G, dif_pos this]
  · rw [Finset.sum_congr rfl (g := fun _ => C), Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp only [G, dif_pos hj.2]
    exact hC _ hj.1

theorem key_sum (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) (K : ℕ) (hK : (typesS n v F).sum A = K) :
    ∑ i, min (∑ s ∈ typesS n v F, if i ∈ s then A s else 0)
        (∑ s ∈ typesS n v F, if i ∉ s then A s else 0) =
      ∑ u : Fin v, min (A Finset.univ + degM F (fun e => A (realS n v e)) u)
          (K - (A Finset.univ + degM F (fun e => A (realS n v e)) u)) +
        (2^(n-1) - v) * min (A Finset.univ + A (guardS n v))
          (K - (A Finset.univ + A (guardS n v))) := by
  rw [sum_split hvP _ (min (A Finset.univ + A (guardS n v))
          (K - (A Finset.univ + A (guardS n v))))]
  · congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [c_compl F A K hK, c_lo hv hvP F A _ u.isLt]
  · intro i hi
    rw [c_compl F A K hK, c_hi hv hvP F A i hi]

theorem total_types (hv : 0 < v) (hvP : v < 2^(n-1)) (F : Finset (Finset (Fin v)))
    (A : Finset (Fin (2^(n-1))) → ℕ) :
    (typesS n v F).sum A = A Finset.univ + A (guardS n v) + F.sum (fun e => A (realS n v e)) := by
  rw [sum_types hv hvP F A]; omega

end reparam

section arith
variable {v : ℕ} {F : Finset (Finset (Fin v))}

theorem degM_le_sum (m : Finset (Fin v) → ℕ) (u : Fin v) : degM F m u ≤ F.sum m := by
  unfold degM
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> omega

theorem row_id (c k : ℕ) (h : c ≤ 2 * k) : min c (2 * k - c) + ((c - k) + (k - c)) = k := by
  omega

theorem arith_row (hF : ∀ e ∈ F, e.card = 2) (a k : ℕ) (m : Finset (Fin v) → ℕ)
    (h : a + F.sum m ≤ 2 * k) :
    ∑ u, min (a + degM F m u) (2 * k - (a + degM F m u)) + 2 * F.sum m + v * ((a - k) + (k - a)) =
      v * k + 2 * valM F (k - a) m := by
  have hu : ∀ u, min (a + degM F m u) (2 * k - (a + degM F m u)) + degM F m u + ((a - k) + (k - a))
      = k + 2 * min (degM F m u) (k - a) := fun u => by
    have := degM_le_sum (F := F) m u
    omega
  have := Finset.sum_congr rfl (fun u (_ : u ∈ (Finset.univ : Finset (Fin v))) => hu u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at this
  rw [sum_degM hF] at this
  unfold valM
  have hj : v * ((a - k) + (k - a)) = v * (a - k) + v * (k - a) := mul_add _ _ _
  omega

end arith

theorem main_final (n v : ℕ) (b : Fin n) (hv : 0 < v) (hvP : v < 2^(n-1))
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F, e.card = 2) (k D : ℕ) :
    worksS n v b row F (2*k) D ↔ ∃ a l t : ℕ, a+l+t = 2*k ∧ (0 < t → F.Nonempty) ∧
      D + (2^(n-1)-v)*((a+l-k)+(k-(a+l))) + 2*t + v*((a-k)+(k-a)) ≤
        k*2^(n-1) + 2*min (2*t) (min (t+nuS v F (k-a)) ((k-a)*(v-isoS v F ∅))) := by
  have hP : k * 2^(n-1) = v * k + (2^(n-1) - v) * k := by
    have : v + (2^(n-1) - v) = 2^(n-1) := by omega
    calc k * 2^(n-1) = k * (v + (2^(n-1) - v)) := by rw [this]
      _ = v * k + (2^(n-1) - v) * k := by ring
  rw [works_iff1]
  constructor
  · rintro ⟨A, hK, hD⟩
    rw [key_sum hv hvP F A _ hK] at hD
    rw [total_types hv hvP] at hK
    refine ⟨A Finset.univ, A (guardS n v), F.sum (fun e => A (realS n v e)), by omega, ?_, ?_⟩
    · intro ht
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at ht
      omega
    · have h1 := arith_row hF (A Finset.univ) k (fun e => A (realS n v e)) (by omega)
      have h2 := row_id (A Finset.univ + A (guardS n v)) k (by omega)
      have h4 : (2^(n-1) - v) * min (A Finset.univ + A (guardS n v))
            (2 * k - (A Finset.univ + A (guardS n v))) +
          (2^(n-1) - v) * ((A Finset.univ + A (guardS n v) - k) +
            (k - (A Finset.univ + A (guardS n v)))) = (2^(n-1) - v) * k := by
        rw [← mul_add, h2]
      have hc := le_min (valM_le_two hF (k - A Finset.univ) (fun e => A (realS n v e)))
        (le_min (cover_upper hF (k - A Finset.univ) (fun e => A (realS n v e)))
          (valM_le_iso hF (k - A Finset.univ) (fun e => A (realS n v e))))
      omega
  · rintro ⟨a, l, t, hsum, hne, hD⟩
    obtain ⟨m, hm, hcov⟩ := cover_lower hF (k - a) t hne
    let A : Finset (Fin (2^(n-1))) → ℕ := fun s =>
      if s = Finset.univ then a else if s = guardS n v then l else
        ∑ e ∈ F, if realS n v e = s then m e else 0
    have hAu : A Finset.univ = a := if_pos rfl
    have hAg : A (guardS n v) = l := by
      simp only [A, (univ_ne_guard hv hvP).symm, ↓reduceIte]
    have hAe : ∀ e ∈ F, A (realS n v e) = m e := by
      intro e he
      simp only [A, realS_ne_univ hvP e, realS_ne_guard hvP e, ↓reduceIte]
      rw [Finset.sum_congr rfl (g := fun e' => if e' = e then m e' else 0), Finset.sum_ite_eq' F e m,
        if_pos he]
      intro e' _
      by_cases h : e' = e
      · subst h; simp
      · rw [if_neg (fun h' => h (realS_inj hvP h')), if_neg h]
    have hdeg : ∀ u, degM F (fun e => A (realS n v e)) u = degM F m u := fun u =>
      Finset.sum_congr rfl (fun e he => by simp only [hAe e he])
    have hFs : F.sum (fun e => A (realS n v e)) = t := by
      rw [← hm]; exact Finset.sum_congr rfl (fun e he => hAe e he)
    have hK : (typesS n v F).sum A = 2 * k := by
      rw [total_types hv hvP, hAu, hAg, hFs]; omega
    refine ⟨A, hK, ?_⟩
    rw [key_sum hv hvP F A _ hK, hAu, hAg]
    simp only [hdeg]
    have h1 := arith_row hF a k m (by omega)
    have h2 := row_id (a + l) k (by omega)
    have h4 : (2^(n-1) - v) * min (a + l) (2 * k - (a + l)) +
        (2^(n-1) - v) * ((a + l - k) + (k - (a + l))) = (2^(n-1) - v) * k := by
      rw [← mul_add, h2]
    omega
end PEqualNP.Outside.L_meta_60340

namespace PEqualNP.Outside.L_meta_60340
def Regular {v : ℕ} (F : Finset (Finset (Fin v))) (d : ℕ) : Prop :=
  ∃ m : Finset (Fin v) → ℕ, ∀ u, degM F m u = d

theorem saturated {v d : ℕ} (f : Fin v → ℕ) (hf : ∀ u, f u ≤ d)
    (ht : v*d ≤ ∑ u, f u) : ∀ u, f u=d := by
  intro u
  by_contra! ne
  have strict : ∑ u, f u < ∑ _ : Fin v, d :=
    Finset.sum_lt_sum (fun x _ => hf x) ⟨u,Finset.mem_univ _,lt_of_le_of_ne (hf u) ne⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at strict
  omega

theorem regularCuts {v d : ℕ} {F : Finset (Finset (Fin v))} (hF : ∀ e ∈ F, e.card=2)
    (even : v%2=0) : Regular F d ↔ ∀ S, d*isoS v F S+(d%2)*oddS v F S ≤ d*S.card := by
  classical
  constructor
  · rintro ⟨m,hm⟩ S
    have hdeg := sum_degM hF m
    simp only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hdeg
    have val : valM F d m = v*d := by simp [valM,hm]
    have h := weak_main hF d m S
    rw [val,Nat.mul_comm d v] at h
    omega
  · intro hc
    have hz : defectS v F d = 0 := by
      unfold defectS; apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le (fun S _ => (Nat.sub_eq_zero_of_le (hc S)).le)
    obtain ⟨m,hm,size⟩ := exists_dmatch (d:=d) F hF
    have hd : d*v%2=0 := by rw [Nat.mul_mod,even]; simp
    simp only [nuS,hz,Nat.sub_zero] at size
    refine ⟨m,saturated _ hm ?_⟩
    rw [sum_degM hF,Nat.mul_comm v d]; omega

theorem volumeParity {v : ℕ} (F : Finset (Finset (Fin v))) (S : Finset (Fin v))
    (even : v%2=0) :
    (S.card+isoS v F S+oddS v F S)%2=0 ∧ S.card+isoS v F S+3*oddS v F S≤v := by
  classical
  let C := compsS v F S
  let i (T:Finset (Fin v)) := if T.card=1 then 1 else 0
  let o (T:Finset (Fin v)) := if 3≤T.card ∧ T.card%2=1 then 1 else 0
  have hi : ∑ T ∈ C, i T = isoS v F S := by
    unfold isoS; rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro T _
    by_cases h : T.card=1 <;> simp [i,h]
  have ho : ∑ T ∈ C, o T = oddS v F S := by
    unfold oddS; rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro T _
    by_cases h : 3≤T.card ∧ T.card%2=1 <;> simp [o,h]
  have card := sum_comps (F:=F) (S:=S) (fun _ => 1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin] at card
  change v-S.card = ∑ T ∈ C, T.card at card
  have sv : S.card ≤ v := by simpa using Finset.card_le_univ S
  have hl (T : Finset (Fin v)) : i T + 3*o T ≤ T.card := by dsimp [i,o]; split_ifs <;> omega
  have he (T : Finset (Fin v)) : i T + o T + 2*(T.card/2) = T.card := by dsimp [i,o]; split_ifs <;> omega
  have el := Finset.sum_le_sum (s:=C) (fun T _=>hl T)
  have ee := Finset.sum_congr (s₁:=C) rfl (fun T _=>he T)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hi,ho,←card] at el ee
  omega
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
theorem catalogueRegular (n v : ℕ) (b : Fin n) (hv : 0<v) (hvP : v<2^(n-1))
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (F : Finset (Finset (Fin v))) (hF : ∀ e ∈ F,e.card=2) (even : v%2=0) (d : ℕ) :
    worksS n v b row F (v*d) (v/2*d*2^(n-1)) ↔ Regular F d := by
  classical
  let k := v/2*d
  let P := 2^(n-1)
  have vk : v*d = 2*k := by
    change v*d=2*(v/2*d)
    rw [←Nat.mul_assoc]; congr 1; omega
  let P' := P-v
  have pv : v+P'=P := by dsimp [P',P]; omega
  have area : v*k+P'*k=k*P := by rw [←Nat.add_mul,pv,Nat.mul_comm]
  have nonzero : 0<P' := by dsimp [P',P]; omega
  change worksS n v b row F (v*d) (k*P) ↔ _
  rw [vk,works_iff1]
  constructor
  · rintro ⟨A,hK,reach⟩
    rw [key_sum hv hvP F A _ hK] at reach
    rw [total_types hv hvP F A] at hK
    let m := fun e => A (realS n v e)
    let a := A Finset.univ
    let l := A (guardS n v)
    let c := fun u => a+degM F m u
    let g := fun u => min (c u) (2*k-c u)
    let t := min (a+l) (2*k-(a+l))
    change k*P≤(∑u,g u)+P'*t at reach
    change a+l+F.sum m=2*k at hK
    have bound (u) : g u≤k := by dsimp [g]; omega
    have gt : t≤k := by dsimp [t]; omega
    have upper : ∑ u,g u ≤ v*k := by
      have low := Finset.sum_le_sum (s:=Finset.univ) (fun u _=>bound u)
      simpa using low
    have equal : t=k := by
      by_contra! ne
      have lt := Nat.mul_lt_mul_of_pos_left (show t<k by omega) nonzero
      omega
    have al : a+l=k := by dsimp [t] at equal; omega
    rw [equal] at reach
    have sat := saturated g bound (by omega)
    have each (u) : c u=k := by
      have cap := degM_le_sum (F:=F) m u
      have s := sat u
      dsimp [g,c] at s ⊢; omega
    have de (u): degM F m u=k-a := by have e:=each u; dsimp [c] at e; omega
    have total := sum_degM hF m
    simp only [de,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
    have mult : v*(k-a)=v*d := by omega
    have eq := Nat.eq_of_mul_eq_mul_left hv mult
    exact ⟨m,fun u=>(de u).trans eq⟩
  · rintro ⟨m,hm⟩
    have total := sum_degM hF m
    simp only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
    have sum : F.sum m=k := by omega
    have dkle : d≤k := by
      have h : 1≤v/2 := by omega
      simpa [k] using Nat.mul_le_mul_right d h
    let a := k-d
    let l := d
    let A : Finset (Fin (2^(n-1))) → ℕ := fun s =>
      if s=Finset.univ then a else if s=guardS n v then l else
        ∑ e ∈ F, if realS n v e=s then m e else 0
    have hAu : A Finset.univ = a := if_pos rfl
    have hAg : A (guardS n v) = l := by
      simp only [A,(univ_ne_guard hv hvP).symm,↓reduceIte]
    have hAe : ∀ e ∈ F, A (realS n v e) = m e := by
      intro e he
      simp only [A,realS_ne_univ hvP e,realS_ne_guard hvP e,↓reduceIte]
      rw [Finset.sum_congr rfl (g:=fun e' => if e'=e then m e' else 0),Finset.sum_ite_eq' F e m,if_pos he]
      intro e' _
      by_cases h : e'=e
      · subst h; simp
      · rw [if_neg (fun h' => h (realS_inj hvP h')),if_neg h]
    have dg (u) : degM F (fun e=>A (realS n v e)) u = d := by
      rw [←hm u]; exact Finset.sum_congr rfl (fun e he=>by simp only [hAe e he])
    have fs : F.sum (fun e=>A (realS n v e))=k := (Finset.sum_congr rfl hAe).trans sum
    have ad : a+d=k := by dsimp [a]; omega
    have hK : (typesS n v F).sum A=2*k := by rw [total_types hv hvP,hAu,hAg,fs]; dsimp [l]; omega
    refine ⟨A,hK,?_⟩
    rw [key_sum hv hvP F A _ hK,hAu,hAg]
    simp only [dg,show a+l=k from ad,ad,show 2*k-k=k by omega,min_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact area.ge
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
theorem barrier {v h j s i o : ℕ}
    (jpos : 0<j) (odd : h % 2 = 1) (atJ : j*i+o ≤ j*s) (atH : h*s < h*i+o)
    (parity : (s+i+o)%2 = 0) (volume : s+i+3*o ≤ v) :
    3*h+7 ≤ v ∧ (v=3*h+7 → s=1 ∧ i=0 ∧ o=h+2 ∧ s+i+3*o=v) := by
  have pos : i<s := by
    by_contra! rev
    have u := Nat.mul_le_mul_left j rev
    have eo : o=0 := by omega
    have eq : s=i := by
      by_contra! ne
      have strict := Nat.mul_lt_mul_of_pos_left (show s < i by omega) jpos
      omega
    subst s; omega
  have dif : h*s = h*i+h*(s-i) := by
    rw [← Nat.mul_add]; congr 1; omega
  have bound : h*(s-i)<o := by omega
  have gp : (h*(s-i))%2 = (s-i)%2 := by rw [Nat.mul_mod,odd]; simp
  have add : h*(s-i)+2 ≤ o := by omega
  have mh := Nat.mul_le_mul_left h (show 1≤s-i by omega)
  have two : h+2≤o := by simpa using (show h*1+2≤o by omega)
  constructor
  · omega
  · intro eq; omega
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
theorem sharpNecessary {v h j : ℕ} {F : Finset (Finset (Fin v))}
    (hF : ∀e∈F,e.card=2) (even : v%2=0) (hj : j%2=1) (hh : h%2=1)
    (found : Regular F j) (miss : ¬Regular F h) :
    3*h+7≤v ∧ (v=3*h+7 → ∃ S : Finset (Fin v), S.card=1 ∧
      isoS v F S=0 ∧ oddS v F S=h+2 ∧
      ∀ T ∈ compsS v F S, T.card=3) := by
  classical
  obtain ⟨S,bad⟩ : ∃S : Finset (Fin v), h*S.card<h*isoS v F S + oddS v F S := by
    by_contra! all
    apply miss
    apply (regularCuts hF even).mpr
    simpa [hh] using all
  have yes := (regularCuts hF even).mp found S
  simp only [hj,one_mul] at yes
  obtain ⟨par,cap⟩:=volumeParity F S even
  obtain ⟨order,eq⟩:=barrier (show 0<j by omega) hh yes bad par cap
  refine ⟨order,fun same=>?_⟩
  obtain ⟨cs,is,os,sz⟩:=eq same
  refine ⟨S,cs,is,os,?_⟩
  let C := compsS v F S
  let f (T : Finset (Fin v)) := if 3≤T.card ∧ T.card%2=1 then 3 else 0
  have fsum : (∑ T ∈ C,f T)=3*oddS v F S := by
    unfold oddS
    rw [Finset.card_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    dsimp [f]; split_ifs <;> simp
  have sum := sum_comps (F:=F) (S:=S) (fun _ => 1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin] at sum
  change v-S.card = ∑ T ∈ C,T.card at sum
  have le (T : Finset (Fin v)) : f T≤T.card := by dsimp [f]; split_ifs <;> omega
  intro T mem
  have eqT : f T=T.card := by
    by_contra! ne
    have strict := Finset.sum_lt_sum (s:=C) (fun T _=>le T)
      ⟨T,mem,lt_of_le_of_ne (le T) ne⟩
    omega
  have positive : 0<T.card := by
    obtain ⟨x,hx,rel⟩ := mem_compsS.mp mem
    exact Finset.card_pos.mpr ⟨x,(rel x).mpr ⟨hx,Relation.ReflTransGen.refl⟩⟩
  dsimp [f] at eqT; split at eqT <;> omega
end PEqualNP.Outside.L_meta_60340

namespace PEqualNP.Outside.L_meta_60340
theorem physicalLower : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ (v : Nat) (b : Fin n), 0 < v →
    let P := 2^(n-1)
    v < P →
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun i : Fin P => (row i).val
      let hi := fun i : Fin P => insert b (lo i)
      let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
      let real := fun e : Finset (Fin v) =>
        Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
      let guard := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
      let types := fun F : Finset (Finset (Fin v)) => F.image real ∪ {Finset.univ, guard}
      let works := fun (F : Finset (Finset (Fin v))) (K D : Nat) =>
        ∃ a : Finset (Fin P) → Nat, (types F).sum a = K ∧
          valid D (fun x => (types F).sum (fun s => if x ∈ block s then a s else 0))
      let full := fun (F : Finset (Finset (Fin v))) (h : Nat) => works F (v*h) (v/2*h*P)
      v % 2 = 0 → ∀ h : Nat, h % 2 = 1 →
        (∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
      (∃ j : Nat, j%2=1 ∧ full F j) → ¬full F h →
      3*h+7≤v ∧ (v=3*h+7 → ∃ S : Finset (Fin v), S.card=1 ∧
        isoS v F S=0 ∧ oddS v F S=h+2 ∧ ∀ T∈compsS v F S, T.card=3))) := by
  intro n v b hv hvP row even h hh F hF existsOdd fail
  obtain ⟨j,hj,ok⟩ := existsOdd
  let cast (d : ℕ) := catalogueRegular n v b hv hvP row F hF even d
  exact sharpNecessary hF even hj hh ((cast j).mp ok) (fun r=>fail ((cast h).mpr r))
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
def flow (k j : ℕ) : Prop :=
  ∃ t a b c : Fin k → ℕ, (∑ i, t i)=j ∧
    ∀ i, t i + a i + b i = j ∧ a i + c i=j ∧ b i+c i=j

theorem spectrum {k j : ℕ} (kp : 0<k) (ko : k%2=1) :
    flow k j ↔ j%2=0 ∨ k≤j := by
  classical
  constructor
  · rintro ⟨t,a,b,c,total,deg⟩
    by_cases odd : j%2=0
    · exact Or.inl odd
    · right
      have fee (i : Fin k) : 1≤t i := by obtain ⟨h1,h2,h3⟩:=deg i; omega
      have low := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>fee i)
      simpa [total] using low
  · intro possible
    let z : Fin k := ⟨0,kp⟩
    let p := j%2
    have budget : k*p ≤ j := by
      rcases possible with ev|ge
      · simp [p,ev]
      · rcases Nat.mod_two_eq_zero_or_one j with h|h <;> simp [p,h,ge]
    let slack := j-k*p
    have bal : slack+k*p=j := by dsimp [slack]; omega
    have evenSlack : slack%2=0 := by
      have h : (k*p)%2=p := by rw [Nat.mul_mod,ko]; simp [p]
      dsimp [p] at h; dsimp [slack,p]; omega
    let t (i:Fin k) := (if i=z then slack else 0)+p
    have tot : (∑ i,t i)=j := by simpa [t,Finset.sum_add_distrib] using bal
    have compat (i) : t i%2=p := by
      dsimp [t]; split <;> omega
    have cap (i) : t i≤j := by rw [←tot]; exact Finset.single_le_sum (fun x _=>Nat.zero_le (t x)) (Finset.mem_univ i)
    let a (i:Fin k) := (j-t i)/2
    refine ⟨t,a,a,fun i=>j-a i,tot,?_⟩
    intro i
    have classi := compat i
    have limiting := cap i
    dsimp [p] at classi
    dsimp [a]; omega

theorem oddTrianglePorts {j x y z ab bc ca : ℕ}
    (hj : j%2=1) (a : x+ab+ca=j) (b : y+ab+bc=j) (c : z+bc+ca=j) :
    (x+y+z)%2=1 ∧ (ab=0 ∨ bc=0 ∨ ca=0 → j≤x+y+z) := by
  constructor
  · omega
  · rintro (h|h|h) <;> omega

theorem triangleForced {k j : ℕ} (many : 2≤k) (hj : j%2=1)
    (x y z ab bc ca : Fin k → ℕ)
    (hub : (∑ i, (x i+y i+z i))≤j)
    (faces : ∀i,x i+ab i+ca i=j ∧ y i+ab i+bc i=j ∧ z i+bc i+ca i=j) :
    ∀i, 0<ab i ∧ 0<bc i ∧ 0<ca i := by
  intro i
  have data (u : Fin k) := oddTrianglePorts hj (faces u).1 (faces u).2.1 (faces u).2.2
  let f (u : Fin k) := x u+y u+z u
  have fee (u) : 1≤f u := by have h := (data u).1; dsimp [f]; omega
  have others := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k)).erase i) (fun u _=>fee u)
  have separate := Finset.sum_erase_add (f:=f) Finset.univ (Finset.mem_univ i)
  have card : ((Finset.univ : Finset (Fin k)).erase i).card=k-1 := by simp
  simp only [Finset.sum_const,smul_eq_mul,mul_one,card] at others
  change (∑u,f u)≤j at hub
  have less : f i<j := by omega
  have no := (data i).2
  dsimp [f] at less
  by_contra! bad
  have bad' : ab i=0 ∨ bc i=0 ∨ ca i=0 := by omega
  exact (not_le_of_gt less) (no bad')
end PEqualNP.Outside.L_meta_60340

namespace PEqualNP.Outside.L_meta_60340
abbrev VLabel (k q : ℕ) := Unit ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin q ⊕ Fin q
abbrev ELabel (k q : ℕ) := Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin q
def tag {k q : ℕ} : VLabel k q → ℕ
  | .inl (_) => 0
  | .inr (.inl (_)) => 1
  | .inr (.inr (.inl (_))) => 2
  | .inr (.inr (.inr (.inl (_)))) => 3
  | .inr (.inr (.inr (.inr (.inl (_))))) => 4
  | .inr (.inr (.inr (.inr (.inr (_))))) => 5
def left {k q : ℕ} : ELabel k q → VLabel k q
  | .inl (i) => Sum.inl (())
  | .inr (.inl (i)) => Sum.inr (Sum.inl (i))
  | .inr (.inr (.inl (i))) => Sum.inr (Sum.inl (i))
  | .inr (.inr (.inr (.inl (i)))) => Sum.inr (Sum.inr (Sum.inl (i)))
  | .inr (.inr (.inr (.inr (i)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))
def right {k q : ℕ} : ELabel k q → VLabel k q
  | .inl (i) => Sum.inr (Sum.inl (i))
  | .inr (.inl (i)) => Sum.inr (Sum.inr (Sum.inl (i)))
  | .inr (.inr (.inl (i))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))
  | .inr (.inr (.inr (.inl (i)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))
  | .inr (.inr (.inr (.inr (i)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i)))))

theorem pairOrdered {A : Type*} [DecidableEq A] (tag : A → ℕ) {a b c d : A}
    (ab : tag a < tag b) (cd : tag c < tag d) (p : ({a,b} : Finset A)={c,d}) : a=c ∧ b=d := by
  have ha : a=c ∨ a=d := by simpa only [Finset.mem_insert,Finset.mem_singleton] using (p ▸ (Finset.mem_insert_self a {b}) : a∈({c,d} : Finset A))
  have hb : b=c ∨ b=d := by
    have m : b∈({a,b} : Finset A) := by simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using (p ▸ m : b∈({c,d} : Finset A))
  rcases ha with eq|eq <;> rcases hb with eq'|eq' <;> subst_vars <;> simp_all <;> omega

def slot {k q : ℕ} (i:ELabel k q) : Finset (VLabel k q) := {left i,right i}

theorem increasing {k q : ℕ} (i:ELabel k q) : tag (left i) < tag (right i) := by
  rcases i with (i|i|i|i|i) <;> decide

theorem injSlot {k q : ℕ} : Function.Injective (@slot k q) := by
  intro u v p
  obtain ⟨h,g⟩ := pairOrdered tag (increasing u) (increasing v) p
  rcases u with (i|i|i|i|i) <;> rcases v with (j|j|j|j|j) <;> simp_all [left,right]

def degree {k q : ℕ} (w:ELabel k q → ℕ) (x:VLabel k q) :=
  ∑i, if x∈slot i then w i else 0

theorem deg0 {k q : ℕ} (w:ELabel k q → ℕ) :
    degree w (Sum.inl (()))=(∑i:Fin k,w (Sum.inl (i))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type]
theorem deg1 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin k) :
    degree w (Sum.inr (Sum.inl (i)))=w (Sum.inl (i))+w (Sum.inr (Sum.inl (i)))+w (Sum.inr (Sum.inr (Sum.inl (i)))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type]
theorem deg2 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin k) :
    degree w (Sum.inr (Sum.inr (Sum.inl (i))))=w (Sum.inr (Sum.inl (i)))+w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type]
theorem deg3 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin k) :
    degree w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))=w (Sum.inr (Sum.inr (Sum.inl (i))))+w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type]
theorem deg4 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin q) :
    degree w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))))=w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i))))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type]
theorem deg5 {k q : ℕ} (w:ELabel k q → ℕ) (i:Fin q) :
    degree w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i))))))=w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i))))) := by
  classical
  simp [degree,slot,left,right,Fintype.sum_sum_type]
theorem labelSpectrum {k q j : ℕ} (kp : 0<k) (ko : k%2=1) :
    (∃ w:ELabel k q → ℕ, ∀v,degree w v=j) ↔ j%2=0 ∨ k≤j := by
  rw [←spectrum kp ko]
  constructor
  · rintro ⟨w,h⟩
    refine ⟨(fun i=>w (Sum.inl (i))),(fun i=>w (Sum.inr (Sum.inl (i)))),(fun i=>w (Sum.inr (Sum.inr (Sum.inl (i))))),(fun i=>w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))),?_,?_⟩
    · simpa only [deg0] using h (Sum.inl (()))
    · intro i
      exact ⟨(deg1 w i).symm.trans (h _) ,(deg2 w i).symm.trans (h _) ,(deg3 w i).symm.trans (h _) ⟩
  · rintro ⟨t,a,b,c,hub,tri⟩
    let w : ELabel k q → ℕ := Sum.elim t (Sum.elim a (Sum.elim b (Sum.elim c (fun _=>j))))
    refine ⟨w,?_⟩
    rintro (u|u|u|u|u|u)
    · cases u; rw [deg0]; exact hub
    · rw [deg1]; exact (tri u).1
    · rw [deg2]; exact (tri u).2.1
    · rw [deg3]; exact (tri u).2.2
    · rw [deg4]; rfl
    · rw [deg5]; rfl
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
def edgeSet {k q v : ℕ} (σ:VLabel k q ≃ Fin v) (i:ELabel k q) : Finset (Fin v) :=
  (slot i).map σ.toEmbedding

theorem edge_injective {k q v:ℕ} (σ:VLabel k q ≃ Fin v) : Function.Injective (edgeSet σ) := by
  intro i j eq
  apply injSlot
  ext u
  have same := Finset.ext_iff.mp eq (σ u)
  simpa [edgeSet,Finset.mem_map] using same

theorem edge_card {k q v:ℕ} (σ:VLabel k q ≃ Fin v) (i:ELabel k q) : (edgeSet σ i).card=2 := by
  have h : left i ≠ right i := by intro eq; have t:=increasing i; rw [eq] at t; omega
  simpa only [edgeSet,Finset.card_map,slot] using Finset.card_pair h

theorem realizable {k q v:ℕ} (σ:VLabel k q ≃ Fin v) (j:ℕ) :
    Regular (Finset.univ.image (edgeSet σ)) j ↔ ∃w:ELabel k q → ℕ, ∀u,degree w u=j := by
  classical
  let F := Finset.univ.image (edgeSet σ)
  have inj := edge_injective σ
  have comp (m : Finset (Fin v) → ℕ) (u:VLabel k q) :
      degM F m (σ u)=degree (fun i=>m (edgeSet σ i)) u := by
    unfold degree degM F
    rw [Finset.sum_image (fun _ _ _ _ eq=>inj eq)]
    apply Finset.sum_congr rfl
    intro i _
    simp [edgeSet,Finset.mem_map]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨fun i=>m (edgeSet σ i),fun u=>(comp m u).symm.trans (hm _)⟩
  · rintro ⟨w,hw⟩
    let m := fun e : Finset (Fin v) => ∑ i, if edgeSet σ i=e then w i else 0
    have each (i:ELabel k q) : m (edgeSet σ i)=w i := by simp [m,inj.eq_iff]
    refine ⟨m,fun u=>?_⟩
    obtain ⟨x,rfl⟩ := σ.surjective u
    rw [comp]; simpa only [each] using hw x

theorem witnessGraph {h v : ℕ} (hh : h%2=1) (even : v%2=0) (big : 3*h+7≤v) :
    ∃ F : Finset (Finset (Fin v)), (∀e∈F,e.card=2) ∧ ∀j,Regular F j ↔ j%2=0 ∨ h+2≤j := by
  let k := h+2
  let q := (v-(3*h+7))/2
  have card : Fintype.card (VLabel k q)=v := by
    simp only [VLabel,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    dsimp [k,q]; omega
  let σ : VLabel k q ≃ Fin v := Fintype.equivFinOfCardEq card
  refine ⟨Finset.univ.image (edgeSet σ),?_,?_⟩
  · intro e he; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he; exact edge_card σ i
  · intro j; exact (realizable σ j).trans (labelSpectrum (by dsimp [k]; omega) (by dsimp [k]; omega))
end PEqualNP.Outside.L_meta_60340

namespace PEqualNP.Outside.L_meta_60340
theorem firstTwo : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ (v : Nat) (b : Fin n), 0 < v →
    let P := 2^(n-1)
    v < P →
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun i : Fin P => (row i).val
      let hi := fun i : Fin P => insert b (lo i)
      let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
      let real := fun e : Finset (Fin v) =>
        Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
      let guard := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
      let types := fun F : Finset (Finset (Fin v)) => F.image real ∪ {Finset.univ, guard}
      let works := fun (F : Finset (Finset (Fin v))) (K D : Nat) =>
        ∃ a : Finset (Fin P) → Nat, (types F).sum a = K ∧
          valid D (fun x => (types F).sum (fun s => if x ∈ block s then a s else 0))
      let full := fun (F : Finset (Finset (Fin v))) (h : Nat) => works F (v*h) (v/2*h*P)
      v % 2 = 0 → ∀ h : Nat, h % 2 = 1 →
        ((∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
           (∃ j : Nat, j % 2 = 1 ∧ full F j) → full F h) ↔ v < 3*h+7) ∧
        (3*h+7 ≤ v → ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
          ∀ j : Nat, full F j ↔ j % 2 = 0 ∨ h+2 ≤ j)) := by
  intro n v b hv hvP row even h hh
  have realize (big : 3*h+7≤v) := witnessGraph hh even big
  constructor
  · constructor
    · intro all
      by_contra! big
      obtain ⟨F,hF,units⟩ := realize big
      let re (k:ℕ) := catalogueRegular n v b hv hvP row F hF even k
      have atNext := (re (h+2)).mpr ((units (h+2)).mpr (Or.inr le_rfl))
      have nextOdd : (h+2)%2=1 := by omega
      have bad := (units h).mp ((re h).mp (all F hF ⟨h+2,nextOdd,atNext⟩))
      omega
    · intro small F hF oddFull
      by_contra miss
      have bound := physicalLower n v b hv hvP row even h hh F hF oddFull miss
      exact (Nat.not_le_of_gt small) bound.1
  · intro big
    obtain ⟨F,hF,units⟩ := realize big
    exact ⟨F,hF,fun j=>(catalogueRegular n v b hv hvP row F hF even j).trans (units j)⟩
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
def hub {k:ℕ} : VLabel k 0 := .inl ()
def u0 {k:ℕ} (i:Fin k) : VLabel k 0 := .inr (.inl i)
def u1 {k:ℕ} (i:Fin k) : VLabel k 0 := .inr (.inr (.inl i))
def u2 {k:ℕ} (i:Fin k) : VLabel k 0 := .inr (.inr (.inr (.inl i)))
def tri {k v : ℕ} (σ:VLabel k 0 ≃ Fin v) (i:Fin k) : Finset (Fin v) :=
  {σ (u0 i),σ (u1 i),σ (u2 i)}
theorem labelPartition {v k:ℕ} (size : v=1+3*k) (z:Fin v) (T:Finset (Finset (Fin v)))
    (ct : T.card=k) (cover : ∀x:Fin v,x≠z → ∃s∈T,x∈s)
    (triple : ∀s∈T,s.card=3) (P : Fin v → Prop) (point : ∀s∈T,∃x∈s,P x) :
    ∃(σ:VLabel k 0 ≃ Fin v) (e:Fin k ≃ T), σ hub=z ∧
      (∀i, tri σ i=(e i).val) ∧ ∀i,P (σ (u0 i)) := by
  classical
  let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simpa using ct : Fintype.card T=k)).symm
  let V (i:Fin k) := (e i).val
  have mark (i:Fin k) : ∃x:V i,P x.val := by
    obtain ⟨x,hx,px⟩ := point _ (e i).property
    exact ⟨⟨x,hx⟩,px⟩
  choose pick atP using mark
  let b (i:Fin k) : Fin 3 ≃ V i :=
    (Fintype.equivFinOfCardEq (by simpa [V] using triple _ (e i).property : Fintype.card (V i)=3)).symm
  let d (i:Fin k) := (b i).trans (Equiv.swap (b i 0) (pick i))
  let f : VLabel k 0 → Fin v := Sum.elim (fun _=>z) (Sum.elim (fun i=>(d i 0).val)
    (Sum.elim (fun i=>(d i 1).val) (Sum.elim (fun i=>(d i 2).val) (Sum.elim Fin.elim0 Fin.elim0))))
  have sur : Function.Surjective f := by
    intro x
    by_cases h : x=z
    · exact ⟨hub,h.symm⟩
    · obtain ⟨s,hs,hx⟩ := cover x h
      obtain ⟨i,eq⟩ := e.surjective ⟨s,hs⟩
      have ei : V i=s := congrArg Subtype.val eq
      obtain ⟨t,et⟩ := (d i).surjective ⟨x,ei.symm ▸ hx⟩
      have ex := congrArg Subtype.val et
      fin_cases t
      · exact ⟨u0 i,ex⟩
      · exact ⟨u1 i,ex⟩
      · exact ⟨u2 i,ex⟩
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,by
    simp only [VLabel,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit];omega⟩
  let σ := Equiv.ofBijective f bij
  refine ⟨σ,e,rfl,fun i=>?_,fun i=>?_⟩
  · ext x
    change x∈({(d i 0).val,(d i 1).val,(d i 2).val}:Finset (Fin v)) ↔ x∈V i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl) <;> exact Subtype.property _
    · intro hx; obtain ⟨t,et⟩ := (d i).surjective ⟨x,hx⟩
      have ex := congrArg Subtype.val et
      fin_cases t <;> simp_all
  · change P ((Equiv.swap (b i 0) (pick i) (b i 0)).val)
    rw [Equiv.swap_apply_left]; exact atP i
end PEqualNP.Outside.L_meta_60340

namespace PEqualNP.Outside.L_meta_60340
abbrev PortLabel (k : ℕ) := ELabel k 0 ⊕ (Fin k ⊕ Fin k)
def pleft {k : ℕ} : PortLabel k → VLabel k 0 := Sum.elim left (fun _=>Sum.inl (()))
def pright {k : ℕ} : PortLabel k → VLabel k 0 := Sum.elim right (Sum.elim (fun i=>Sum.inr (Sum.inr (Sum.inl (i)))) (fun i=>Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))))
def ports {k : ℕ} (i:PortLabel k) : Finset (VLabel k 0) := {pleft i,pright i}
theorem pInc {k : ℕ} (i:PortLabel k) : tag (pleft i)<tag (pright i) := by
  rcases i with (u|u|u)
  · exact increasing u
  · decide
  · decide
theorem pInj {k : ℕ} : Function.Injective (@ports k) := by
  intro u v eq
  obtain ⟨a,b⟩ := pairOrdered tag (pInc u) (pInc v) eq
  rcases u with ((i|i|i|i|i)|i|i) <;> rcases v with ((j|j|j|j|j)|j|j) <;> simp_all [pleft,pright,left,right]
def portEdge {k v : ℕ} (σ:VLabel k 0 ≃ Fin v) (e:PortLabel k) := (ports e).map σ.toEmbedding
def portDegree {k : ℕ} (w:PortLabel k → ℕ) (u:VLabel k 0) := ∑e,if u∈ports e then w e else 0
theorem pImageInj {k v : ℕ} (σ:VLabel k 0 ≃ Fin v) : Function.Injective (portEdge σ) := by
  intro i j eq; apply pInj; ext u
  have same:=Finset.ext_iff.mp eq (σ u)
  simpa [portEdge,Finset.mem_map] using same

theorem pPush {k v j : ℕ} (σ:VLabel k 0 ≃ Fin v) (F:Finset (Finset (Fin v)))
    (ambient : F ⊆ Finset.univ.image (portEdge σ)) :
    Regular F j → ∃w : PortLabel k → ℕ, (∀ i, 0<w i → portEdge σ i∈F) ∧ ∀u,portDegree w u=j := by
  classical
  rintro ⟨m,hm⟩
  let w (i:PortLabel k):=if portEdge σ i∈F then m (portEdge σ i) else 0
  refine ⟨w,fun i pos=>?_,fun u=>?_⟩
  · by_contra ne; simp [w,ne] at pos
  · let A:Finset (Finset (Fin v)):=Finset.univ.image (portEdge σ)
    let f (e:Finset (Fin v)):=if e∈F then (if σ u∈e then m e else 0) else 0
    have sum : ∑e ∈ A,f e=degM F m (σ u) := by
      unfold degM
      rw [←Finset.sum_subset (show F⊆A from ambient) (f:=f) (fun e _ he=>by simp [f,he])]
      apply Finset.sum_congr rfl; intro e he; simp [f,he]
    rw [←hm (σ u),←sum]
    unfold A; rw [Finset.sum_image (fun _ _ _ _ eq=>pImageInj σ eq)]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : portEdge σ e ∈F <;> simp [w,f,he,portEdge,Finset.mem_map] at *
theorem pdeg0 {k : ℕ} (w:PortLabel k → ℕ) : portDegree w (Sum.inl (())) = (∑ i, (w (Sum.inl (Sum.inl (i))) + w (Sum.inr (Sum.inl (i))) + w (Sum.inr (Sum.inr (i))))) := by
  classical
  simp [portDegree,ports,pleft,pright,left,right,Fintype.sum_sum_type,Finset.sum_add_distrib]
theorem pdeg1 {k : ℕ} (w:PortLabel k → ℕ) (i:Fin k) : portDegree w (Sum.inr (Sum.inl (i))) = w (Sum.inl (Sum.inl (i))) + w (Sum.inl (Sum.inr (Sum.inl (i)))) + w (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i))))) := by
  classical
  simp [portDegree,ports,pleft,pright,left,right,Fintype.sum_sum_type,Finset.sum_add_distrib]
theorem pdeg2 {k : ℕ} (w:PortLabel k → ℕ) (i:Fin k) : portDegree w (Sum.inr (Sum.inr (Sum.inl (i)))) = w (Sum.inr (Sum.inl (i))) + w (Sum.inl (Sum.inr (Sum.inl (i)))) + w (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))) := by
  classical
  simp [portDegree,ports,pleft,pright,left,right,Fintype.sum_sum_type,Finset.sum_add_distrib]
theorem pdeg3 {k : ℕ} (w:PortLabel k → ℕ) (i:Fin k) : portDegree w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))) = w (Sum.inr (Sum.inr (i))) + w (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i))))) + w (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))) := by
  classical
  simp [portDegree,ports,pleft,pright,left,right,Fintype.sum_sum_type,Finset.sum_add_distrib]
theorem forced {k v j : ℕ} (σ:VLabel k 0 ≃ Fin v) (F:Finset (Finset (Fin v)))
    (ambient : F ⊆ Finset.univ.image (portEdge σ)) (many : 2≤k) (hj : j%2=1) (sat : Regular F j) :
    k≤j ∧ ∀i : Fin k,
portEdge σ (Sum.inl (Sum.inr (Sum.inl (i))))∈F ∧ portEdge σ (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i)))))∈F ∧ portEdge σ (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))))∈F ∧ (portEdge σ (Sum.inl (Sum.inl (i)))∈F ∨ portEdge σ (Sum.inr (Sum.inl (i)))∈F ∨ portEdge σ (Sum.inr (Sum.inr (i)))∈F) := by
  obtain ⟨w,support,deg⟩ := pPush σ F ambient sat
  let x (i:Fin k) := w (Sum.inl (Sum.inl (i)))
  let y (i:Fin k) := w (Sum.inr (Sum.inl (i)))
  let z (i:Fin k) := w (Sum.inr (Sum.inr (i)))
  let ab (i:Fin k) := w (Sum.inl (Sum.inr (Sum.inl (i))))
  let ca (i:Fin k) := w (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i)))))
  let bc (i:Fin k) := w (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i))))))
  have hub : (∑ i,(x i+y i+z i))=j := (pdeg0 w).symm.trans (deg _)
  have faces (i:Fin k) : x i+ab i+ca i=j ∧ y i+ab i+bc i=j ∧ z i+bc i+ca i=j :=
    ⟨(pdeg1 w i).symm.trans (deg _),(pdeg2 w i).symm.trans (deg _),by rw [Nat.add_right_comm]; exact (pdeg3 w i).symm.trans (deg _)⟩
  have all := triangleForced many hj x y z ab bc ca hub.le faces
  have fee (i:Fin k) := (oddTrianglePorts hj (faces i).1 (faces i).2.1 (faces i).2.2).1
  have low:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>show 1≤x i+y i+z i by have:=fee i; omega)
  constructor
  · simpa [hub] using low
  · intro i
    obtain ⟨abpos,bcpos,capos⟩ := all i
    refine ⟨support _ abpos,support _ capos,support _ bcpos,?_⟩
    have t:=fee i
    rcases (show 0<x i ∨ 0<y i ∨ 0<z i by omega) with a|b|c
    · exact Or.inl (support _ a)
    · exact Or.inr (Or.inl (support _ b))
    · exact Or.inr (Or.inr (support _ c))
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
theorem port0 {k v:ℕ} (σ:VLabel k 0 ≃ Fin v) (i:Fin k) : portEdge σ (Sum.inl (Sum.inl (i))) = {σ (hub),σ (u0 i)} := by simp [portEdge,ports,pleft,pright,left,right,hub,u0,u1,u2]
theorem port1 {k v:ℕ} (σ:VLabel k 0 ≃ Fin v) (i:Fin k) : portEdge σ (Sum.inl (Sum.inr (Sum.inl (i)))) = {σ (u0 i),σ (u1 i)} := by simp [portEdge,ports,pleft,pright,left,right,hub,u0,u1,u2]
theorem port2 {k v:ℕ} (σ:VLabel k 0 ≃ Fin v) (i:Fin k) : portEdge σ (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i))))) = {σ (u0 i),σ (u2 i)} := by simp [portEdge,ports,pleft,pright,left,right,hub,u0,u1,u2]
theorem port3 {k v:ℕ} (σ:VLabel k 0 ≃ Fin v) (i:Fin k) : portEdge σ (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i)))))) = {σ (u1 i),σ (u2 i)} := by simp [portEdge,ports,pleft,pright,left,right,hub,u0,u1,u2]
theorem port4 {k v:ℕ} (σ:VLabel k 0 ≃ Fin v) (i:Fin k) : portEdge σ (Sum.inr (Sum.inl (i))) = {σ (hub),σ (u1 i)} := by simp [portEdge,ports,pleft,pright,left,right,hub,u0,u1,u2]
theorem port5 {k v:ℕ} (σ:VLabel k 0 ≃ Fin v) (i:Fin k) : portEdge σ (Sum.inr (Sum.inr (i))) = {σ (hub),σ (u2 i)} := by simp [portEdge,ports,pleft,pright,left,right,hub,u0,u1,u2]
theorem closePorts {k v:ℕ} (σ:VLabel k 0 ≃ Fin v) {F : Finset (Finset (Fin v))}
    (pairs : ∀e∈F,e.card=2) (inside : ∀ e∈F,σ hub∈e ∨ ∃i,e⊆tri σ i) :
    F⊆Finset.univ.image (portEdge σ) := by
  classical
  intro e he
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp (pairs e he)
  have H:=inside _ he
  have hit {u w:Fin v} (i:PortLabel k) (h:portEdge σ i={u,w}) :
      ({u,w}:Finset (Fin v))∈Finset.univ.image (portEdge σ) := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩
  have star (y:Fin v) (away:y≠σ hub) : ({σ hub,y}:Finset (Fin v))∈Finset.univ.image (portEdge σ) := by
    obtain ⟨a,rfl⟩:=σ.surjective y
    rcases a with (u|i|i|i|i|i)
    · cases u; exact False.elim (away rfl)
    · exact hit _ (port0 σ i)
    · exact hit _ (port4 σ i)
    · exact hit _ (port5 σ i)
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  rcases H with Z | ⟨i,subset⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at Z
    rcases Z with ea|eb
    · subst a; exact star b ne.symm
    · subst b; simpa [Finset.pair_comm] using star a ne
  · have ha := subset (Finset.mem_insert_self a {b})
    have hb := subset (show b∈({a,b}:Finset (Fin v)) by simp)
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    · exact False.elim (ne rfl)
    · exact hit _ (port1 σ i)
    · exact hit _ (port2 σ i)
    · simpa only [Finset.pair_comm (σ (u0 i)) (σ (u1 i))] using hit _ (port1 σ i)
    · exact False.elim (ne rfl)
    · exact hit _ (port3 σ i)
    · simpa only [Finset.pair_comm (σ (u0 i)) (σ (u2 i))] using hit _ (port2 σ i)
    · simpa only [Finset.pair_comm (σ (u1 i)) (σ (u2 i))] using hit _ (port3 σ i)
    · exact False.elim (ne rfl)
theorem groupOutput {k v j:ℕ} (σ:VLabel k 0 ≃ Fin v) {F:Finset (Finset (Fin v))}
    (ambient : F⊆Finset.univ.image (portEdge σ)) (many:2≤k) (odd:j%2=1) (works:Regular F j) :
    k≤j ∧ ∀i, (∃x∈tri σ i, ({σ hub,x}:Finset (Fin v))∈F) ∧
      ∀x∈tri σ i, ∀y∈tri σ i,x≠y → ({x,y}:Finset (Fin v))∈F := by
  obtain ⟨fee,hs⟩:=forced σ F ambient many odd works
  refine ⟨fee,fun i=>?_⟩
  obtain ⟨ab,ac,bc,lit⟩:=hs i
  simp only [port0,port1,port2,port3,port4,port5] at ab ac bc lit
  constructor
  · rcases lit with a|b|c
    · exact ⟨_,by simp [tri],a⟩
    · exact ⟨_,by simp [tri],b⟩
    · exact ⟨_,by simp [tri],c⟩
  · intro x hx y hy ne
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact False.elim (ne rfl) | assumption | rw [Finset.pair_comm]; assumption

theorem subRegular {v j : ℕ} {A B:Finset (Finset (Fin v))} (sub : A⊆B) (h:Regular A j) : Regular B j := by
  classical
  obtain ⟨m,hm⟩:=h
  refine ⟨fun e=>if e∈A then m e else 0,fun u=>?_⟩
  rw [←hm u]; unfold degM
  rw [←Finset.sum_subset sub (f:=fun e=>if u∈e then (if e∈A then m e else 0) else 0) (fun e _ h=>by simp [h])]
  apply Finset.sum_congr rfl; intro e he; simp [he]

theorem fromGroup {v k:ℕ} (σ:VLabel k 0 ≃ Fin v) {F:Finset (Finset (Fin v))}
    (base : ∀i,({σ hub,σ (u0 i)} : Finset (Fin v))∈F)
    (inner : ∀i,∀x∈tri σ i,∀y∈tri σ i,x≠y→ ({x,y}:Finset (Fin v))∈F) :
    Finset.univ.image (edgeSet σ) ⊆ F := by
  intro e he; obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp he
  change portEdge σ (Sum.inl a)∈F
  rcases a with (i|i|i|i|i)
  · rw [port0]; exact base i
  · rw [port1]; exact inner i _ (by simp [tri]) _ (by simp [tri]) (by simp [u0,u1,u2])
  · rw [port2]; exact inner i _ (by simp [tri]) _ (by simp [tri]) (by simp [u0,u1,u2])
  · rw [port3]; exact inner i _ (by simp [tri]) _ (by simp [tri]) (by simp [u0,u1,u2])
  · exact Fin.elim0 i
end PEqualNP.Outside.L_meta_60340
namespace PEqualNP.Outside.L_meta_60340
def classified {v : ℕ} (F:Finset (Finset (Fin v))) (h:ℕ) :=
  ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
    (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
    (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
    ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s

theorem classify {v h:ℕ} (F:Finset (Finset (Fin v))) (hF:∀e∈F,e.card=2)
    (even:v%2=0) (hh:h%2=1) (eq:v=3*h+7) :
    ((∃j,j%2=1 ∧ Regular F j) ∧ ¬Regular F h) ↔ classified F h := by
  classical
  let k:=h+2
  have order : v=1+3*k := by dsimp [k]; omega
  have many : 2≤k := by dsimp [k]; omega
  have oddK : k%2=1 := by dsimp [k]; omega
  constructor
  · rintro ⟨⟨j,hj,fit⟩,miss⟩
    obtain ⟨S,cs,iso,os,triples⟩ := (sharpNecessary hF even hj hh fit miss).2 eq
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp cs
    let T := compsS v F {z}
    have count : T.card=k := by
      have all : T.filter (fun s=>3≤s.card ∧ s.card%2=1)=T :=
        Finset.filter_true_of_mem (fun s hs=>by rw [triples s hs];decide)
      change (T.filter (fun s=>3≤s.card ∧ s.card%2=1)).card=k at os
      rw [all] at os; exact os
    have uniq (x:Fin v) (hx:x≠z) : ∃!s,s∈T ∧ x∈s := by
      have h : x∉({z}:Finset (Fin v)) := by simpa
      exact ⟨clsS v F {z} x,⟨clsS_mem h,self_mem_clsS h⟩,fun y hy=>eq_clsS hy.1 hy.2⟩
    have inside (e) (he:e∈F) : z∈e ∨ ∃s∈T,e⊆s := by
      by_cases hz : z∈e
      · exact Or.inl hz
      · right
        obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp (hF _ he)
        have away : a∉({z}:Finset (Fin v)) ∧ b∉({z}:Finset (Fin v)) := by
          simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
          simpa [ne_comm] using hz
        let t:=clsS v F {z} a
        have bmem : b∈t := mem_clsS.mpr ⟨away.2,Relation.ReflTransGen.single ⟨away.1,away.2,ab,_,he,by simp,by simp⟩⟩
        refine ⟨t,clsS_mem away.1,?_⟩; intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact self_mem_clsS away.1
        · simpa only [Finset.mem_singleton.mp hx] using bmem
    obtain ⟨σ,idx,sz,st,_⟩ := labelPartition order z T count
      (fun x hx =>by obtain ⟨s,pq,_⟩:=uniq x hx;exact ⟨s,pq⟩) triples (fun _=>True)
      (fun s hs=>by obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<s.card by rw [triples s hs];decide);exact ⟨a,ha,trivial⟩)
    have within (e) (he:e∈F) : σ hub∈e ∨ ∃i,e⊆tri σ i := by
      rw [sz]
      rcases inside e he with hz|⟨s,hs,sub⟩
      · exact Or.inl hz
      · obtain ⟨i,ei⟩:=idx.surjective ⟨s,hs⟩
        exact Or.inr ⟨i,by rw [st i,ei];exact sub⟩
    have flags := (groupOutput σ (closePorts σ hF within) many hj fit).2
    refine ⟨z,T,count,uniq,?_,inside⟩
    intro s hs
    obtain ⟨i,ei⟩ := idx.surjective ⟨s,hs⟩
    have et : tri σ i=s := (st i).trans (congrArg Subtype.val ei)
    have f := flags i; rw [sz,et] at f
    exact ⟨triples s hs,fun hz=>(mem_comps_alive hs hz) (by simp),f⟩
  · rintro ⟨z,T,count,uniq,good,inside⟩
    obtain ⟨σ,idx,sz,st,starts⟩:=labelPartition order z T count
      (fun x hx =>by obtain ⟨s,pq,_⟩:=uniq x hx;exact ⟨s,pq⟩)
      (fun s hs=>(good s hs).1) (fun x=>({z,x}:Finset (Fin v))∈F) (fun s hs=>(good s hs).2.2.1)
    have inside' (e) (he:e∈F) : σ hub∈e ∨ ∃i,e⊆tri σ i := by
      rw [sz];rcases inside e he with hz|⟨s,hs,sub⟩
      · exact Or.inl hz
      · obtain ⟨i,ei⟩:=idx.surjective ⟨s,hs⟩
        exact Or.inr ⟨i,by rw [st i,ei];exact sub⟩
    have ambient:=closePorts σ hF inside'
    have base:=fromGroup σ (fun i=>by rw [sz];exact starts i)
      (fun i=>by rw [st];exact (good _ (idx i).property).2.2.2)
    have attains : Regular (Finset.univ.image (edgeSet σ)) k :=
      (realizable σ k).mpr ((labelSpectrum (by omega) oddK).mpr (Or.inr le_rfl))
    refine ⟨⟨k,oddK,subRegular base attains⟩,fun sat=>?_⟩
    have fee := (groupOutput σ ambient many hh sat).1
    dsimp [k] at fee;omega
end PEqualNP.Outside.L_meta_60340

theorem PEqualNP.Outside.L_meta_60340 : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ (v : Nat) (b : Fin n), 0 < v →
    let P := 2^(n-1)
    v < P →
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun i : Fin P => (row i).val
      let hi := fun i : Fin P => insert b (lo i)
      let block := fun s : Finset (Fin P) => s.image lo ∪ (Finset.univ \ s).image hi
      let real := fun e : Finset (Fin v) =>
        Finset.univ.filter (fun i : Fin P => ∃ u ∈ e, u.val = i.val)
      let guard := Finset.univ.filter (fun i : Fin P => v ≤ i.val)
      let types := fun F : Finset (Finset (Fin v)) => F.image real ∪ {Finset.univ, guard}
      let works := fun (F : Finset (Finset (Fin v))) (K D : Nat) =>
        ∃ a : Finset (Fin P) → Nat, (types F).sum a = K ∧
          valid D (fun x => (types F).sum (fun s => if x ∈ block s then a s else 0))
      let full := fun (F : Finset (Finset (Fin v))) (h : Nat) => works F (v*h) (v/2*h*P)
      v % 2 = 0 → ∀ h : Nat, h % 2 = 1 →
        ((∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
           (∃ j : Nat, j % 2 = 1 ∧ full F j) → full F h) ↔ v < 3*h+7) ∧
        (3*h+7 ≤ v → ∃ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) ∧
          ∀ j : Nat, full F j ↔ j % 2 = 0 ∨ h+2 ≤ j) ∧
        (v = 3*h+7 → ∀ F : Finset (Finset (Fin v)), (∀ e ∈ F, e.card = 2) →
          ((∃ j : Nat, j % 2 = 1 ∧ full F j) ∧ ¬ full F h) ↔
            ∃ (z : Fin v) (T : Finset (Finset (Fin v))), T.card = h+2 ∧
              (∀ x : Fin v, x ≠ z → ∃! s, s ∈ T ∧ x ∈ s) ∧
              (∀ s ∈ T, s.card = 3 ∧ z ∉ s ∧ (∃ x ∈ s, ({z,x} : Finset (Fin v)) ∈ F) ∧
                ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x,y} : Finset (Fin v)) ∈ F) ∧
              ∀ e ∈ F, z ∈ e ∨ ∃ s ∈ T, e ⊆ s)) := fun n v b hv hvP row even h hh => by
  obtain ⟨low,existsF⟩ := PEqualNP.Outside.L_meta_60340.firstTwo n v b hv hvP row even h hh
  refine ⟨low,existsF,?_⟩
  intro eq F hF
  let reg (d : ℕ) := PEqualNP.Outside.L_meta_60340.catalogueRegular n v b hv hvP row F hF even d
  apply Iff.trans _ (PEqualNP.Outside.L_meta_60340.classify F hF even hh eq)
  constructor
  · rintro ⟨⟨j,hj,feas⟩,miss⟩;exact ⟨⟨j,hj,(reg j).mp feas⟩,fun r=>miss ((reg _).mpr r)⟩
  · rintro ⟨⟨j,hj,r⟩,miss⟩;exact ⟨⟨j,hj,(reg j).mpr r⟩,fun f=>miss ((reg _).mp f)⟩

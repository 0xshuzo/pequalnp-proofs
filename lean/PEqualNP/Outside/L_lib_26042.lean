import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_26042_aux

open Finset

/-- Easy direction: removing a set `D` of at most `k` clauses that leaves no deficient set
gives deficiency at most `k`. -/
theorem easy_dir (m k : ℕ) (V : ℕ → Finset ℕ) (D : Finset ℕ) (hDk : D.card ≤ k)
    (hD : ∀ X : Finset ℕ, X ⊆ Finset.range m \ D → X.card ≤ (X.biUnion V).card)
    (X : Finset ℕ) (hX : X ⊆ Finset.range m) : X.card ≤ (X.biUnion V).card + k := by
  have h1 : X \ D ⊆ Finset.range m \ D := Finset.sdiff_subset_sdiff hX (Finset.Subset.refl D)
  have h2 := hD _ h1
  have h3 : ((X \ D).biUnion V).card ≤ (X.biUnion V).card :=
    Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)
  have h4 : X.card ≤ (X \ D).card + D.card := Finset.card_le_card_sdiff_add_card
  omega

/-- Hard direction, via Hall's theorem with `k` dummy variables joined to every clause. -/
theorem hard_dir (m k : ℕ) (V : ℕ → Finset ℕ)
    (H : ∀ X : Finset ℕ, X ⊆ Finset.range m → X.card ≤ (X.biUnion V).card + k) :
    ∃ D : Finset ℕ, D ⊆ Finset.range m ∧ D.card ≤ k ∧
      ∀ X : Finset ℕ, X ⊆ Finset.range m \ D → X.card ≤ (X.biUnion V).card := by
  classical
  let t : {c // c ∈ Finset.range m} → Finset (ℕ ⊕ Fin k) :=
    fun c => (V c.1).disjSum (Finset.univ : Finset (Fin k))
  have hall : ∀ s : Finset {c // c ∈ Finset.range m}, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    · let X : Finset ℕ := s.map (Function.Embedding.subtype _)
      have hX : X ⊆ Finset.range m := by
        intro x hx
        simp only [X, Finset.mem_map, Function.Embedding.coe_subtype] at hx
        obtain ⟨a, _, rfl⟩ := hx
        exact a.2
      have hc : X.card = s.card := Finset.card_map _
      have hsub : (X.biUnion V).disjSum (Finset.univ : Finset (Fin k)) ⊆ s.biUnion t := by
        intro x hx
        rcases x with v | j
        · rw [Finset.inl_mem_disjSum, Finset.mem_biUnion] at hx
          rw [Finset.mem_biUnion]
          obtain ⟨c, hc, hv⟩ := hx
          simp only [X, Finset.mem_map, Function.Embedding.coe_subtype] at hc
          obtain ⟨a, ha, rfl⟩ := hc
          exact ⟨a, ha, by simp only [t]; exact Finset.inl_mem_disjSum.2 hv⟩
        · obtain ⟨a, ha⟩ := hs
          rw [Finset.mem_biUnion]
          exact ⟨a, ha, by simp only [t]; exact Finset.inr_mem_disjSum.2 (Finset.mem_univ _)⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at h1
      have h2 := H X hX
      omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let S : Finset {c // c ∈ Finset.range m} :=
    (Finset.range m).attach.filter (fun c => (f c).isRight)
  let D : Finset ℕ := S.image Subtype.val
  have hDsub : D ⊆ Finset.range m := by
    intro x hx
    simp only [D, Finset.mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact a.2
  have hSk : S.card ≤ k := by
    have hmaps : Set.MapsTo f (S : Set {c // c ∈ Finset.range m})
        (↑((Finset.univ : Finset (Fin k)).map (Function.Embedding.inr : Fin k ↪ ℕ ⊕ Fin k)) :
          Set (ℕ ⊕ Fin k)) := by
      intro c hc
      have hc' : (f c).isRight = true := by
        rw [Finset.mem_coe, Finset.mem_filter] at hc
        exact hc.2
      rcases hfc : f c with v | j
      · rw [hfc] at hc'
        exact absurd hc' (by simp)
      · rw [Finset.mem_coe, Finset.mem_map]
        exact ⟨j, Finset.mem_univ _, rfl⟩
    have := Finset.card_le_card_of_injOn f hmaps hfinj.injOn
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have key : ∀ c (h : c ∈ Finset.range m), c ∉ D → ∃ v, f ⟨c, h⟩ = Sum.inl v ∧ v ∈ V c := by
    intro c h hcD
    rcases hfc : f ⟨c, h⟩ with v | j
    · refine ⟨v, rfl, ?_⟩
      have := hft ⟨c, h⟩
      rw [hfc] at this
      exact Finset.inl_mem_disjSum.1 this
    · exfalso
      apply hcD
      refine Finset.mem_image.2 ⟨⟨c, h⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_attach _ _, by rw [hfc]; rfl⟩
  refine ⟨D, hDsub, (Finset.card_image_le).trans hSk, ?_⟩
  intro X hX
  let g : ℕ → ℕ := fun c =>
    if h : c ∈ Finset.range m then Sum.elim id (fun _ => 0) (f ⟨c, h⟩) else 0
  have hg : ∀ c (h : c ∈ Finset.range m) (v : ℕ), f ⟨c, h⟩ = Sum.inl v → g c = v := by
    intro c h v hv
    show (if h : c ∈ Finset.range m then Sum.elim id (fun _ => 0) (f ⟨c, h⟩) else 0) = v
    split
    · rename_i h'
      rw [show f ⟨c, h'⟩ = Sum.inl v from hv]
      rfl
    · contradiction
  apply Finset.card_le_card_of_injOn g
  · intro c hc
    have hc' := hX hc
    rw [Finset.mem_sdiff] at hc'
    obtain ⟨v, hv, hvV⟩ := key c hc'.1 hc'.2
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨c, hc, by rw [hg c hc'.1 v hv]; exact hvV⟩
  · intro c1 hc1 c2 hc2 heq
    have h1 := hX hc1
    have h2 := hX hc2
    rw [Finset.mem_sdiff] at h1 h2
    obtain ⟨v1, hv1, _⟩ := key c1 h1.1 h1.2
    obtain ⟨v2, hv2, _⟩ := key c2 h2.1 h2.2
    have e1 := hg c1 h1.1 v1 hv1
    have e2 := hg c2 h2.1 v2 hv2
    have : f ⟨c1, h1.1⟩ = f ⟨c2, h2.1⟩ := by rw [hv1, hv2, ← e1, ← e2, heq]
    exact congrArg Subtype.val (hfinj this)

end PEqualNP.Outside.L_lib_26042_aux

theorem PEqualNP.Outside.L_lib_26042 : ∀ (Cl : List (List ℕ)) (k : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  ((∀ X : Finset ℕ, X ⊆ Finset.range m → X.card ≤ (vars X).card + k) ↔
   (∃ D : Finset ℕ, D ⊆ Finset.range m ∧ D.card ≤ k ∧
      ∀ X : Finset ℕ, X ⊆ Finset.range m \ D → X.card ≤ (vars X).card)) := by
  intro Cl k m len lit vars
  constructor
  · intro H
    exact PEqualNP.Outside.L_lib_26042_aux.hard_dir m k
      (fun c => (Finset.range (len c)).image (fun p => lit c p / 2)) H
  · rintro ⟨D, _, hDk, hD⟩ X hX
    exact PEqualNP.Outside.L_lib_26042_aux.easy_dir m k
      (fun c => (Finset.range (len c)).image (fun p => lit c p / 2)) D hDk hD X hX

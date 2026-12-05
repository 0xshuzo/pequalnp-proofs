import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_399 : (
  ∀ (v k s : ℕ) (π : Equiv.Perm (Fin v)) (o : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v)))),
    let forcedEdges : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
      fun B0 => (Finset.univ : Finset (Fin 3)).biUnion fun i => (B0 i).powersetCard 2;
    let background : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
      fun B0 => (Finset.univ : Finset (Fin v)).powersetCard 2 \ forcedEdges B0;
    let IsBlockTriple : (Fin 3 → Finset (Fin v)) → Prop :=
      fun B0 => (∀ i, (B0 i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (B0 i) (B0 j);
    let IsOrderedMatching : Finset (Fin v) → (Fin 4 → Finset (Fin v)) → Prop :=
      fun S0 m0 => (∀ j, m0 j ∈ S0.powersetCard 2) ∧ ∀ j j', j ≠ j' → Disjoint (m0 j) (m0 j');
    let IsValid : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop :=
      fun w => IsBlockTriple w.1 ∧ (∀ i, IsOrderedMatching (w.1 i) (w.2.2.1 i)) ∧
        w.2.2.2 ⊆ background w.1 ∧ w.2.2.2.card = s;
    IsValid o →
    IsValid ((fun i => (o.1 i).map π.toEmbedding), o.2.1,
      (fun i j => (o.2.2.1 i j).map π.toEmbedding), o.2.2.2.image (fun e => e.map π.toEmbedding))
  ) := by
  intro v k s π o
  dsimp only
  rintro ⟨⟨hc, hd⟩, hm, hsub, hcard⟩
  refine ⟨⟨fun i => by simp [hc i], fun i j hij => (Finset.disjoint_map _).mpr (hd i j hij)⟩,
    fun i => ⟨fun j => ?_, fun j j' hjj => (Finset.disjoint_map _).mpr ((hm i).2 j j' hjj)⟩, ?_, ?_⟩
  · have h1 := (hm i).1 j
    rw [Finset.mem_powersetCard] at h1 ⊢
    exact ⟨Finset.map_subset_map.mpr h1.1, by simp [h1.2]⟩
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
    have h0 := hsub he0
    simp only [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion,
      Finset.mem_univ, not_exists, not_and] at h0 ⊢
    refine ⟨by simp [h0.1], fun i hi _ => h0.2 i (Finset.map_subset_map.mp hi) h0.1⟩
  · rw [Finset.card_image_of_injective _ (Finset.map_injective π.toEmbedding), hcard]

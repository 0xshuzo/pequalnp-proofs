import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_400_aux

variable {v : ℕ}

abbrev Ω (v : ℕ) := (Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) ×
  Finset (Finset (Fin v))

def F (σ : Equiv.Perm (Fin v)) (w : Ω v) : Ω v :=
  (fun i => (w.1 i).image σ, w.2.1, fun i j => (w.2.2.1 i j).image σ,
    w.2.2.2.image (fun e => e.image σ))

theorem img_img (σ : Equiv.Perm (Fin v)) (s : Finset (Fin v)) : (s.image σ).image σ.symm = s := by
  rw [Finset.image_image, Equiv.symm_comp_self, Finset.image_id]

theorem img_img' (σ : Equiv.Perm (Fin v)) (s : Finset (Fin v)) : (s.image σ.symm).image σ = s := by
  rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]

theorem img_img2 (σ : Equiv.Perm (Fin v)) (X : Finset (Finset (Fin v))) :
    (X.image (fun e => e.image σ)).image (fun e => e.image σ.symm) = X := by
  rw [Finset.image_image]
  have : ((fun e : Finset (Fin v) => e.image σ.symm) ∘ fun e => e.image σ) = id := by
    funext e; simp only [Function.comp_apply, img_img, id_eq]
  rw [this, Finset.image_id]

theorem F_inv (σ : Equiv.Perm (Fin v)) (w : Ω v) : F σ.symm (F σ w) = w := by
  obtain ⟨B, p, m, X⟩ := w
  simp only [F, img_img, img_img2]

theorem F_inv' (σ : Equiv.Perm (Fin v)) (w : Ω v) : F σ (F σ.symm w) = w := by
  have := F_inv σ.symm w
  rwa [Equiv.symm_symm] at this

theorem sub_iff (σ : Equiv.Perm (Fin v)) (s t : Finset (Fin v)) : s.image σ ⊆ t.image σ ↔ s ⊆ t :=
  Finset.image_subset_image_iff σ.injective

theorem card_img (σ : Equiv.Perm (Fin v)) (s : Finset (Fin v)) : (s.image σ).card = s.card :=
  Finset.card_image_of_injective _ σ.injective

theorem pc_iff (σ : Equiv.Perm (Fin v)) (e B : Finset (Fin v)) :
    e.image σ ∈ (B.image σ).powersetCard 2 ↔ e ∈ B.powersetCard 2 := by
  simp only [Finset.mem_powersetCard, sub_iff, card_img]

theorem pcu_iff (σ : Equiv.Perm (Fin v)) (e : Finset (Fin v)) :
    e.image σ ∈ (Finset.univ : Finset (Fin v)).powersetCard 2 ↔
      e ∈ (Finset.univ : Finset (Fin v)).powersetCard 2 := by
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, card_img]

theorem valid_F (σ : Equiv.Perm (Fin v)) (k s : ℕ) (B : Fin 3 → Finset (Fin v))
    (m : Fin 3 → Fin 4 → Finset (Fin v)) (X : Finset (Finset (Fin v)))
    (hB : (∀ i, (B i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hm : ∀ i, (∀ j, m i j ∈ (B i).powersetCard 2) ∧ ∀ j j', j ≠ j' → Disjoint (m i j) (m i j'))
    (hX : X ⊆ (Finset.univ : Finset (Fin v)).powersetCard 2 \
      (Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2)
    (hs : X.card = s) :
    ((∀ i, ((B i).image σ).card = k) ∧ ∀ i j, i ≠ j → Disjoint ((B i).image σ) ((B j).image σ)) ∧
    (∀ i, (∀ j, (m i j).image σ ∈ ((B i).image σ).powersetCard 2) ∧
      ∀ j j', j ≠ j' → Disjoint ((m i j).image σ) ((m i j').image σ)) ∧
    X.image (fun e => e.image σ) ⊆ (Finset.univ : Finset (Fin v)).powersetCard 2 \
      ((Finset.univ : Finset (Fin 3)).biUnion fun i => ((B i).image σ).powersetCard 2) ∧
    (X.image (fun e => e.image σ)).card = s := by
  refine ⟨⟨fun i => (card_img σ _).trans (hB.1 i), fun i j hij =>
    (Finset.disjoint_image σ.injective).mpr (hB.2 i j hij)⟩,
    fun i => ⟨fun j => (pc_iff σ _ _).mpr ((hm i).1 j), fun j j' hjj =>
      (Finset.disjoint_image σ.injective).mpr ((hm i).2 j j' hjj)⟩, ?_, ?_⟩
  · intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    have he' := hX he
    rw [Finset.mem_sdiff] at he' ⊢
    refine ⟨(pcu_iff σ e).mpr he'.1, fun hmem => he'.2 ?_⟩
    rw [Finset.mem_biUnion] at hmem ⊢
    obtain ⟨i, hi, hie⟩ := hmem
    exact ⟨i, hi, (pc_iff σ e (B i)).mp hie⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg (fun x => x.image σ.symm) h
      simpa only [img_img] using this)]
    exact hs

theorem pred_iff (σ : Equiv.Perm (Fin v)) (S : Finset (Fin v)) (B : Fin 3 → Finset (Fin v)) :
    S.image σ ⊆ (Finset.univ : Finset (Fin 3)).biUnion (fun i => (B i).image σ) ↔
      S ⊆ (Finset.univ : Finset (Fin 3)).biUnion B := by
  rw [← Finset.biUnion_image, sub_iff]

end PEqualNP.Outside.L_clb_400_aux

theorem PEqualNP.Outside.L_clb_400 :
    ∀ (v k s : ℕ) (π : Equiv.Perm (Fin v)) (S : Finset (Fin v)),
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
      let outcomes : Finset ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) :=
        @Finset.filter _ IsValid (fun w => Classical.propDecidable (IsValid w)) Finset.univ;
      let outcomeProb : (((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop) → ℚ :=
        fun P => ((@Finset.filter _ P (fun w => Classical.propDecidable (P w)) outcomes).card : ℚ) /
          (outcomes.card : ℚ);
      outcomeProb (fun o => S ⊆ (Finset.univ : Finset (Fin 3)).biUnion o.1) =
        outcomeProb (fun o => S.map π.toEmbedding ⊆ (Finset.univ : Finset (Fin 3)).biUnion o.1) := by
  intro v k s π S forcedEdges background IsBlockTriple IsOrderedMatching IsValid outcomes outcomeProb
  have hc : (@Finset.filter _ (fun o => S ⊆ (Finset.univ : Finset (Fin 3)).biUnion o.1)
        (fun w => Classical.propDecidable _) outcomes).card =
      (@Finset.filter _ (fun o => S.map π.toEmbedding ⊆ (Finset.univ : Finset (Fin 3)).biUnion o.1)
        (fun w => Classical.propDecidable _) outcomes).card := by
    apply Finset.card_nbij' (PEqualNP.Outside.L_clb_400_aux.F π)
      (PEqualNP.Outside.L_clb_400_aux.F π.symm)
    · intro w hw
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, outcomes, IsValid, IsBlockTriple,
        IsOrderedMatching, background, forcedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨⟨hB, hm, hX, hs⟩, hP⟩ := hw
      refine ⟨PEqualNP.Outside.L_clb_400_aux.valid_F π k s _ _ _ hB hm hX hs, ?_⟩
      simp only [PEqualNP.Outside.L_clb_400_aux.F, Finset.map_eq_image, Equiv.coe_toEmbedding]
      exact (PEqualNP.Outside.L_clb_400_aux.pred_iff π S w.1).mpr hP
    · intro w hw
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, outcomes, IsValid, IsBlockTriple,
        IsOrderedMatching, background, forcedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨⟨hB, hm, hX, hs⟩, hP⟩ := hw
      refine ⟨PEqualNP.Outside.L_clb_400_aux.valid_F π.symm k s _ _ _ hB hm hX hs, ?_⟩
      rw [← PEqualNP.Outside.L_clb_400_aux.pred_iff π S]
      simp only [PEqualNP.Outside.L_clb_400_aux.F, PEqualNP.Outside.L_clb_400_aux.img_img']
      simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hP
    · intro w _
      exact PEqualNP.Outside.L_clb_400_aux.F_inv π w
    · intro w _
      exact PEqualNP.Outside.L_clb_400_aux.F_inv' π w
  simp only [outcomeProb]
  rw [hc]

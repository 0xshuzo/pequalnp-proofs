import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_404 : (
  ∀ (v k s : ℕ) (B : Fin 3 → Finset (Fin v)) (σ : Equiv.Perm (Fin 3))
    (m : Fin 3 → Fin 4 → Finset (Fin v)) (R : Finset (Finset (Fin v)) → Prop),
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
    IsBlockTriple B → (∀ i, IsOrderedMatching (B i) (m i)) →
    (@Finset.filter _ (fun o => o.1 = B ∧ o.2.1 = σ ∧ o.2.2.1 = m ∧ R o.2.2.2)
      (fun o => Classical.propDecidable (o.1 = B ∧ o.2.1 = σ ∧ o.2.2.1 = m ∧ R o.2.2.2)) outcomes).card =
      (@Finset.filter _ R (fun Y => Classical.propDecidable (R Y)) ((background B).powersetCard s)).card
  ) := by
  intro v k s B σ m R forcedEdges background IsBlockTriple IsOrderedMatching IsValid outcomes hB hm
  apply Finset.card_bij (fun o _ => o.2.2.2)
  · intro o ho
    simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨⟨_, _, hsub, hcard⟩, h1, _, _, hR⟩ := ho
    subst h1
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨hsub, hcard⟩, hR⟩
  · intro o₁ h₁ o₂ h₂ he
    simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨a1, b1, c1, d1⟩ := o₁
    obtain ⟨a2, b2, c2, d2⟩ := o₂
    simp only at h₁ h₂ he
    obtain ⟨_, rfl, rfl, rfl, _⟩ := h₁
    obtain ⟨_, rfl, rfl, rfl, _⟩ := h₂
    subst he
    rfl
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hY
    obtain ⟨⟨hsub, hcard⟩, hR⟩ := hY
    refine ⟨(B, σ, m, Y), ?_, rfl⟩
    simp only [outcomes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hB, hm, hsub, hcard⟩, hR⟩

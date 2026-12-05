import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_401 : (
  ∀ (v k s j : ℕ) (o : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v)))),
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
    o ∈ outcomes →
    (((Finset.univ : Finset (Fin v)).powersetCard j).filter (fun S => S ⊆ (Finset.univ : Finset (Fin 3)).biUnion o.1)).card =
      (3 * k).choose j
  ) := by
  intro v k s j o forcedEdges background IsBlockTriple IsOrderedMatching IsValid outcomes ho
  have hv : IsValid o := by
    have := ho
    simp only [outcomes, Finset.mem_filter] at this
    exact this.2
  obtain ⟨⟨hcard, hdisj⟩, -, -, -⟩ := hv
  have hfilt : ((Finset.univ : Finset (Fin v)).powersetCard j).filter
      (fun S => S ⊆ (Finset.univ : Finset (Fin 3)).biUnion o.1) =
      ((Finset.univ : Finset (Fin 3)).biUnion o.1).powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hfilt, Finset.card_powersetCard]
  congr 1
  rw [Finset.card_biUnion]
  · simp [hcard]
  · intro a _ b _ hab
    exact hdisj a b hab

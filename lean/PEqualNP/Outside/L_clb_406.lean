import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_406

theorem unionBound {α ι : Type} (S : Finset α) (I : Finset ι)
    (P : α → Prop) (Q : ι → α → Prop) (h : ∀ o ∈ S, P o → ∃ i ∈ I, Q i o) :
    ((@Finset.filter _ P (fun w => Classical.propDecidable (P w)) S).card : ℚ) / (S.card : ℚ) ≤
      ∑ i ∈ I, ((@Finset.filter _ (Q i) (fun w => Classical.propDecidable (Q i w)) S).card : ℚ) / (S.card : ℚ) := by
  classical
  have hsub : (@Finset.filter _ P (fun w => Classical.propDecidable (P w)) S) ⊆
      I.biUnion (fun i => @Finset.filter _ (Q i) (fun w => Classical.propDecidable (Q i w)) S) := by
    intro o ho
    rw [Finset.mem_filter] at ho
    obtain ⟨i, hi, hq⟩ := h o ho.1 ho.2
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨ho.1, hq⟩⟩
  have hle : (@Finset.filter _ P (fun w => Classical.propDecidable (P w)) S).card ≤
      ∑ i ∈ I, (@Finset.filter _ (Q i) (fun w => Classical.propDecidable (Q i w)) S).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hle

end PEqualNP.Outside.L_clb_406

theorem PEqualNP.Outside.L_clb_406 : (
  ∀ (v k s : ℕ) {ι : Type} (I : Finset ι) (P : ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop)
    (Q : ι → ((Fin 3 → Finset (Fin v)) × Equiv.Perm (Fin 3) × (Fin 3 → Fin 4 → Finset (Fin v)) × Finset (Finset (Fin v))) → Prop),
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
    (∀ o ∈ outcomes, P o → ∃ i ∈ I, Q i o) →
    outcomeProb P ≤ ∑ i ∈ I, outcomeProb (Q i)
  ) := by
  intro v k s ι I P Q
  intro forcedEdges background IsBlockTriple IsOrderedMatching IsValid outcomes outcomeProb h
  exact PEqualNP.Outside.L_clb_406.unionBound outcomes I P Q h

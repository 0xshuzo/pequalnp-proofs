import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_403 : (∀ (v k : ℕ) (B : Fin 3 → Finset (Fin v)),
  let forcedEdges : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
    fun B0 => (Finset.univ : Finset (Fin 3)).biUnion fun i => (B0 i).powersetCard 2;
  let background : (Fin 3 → Finset (Fin v)) → Finset (Finset (Fin v)) :=
    fun B0 => (Finset.univ : Finset (Fin v)).powersetCard 2 \ forcedEdges B0;
  let IsBlockTriple : (Fin 3 → Finset (Fin v)) → Prop :=
    fun B0 => (∀ i, (B0 i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (B0 i) (B0 j);
  let backgroundSize : ℕ := v.choose 2 - 3 * k.choose 2;
  IsBlockTriple B → (background B).card = backgroundSize) := by
  intro v k B
  show ((∀ i, (B i).card = k) ∧ ∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    (((Finset.univ : Finset (Fin v)).powersetCard 2 \
      ((Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2)).card
      = v.choose 2 - 3 * k.choose 2)
  intro h
  obtain ⟨hcard, hdisj⟩ := h
  have hall : ((Finset.univ : Finset (Fin v)).powersetCard 2).card = v.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpd : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      i ≠ j → Disjoint ((B i).powersetCard 2) ((B j).powersetCard 2) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro s hs hsj
    rw [Finset.mem_powersetCard] at hs hsj
    obtain ⟨hsi, hsc⟩ := hs
    obtain ⟨hsj2, _⟩ := hsj
    have hne : s.Nonempty := by
      rw [← Finset.card_pos, hsc]; norm_num
    obtain ⟨x, hx⟩ := hne
    exact (Finset.disjoint_left.mp (hdisj i j hij)) (hsi hx) (hsj2 hx)
  have hforced : ((Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2).card
      = 3 * k.choose 2 := by
    rw [Finset.card_biUnion hpd]
    have : ∀ i : Fin 3, ((B i).powersetCard 2).card = k.choose 2 := by
      intro i
      rw [Finset.card_powersetCard, hcard i]
    simp [this]
  have hsub : ((Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2)
      ⊆ (Finset.univ : Finset (Fin v)).powersetCard 2 := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨i, _, hi⟩ := hs
    rw [Finset.mem_powersetCard] at hi ⊢
    exact ⟨Finset.subset_univ s, hi.2⟩
  rw [Finset.card_sdiff_of_subset hsub, hall, hforced]

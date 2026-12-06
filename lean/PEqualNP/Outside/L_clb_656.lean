import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_656_aux

private def U : Fin 4 → Finset (Fin 12)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4, 5}
  | ⟨1, _⟩ => {0, 1, 6, 7, 8, 9}
  | ⟨2, _⟩ => {2, 3, 6, 7, 10, 11}
  | ⟨3, _⟩ => {4, 5, 8, 9, 10, 11}

private lemma U_card : ∀ i : Fin 4, (U i).card = 6 := by decide

private lemma U_inter : ∀ i j : Fin 4, i ≠ j → (U i ∩ U j).card ≤ 2 := by decide

private def block (u : Finset (Fin 12)) : Finset (Finset (Fin 12) × Finset (Fin 12)) :=
  (u.image (fun a => u.erase a)) ×ˢ ((Finset.univ \ u).image (fun b => insert b u))

private lemma block_card (u : Finset (Fin 12)) (hu : u.card = 6) :
    (block u).card = 36 := by
  unfold block
  rw [Finset.card_product]
  have h1 : (u.image (fun a => u.erase a)).card = u.card := by
    apply Finset.card_image_of_injOn
    intro a₁ ha₁ a₂ ha₂ heq
    dsimp only at heq
    by_contra hne
    have hm : a₁ ∈ u.erase a₂ := Finset.mem_erase.mpr ⟨hne, ha₁⟩
    rw [← heq] at hm
    exact (Finset.notMem_erase a₁ u) hm
  have h2 : ((Finset.univ \ u).image (fun b => insert b u)).card = (Finset.univ \ u).card := by
    apply Finset.card_image_of_injOn
    intro b₁ hb₁ b₂ hb₂ heq
    dsimp only at heq
    have hb₁_not : b₁ ∉ u := (Finset.mem_sdiff.mp hb₁).2
    have hm : b₁ ∈ insert b₂ u := by
      rw [← heq]
      exact Finset.mem_insert_self b₁ u
    rcases Finset.mem_insert.mp hm with hEq | hIn
    · exact hEq
    · exact (hb₁_not hIn).elim
  have h3 : (Finset.univ \ u).card = 6 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hu]
  rw [h1, h2, hu, h3]

private lemma mem_block_props {u : Finset (Fin 12)} (hu : u.card = 6)
    {p : Finset (Fin 12) × Finset (Fin 12)} (hp : p ∈ block u) :
    p.1.card = 5 ∧ p.2.card = 7 ∧ p.1 ⊆ u ∧ u ⊆ p.2 ∧
      ∃ b : Fin 12, b ∉ u ∧ p.2 = insert b u := by
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  rcases Finset.mem_image.mp h1 with ⟨a, ha, hp1⟩
  rcases Finset.mem_image.mp h2 with ⟨b, hb, hp2⟩
  have hb_not : b ∉ u := (Finset.mem_sdiff.mp hb).2
  rw [← hp1, ← hp2]
  refine ⟨?_, ?_, Finset.erase_subset a u, Finset.subset_insert b u, b, hb_not, rfl⟩
  · rw [Finset.card_erase_of_mem ha, hu]
  · rw [Finset.card_insert_of_notMem hb_not, hu]

def buildS : Finset (Finset (Fin 12) × Finset (Fin 12)) :=
  Finset.univ.biUnion (fun i : Fin 4 => block (U i))

lemma buildS_mem : ∀ p ∈ buildS, p.1.card = 5 ∧ p.2.card = 7 ∧ p.1 ⊆ p.2 := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
  obtain ⟨hc1, hc2, hsub1, hsub2, _⟩ := mem_block_props (U_card i) hpi
  exact ⟨hc1, hc2, Finset.Subset.trans hsub1 hsub2⟩

lemma buildS_no1 : ∀ p ∈ buildS, ∀ q ∈ buildS, (p.1 \ q.2).card ≠ 1 := by
  intro p hp q hq
  rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
  rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
  obtain ⟨hc1, _, hsub1, _, _⟩ := mem_block_props (U_card i) hpi
  obtain ⟨_, _, _, hsub2, b, _, hq2⟩ := mem_block_props (U_card j) hqj
  by_cases hij : i = j
  · subst hij
    have hsub : p.1 ⊆ q.2 := Finset.Subset.trans hsub1 hsub2
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
    omega
  · have hinter_sub : p.1 ∩ q.2 ⊆ insert b (U i ∩ U j) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxp, hxq⟩
      rw [hq2] at hxq
      rcases Finset.mem_insert.mp hxq with hxb | hxv
      · rw [hxb]
        exact Finset.mem_insert_self b _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hsub1 hxp, hxv⟩)
    have hinter_le : (p.1 ∩ q.2).card ≤ 3 := by
      have h1 := Finset.card_le_card hinter_sub
      have h2 := Finset.card_insert_le b (U i ∩ U j)
      have h3 := U_inter i j hij
      omega
    have hsum := Finset.card_sdiff_add_card_inter p.1 q.2
    omega

lemma buildS_card : buildS.card = 144 := by
  unfold buildS
  rw [Finset.card_biUnion]
  · simp_rw [fun i : Fin 4 => block_card (U i) (U_card i)]
    simp
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨hc1, _, hsub1, _, _⟩ := mem_block_props (U_card i) hpi
    obtain ⟨_, _, hsub2, _, _⟩ := mem_block_props (U_card j) hpj
    have hsub : p.1 ⊆ U i ∩ U j := Finset.subset_inter hsub1 hsub2
    have hle := Finset.card_le_card hsub
    have hi := U_inter i j hij
    omega

end PEqualNP.Outside.L_clb_656_aux

theorem PEqualNP.Outside.L_clb_656 : ¬ ((∀ S : Finset (Finset (Fin 10) × Finset (Fin 10)),
  (∀ p ∈ S, p.1.card = 4 ∧ p.2.card = 6 ∧ p.1 ⊆ p.2) → (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) →
  S.card ≤ 50) ∧
(∀ S : Finset (Finset (Fin 11) × Finset (Fin 11)),
  (∀ p ∈ S, p.1.card = 4 ∧ p.2.card = 6 ∧ p.1 ⊆ p.2) → (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) →
  S.card ≤ 72) ∧
(∀ S : Finset (Finset (Fin 12) × Finset (Fin 12)),
  (∀ p ∈ S, p.1.card = 5 ∧ p.2.card = 7 ∧ p.1 ⊆ p.2) → (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) →
  S.card ≤ 124)) := by
  intro h
  rcases h with ⟨_, _, h12⟩
  have hle := h12 (PEqualNP.Outside.L_clb_656_aux.buildS)
    PEqualNP.Outside.L_clb_656_aux.buildS_mem
    PEqualNP.Outside.L_clb_656_aux.buildS_no1
  have hcard := PEqualNP.Outside.L_clb_656_aux.buildS_card
  omega

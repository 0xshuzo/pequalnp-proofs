import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_635_aux

private lemma card_sdiff_eq_one_of_subset {n l : ℕ} {x y : Finset (Fin n)}
    (hxy : x ⊆ y) (hx : x.card = l) (hy : y.card = l + 1) :
    ∃ a : Fin n, y \ x = {a} := by
  have h1 : (y \ x).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxy, hy, hx]; omega
  exact Finset.card_eq_one.mp h1

private lemma edge_in_A1_or_B1 {n l : ℕ} {A B : Finset (Finset (Fin n))}
    (hA : ∀ x ∈ A, x.card = l) (hB : ∀ y ∈ B, y.card = l + 1)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1)
    {x y : Finset (Fin n)} (hxA : x ∈ A) (hyB : y ∈ B) (hxy : x ⊆ y) :
    (B.filter (fun y' => x ⊆ y')).card = 1 ∨ (A.filter (fun x' => x' ⊆ y)).card = 1 := by
  by_contra h
  push Not at h
  have hx_mem : x ∈ A.filter (fun x' => x' ⊆ y) := Finset.mem_filter.mpr ⟨hxA, hxy⟩
  have hy_mem : y ∈ B.filter (fun y' => x ⊆ y') := Finset.mem_filter.mpr ⟨hyB, hxy⟩
  have hAx_gt : 1 < (A.filter (fun x' => x' ⊆ y)).card := by
    have hpos : 0 < (A.filter (fun x' => x' ⊆ y)).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
    omega
  have hBy_gt : 1 < (B.filter (fun y' => x ⊆ y')).card := by
    have hpos : 0 < (B.filter (fun y' => x ⊆ y')).card := Finset.card_pos.mpr ⟨y, hy_mem⟩
    omega
  obtain ⟨x', hx'_mem, hx'_ne⟩ := Finset.exists_mem_ne hAx_gt x
  obtain ⟨y', hy'_mem, hy'_ne⟩ := Finset.exists_mem_ne hBy_gt y
  rcases Finset.mem_filter.mp hx'_mem with ⟨hx'A, hx'y⟩
  rcases Finset.mem_filter.mp hy'_mem with ⟨hy'B, hxy'⟩
  obtain ⟨a, ha⟩ := card_sdiff_eq_one_of_subset hxy (hA x hxA) (hB y hyB)
  have ha_mem : a ∈ y \ x := by rw [ha]; exact Finset.mem_singleton_self a
  have ha_y : a ∈ y := (Finset.mem_sdiff.mp ha_mem).1
  have ha_nx : a ∉ x := (Finset.mem_sdiff.mp ha_mem).2
  have hy_sub_ins : ∀ u ∈ y, u = a ∨ u ∈ x := by
    intro u hu
    by_cases hux : u ∈ x
    · exact Or.inr hux
    · left
      have : u ∈ y \ x := Finset.mem_sdiff.mpr ⟨hu, hux⟩
      rw [ha] at this
      exact Finset.mem_singleton.mp this
  have ha_x' : a ∈ x' := by
    by_contra hna
    have hsub : x' ⊆ x := fun u hu => by
      rcases hy_sub_ins u (hx'y hu) with rfl | hux
      · exact absurd hu hna
      · exact hux
    have heq : x' = x := Finset.eq_of_subset_of_card_le hsub (by rw [hA x' hx'A, hA x hxA])
    exact hx'_ne heq
  have ha_ny' : a ∉ y' := by
    intro hay'
    have hsub : y ⊆ y' := fun u hu => by
      rcases hy_sub_ins u hu with rfl | hux
      · exact hay'
      · exact hxy' hux
    have heq : y = y' := Finset.eq_of_subset_of_card_le hsub (by rw [hB y hyB, hB y' hy'B])
    exact hy'_ne heq.symm
  have hsdiff : x' \ y' = {a} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hux', huny'⟩
      rcases hy_sub_ins u (hx'y hux') with rfl | hux
      · rfl
      · exact absurd (hxy' hux) huny'
    · rintro rfl
      exact ⟨ha_x', ha_ny'⟩
  have hcard1 : (x' \ y').card = 1 := by rw [hsdiff]; simp
  exact hforb x' hx'A y' hy'B hcard1

private lemma ineq_A {n l : ℕ} {A B : Finset (Finset (Fin n))}
    (hA : ∀ x ∈ A, x.card = l) (hB : ∀ y ∈ B, y.card = l + 1)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) :
    let B1 := B.filter (fun y => (A.filter (fun x => x ⊆ y)).card = 1)
    let A1 := A.filter (fun x => (B.filter (fun y => x ⊆ y)).card = 1)
    l * B1.card + A1.card ≤ Nat.choose n l := by
  intro B1 A1
  let S : Finset (Fin n) → Finset (Finset (Fin n)) :=
    fun y => (y.powersetCard l).filter (fun z => z ∉ A)
  have hS_card : ∀ y ∈ B1, (S y).card = l := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyB, hy1⟩
    have hpow : (y.powersetCard l).card = l + 1 := by
      rw [Finset.card_powersetCard, hB y hyB, Nat.choose_succ_self_right]
    have hA_eq : (y.powersetCard l).filter (fun z => z ∈ A) = A.filter (fun x => x ⊆ y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hzy, _⟩, hzA⟩; exact ⟨hzA, hzy⟩
      · rintro ⟨hzA, hzy⟩; exact ⟨⟨hzy, hA z hzA⟩, hzA⟩
    have hdisj : Disjoint ((y.powersetCard l).filter (fun z => z ∈ A)) (S y) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_filter.mp hz2).2 (Finset.mem_filter.mp hz1).2
    have hunion : (y.powersetCard l).filter (fun z => z ∈ A) ∪ S y = y.powersetCard l := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, S]
      by_cases hzA : z ∈ A <;> simp [hzA]
    have hsplit : ((y.powersetCard l).filter (fun z => z ∈ A)).card + (S y).card = (y.powersetCard l).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hA_eq, hy1, hpow] at hsplit
    omega
  have hS_disj : Set.PairwiseDisjoint (B1 : Set (Finset (Fin n))) S := by
    intro y1 hy1 y2 hy2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_filter.mp hy1 with ⟨hy1B, hy1_1⟩
    rcases Finset.mem_filter.mp hy2 with ⟨hy2B, _⟩
    rcases Finset.mem_filter.mp hz1 with ⟨hz1_p, hz_nA⟩
    rcases Finset.mem_filter.mp hz2 with ⟨hz2_p, _⟩
    rcases Finset.mem_powersetCard.mp hz1_p with ⟨hzy1, hzc⟩
    rcases Finset.mem_powersetCard.mp hz2_p with ⟨hzy2, _⟩
    obtain ⟨x1, hx1_mem⟩ := Finset.card_pos.mp (by rw [hy1_1]; omega : 0 < (A.filter (fun x => x ⊆ y1)).card)
    rcases Finset.mem_filter.mp hx1_mem with ⟨hx1A, hx1y1⟩
    have hx1_nez : x1 ≠ z := fun heq => hz_nA (heq ▸ hx1A)
    obtain ⟨c, hc⟩ := card_sdiff_eq_one_of_subset hzy1 hzc (hB y1 hy1B)
    have hc_mem : c ∈ y1 \ z := by rw [hc]; exact Finset.mem_singleton_self c
    have hc_y1 : c ∈ y1 := (Finset.mem_sdiff.mp hc_mem).1
    have hc_nz : c ∉ z := (Finset.mem_sdiff.mp hc_mem).2
    have hy1_sub : ∀ u ∈ y1, u = c ∨ u ∈ z := by
      intro u hu
      by_cases huz : u ∈ z
      · exact Or.inr huz
      · left
        have : u ∈ y1 \ z := Finset.mem_sdiff.mpr ⟨hu, huz⟩
        rw [hc] at this
        exact Finset.mem_singleton.mp this
    have hc_x1 : c ∈ x1 := by
      by_contra hnc
      have hsub : x1 ⊆ z := fun u hu => by
        rcases hy1_sub u (hx1y1 hu) with rfl | huz
        · exact absurd hu hnc
        · exact huz
      exact hx1_nez (Finset.eq_of_subset_of_card_le hsub (by rw [hA x1 hx1A, hzc]))
    have hc_ny2 : c ∉ y2 := by
      intro hcy2
      have hsub : y1 ⊆ y2 := fun u hu => by
        rcases hy1_sub u hu with rfl | huz
        · exact hcy2
        · exact hzy2 huz
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hB y1 hy1B, hB y2 hy2B]))
    have hsdiff : x1 \ y2 = {c} := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hux1, huny2⟩
        rcases hy1_sub u (hx1y1 hux1) with rfl | huz
        · rfl
        · exact absurd (hzy2 huz) huny2
      · rintro rfl
        exact ⟨hc_x1, hc_ny2⟩
    exact hforb x1 hx1A y2 hy2B (by rw [hsdiff]; simp)
  have hbi_card : (B1.biUnion S).card = l * B1.card := by
    rw [Finset.card_biUnion hS_disj]
    have hsum : ∑ y ∈ B1, (S y).card = ∑ _y ∈ B1, l := Finset.sum_congr rfl (fun y hy => hS_card y hy)
    rw [hsum, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hdisj_A1 : Disjoint (B1.biUnion S) A1 := by
    rw [Finset.disjoint_left]
    intro z hzS hzA1
    rcases Finset.mem_biUnion.mp hzS with ⟨y, _, hzy⟩
    have hz_nA : z ∉ A := (Finset.mem_filter.mp hzy).2
    have hz_A : z ∈ A := (Finset.mem_filter.mp hzA1).1
    exact hz_nA hz_A
  have hsub_all : B1.biUnion S ∪ A1 ⊆ (Finset.univ : Finset (Fin n)).powersetCard l := by
    intro z hz
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ z, ?_⟩
    rcases Finset.mem_union.mp hz with hzS | hzA1
    · rcases Finset.mem_biUnion.mp hzS with ⟨y, _, hzy⟩
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hzy).1).2
    · exact hA z (Finset.mem_filter.mp hzA1).1
  calc l * B1.card + A1.card
      = (B1.biUnion S).card + A1.card := by rw [hbi_card]
    _ = (B1.biUnion S ∪ A1).card := (Finset.card_union_of_disjoint hdisj_A1).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard l).card := Finset.card_le_card hsub_all
    _ = Nat.choose n l := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma ineq_B {n l : ℕ} (hln : l < n) {A B : Finset (Finset (Fin n))}
    (hA : ∀ x ∈ A, x.card = l) (hB : ∀ y ∈ B, y.card = l + 1)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) :
    let B1 := B.filter (fun y => (A.filter (fun x => x ⊆ y)).card = 1)
    let A1 := A.filter (fun x => (B.filter (fun y => x ⊆ y)).card = 1)
    B1.card + (n - l - 1) * A1.card ≤ Nat.choose n (l + 1) := by
  intro B1 A1
  let m := n - l - 1
  let A' := B.image (fun s : Finset (Fin n) => sᶜ)
  let B' := A.image (fun s : Finset (Fin n) => sᶜ)
  have hA' : ∀ u ∈ A', u.card = m := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨y, hyB, rfl⟩
    rw [Finset.card_compl, Fintype.card_fin, hB y hyB]; omega
  have hB' : ∀ v ∈ B', v.card = m + 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hxA, rfl⟩
    rw [Finset.card_compl, Fintype.card_fin, hA x hxA]; omega
  have hforb' : ∀ u ∈ A', ∀ v ∈ B', (u \ v).card ≠ 1 := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨y, hyB, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨x, hxA, rfl⟩
    have heq : yᶜ \ xᶜ = x \ y := by
      ext t; simp [Finset.mem_sdiff, Finset.mem_compl, and_comm]
    rw [heq]
    exact hforb x hxA y hyB
  have hmain := ineq_A hA' hB' hforb'
  have hB1'_eq : B'.filter (fun v => (A'.filter (fun u => u ⊆ v)).card = 1) = A1.image (fun s => sᶜ) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, A', B', A1]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hcard⟩
      refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
      have hfil : (B.image (fun s => sᶜ)).filter (fun u => u ⊆ xᶜ) = (B.filter (fun y => x ⊆ y)).image (fun s => sᶜ) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨y, hyB, rfl⟩, hyx⟩
          exact ⟨y, ⟨hyB, Finset.compl_subset_compl.mp hyx⟩, rfl⟩
        · rintro ⟨y, ⟨hyB, hxy⟩, rfl⟩
          exact ⟨⟨y, hyB, rfl⟩, Finset.compl_subset_compl.mpr hxy⟩
      rw [hfil, Finset.card_image_of_injective _ compl_injective] at hcard
      exact hcard
    · rintro ⟨x, ⟨hxA, hcard⟩, rfl⟩
      refine ⟨⟨x, hxA, rfl⟩, ?_⟩
      have hfil : (B.image (fun s => sᶜ)).filter (fun u => u ⊆ xᶜ) = (B.filter (fun y => x ⊆ y)).image (fun s => sᶜ) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨y, hyB, rfl⟩, hyx⟩
          exact ⟨y, ⟨hyB, Finset.compl_subset_compl.mp hyx⟩, rfl⟩
        · rintro ⟨y, ⟨hyB, hxy⟩, rfl⟩
          exact ⟨⟨y, hyB, rfl⟩, Finset.compl_subset_compl.mpr hxy⟩
      rw [hfil, Finset.card_image_of_injective _ compl_injective]
      exact hcard
  have hA1'_eq : A'.filter (fun u => (B'.filter (fun v => u ⊆ v)).card = 1) = B1.image (fun s => sᶜ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, A', B', B1]
    constructor
    · rintro ⟨⟨y, hyB, rfl⟩, hcard⟩
      refine ⟨y, ⟨hyB, ?_⟩, rfl⟩
      have hfil : (A.image (fun s => sᶜ)).filter (fun v => yᶜ ⊆ v) = (A.filter (fun x => x ⊆ y)).image (fun s => sᶜ) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxA, rfl⟩, hyx⟩
          exact ⟨x, ⟨hxA, Finset.compl_subset_compl.mp hyx⟩, rfl⟩
        · rintro ⟨x, ⟨hxA, hxy⟩, rfl⟩
          exact ⟨⟨x, hxA, rfl⟩, Finset.compl_subset_compl.mpr hxy⟩
      rw [hfil, Finset.card_image_of_injective _ compl_injective] at hcard
      exact hcard
    · rintro ⟨y, ⟨hyB, hcard⟩, rfl⟩
      refine ⟨⟨y, hyB, rfl⟩, ?_⟩
      have hfil : (A.image (fun s => sᶜ)).filter (fun v => yᶜ ⊆ v) = (A.filter (fun x => x ⊆ y)).image (fun s => sᶜ) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxA, rfl⟩, hyx⟩
          exact ⟨x, ⟨hxA, Finset.compl_subset_compl.mp hyx⟩, rfl⟩
        · rintro ⟨x, ⟨hxA, hxy⟩, rfl⟩
          exact ⟨⟨x, hxA, rfl⟩, Finset.compl_subset_compl.mpr hxy⟩
      rw [hfil, Finset.card_image_of_injective _ compl_injective]
      exact hcard
  dsimp only at hmain
  rw [hB1'_eq, hA1'_eq, Finset.card_image_of_injective _ compl_injective,
      Finset.card_image_of_injective _ compl_injective] at hmain
  have hsymm : Nat.choose n m = Nat.choose n (l + 1) := by
    have h1 : n - (l + 1) = m := by omega
    rw [← h1, Nat.choose_symm (by omega)]
  rw [hsymm] at hmain
  dsimp only [m] at hmain
  omega

private lemma middle_rect_bound {n l : ℕ} (hn : n = 2 * l + 1)
    {A B : Finset (Finset (Fin n))}
    (hA : ∀ x ∈ A, x.card = l) (hB : ∀ y ∈ B, y.card = l + 1)
    (hforb : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) :
    (l + 1) * ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card ≤
      2 * Nat.choose n l := by
  set E := (A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)
  set B1 := B.filter (fun y => (A.filter (fun x => x ⊆ y)).card = 1)
  set A1 := A.filter (fun x => (B.filter (fun y => x ⊆ y)).card = 1)
  set E1 := E.filter (fun p => p.2 ∈ B1)
  set E2 := E.filter (fun p => p.1 ∈ A1)
  have hE_sub : E ⊆ E1 ∪ E2 := by
    intro p hp
    rw [Finset.mem_union]
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hsub⟩
    rcases Finset.mem_product.mp hpAB with ⟨hxA, hyB⟩
    rcases edge_in_A1_or_B1 hA hB hforb hxA hyB hsub with hA1 | hB1
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hxA, hA1⟩⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨hyB, hB1⟩⟩)
  have hE1_le : E1.card ≤ B1.card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p1 hp1 p2 hp2 hEq
      rcases Finset.mem_filter.mp hp1 with ⟨hp1E, hp1B1⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hp2E, _⟩
      rcases Finset.mem_filter.mp hp1E with ⟨hp1AB, hsub1⟩
      rcases Finset.mem_filter.mp hp2E with ⟨hp2AB, hsub2⟩
      rcases Finset.mem_product.mp hp1AB with ⟨hx1A, _⟩
      rcases Finset.mem_product.mp hp2AB with ⟨hx2A, _⟩
      have h1 : p1.1 ∈ A.filter (fun x => x ⊆ p1.2) := Finset.mem_filter.mpr ⟨hx1A, hsub1⟩
      have h2 : p2.1 ∈ A.filter (fun x => x ⊆ p1.2) := Finset.mem_filter.mpr ⟨hx2A, hEq ▸ hsub2⟩
      have hcard1 : (A.filter (fun x => x ⊆ p1.2)).card = 1 := (Finset.mem_filter.mp hp1B1).2
      exact Prod.ext (Finset.card_le_one.mp (le_of_eq hcard1) p1.1 h1 p2.1 h2) hEq
  have hE2_le : E2.card ≤ A1.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p1 hp1 p2 hp2 hEq
      rcases Finset.mem_filter.mp hp1 with ⟨hp1E, hp1A1⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hp2E, _⟩
      rcases Finset.mem_filter.mp hp1E with ⟨hp1AB, hsub1⟩
      rcases Finset.mem_filter.mp hp2E with ⟨hp2AB, hsub2⟩
      rcases Finset.mem_product.mp hp1AB with ⟨_, hy1B⟩
      rcases Finset.mem_product.mp hp2AB with ⟨_, hy2B⟩
      have h1 : p1.2 ∈ B.filter (fun y => p1.1 ⊆ y) := Finset.mem_filter.mpr ⟨hy1B, hsub1⟩
      have h2 : p2.2 ∈ B.filter (fun y => p1.1 ⊆ y) := Finset.mem_filter.mpr ⟨hy2B, hEq ▸ hsub2⟩
      have hcard1 : (B.filter (fun y => p1.1 ⊆ y)).card = 1 := (Finset.mem_filter.mp hp1A1).2
      exact Prod.ext hEq (Finset.card_le_one.mp (le_of_eq hcard1) p1.2 h1 p2.2 h2)
  have hE_le : E.card ≤ A1.card + B1.card := by
    have h1 : E.card ≤ (E1 ∪ E2).card := Finset.card_le_card hE_sub
    have h2 : (E1 ∪ E2).card ≤ E1.card + E2.card := Finset.card_union_le E1 E2
    omega
  have hA_in : l * B1.card + A1.card ≤ Nat.choose n l := ineq_A hA hB hforb
  have hB_in : B1.card + (n - l - 1) * A1.card ≤ Nat.choose n (l + 1) := ineq_B (by omega : l < n) hA hB hforb
  have hsymm : Nat.choose n (l + 1) = Nat.choose n l := by
    have : n - l = l + 1 := by omega
    rw [← this, Nat.choose_symm (by omega)]
  have hm : n - l - 1 = l := by omega
  rw [hsymm, hm] at hB_in
  have hsum : (l + 1) * (A1.card + B1.card) ≤ 2 * Nat.choose n l := by
    nlinarith
  exact le_trans (Nat.mul_le_mul_left (l + 1) hE_le) hsum


theorem main_clb_635 :
    ∀ (n l : ℕ) (S : Finset (Finset (Fin n) × Finset (Fin n))), n = 2 * l + 1 →
      (∀ p ∈ S, p.1.card = l ∧ p.2.card = l + 1 ∧ p.1 ⊆ p.2) →
      (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) →
      n ^ 2 * S.card ≤ 8 * (Nat.choose n l * (l + 1)) := by
  intro n l S hn hS hforb
  set A := S.image Prod.fst
  set B := S.image Prod.snd
  have hA : ∀ x ∈ A, x.card = l := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact (hS p hp).1
  have hB : ∀ y ∈ B, y.card = l + 1 := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact (hS p hp).2.1
  have hforbAB : ∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1 := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    exact hforb p hp q hq
  have hS_sub : S ⊆ (A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩, (hS p hp).2.2⟩
  have hS_le : S.card ≤ ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card :=
    Finset.card_le_card hS_sub
  have hbd := middle_rect_bound hn hA hB hforbAB
  have h1 : (l + 1) * S.card ≤ 2 * Nat.choose n l := le_trans (Nat.mul_le_mul_left _ hS_le) hbd
  have h2 : n ^ 2 ≤ 4 * (l + 1) * (l + 1) := by nlinarith
  calc n ^ 2 * S.card
      ≤ (4 * (l + 1) * (l + 1)) * S.card := Nat.mul_le_mul_right _ h2
    _ = 4 * (l + 1) * ((l + 1) * S.card) := by ring
    _ ≤ 4 * (l + 1) * (2 * Nat.choose n l) := Nat.mul_le_mul_left _ h1
    _ = 8 * (Nat.choose n l * (l + 1)) := by ring

end PEqualNP.Outside.L_clb_635_aux

theorem PEqualNP.Outside.L_clb_635 : ∀ (n l : ℕ) (S : Finset (Finset (Fin n) × Finset (Fin n))), n = 2 * l + 1 →
  (∀ p ∈ S, p.1.card = l ∧ p.2.card = l + 1 ∧ p.1 ⊆ p.2) →
  (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) →
  n ^ 2 * S.card ≤ 8 * (Nat.choose n l * (l + 1)) := by
  exact PEqualNP.Outside.L_clb_635_aux.main_clb_635

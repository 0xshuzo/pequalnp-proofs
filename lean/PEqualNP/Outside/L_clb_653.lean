import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PEqualNP.Outside.L_clb_653_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private lemma two_mul_edge_div (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  have heven : Even (m * (m - 1)) := Nat.even_mul_pred_self m
  rcases heven with ⟨r, hr⟩
  omega

private lemma edgeIdx_lt {N : ℕ} {i j : Fin N} (hij : (i : ℕ) < (j : ℕ)) :
    edgeIdx i j < N * (N - 1) / 2 := by
  unfold edgeIdx
  have hjN : (j : ℕ) + 1 ≤ N := j.isLt
  have h1 : 2 * ((j : ℕ) * ((j : ℕ) - 1) / 2) = (j : ℕ) * ((j : ℕ) - 1) :=
    two_mul_edge_div j
  have h2 : 2 * (N * (N - 1) / 2) = N * (N - 1) := two_mul_edge_div N
  have h3 : (j : ℕ) * ((j : ℕ) - 1) + 2 * (j : ℕ) = (j : ℕ) * ((j : ℕ) + 1) := by
    cases h : (j : ℕ) with
    | zero => omega
    | succ a =>
      simp only [Nat.add_sub_cancel]
      ring
  have h4 : (j : ℕ) * ((j : ℕ) + 1) ≤ (N - 1) * N := by
    apply Nat.mul_le_mul
    · omega
    · exact hjN
  have h5 : (N - 1) * N = N * (N - 1) := Nat.mul_comm _ _
  omega

private lemma edgeIdx_inj {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : edgeIdx i₁ j₁ = edgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  unfold edgeIdx at heq
  have hlt_imp : ∀ a b c d : ℕ, a < b → c < d → b < d →
      b * (b - 1) / 2 + a < d * (d - 1) / 2 + c := by
    intro a b c d hab _ hbd
    have hb1 : 2 * (b * (b - 1) / 2) = b * (b - 1) := two_mul_edge_div b
    have hd1 : 2 * (d * (d - 1) / 2) = d * (d - 1) := two_mul_edge_div d
    have hb2 : b * (b - 1) + 2 * b = b * (b + 1) := by
      cases b with
      | zero => omega
      | succ x =>
        simp only [Nat.add_sub_cancel]
        ring
    have hmul : b * (b + 1) ≤ (d - 1) * d := by
      apply Nat.mul_le_mul <;> omega
    have hcomm : (d - 1) * d = d * (d - 1) := Nat.mul_comm _ _
    omega
  by_cases hj : j₁ = j₂
  · subst hj
    exact ⟨by omega, rfl⟩
  · rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact absurd heq (ne_of_lt (hlt_imp i₁ j₁ i₂ j₂ h₁ h₂ hlt))
    · exact absurd heq.symm (ne_of_lt (hlt_imp i₂ j₂ i₁ j₁ h₂ h₁ hgt))

private def cliqueEdges {N : ℕ} (K : Finset (Fin N)) : Finset (Fin (N * (N - 1) / 2)) :=
  Finset.univ.filter (fun b => ∃ i ∈ K, ∃ j ∈ K, (i : ℕ) < (j : ℕ) ∧ (b : ℕ) = edgeIdx i j)

private def pairSet {N : ℕ} (K : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (K ×ˢ K).filter (fun p => (p.1 : ℕ) < (p.2 : ℕ))

private lemma card_pairSet {N : ℕ} (K : Finset (Fin N)) :
    (pairSet K).card = K.card * (K.card - 1) / 2 := by
  set A := (K ×ˢ K).filter (fun p : Fin N × Fin N => (p.1 : ℕ) < (p.2 : ℕ))
  set B := (K ×ˢ K).filter (fun p : Fin N × Fin N => (p.2 : ℕ) < (p.1 : ℕ))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    omega
  have hunion : A ∪ B = K.offDiag := by
    ext ⟨u, v⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hu, hv⟩, hlt⟩ | ⟨⟨hu, hv⟩, hlt⟩)
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
      · exact ⟨hu, hv, fun h => by subst h; omega⟩
    · rintro ⟨hu, hv, hne⟩
      have hne' : (u : ℕ) ≠ (v : ℕ) := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨⟨hu, hv⟩, hlt⟩
      · exact Or.inr ⟨⟨hu, hv⟩, hgt⟩
  have hswap : B = A.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, hlt⟩
      exact ⟨v, u, ⟨⟨hv, hu⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hlt⟩
  have hcardB : B.card = A.card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hcard_off : K.offDiag.card = K.card * (K.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have h2A : 2 * A.card = K.card * (K.card - 1) := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcardB, hcard_off] at this
    omega
  change A.card = K.card * (K.card - 1) / 2
  omega

private lemma card_cliqueEdges_union {N : ℕ} (P : Finset (Fin N × Fin N))
    (hP : ∀ p ∈ P, (p.1 : ℕ) < (p.2 : ℕ)) :
    (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) =>
      ∃ p ∈ P, (b : ℕ) = edgeIdx p.1 p.2)).card = P.card := by
  symm
  apply Finset.card_bij
    (fun p hp => (⟨edgeIdx p.1 p.2, edgeIdx_lt (hP p hp)⟩ : Fin (N * (N - 1) / 2)))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p, hp, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hval : edgeIdx p₁.1 p₁.2 = edgeIdx p₂.1 p₂.2 := congrArg Fin.val heq
    have ⟨h1, h2⟩ := edgeIdx_inj (hP p₁ hp₁) (hP p₂ hp₂) hval
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨p, hp, hval⟩
    exact ⟨p, hp, Fin.ext hval.symm⟩

private lemma card_cliqueEdges {N : ℕ} (K : Finset (Fin N)) :
    (cliqueEdges K).card = K.card * (K.card - 1) / 2 := by
  have heq : cliqueEdges K = Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) =>
      ∃ p ∈ pairSet K, (b : ℕ) = edgeIdx p.1 p.2) := by
    ext b
    simp only [cliqueEdges, pairSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨i, hi, j, hj, hij, hb⟩
      exact ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, hb⟩
    · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, hb⟩
      exact ⟨i, hi, j, hj, hij, hb⟩
  rw [heq, card_cliqueEdges_union (pairSet K) (fun p hp => (Finset.mem_filter.mp hp).2),
    card_pairSet]

private lemma cliqueEdges_disjoint {N : ℕ} {K₁ K₂ : Finset (Fin N)} (h : Disjoint K₁ K₂) :
    Disjoint (cliqueEdges K₁) (cliqueEdges K₂) := by
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
  rcases hb1 with ⟨i₁, hi₁, j₁, hj₁, hlt₁, hval₁⟩
  rcases hb2 with ⟨i₂, hi₂, j₂, hj₂, hlt₂, hval₂⟩
  have ⟨hi, _⟩ := edgeIdx_inj hlt₁ hlt₂ (hval₁.symm.trans hval₂)
  have hiEq : i₁ = i₂ := Fin.ext hi
  subst hiEq
  exact Finset.disjoint_left.mp h hi₁ hi₂

private lemma clique_iff_edges {N k : ℕ} (z : Fin (N * (N - 1) / 2) → Bool) :
    (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    ∃ K ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∀ b ∈ cliqueEdges K, z b = true := by
  constructor
  · rintro ⟨K, hcard, hall⟩
    refine ⟨K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
    intro b hb
    simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨i, hi, j, hj, hij, hval⟩
    have hget : (List.ofFn z).getD (edgeIdx i j) false = true := hall i hi j hj hij
    have hlt : edgeIdx i j < (List.ofFn z).length := by
      rw [List.length_ofFn]
      exact edgeIdx_lt hij
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn] at hget
    have hbEq : (⟨edgeIdx i j, edgeIdx_lt hij⟩ : Fin (N * (N - 1) / 2)) = b := Fin.ext hval.symm
    rw [← hbEq]
    exact hget
  · rintro ⟨K, hK, hall⟩
    refine ⟨K, (Finset.mem_powersetCard.mp hK).2, ?_⟩
    intro i hi j hj hij
    have hlt : edgeIdx i j < (List.ofFn z).length := by
      rw [List.length_ofFn]
      exact edgeIdx_lt hij
    change (List.ofFn z).getD (edgeIdx i j) false = true
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]
    apply hall ⟨edgeIdx i j, edgeIdx_lt hij⟩
    simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, j, hj, hij, rfl⟩

private lemma handshaking_ordered {N : ℕ} (V : Finset (Fin N)) (P : Finset (Fin N × Fin N))
    (hP : ∀ p ∈ P, (p.1 : ℕ) < (p.2 : ℕ))
    (hPV : ∀ p ∈ P, p.1 ∈ V ∧ p.2 ∈ V) :
    ∑ u ∈ V, (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card = 2 * P.card := by
  have hsum : ∑ u ∈ V, (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card =
      ((V ×ˢ V).filter (fun p => p ∈ P ∨ p.swap ∈ P)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.card_filter]
    simp only [Prod.swap_prod_mk]
  rw [hsum]
  have heq : (V ×ˢ V).filter (fun p => p ∈ P ∨ p.swap ∈ P) = P ∪ P.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨v, u, h2, rfl, rfl⟩
    · rintro (h1 | ⟨a, b, hab, rfl, rfl⟩)
      · exact ⟨hPV (u, v) h1, Or.inl h1⟩
      · have hmem := hPV (a, b) hab
        exact ⟨⟨hmem.2, hmem.1⟩, Or.inr hab⟩
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨q, hq, hqp⟩
    have h1 := hP p hp1
    have h2 := hP q hq
    rw [← hqp] at h1
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective]
  omega

private lemma overlapping_pair_edges {N k : ℕ} {K₁ K₂ : Finset (Fin N)}
    (h1 : K₁.card = k) (h2 : K₂.card = k) (hne : K₁ ≠ K₂) (hov : ¬ Disjoint K₁ K₂) :
    (k - 1) * (K₁ ∪ K₂).card + 1 ≤ 2 * (cliqueEdges K₁ ∪ cliqueEdges K₂).card := by
  set V := K₁ ∪ K₂
  set P := pairSet K₁ ∪ pairSet K₂
  have hP : ∀ p ∈ P, (p.1 : ℕ) < (p.2 : ℕ) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (Finset.mem_filter.mp hp1).2
    · exact (Finset.mem_filter.mp hp2).2
  have hPV : ∀ p ∈ P, p.1 ∈ V ∧ p.2 ∈ V := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
      exact ⟨Finset.mem_union_left _ hm.1, Finset.mem_union_left _ hm.2⟩
    · have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
      exact ⟨Finset.mem_union_right _ hm.1, Finset.mem_union_right _ hm.2⟩
  have hEeq : cliqueEdges K₁ ∪ cliqueEdges K₂ =
      Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) =>
        ∃ p ∈ P, (b : ℕ) = edgeIdx p.1 p.2) := by
    ext b
    simp only [cliqueEdges, P, pairSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product, Prod.exists]
    constructor
    · rintro (⟨i, hi, j, hj, hij, hb⟩ | ⟨i, hi, j, hj, hij, hb⟩)
      · exact ⟨i, j, Or.inl ⟨⟨hi, hj⟩, hij⟩, hb⟩
      · exact ⟨i, j, Or.inr ⟨⟨hi, hj⟩, hij⟩, hb⟩
    · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩ | ⟨⟨hi, hj⟩, hij⟩, hb⟩
      · exact Or.inl ⟨i, hi, j, hj, hij, hb⟩
      · exact Or.inr ⟨i, hi, j, hj, hij, hb⟩
  rw [hEeq, card_cliqueEdges_union P hP, ← handshaking_ordered V P hP hPV]
  have hdeg_all : ∀ u ∈ V, k - 1 ≤ (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · have hsub : K₁.erase u ⊆ V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P) := by
        intro v hv
        have ⟨hvu, hv1⟩ := Finset.mem_erase.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hv1, ?_⟩
        have hne' : (u : ℕ) ≠ (v : ℕ) := fun h => hvu (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Or.inl (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, hv1⟩, hlt⟩))
        · exact Or.inr (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1, hu1⟩, hgt⟩))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu1, h1] at hc
      exact hc
    · have hsub : K₂.erase u ⊆ V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P) := by
        intro v hv
        have ⟨hvu, hv2⟩ := Finset.mem_erase.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hv2, ?_⟩
        have hne' : (u : ℕ) ≠ (v : ℕ) := fun h => hvu (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Or.inl (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu2, hv2⟩, hlt⟩))
        · exact Or.inr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv2, hu2⟩, hgt⟩))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu2, h2] at hc
      exact hc
  rw [Finset.not_disjoint_iff] at hov
  rcases hov with ⟨x, hx1, hx2⟩
  have hnot_sub : ¬ K₂ ⊆ K₁ := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [h1, h2])).symm
  rcases Finset.not_subset.mp hnot_sub with ⟨y, hy2, hy1⟩
  have hyx : y ≠ x := fun h => hy1 (h ▸ hx1)
  have hdeg_x : k ≤ (V.filter (fun v => (x, v) ∈ P ∨ (v, x) ∈ P)).card := by
    have hsub : insert y (K₁.erase x) ⊆ V.filter (fun v => (x, v) ∈ P ∨ (v, x) ∈ P) := by
      intro v hv
      rcases Finset.mem_insert.mp hv with hvy | hv'
      · rw [hvy]
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hy2, ?_⟩
        have hne' : (x : ℕ) ≠ (y : ℕ) := fun h => hyx (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Or.inl (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx2, hy2⟩, hlt⟩))
        · exact Or.inr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy2, hx2⟩, hgt⟩))
      · have ⟨hvx, hv1⟩ := Finset.mem_erase.mp hv'
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hv1, ?_⟩
        have hne' : (x : ℕ) ≠ (v : ℕ) := fun h => hvx (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Or.inl (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hv1⟩, hlt⟩))
        · exact Or.inr (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1, hx1⟩, hgt⟩))
    have hc := Finset.card_le_card hsub
    have hy_not : y ∉ K₁.erase x := fun h => hy1 (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx1, h1] at hc
    have hk1 : 1 ≤ k := by
      have : 0 < K₁.card := Finset.card_pos.mpr ⟨x, hx1⟩
      omega
    omega
  have hxV : x ∈ V := Finset.mem_union_left _ hx1
  have hsplit := Finset.add_sum_erase V
    (fun u => (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card) hxV
  have herase : (V.card - 1) * (k - 1) ≤
      ∑ u ∈ V.erase x, (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card := by
    calc (V.card - 1) * (k - 1)
        = (V.erase x).card * (k - 1) := by rw [Finset.card_erase_of_mem hxV]
      _ = ∑ _u ∈ V.erase x, (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ V.erase x, (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card :=
          Finset.sum_le_sum (fun u hu => hdeg_all u (Finset.mem_of_mem_erase hu))
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨x, hxV⟩
  have hkpos : 1 ≤ k := by
    have : 0 < K₁.card := Finset.card_pos.mpr ⟨x, hx1⟩
    omega
  have hmul : (V.card - 1) * (k - 1) + k = (k - 1) * V.card + 1 := by
    cases hV : V.card with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        ring
  omega

private lemma overlapping_triple_edges {N k : ℕ} {K₁ K₂ K₃ : Finset (Fin N)}
    (h1 : K₁.card = k) (h2 : K₂.card = k) (h3 : K₃.card = k)
    (hne12 : K₁ ≠ K₂) (hne13 : K₁ ≠ K₃) (hne23 : K₂ ≠ K₃)
    (hov : ¬ Disjoint K₁ K₂ ∨ ¬ Disjoint K₁ K₃ ∨ ¬ Disjoint K₂ K₃) :
    (k - 1) * (K₁ ∪ K₂ ∪ K₃).card + 1 ≤
      2 * (cliqueEdges K₁ ∪ cliqueEdges K₂ ∪ cliqueEdges K₃).card := by
  set V := K₁ ∪ K₂ ∪ K₃
  set P := pairSet K₁ ∪ pairSet K₂ ∪ pairSet K₃
  have hP : ∀ p ∈ P, (p.1 : ℕ) < (p.2 : ℕ) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp12 | hp3
    · rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · exact (Finset.mem_filter.mp hp1).2
      · exact (Finset.mem_filter.mp hp2).2
    · exact (Finset.mem_filter.mp hp3).2
  have hPV : ∀ p ∈ P, p.1 ∈ V ∧ p.2 ∈ V := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp12 | hp3
    · rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hm.1),
               Finset.mem_union_left _ (Finset.mem_union_left _ hm.2)⟩
      · have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hm.1),
               Finset.mem_union_left _ (Finset.mem_union_right _ hm.2)⟩
    · have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp3).1
      exact ⟨Finset.mem_union_right _ hm.1, Finset.mem_union_right _ hm.2⟩
  have hEeq : cliqueEdges K₁ ∪ cliqueEdges K₂ ∪ cliqueEdges K₃ =
      Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) =>
        ∃ p ∈ P, (b : ℕ) = edgeIdx p.1 p.2) := by
    ext b
    simp only [cliqueEdges, P, pairSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product, Prod.exists]
    constructor
    · rintro ((⟨i, hi, j, hj, hij, hb⟩ | ⟨i, hi, j, hj, hij, hb⟩) | ⟨i, hi, j, hj, hij, hb⟩)
      · exact ⟨i, j, Or.inl (Or.inl ⟨⟨hi, hj⟩, hij⟩), hb⟩
      · exact ⟨i, j, Or.inl (Or.inr ⟨⟨hi, hj⟩, hij⟩), hb⟩
      · exact ⟨i, j, Or.inr ⟨⟨hi, hj⟩, hij⟩, hb⟩
    · rintro ⟨i, j, (⟨⟨hi, hj⟩, hij⟩ | ⟨⟨hi, hj⟩, hij⟩) | ⟨⟨hi, hj⟩, hij⟩, hb⟩
      · exact Or.inl (Or.inl ⟨i, hi, j, hj, hij, hb⟩)
      · exact Or.inl (Or.inr ⟨i, hi, j, hj, hij, hb⟩)
      · exact Or.inr ⟨i, hi, j, hj, hij, hb⟩
  rw [hEeq, card_cliqueEdges_union P hP, ← handshaking_ordered V P hP hPV]
  have hmem_pair : ∀ (K : Finset (Fin N)), pairSet K ⊆ P → K ⊆ V →
      ∀ u ∈ K, ∀ v ∈ K, v ≠ u → v ∈ V.filter (fun w => (u, w) ∈ P ∨ (w, u) ∈ P) := by
    intro K hKP hKV u hu v hv hvu
    refine Finset.mem_filter.mpr ⟨hKV hv, ?_⟩
    have hne' : (u : ℕ) ≠ (v : ℕ) := fun h => hvu (Fin.ext h.symm)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact Or.inl (hKP (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hlt⟩))
    · exact Or.inr (hKP (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hgt⟩))
  have hP1 : pairSet K₁ ⊆ P := Finset.subset_union_left.trans Finset.subset_union_left
  have hP2 : pairSet K₂ ⊆ P := Finset.subset_union_right.trans Finset.subset_union_left
  have hP3 : pairSet K₃ ⊆ P := Finset.subset_union_right
  have hV1 : K₁ ⊆ V := Finset.subset_union_left.trans Finset.subset_union_left
  have hV2 : K₂ ⊆ V := Finset.subset_union_right.trans Finset.subset_union_left
  have hV3 : K₃ ⊆ V := Finset.subset_union_right
  have hdeg_all : ∀ u ∈ V, k - 1 ≤ (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card := by
    intro u hu
    have hfrom : ∀ K : Finset (Fin N), K.card = k → pairSet K ⊆ P → K ⊆ V → u ∈ K →
        k - 1 ≤ (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card := by
      intro K hK hKP hKV huK
      have hsub : K.erase u ⊆ V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P) := by
        intro v hv
        have ⟨hvu, hvK⟩ := Finset.mem_erase.mp hv
        exact hmem_pair K hKP hKV u huK v hvK hvu
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem huK, hK] at hc
      exact hc
    rcases Finset.mem_union.mp hu with hu12 | hu3
    · rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · exact hfrom K₁ h1 hP1 hV1 hu1
      · exact hfrom K₂ h2 hP2 hV2 hu2
    · exact hfrom K₃ h3 hP3 hV3 hu3
  have hex_high : ∃ x ∈ V, k ≤ (V.filter (fun v => (x, v) ∈ P ∨ (v, x) ∈ P)).card ∧ 1 ≤ k := by
    have hfrom2 : ∀ (Ka Kb : Finset (Fin N)), Ka.card = k → Kb.card = k → Ka ≠ Kb →
        ¬ Disjoint Ka Kb → pairSet Ka ⊆ P → pairSet Kb ⊆ P → Ka ⊆ V → Kb ⊆ V →
        ∃ x ∈ V, k ≤ (V.filter (fun v => (x, v) ∈ P ∨ (v, x) ∈ P)).card ∧ 1 ≤ k := by
      intro Ka Kb hKa hKb hneAB hovAB hPa hPb hVa hVb
      rcases Finset.not_disjoint_iff.mp hovAB with ⟨x, hxa, hxb⟩
      have hnot_sub : ¬ Kb ⊆ Ka := by
        intro hsub
        exact hneAB (Finset.eq_of_subset_of_card_le hsub (by rw [hKa, hKb])).symm
      rcases Finset.not_subset.mp hnot_sub with ⟨y, hyb, hya⟩
      have hyx : y ≠ x := fun h => hya (h ▸ hxa)
      have hsub : insert y (Ka.erase x) ⊆ V.filter (fun v => (x, v) ∈ P ∨ (v, x) ∈ P) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with hvy | hv'
        · rw [hvy]
          exact hmem_pair Kb hPb hVb x hxb y hyb hyx
        · have ⟨hvx, hva⟩ := Finset.mem_erase.mp hv'
          exact hmem_pair Ka hPa hVa x hxa v hva hvx
      have hc := Finset.card_le_card hsub
      have hy_not : y ∉ Ka.erase x := fun h => hya (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hxa, hKa] at hc
      have hk1 : 1 ≤ k := by
        have : 0 < Ka.card := Finset.card_pos.mpr ⟨x, hxa⟩
        omega
      exact ⟨x, hVa hxa, by omega, hk1⟩
    rcases hov with h12 | h13 | h23
    · exact hfrom2 K₁ K₂ h1 h2 hne12 h12 hP1 hP2 hV1 hV2
    · exact hfrom2 K₁ K₃ h1 h3 hne13 h13 hP1 hP3 hV1 hV3
    · exact hfrom2 K₂ K₃ h2 h3 hne23 h23 hP2 hP3 hV2 hV3
  rcases hex_high with ⟨x, hxV, hdeg_x, hkpos⟩
  have hsplit := Finset.add_sum_erase V
    (fun u => (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card) hxV
  have herase : (V.card - 1) * (k - 1) ≤
      ∑ u ∈ V.erase x, (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card := by
    calc (V.card - 1) * (k - 1)
        = (V.erase x).card * (k - 1) := by rw [Finset.card_erase_of_mem hxV]
      _ = ∑ _u ∈ V.erase x, (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ V.erase x, (V.filter (fun v => (u, v) ∈ P ∨ (v, u) ∈ P)).card :=
          Finset.sum_le_sum (fun u hu => hdeg_all u (Finset.mem_of_mem_erase hu))
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨x, hxV⟩
  have hmul : (V.card - 1) * (k - 1) + k = (k - 1) * V.card + 1 := by
    cases hV : V.card with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        ring
  omega

private def gateInputsFin (n : ℕ) (g : Gate) : Finset (Fin n) :=
  Finset.univ.filter (fun b : Fin n => (b : ℕ) ∈ g.inputs)

private def gatesSupport (n : ℕ) : List Gate → Finset (Fin n)
  | [] => ∅
  | g :: gs => gateInputsFin n g ∪ gatesSupport n gs

private def circuitSupport (n : ℕ) (M : Circuit) : Finset (Fin n) :=
  (Finset.univ.filter (fun b : Fin n => (b : ℕ) = M.output)) ∪ gatesSupport n M.gates

private lemma mem_gatesSupport_iff {n : ℕ} {gs : List Gate} {b : Fin n} :
    b ∈ gatesSupport n gs ↔ ∃ g ∈ gs, (b : ℕ) ∈ g.inputs := by
  induction gs with
  | nil => simp [gatesSupport]
  | cons g gs ih =>
    simp only [gatesSupport, Finset.mem_union, gateInputsFin, Finset.mem_filter,
      Finset.mem_univ, true_and, List.mem_cons, exists_eq_or_imp, ih]

private lemma card_gateInputsFin (n : ℕ) (g : Gate) :
    (gateInputsFin n g).card ≤ g.inputs.length := by
  have hinj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  calc (gateInputsFin n g).card
      = ((gateInputsFin n g).image Fin.val).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ g.inputs.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hb).2
    _ ≤ g.inputs.length := List.toFinset_card_le g.inputs

private lemma card_gatesSupport (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (gatesSupport n gs).card ≤ 2 * gs.length := by
  induction gs with
  | nil => simp [gatesSupport]
  | cons g gs ih =>
    simp only [gatesSupport, List.length_cons]
    have h1 := Finset.card_union_le (gateInputsFin n g) (gatesSupport n gs)
    have h2 : (gateInputsFin n g).card ≤ 2 :=
      (card_gateInputsFin n g).trans (hgs g List.mem_cons_self)
    have h3 := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
    omega

private lemma card_circuitSupport {n : ℕ} {M : Circuit} (hM : Monotone2 M) :
    (circuitSupport n M).card ≤ 2 * M.size + 1 := by
  unfold circuitSupport
  have h1 : (Finset.univ.filter (fun b : Fin n => (b : ℕ) = M.output)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have h2 : (gatesSupport n M.gates).card ≤ 2 * M.size :=
    card_gatesSupport n M.gates (fun g hg => (hM g hg).2)
  have h3 := Finset.card_union_le
    (Finset.univ.filter (fun b : Fin n => (b : ℕ) = M.output))
    (gatesSupport n M.gates)
  omega

private lemma eval_eq_of_support_false {n : ℕ} {M : Circuit}
    {z : Fin n → Bool} (hz : ∀ b ∈ circuitSupport n M, z b = false) :
    M.eval (List.ofFn z) = M.eval (List.ofFn (fun _ : Fin n => false)) := by
  set z0 : Fin n → Bool := fun _ => false
  have hstep : ∀ (gs : List Gate), (∀ g ∈ gs, g ∈ M.gates) →
      ∀ (w1 w2 : List Bool),
        w1.length = w2.length → n ≤ w1.length →
        (∀ i : ℕ, (hi : i < n) → w1.getD i false = z ⟨i, hi⟩ ∧ w2.getD i false = false) →
        (∀ i : ℕ, n ≤ i → w1.getD i false = w2.getD i false) →
        let r1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1
        let r2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w2
        r1.length = r2.length ∧ n ≤ r1.length ∧
        (∀ i : ℕ, (hi : i < n) → r1.getD i false = z ⟨i, hi⟩ ∧ r2.getD i false = false) ∧
        (∀ i : ℕ, n ≤ i → r1.getD i false = r2.getD i false) := by
    intro gs
    induction gs with
    | nil =>
      intro _ w1 w2 hlen hn hlt hge
      exact ⟨hlen, hn, hlt, hge⟩
    | cons g gs ih =>
      intro hmem w1 w2 hlen hn hlt hge
      have hgM : g ∈ M.gates := hmem g List.mem_cons_self
      have hmap : g.inputs.map (fun i => w1.getD i false) =
          g.inputs.map (fun i => w2.getD i false) := by
        apply List.map_congr_left
        intro i hi
        by_cases hin : i < n
        · have ⟨h1, h2⟩ := hlt i hin
          rw [h1, h2]
          apply hz ⟨i, hin⟩
          unfold circuitSupport
          apply Finset.mem_union_right
          rw [mem_gatesSupport_iff]
          exact ⟨g, hgM, hi⟩
        · exact hge i (by omega)
      set v := g.op.eval (g.inputs.map fun i => w1.getD i false)
      have hv2 : g.op.eval (g.inputs.map fun i => w2.getD i false) = v := by rw [← hmap]
      simp only [List.foldl_cons, hv2]
      apply ih (fun g' hg' => hmem g' (List.mem_cons_of_mem g hg'))
      · simp [hlen]
      · simp; omega
      · intro i hi
        have hlt1 : i < w1.length := by omega
        have hlt2 : i < w2.length := by omega
        have ⟨h1, h2⟩ := hlt i hi
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt1,
            ← List.getD_eq_getElem _ _ hlt1, h1]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt2,
            ← List.getD_eq_getElem _ _ hlt2, h2]
        exact ⟨rfl, rfl⟩
      · intro i hi
        by_cases hlt1 : i < w1.length
        · have hlt2 : i < w2.length := by omega
          have hlt1' : i < (w1 ++ [v]).length := by rw [List.length_append, List.length_singleton]; omega
          have hlt2' : i < (w2 ++ [v]).length := by rw [List.length_append, List.length_singleton]; omega
          rw [List.getD_eq_getElem _ _ hlt1', List.getElem_append_left hlt1,
              ← List.getD_eq_getElem _ _ hlt1]
          rw [List.getD_eq_getElem _ _ hlt2', List.getElem_append_left hlt2,
              ← List.getD_eq_getElem _ _ hlt2]
          exact hge i hi
        · by_cases heq1 : i = w1.length
          · have hlt1' : i < (w1 ++ [v]).length := by rw [List.length_append, List.length_singleton]; omega
            have hlt2' : i < (w2 ++ [v]).length := by rw [List.length_append, List.length_singleton]; omega
            rw [List.getD_eq_getElem _ _ hlt1', List.getElem_append_right (by omega)]
            rw [List.getD_eq_getElem _ _ hlt2', List.getElem_append_right (by omega)]
            simp [heq1, hlen]
          · rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega),
                List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega)]
  have hres := hstep M.gates (fun _ h => h) (List.ofFn z) (List.ofFn z0)
    (by simp) (by simp)
    (fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
      exact ⟨rfl, rfl⟩)
    (fun i hi => by
      rw [List.getD_eq_default _ _ (by simp; omega),
          List.getD_eq_default _ _ (by simp; omega)])
  rcases hres with ⟨_, _, hlt, hge⟩
  unfold Circuit.eval Circuit.wires
  by_cases hout : M.output < n
  · have ⟨h1, h2⟩ := hlt M.output hout
    rw [h1, h2]
    apply hz ⟨M.output, hout⟩
    unfold circuitSupport
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · exact hge M.output (by omega)

private def levelSet (n m : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun z => (Finset.univ.filter (fun b => z b = true)).card = m)

private lemma card_levelSet_with {n m : ℕ} (E : Finset (Fin n)) (hEm : E.card ≤ m) :
    ((levelSet n m).filter (fun z => ∀ b ∈ E, z b = true)).card =
      (n - E.card).choose (m - E.card) := by
  have hcard_compl : ((Finset.univ : Finset (Fin n)) \ E).card = n - E.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ E), Finset.card_fin]
  rw [← hcard_compl, ← Finset.card_powersetCard]
  apply Finset.card_bij
    (fun z _ => (Finset.univ.filter (fun b => z b = true)) \ E)
  · intro z hz
    have hzL := (Finset.mem_filter.mp hz).1
    have hzE := (Finset.mem_filter.mp hz).2
    have hzm := (Finset.mem_filter.mp hzL).2
    have hEsub : E ⊆ Finset.univ.filter (fun b => z b = true) := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzE b hb⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro b hb
      have ⟨_, hb2⟩ := Finset.mem_sdiff.mp hb
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb2⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEsub, hzm]
  · intro z₁ hz₁ z₂ hz₂ heq
    have hE₁ : ∀ b ∈ E, z₁ b = true := (Finset.mem_filter.mp hz₁).2
    have hE₂ : ∀ b ∈ E, z₂ b = true := (Finset.mem_filter.mp hz₂).2
    funext b
    by_cases hbE : b ∈ E
    · rw [hE₁ b hbE, hE₂ b hbE]
    · have hiff : b ∈ (Finset.univ.filter (fun x => z₁ x = true)) \ E ↔
          b ∈ (Finset.univ.filter (fun x => z₂ x = true)) \ E := by rw [heq]
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hbE,
        not_false_eq_true, and_true] at hiff
      cases h1 : z₁ b <;> cases h2 : z₂ b <;> simp_all
  · intro T hT
    have ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hdisj : Disjoint T E := by
      rw [Finset.disjoint_left]
      intro b hbT hbE
      exact (Finset.mem_sdiff.mp (hTsub hbT)).2 hbE
    refine ⟨fun b => decide (b ∈ T ∪ E), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfeq : Finset.univ.filter (fun b => decide (b ∈ T ∪ E) = true) = T ∪ E := by
          ext b; simp
        rw [hfeq, Finset.card_union_of_disjoint hdisj, hTcard]
        omega
      · intro b hb
        simp [hb]
    · ext b
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_union]
      constructor
      · rintro ⟨hbT | hbE, hbnotE⟩
        · exact hbT
        · exact absurd hbE hbnotE
      · intro hbT
        exact ⟨Or.inl hbT, Finset.disjoint_left.mp hdisj hbT⟩

private lemma card_levelSet (n m : ℕ) : (levelSet n m).card = n.choose m := by
  have h := card_levelSet_with (n := n) (m := m) (∅ : Finset (Fin n)) (Nat.zero_le m)
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
    Finset.card_empty, Nat.sub_zero] at h
  exact h

private lemma choose_sub_mul_desc (n m s : ℕ) (hsm : s ≤ m) (hmn : m ≤ n) :
    (n - s).choose (m - s) * n.descFactorial s = n.choose m * m.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsm' : s ≤ m := by omega
    have hih := ih hsm'
    have hstep : (n - s) * (n - (s + 1)).choose (m - (s + 1)) =
        (n - s).choose (m - s) * (m - s) := by
      set a := n - (s + 1)
      set b := m - (s + 1)
      have ha : a + 1 = n - s := by omega
      have hb : b + 1 = m - s := by omega
      have hba : b ≤ a := by omega
      have h1 := Nat.choose_mul_factorial_mul_factorial hba
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : b + 1 ≤ a + 1)
      have hsub : a + 1 - (b + 1) = a - b := by omega
      rw [hsub, Nat.factorial_succ a, Nat.factorial_succ b] at h2
      have hpos : 0 < b.factorial * (a - b).factorial :=
        Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos (a - b))
      have heq : (a + 1) * a.choose b * (b.factorial * (a - b).factorial) =
          (a + 1).choose (b + 1) * (b + 1) * (b.factorial * (a - b).factorial) := by
        calc (a + 1) * a.choose b * (b.factorial * (a - b).factorial)
            = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by ring
          _ = (a + 1) * a.factorial := by rw [h1]
          _ = (a + 1).choose (b + 1) * ((b + 1) * b.factorial) * (a - b).factorial := h2.symm
          _ = (a + 1).choose (b + 1) * (b + 1) * (b.factorial * (a - b).factorial) := by ring
      have hcan := Nat.eq_of_mul_eq_mul_right hpos heq
      rw [← ha, ← hb]
      exact hcan
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc (n - (s + 1)).choose (m - (s + 1)) * ((n - s) * n.descFactorial s)
        = ((n - s) * (n - (s + 1)).choose (m - (s + 1))) * n.descFactorial s := by ring
      _ = ((n - s).choose (m - s) * (m - s)) * n.descFactorial s := by rw [hstep]
      _ = ((n - s).choose (m - s) * n.descFactorial s) * (m - s) := by ring
      _ = (n.choose m * m.descFactorial s) * (m - s) := by rw [hih]
      _ = n.choose m * ((m - s) * m.descFactorial s) := by ring

private lemma desc_mul_pow_le (n m s : ℕ) (hmn : m ≤ n) :
    m.descFactorial s * n ^ s ≤ m ^ s * n.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (m - s) * n ≤ m * (n - s) := by
      by_cases hsm : s ≤ m
      · have hsn : s ≤ n := by omega
        zify [hsm, hsn]
        nlinarith
      · have : m - s = 0 := by omega
        simp [this]
    calc (m - s) * m.descFactorial s * (n ^ s * n)
        = ((m - s) * n) * (m.descFactorial s * n ^ s) := by ring
      _ ≤ (m * (n - s)) * (m ^ s * n.descFactorial s) := Nat.mul_le_mul h1 ih
      _ = m ^ s * m * ((n - s) * n.descFactorial s) := by ring

private lemma desc_le_pow (n s : ℕ) : n.descFactorial s ≤ n ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    calc (n - s) * n.descFactorial s
        ≤ n * n ^ s := Nat.mul_le_mul (Nat.sub_le n s) ih
      _ = n ^ s * n := Nat.mul_comm _ _

private lemma pow_sub_le_desc (n s : ℕ) : (n - s) ^ s ≤ n.descFactorial s := by
  have hgen : ∀ t : ℕ, t ≤ s → (n - s) ^ t ≤ n.descFactorial t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro hts
      rw [pow_succ, Nat.descFactorial_succ]
      calc (n - s) ^ t * (n - s)
          = (n - s) * (n - s) ^ t := Nat.mul_comm _ _
        _ ≤ (n - t) * n.descFactorial t :=
            Nat.mul_le_mul (Nat.sub_le_sub_left (by omega) n) (ih (by omega))
  exact hgen s le_rfl

private lemma choose_sub_le_real {n m s : ℕ} {p : ℝ}
    (hsm : s ≤ m) (hmn : m ≤ n) (hn : 0 < n) (hp : (m : ℝ) ≤ p * (n : ℝ)) :
    ((n - s).choose (m - s) : ℝ) ≤ (n.choose m : ℝ) * p ^ s := by
  have hdesc_pos : 0 < n.descFactorial s := by
    rw [Nat.descFactorial_pos]
    omega
  have hnat : (n - s).choose (m - s) * n ^ s ≤ n.choose m * m ^ s := by
    have h1 := choose_sub_mul_desc n m s hsm hmn
    have h2 := desc_mul_pow_le n m s hmn
    have h3 : (n - s).choose (m - s) * n ^ s * n.descFactorial s ≤
        n.choose m * m ^ s * n.descFactorial s := by
      calc (n - s).choose (m - s) * n ^ s * n.descFactorial s
          = ((n - s).choose (m - s) * n.descFactorial s) * n ^ s := by ring
        _ = n.choose m * (m.descFactorial s * n ^ s) := by rw [h1]; ring
        _ ≤ n.choose m * (m ^ s * n.descFactorial s) := Nat.mul_le_mul_left _ h2
        _ = n.choose m * m ^ s * n.descFactorial s := by ring
    exact Nat.le_of_mul_le_mul_right h3 hdesc_pos
  have hreal : ((n - s).choose (m - s) : ℝ) * (n : ℝ) ^ s ≤
      (n.choose m : ℝ) * (m : ℝ) ^ s := by
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos (Nat.cast_pos.mpr hn) s
  have hm_pow : (m : ℝ) ^ s ≤ (p * (n : ℝ)) ^ s :=
    pow_le_pow_left₀ (Nat.cast_nonneg m) hp s
  have hcomb : ((n - s).choose (m - s) : ℝ) * (n : ℝ) ^ s ≤
      (n.choose m : ℝ) * p ^ s * (n : ℝ) ^ s := by
    calc ((n - s).choose (m - s) : ℝ) * (n : ℝ) ^ s
        ≤ (n.choose m : ℝ) * (m : ℝ) ^ s := hreal
      _ ≤ (n.choose m : ℝ) * (p * (n : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_left hm_pow (Nat.cast_nonneg _)
      _ = (n.choose m : ℝ) * p ^ s * (n : ℝ) ^ s := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right hcomb hn_pos

private lemma bernoulli_sub (x : ℝ) (hx1 : x ≤ 1) (s : ℕ) :
    1 - (s : ℝ) * x ≤ (1 - x) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (s : ℝ) * x) * (1 - x) ≤ (1 - x) ^ s * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (s : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma choose_sub_ge_real {n m s : ℕ} {p : ℝ}
    (hsm : s ≤ m) (hmn : m ≤ n) (hn : 0 < n) (hp_pos : 0 < p)
    (hpn : p * (n : ℝ) < (m : ℝ) + 1) (hs_small : ((s : ℝ) + 1) ≤ p * (n : ℝ)) :
    (n.choose m : ℝ) * p ^ s * (1 - (s : ℝ) * ((s : ℝ) + 1) / (p * (n : ℝ))) ≤
      ((n - s).choose (m - s) : ℝ) := by
  have hnat : n.choose m * (m - s) ^ s ≤ (n - s).choose (m - s) * n ^ s := by
    calc n.choose m * (m - s) ^ s
        ≤ n.choose m * m.descFactorial s := Nat.mul_le_mul_left _ (pow_sub_le_desc m s)
      _ = (n - s).choose (m - s) * n.descFactorial s := (choose_sub_mul_desc n m s hsm hmn).symm
      _ ≤ (n - s).choose (m - s) * n ^ s := Nat.mul_le_mul_left _ (desc_le_pow n s)
  have hreal : (n.choose m : ℝ) * ((m - s : ℕ) : ℝ) ^ s ≤
      ((n - s).choose (m - s) : ℝ) * (n : ℝ) ^ s := by
    exact_mod_cast hnat
  have hpn_pos : 0 < p * (n : ℝ) := mul_pos hp_pos (Nat.cast_pos.mpr hn)
  set x : ℝ := ((s : ℝ) + 1) / (p * (n : ℝ))
  have hx1 : x ≤ 1 := by
    rw [div_le_one hpn_pos]
    exact hs_small
  have hms_cast : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub hsm
  have hbase : p * (n : ℝ) * (1 - x) ≤ ((m - s : ℕ) : ℝ) := by
    rw [hms_cast]
    have hxmul : p * (n : ℝ) * x = (s : ℝ) + 1 := by
      dsimp [x]
      field_simp [ne_of_gt hpn_pos]
    linarith
  have hbase_nn : 0 ≤ p * (n : ℝ) * (1 - x) := mul_nonneg (le_of_lt hpn_pos) (by linarith)
  have hpow_ge : (p * (n : ℝ)) ^ s * (1 - (s : ℝ) * x) ≤ ((m - s : ℕ) : ℝ) ^ s := by
    calc (p * (n : ℝ)) ^ s * (1 - (s : ℝ) * x)
        ≤ (p * (n : ℝ)) ^ s * (1 - x) ^ s :=
          mul_le_mul_of_nonneg_left (bernoulli_sub x hx1 s) (pow_nonneg (le_of_lt hpn_pos) s)
      _ = (p * (n : ℝ) * (1 - x)) ^ s := (mul_pow _ _ _).symm
      _ ≤ ((m - s : ℕ) : ℝ) ^ s := pow_le_pow_left₀ hbase_nn hbase s
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos (Nat.cast_pos.mpr hn) s
  have hcomb : (n.choose m : ℝ) * p ^ s * (1 - (s : ℝ) * x) * (n : ℝ) ^ s ≤
      ((n - s).choose (m - s) : ℝ) * (n : ℝ) ^ s := by
    calc (n.choose m : ℝ) * p ^ s * (1 - (s : ℝ) * x) * (n : ℝ) ^ s
        = (n.choose m : ℝ) * ((p * (n : ℝ)) ^ s * (1 - (s : ℝ) * x)) := by rw [mul_pow]; ring
      _ ≤ (n.choose m : ℝ) * ((m - s : ℕ) : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
      _ ≤ ((n - s).choose (m - s) : ℝ) * (n : ℝ) ^ s := hreal
  have hres := le_of_mul_le_mul_right hcomb hn_pos
  have hxeq : (s : ℝ) * x = (s : ℝ) * ((s : ℝ) + 1) / (p * (n : ℝ)) := by
    dsimp [x]; ring
  rw [hxeq] at hres
  exact hres

private lemma choose_le_pow_self (N k : ℕ) : N.choose k ≤ N ^ k := by
  have h1 : N.choose k * k.factorial = N.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  have h2 : k.factorial ≥ 1 := Nat.factorial_pos k
  have h3 : N.choose k ≤ N.choose k * k.factorial := Nat.le_mul_of_pos_right _ h2
  exact h3.trans (h1.le.trans (desc_le_pow N k))

private lemma pow_le_choose_mul (N k : ℕ) (hNk : 2 * k ≤ N) :
    N ^ k ≤ (2 ^ k * k.factorial) * N.choose k := by
  have h1 : N.choose k * k.factorial = N.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  have h2 : N ≤ 2 * (N - k) := by omega
  calc N ^ k
      ≤ (2 * (N - k)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ k * (N - k) ^ k := mul_pow 2 (N - k) k
    _ ≤ 2 ^ k * N.descFactorial k := Nat.mul_le_mul_left _ (pow_sub_le_desc N k)
    _ = 2 ^ k * (N.choose k * k.factorial) := by rw [h1]
    _ = (2 ^ k * k.factorial) * N.choose k := by ring

private lemma choose_shift_ge (N k : ℕ) (hNk : 2 * k ≤ N) :
    N.choose k * (N - 2 * k) ^ k ≤ (N - k).choose k * N ^ k := by
  have h1 : (N - k).choose k * k.factorial = (N - k).descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  have h2 : N.choose k * k.factorial = N.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
  have h3 : N.choose k * (N - k).descFactorial k = (N - k).choose k * N.descFactorial k := by
    have := congrArg (· * (N - k).choose k) h2
    have h4 : N.choose k * k.factorial * (N - k).choose k =
        N.choose k * ((N - k).choose k * k.factorial) := by ring
    rw [h4, h1] at this
    have h5 : N.descFactorial k * (N - k).choose k = (N - k).choose k * N.descFactorial k :=
      Nat.mul_comm _ _
    exact this.trans h5
  have hsub : N - k - k = N - 2 * k := by omega
  calc N.choose k * (N - 2 * k) ^ k
      = N.choose k * (N - k - k) ^ k := by rw [hsub]
    _ ≤ N.choose k * (N - k).descFactorial k := Nat.mul_le_mul_left _ (pow_sub_le_desc (N - k) k)
    _ = (N - k).choose k * N.descFactorial k := h3
    _ ≤ (N - k).choose k * N ^ k := Nat.mul_le_mul_left _ (desc_le_pow N k)

private lemma card_distinct_triples {α : Type*} [DecidableEq α] (S : Finset α) :
    ((S ×ˢ (S ×ˢ S)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card =
      S.card * (S.card - 1) * (S.card - 2) := by
  rw [Finset.card_filter, Finset.sum_product]
  have hinner : ∀ a ∈ S,
      ∑ p ∈ S ×ˢ S, (if a ≠ p.1 ∧ a ≠ p.2 ∧ p.1 ≠ p.2 then 1 else 0) =
        (S.card - 1) * (S.card - 2) := by
    intro a ha
    rw [Finset.sum_product]
    have h1 : ∀ b ∈ S,
        ∑ c ∈ S, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) =
          if b ∈ S.erase a then ((S.erase a).erase b).card else 0 := by
      intro b hb
      by_cases hba : b = a
      · subst hba
        simp
      · have hmem : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
        simp only [hmem, ite_true, ← Finset.card_filter]
        congr 1
        ext c
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hc, _, hac, hbc⟩
          exact ⟨Ne.symm hbc, Ne.symm hac, hc⟩
        · rintro ⟨hcb, hca, hc⟩
          exact ⟨hc, Ne.symm hba, Ne.symm hca, Ne.symm hcb⟩
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ b ∈ S, (if b ∈ S.erase a then ((S.erase a).erase b).card else 0) =
        ∑ b ∈ S.erase a, ((S.erase a).erase b).card := by
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [h2]
    have h3 : ∀ b ∈ S.erase a, ((S.erase a).erase b).card = S.card - 2 := by
      intro b hb
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      omega
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]

private lemma card_disjoint_pairs {N k : ℕ} (hk : 1 ≤ k) :
    (((Finset.univ : Finset (Fin N)).powersetCard k).offDiag.filter
      (fun p => Disjoint p.1 p.2)).card = N.choose k * (N - k).choose k := by
  set Kset := (Finset.univ : Finset (Fin N)).powersetCard k
  rw [Finset.card_filter]
  have hoff : ∑ p ∈ Kset.offDiag, (if Disjoint p.1 p.2 then 1 else 0) =
      ∑ K₁ ∈ Kset, ∑ K₂ ∈ Kset, (if K₁ ≠ K₂ ∧ Disjoint K₁ K₂ then 1 else 0) := by
    have hoff_eq : Kset.offDiag = (Kset ×ˢ Kset).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨K₁, K₂⟩
      simp [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product, and_assoc]
    rw [hoff_eq, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro K₁ _
    apply Finset.sum_congr rfl
    intro K₂ _
    by_cases h : K₁ ≠ K₂ <;> simp [h]
  rw [hoff]
  have hinner : ∀ K₁ ∈ Kset,
      ∑ K₂ ∈ Kset, (if K₁ ≠ K₂ ∧ Disjoint K₁ K₂ then 1 else 0) = (N - k).choose k := by
    intro K₁ hK₁
    have hcard1 : K₁.card = k := (Finset.mem_powersetCard.mp hK₁).2
    rw [← Finset.card_filter]
    have hfeq : Kset.filter (fun K₂ => K₁ ≠ K₂ ∧ Disjoint K₁ K₂) =
        ((Finset.univ : Finset (Fin N)) \ K₁).powersetCard k := by
      ext K₂
      simp only [Kset, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hcard2, _, hdisj⟩
        refine ⟨?_, hcard2⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hx⟩
      · rintro ⟨hsub, hcard2⟩
        have hdisj : Disjoint K₁ K₂ := by
          rw [Finset.disjoint_right]
          intro x hx
          exact (Finset.mem_sdiff.mp (hsub hx)).2
        have hne : K₁ ≠ K₂ := by
          intro heq
          subst heq
          have hne_emp : K₁.Nonempty := Finset.card_pos.mp (by omega)
          rcases hne_emp with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisj hx hx
        exact ⟨hcard2, hne, hdisj⟩
    rw [hfeq, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ K₁), Finset.card_fin, hcard1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_fin]

private lemma ie3_pointwise (x : ℕ) :
    6 * (if 1 ≤ x then (1 : ℝ) else 0) ≤
      6 * (x : ℝ) - 3 * ((x * (x - 1) : ℕ) : ℝ) + ((x * (x - 1) * (x - 2) : ℕ) : ℝ) := by
  rcases x with _ | _ | _ | x
  · norm_num
  · norm_num
  · norm_num
  · have hge : 1 ≤ x + 3 := by omega
    have h1 : x + 3 - 1 = x + 2 := by omega
    have h2 : x + 3 - 2 = x + 1 := by omega
    simp only [hge, ite_true, h1, h2]
    push_cast
    have hnn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    nlinarith [sq_nonneg (x : ℝ)]

private lemma overlapping_term_le {N k v e Mbound : ℕ} {p : ℝ}
    (hk : 3 ≤ k) (hNk : 2 * k ≤ N) (hp0 : 0 ≤ p)
    (hchoose : (N.choose k : ℝ) * p ^ (k * (k - 1) / 2) = 1)
    (he_ge : (k - 1) * v + 1 ≤ 2 * e) (he_le : e ≤ 3 * (k * (k - 1) / 2))
    (hMpos : 0 < Mbound)
    (hNbig : (2 ^ k * k.factorial) ^ (6 * (k * (k - 1) / 2)) *
      Mbound ^ (2 * (k * (k - 1) / 2)) ≤ N) :
    (N : ℝ) ^ v * p ^ e ≤ 1 / (Mbound : ℝ) := by
  set d := k * (k - 1) / 2
  have h2d : 2 * d = k * (k - 1) := two_mul_edge_div k
  have hd_pos : 0 < 2 * d := by
    have : 6 ≤ k * (k - 1) := by
      have : 2 ≤ k - 1 := by omega
      nlinarith
    omega
  have hM_pos_r : (0 : ℝ) < (Mbound : ℝ) := Nat.cast_pos.mpr hMpos
  rw [le_div_iff₀ hM_pos_r]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC_pow_pos : (0 : ℝ) < (N.choose k : ℝ) ^ (2 * e) := pow_pos hC_pos (2 * e)
  set Kconst : ℕ := 2 ^ k * k.factorial
  have hK1 : (1 : ℝ) ≤ (Kconst : ℝ) := by
    have : 1 ≤ Kconst := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos k)
    exact_mod_cast this
  have hKpow_pos : (0 : ℝ) < (Kconst : ℝ) ^ (6 * d) := pow_pos (by linarith) (6 * d)
  have hpow_goal : ((N : ℝ) ^ v * p ^ e * (Mbound : ℝ)) ^ (2 * d) ≤ (1 : ℝ) ^ (2 * d) := by
    rw [one_pow]
    have hmul_C : ((N : ℝ) ^ v * p ^ e * (Mbound : ℝ)) ^ (2 * d) * (N.choose k : ℝ) ^ (2 * e) =
        (N : ℝ) ^ (k * (k - 1) * v) * (Mbound : ℝ) ^ (2 * d) := by
      have hp_eq : (p ^ e) ^ (2 * d) * (N.choose k : ℝ) ^ (2 * e) = 1 := by
        calc (p ^ e) ^ (2 * d) * (N.choose k : ℝ) ^ (2 * e)
            = (p ^ d) ^ (2 * e) * (N.choose k : ℝ) ^ (2 * e) := by
                rw [← pow_mul, ← pow_mul]
                congr 1
                ring
          _ = ((N.choose k : ℝ) * p ^ d) ^ (2 * e) := by rw [mul_pow]; ring
          _ = 1 := by rw [hchoose, one_pow]
      calc ((N : ℝ) ^ v * p ^ e * (Mbound : ℝ)) ^ (2 * d) * (N.choose k : ℝ) ^ (2 * e)
          = ((N : ℝ) ^ v) ^ (2 * d) * ((p ^ e) ^ (2 * d) * (N.choose k : ℝ) ^ (2 * e)) *
              (Mbound : ℝ) ^ (2 * d) := by rw [mul_pow, mul_pow]; ring
        _ = (N : ℝ) ^ (v * (2 * d)) * 1 * (Mbound : ℝ) ^ (2 * d) := by rw [← pow_mul, hp_eq]
        _ = (N : ℝ) ^ (k * (k - 1) * v) * (Mbound : ℝ) ^ (2 * d) := by
            rw [mul_one, h2d, mul_comm v]
    have hnat_C : (N : ℝ) ^ k ≤ (Kconst : ℝ) * (N.choose k : ℝ) := by
      exact_mod_cast pow_le_choose_mul N k hNk
    have hpow_C : (N : ℝ) ^ (k * (2 * e)) ≤ (Kconst : ℝ) ^ (2 * e) * (N.choose k : ℝ) ^ (2 * e) := by
      calc (N : ℝ) ^ (k * (2 * e))
          = ((N : ℝ) ^ k) ^ (2 * e) := by rw [pow_mul]
        _ ≤ ((Kconst : ℝ) * (N.choose k : ℝ)) ^ (2 * e) :=
            pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg N) k) hnat_C (2 * e)
        _ = (Kconst : ℝ) ^ (2 * e) * (N.choose k : ℝ) ^ (2 * e) := mul_pow _ _ _
    have hexp_le : k * (k - 1) * v + 1 ≤ k * (2 * e) := by
      have h1 : k * ((k - 1) * v + 1) ≤ k * (2 * e) := Nat.mul_le_mul_left k he_ge
      have h2 : k * (k - 1) * v + k = k * ((k - 1) * v + 1) := by ring
      omega
    have hNpow_le : (N : ℝ) ^ (k * (k - 1) * v) * (N : ℝ) ≤ (N : ℝ) ^ (k * (2 * e)) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hN1 hexp_le
    have hKpow_le : (Kconst : ℝ) ^ (2 * e) ≤ (Kconst : ℝ) ^ (6 * d) :=
      pow_le_pow_right₀ hK1 (by omega)
    have hNbig_r : (Kconst : ℝ) ^ (6 * d) * (Mbound : ℝ) ^ (2 * d) ≤ (N : ℝ) := by
      exact_mod_cast hNbig
    have hchain : (Kconst : ℝ) ^ (6 * d) *
        (((N : ℝ) ^ v * p ^ e * (Mbound : ℝ)) ^ (2 * d) * (N.choose k : ℝ) ^ (2 * e)) ≤
        (Kconst : ℝ) ^ (6 * d) * (N.choose k : ℝ) ^ (2 * e) := by
      rw [hmul_C]
      calc (Kconst : ℝ) ^ (6 * d) * ((N : ℝ) ^ (k * (k - 1) * v) * (Mbound : ℝ) ^ (2 * d))
          = (N : ℝ) ^ (k * (k - 1) * v) * ((Kconst : ℝ) ^ (6 * d) * (Mbound : ℝ) ^ (2 * d)) := by ring
        _ ≤ (N : ℝ) ^ (k * (k - 1) * v) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hNbig_r (pow_nonneg (Nat.cast_nonneg N) _)
        _ ≤ (N : ℝ) ^ (k * (2 * e)) := hNpow_le
        _ ≤ (Kconst : ℝ) ^ (2 * e) * (N.choose k : ℝ) ^ (2 * e) := hpow_C
        _ ≤ (Kconst : ℝ) ^ (6 * d) * (N.choose k : ℝ) ^ (2 * e) :=
            mul_le_mul_of_nonneg_right hKpow_le (le_of_lt hC_pow_pos)
    have hcancel1 := le_of_mul_le_mul_left hchain hKpow_pos
    have hcancel2 : ((N : ℝ) ^ v * p ^ e * (Mbound : ℝ)) ^ (2 * d) * (N.choose k : ℝ) ^ (2 * e) ≤
        1 * (N.choose k : ℝ) ^ (2 * e) := by simpa using hcancel1
    exact le_of_mul_le_mul_right hcancel2 hC_pow_pos
  have hlhs_nn : 0 ≤ (N : ℝ) ^ v * p ^ e * (Mbound : ℝ) := by positivity
  exact le_of_pow_le_pow_left₀ (ne_of_gt hd_pos) zero_le_one hpow_goal

private def cliqueCount (N k : ℕ) (z : Fin (N * (N - 1) / 2) → Bool) : ℕ :=
  (((Finset.univ : Finset (Fin N)).powersetCard k).filter
    (fun K => ∀ b ∈ cliqueEdges K, z b = true)).card

private lemma pn_ge_quarter_N {N k : ℕ} {p : ℝ}
    (hk : 3 ≤ k) (hN2 : 2 ≤ N) (hp0 : 0 ≤ p)
    (hchoose : (N.choose k : ℝ) * p ^ (k * (k - 1) / 2) = 1) :
    (N : ℝ) ≤ 4 * (p * ((N * (N - 1) / 2 : ℕ) : ℝ)) := by
  set d := k * (k - 1) / 2
  set n := N * (N - 1) / 2
  have h2d : 2 * d = k * (k - 1) := two_mul_edge_div k
  have h2n : 2 * n = N * (N - 1) := two_mul_edge_div N
  have hd_pos : 0 < d := by
    have : 6 ≤ k * (k - 1) := by
      have : 2 ≤ k - 1 := by omega
      nlinarith
    omega
  have hN2_le_4n : N ^ 2 ≤ 4 * n := by
    have h1 : N ≤ 2 * (N - 1) := by omega
    have h2 : N * N ≤ 2 * (N * (N - 1)) := by
      calc N * N ≤ N * (2 * (N - 1)) := Nat.mul_le_mul_left N h1
        _ = 2 * (N * (N - 1)) := by ring
    have h3 : N ^ 2 = N * N := sq N
    omega
  have hexp : k + d ≤ 2 * d := by
    have : 2 * k ≤ k * (k - 1) := by
      have : 2 ≤ k - 1 := by omega
      nlinarith
    omega
  have hnat : N ^ d * N.choose k ≤ (4 * n) ^ d := by
    calc N ^ d * N.choose k
        ≤ N ^ d * N ^ k := Nat.mul_le_mul_left _ (choose_le_pow_self N k)
      _ = N ^ (d + k) := (pow_add N d k).symm
      _ ≤ N ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (N ^ 2) ^ d := by rw [pow_mul]
      _ ≤ (4 * n) ^ d := Nat.pow_le_pow_left hN2_le_4n d
  have hreal : (N : ℝ) ^ d * (N.choose k : ℝ) ≤ (4 * (n : ℝ)) ^ d := by
    exact_mod_cast hnat
  have hpow : (N : ℝ) ^ d ≤ (4 * (p * (n : ℝ))) ^ d := by
    calc (N : ℝ) ^ d
        = (N : ℝ) ^ d * ((N.choose k : ℝ) * p ^ d) := by rw [hchoose, mul_one]
      _ = ((N : ℝ) ^ d * (N.choose k : ℝ)) * p ^ d := by ring
      _ ≤ (4 * (n : ℝ)) ^ d * p ^ d := mul_le_mul_of_nonneg_right hreal (pow_nonneg hp0 d)
      _ = (4 * (p * (n : ℝ))) ^ d := by rw [← mul_pow]; ring
  exact le_of_pow_le_pow_left₀ (ne_of_gt hd_pos) (by positivity) hpow

private lemma circuit_support_prob_le {N k s : ℕ} {p : ℝ}
    (hk : 3 ≤ k) (hNk : 2 * k ≤ N)
    (hchoose : (N.choose k : ℝ) * p ^ (k * (k - 1) / 2) = 1)
    (hs_lt : (s : ℝ) ^ k < (N : ℝ))
    (hNcirc : 100 ^ (2 * (k * (k - 1) / 2)) * 3 ^ (2 * (k * (k - 1) / 2)) *
      (2 ^ k * k.factorial) ^ 2 ≤ N) :
    ((2 * s + 1 : ℕ) : ℝ) * p ≤ 1 / 100 := by
  set d := k * (k - 1) / 2
  have h2d : 2 * d = k * (k - 1) := two_mul_edge_div k
  have hd_pos : 0 < 2 * d := by
    have : 6 ≤ k * (k - 1) := by
      have : 2 ≤ k - 1 := by omega
      nlinarith
    omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have h2s1_k : ((2 * s + 1 : ℕ) : ℝ) ^ k ≤ (3 : ℝ) ^ k * (N : ℝ) := by
    cases s with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, one_pow]
      have h3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    | succ s' =>
      have hle3 : ((2 * (s' + 1) + 1 : ℕ) : ℝ) ≤ 3 * ((s' + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((2 * (s' + 1) + 1 : ℕ) : ℝ) ^ k
          ≤ (3 * ((s' + 1 : ℕ) : ℝ)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hle3 k
        _ = (3 : ℝ) ^ k * ((s' + 1 : ℕ) : ℝ) ^ k := mul_pow _ _ _
        _ ≤ (3 : ℝ) ^ k * (N : ℝ) :=
            mul_le_mul_of_nonneg_left (le_of_lt hs_lt) (pow_nonneg (by norm_num) k)
  have h2s1_2d : ((2 * s + 1 : ℕ) : ℝ) ^ (2 * d) ≤ (3 : ℝ) ^ (2 * d) * (N : ℝ) ^ (k - 1) := by
    calc ((2 * s + 1 : ℕ) : ℝ) ^ (2 * d)
        = (((2 * s + 1 : ℕ) : ℝ) ^ k) ^ (k - 1) := by rw [← pow_mul, h2d]
      _ ≤ ((3 : ℝ) ^ k * (N : ℝ)) ^ (k - 1) :=
          pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) k) h2s1_k (k - 1)
      _ = (3 : ℝ) ^ (2 * d) * (N : ℝ) ^ (k - 1) := by rw [mul_pow, ← pow_mul, h2d]
  have hC_pos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC2_pos : (0 : ℝ) < (N.choose k : ℝ) ^ 2 := pow_pos hC_pos 2
  have hnat_C : (N : ℝ) ^ k ≤ ((2 ^ k * k.factorial : ℕ) : ℝ) * (N.choose k : ℝ) := by
    exact_mod_cast pow_le_choose_mul N k hNk
  have hC2_ge : (N : ℝ) ^ (2 * k) ≤ ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 * (N.choose k : ℝ) ^ 2 := by
    calc (N : ℝ) ^ (2 * k)
        = ((N : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (((2 ^ k * k.factorial : ℕ) : ℝ) * (N.choose k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg N) k) hnat_C 2
      _ = ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 * (N.choose k : ℝ) ^ 2 := mul_pow _ _ _
  have hK2_pos : (0 : ℝ) < ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 := by
    have : 0 < 2 ^ k * k.factorial := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos k)
    exact pow_pos (Nat.cast_pos.mpr this) 2
  have hNcirc_r : (100 : ℝ) ^ (2 * d) * (3 : ℝ) ^ (2 * d) *
      ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast hNcirc
  have hpow_goal : (((2 * s + 1 : ℕ) : ℝ) * p) ^ (2 * d) ≤ (1 / 100 : ℝ) ^ (2 * d) := by
    have hp2d : p ^ (2 * d) * (N.choose k : ℝ) ^ 2 = 1 := by
      calc p ^ (2 * d) * (N.choose k : ℝ) ^ 2
          = (p ^ d) ^ 2 * (N.choose k : ℝ) ^ 2 := by rw [← pow_mul, mul_comm d 2]
        _ = ((N.choose k : ℝ) * p ^ d) ^ 2 := by rw [mul_pow]; ring
        _ = 1 := by rw [hchoose, one_pow]
    have hstep1 : (((2 * s + 1 : ℕ) : ℝ) * p) ^ (2 * d) * (N.choose k : ℝ) ^ 2 ≤
        (3 : ℝ) ^ (2 * d) * (N : ℝ) ^ (k - 1) := by
      rw [mul_pow, mul_assoc, hp2d, mul_one]
      exact h2s1_2d
    have hstep2 : (100 : ℝ) ^ (2 * d) * ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 *
        ((((2 * s + 1 : ℕ) : ℝ) * p) ^ (2 * d) * (N.choose k : ℝ) ^ 2) ≤
        ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 * (N.choose k : ℝ) ^ 2 := by
      calc (100 : ℝ) ^ (2 * d) * ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 *
            ((((2 * s + 1 : ℕ) : ℝ) * p) ^ (2 * d) * (N.choose k : ℝ) ^ 2)
          ≤ (100 : ℝ) ^ (2 * d) * ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 *
            ((3 : ℝ) ^ (2 * d) * (N : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = ((100 : ℝ) ^ (2 * d) * (3 : ℝ) ^ (2 * d) *
              ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2) * (N : ℝ) ^ (k - 1) := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right hNcirc_r (pow_nonneg (Nat.cast_nonneg N) _)
        _ = (N : ℝ) ^ (k - 1 + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (N : ℝ) ^ (2 * k) := pow_le_pow_right₀ hN1 (by omega)
        _ ≤ ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 * (N.choose k : ℝ) ^ 2 := hC2_ge
    have hstep3 : (100 : ℝ) ^ (2 * d) * (((2 * s + 1 : ℕ) : ℝ) * p) ^ (2 * d) ≤ 1 := by
      have hpos : 0 < ((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 * (N.choose k : ℝ) ^ 2 :=
        mul_pos hK2_pos hC2_pos
      have hre : (100 : ℝ) ^ (2 * d) * (((2 * s + 1 : ℕ) : ℝ) * p) ^ (2 * d) *
          (((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 * (N.choose k : ℝ) ^ 2) ≤
          1 * (((2 ^ k * k.factorial : ℕ) : ℝ) ^ 2 * (N.choose k : ℝ) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_right hre hpos
    rw [div_pow, one_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (100 : ℝ) ^ (2 * d))]
    linarith
  exact le_of_pow_le_pow_left₀ (ne_of_gt hd_pos) (by positivity) hpow_goal

private lemma sum_overlapping_pairs_le {N k Mbound : ℕ} {p : ℝ}
    (hk : 3 ≤ k) (hNk : 2 * k ≤ N) (hp0 : 0 ≤ p)
    (hchoose : (N.choose k : ℝ) * p ^ (k * (k - 1) / 2) = 1)
    (hMpos : 0 < Mbound)
    (hNbig : (2 ^ k * k.factorial) ^ (6 * (k * (k - 1) / 2)) *
      Mbound ^ (2 * (k * (k - 1) / 2)) ≤ N) :
    ∑ q ∈ (((Finset.univ : Finset (Fin N)).powersetCard k).offDiag.filter
        (fun q => ¬ Disjoint q.1 q.2)),
      p ^ (cliqueEdges q.1 ∪ cliqueEdges q.2).card ≤
      ((2 * k + 1 : ℕ) : ℝ) * ((4 ^ (2 * k) : ℕ) : ℝ) / (Mbound : ℝ) := by
  set Kset := (Finset.univ : Finset (Fin N)).powersetCard k
  set Op := Kset.offDiag.filter (fun q => ¬ Disjoint q.1 q.2)
  set Vset := (Finset.univ : Finset (Finset (Fin N))).filter (fun V => V.card ≤ 2 * k)
  have hmaps : ∀ q ∈ Op, q.1 ∪ q.2 ∈ Vset := by
    intro q hq
    have hq1 := Finset.mem_offDiag.mp (Finset.mem_filter.mp hq).1
    have hc1 := (Finset.mem_powersetCard.mp hq1.1).2
    have hc2 := (Finset.mem_powersetCard.mp hq1.2.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Finset.card_union_le q.1 q.2).trans (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos_r : (0 : ℝ) < (Mbound : ℝ) := Nat.cast_pos.mpr hMpos
  have hfiber : ∀ V ∈ Vset,
      ∑ q ∈ Op.filter (fun q => q.1 ∪ q.2 = V),
        p ^ (cliqueEdges q.1 ∪ cliqueEdges q.2).card ≤
      ((4 ^ (2 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) := by
    intro V hV
    have hVle : V.card ≤ 2 * k := (Finset.mem_filter.mp hV).2
    have hterm : ∀ q ∈ Op.filter (fun q => q.1 ∪ q.2 = V),
        p ^ (cliqueEdges q.1 ∪ cliqueEdges q.2).card ≤
        1 / ((Mbound : ℝ) * (N : ℝ) ^ V.card) := by
      intro q hq
      have hqOp := (Finset.mem_filter.mp hq).1
      have hqV : q.1 ∪ q.2 = V := (Finset.mem_filter.mp hq).2
      have hqOff := Finset.mem_offDiag.mp (Finset.mem_filter.mp hqOp).1
      have hov : ¬ Disjoint q.1 q.2 := (Finset.mem_filter.mp hqOp).2
      have hc1 : q.1.card = k := (Finset.mem_powersetCard.mp hqOff.1).2
      have hc2 : q.2.card = k := (Finset.mem_powersetCard.mp hqOff.2.1).2
      have he_ge : (k - 1) * V.card + 1 ≤ 2 * (cliqueEdges q.1 ∪ cliqueEdges q.2).card := by
        rw [← hqV]
        exact overlapping_pair_edges hc1 hc2 hqOff.2.2 hov
      have he_le : (cliqueEdges q.1 ∪ cliqueEdges q.2).card ≤ 3 * (k * (k - 1) / 2) := by
        calc (cliqueEdges q.1 ∪ cliqueEdges q.2).card
            ≤ (cliqueEdges q.1).card + (cliqueEdges q.2).card := Finset.card_union_le _ _
          _ = k * (k - 1) / 2 + k * (k - 1) / 2 := by rw [card_cliqueEdges, card_cliqueEdges, hc1, hc2]
          _ ≤ 3 * (k * (k - 1) / 2) := by omega
      have hbd := overlapping_term_le hk hNk hp0 hchoose he_ge he_le hMpos hNbig
      rw [le_div_iff₀ (mul_pos hMpos_r (pow_pos hNpos V.card))]
      have hbd' := (le_div_iff₀ hMpos_r).mp hbd
      linarith
    have hsub : Op.filter (fun q => q.1 ∪ q.2 = V) ⊆ V.powerset ×ˢ V.powerset := by
      intro q hq
      have hqV : q.1 ∪ q.2 = V := (Finset.mem_filter.mp hq).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩
      · rw [← hqV]; exact Finset.subset_union_left
      · rw [← hqV]; exact Finset.subset_union_right
    have hcard_fib : (Op.filter (fun q => q.1 ∪ q.2 = V)).card ≤ 4 ^ (2 * k) := by
      calc (Op.filter (fun q => q.1 ∪ q.2 = V)).card
          ≤ (V.powerset ×ˢ V.powerset).card := Finset.card_le_card hsub
        _ = 2 ^ V.card * 2 ^ V.card := by rw [Finset.card_product, Finset.card_powerset]
        _ = 4 ^ V.card := by rw [← mul_pow]; norm_num
        _ ≤ 4 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hVle
    calc ∑ q ∈ Op.filter (fun q => q.1 ∪ q.2 = V),
          p ^ (cliqueEdges q.1 ∪ cliqueEdges q.2).card
        ≤ ∑ _q ∈ Op.filter (fun q => q.1 ∪ q.2 = V),
            (1 / ((Mbound : ℝ) * (N : ℝ) ^ V.card)) := Finset.sum_le_sum hterm
      _ = ((Op.filter (fun q => q.1 ∪ q.2 = V)).card : ℝ) *
            (1 / ((Mbound : ℝ) * (N : ℝ) ^ V.card)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((4 ^ (2 * k) : ℕ) : ℝ) * (1 / ((Mbound : ℝ) * (N : ℝ) ^ V.card)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fib) (by positivity)
      _ = ((4 ^ (2 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) := by ring
  calc ∑ V ∈ Vset, ∑ q ∈ Op.filter (fun q => q.1 ∪ q.2 = V),
        p ^ (cliqueEdges q.1 ∪ cliqueEdges q.2).card
      ≤ ∑ V ∈ Vset, ((4 ^ (2 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) :=
        Finset.sum_le_sum hfiber
    _ = ∑ v ∈ Finset.range (2 * k + 1),
          ∑ V ∈ Vset.filter (fun V => V.card = v),
            ((4 ^ (2 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
        intro V hV
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hV).2; omega)
    _ ≤ ∑ _v ∈ Finset.range (2 * k + 1), (((4 ^ (2 * k) : ℕ) : ℝ) / (Mbound : ℝ)) := by
        apply Finset.sum_le_sum
        intro v hv
        have hfeq : Vset.filter (fun V => V.card = v) =
            (Finset.univ : Finset (Fin N)).powersetCard v := by
          ext V
          have hvle : v ≤ 2 * k := by
            have := Finset.mem_range.mp hv; omega
          simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          constructor
          · rintro ⟨_, hvc⟩; exact hvc
          · intro hvc; exact ⟨hvc.le.trans hvle, hvc⟩
        rw [hfeq]
        have hconst : ∀ V ∈ (Finset.univ : Finset (Fin N)).powersetCard v,
            ((4 ^ (2 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) =
            ((4 ^ (2 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ v) := by
          intro V hV
          rw [(Finset.mem_powersetCard.mp hV).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_fin]
        have hch : (N.choose v : ℝ) ≤ (N : ℝ) ^ v := by exact_mod_cast choose_le_pow_self N v
        have hNv_pos : (0 : ℝ) < (N : ℝ) ^ v := pow_pos hNpos v
        calc (N.choose v : ℝ) * (((4 ^ (2 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ v))
            ≤ (N : ℝ) ^ v * (((4 ^ (2 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ v)) :=
              mul_le_mul_of_nonneg_right hch (by positivity)
          _ = ((4 ^ (2 * k) : ℕ) : ℝ) / (Mbound : ℝ) := by
              field_simp [ne_of_gt hNv_pos, ne_of_gt hMpos_r]
    _ = ((2 * k + 1 : ℕ) : ℝ) * ((4 ^ (2 * k) : ℕ) : ℝ) / (Mbound : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma sum_overlapping_triples_le {N k Mbound : ℕ} {p : ℝ}
    (hk : 3 ≤ k) (hNk : 2 * k ≤ N) (hp0 : 0 ≤ p)
    (hchoose : (N.choose k : ℝ) * p ^ (k * (k - 1) / 2) = 1)
    (hMpos : 0 < Mbound)
    (hNbig : (2 ^ k * k.factorial) ^ (6 * (k * (k - 1) / 2)) *
      Mbound ^ (2 * (k * (k - 1) / 2)) ≤ N) :
    ∑ t ∈ ((((Finset.univ : Finset (Fin N)).powersetCard k ×ˢ
          ((Finset.univ : Finset (Fin N)).powersetCard k ×ˢ
           (Finset.univ : Finset (Fin N)).powersetCard k)).filter
        (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).filter
        (fun t => ¬ Disjoint t.1 t.2.1 ∨ ¬ Disjoint t.1 t.2.2 ∨ ¬ Disjoint t.2.1 t.2.2)),
      p ^ (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card ≤
      ((3 * k + 1 : ℕ) : ℝ) * ((8 ^ (3 * k) : ℕ) : ℝ) / (Mbound : ℝ) := by
  set Kset := (Finset.univ : Finset (Fin N)).powersetCard k
  set T := (Kset ×ˢ (Kset ×ˢ Kset)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  set Ot := T.filter (fun t => ¬ Disjoint t.1 t.2.1 ∨ ¬ Disjoint t.1 t.2.2 ∨ ¬ Disjoint t.2.1 t.2.2)
  set Vset := (Finset.univ : Finset (Finset (Fin N))).filter (fun V => V.card ≤ 3 * k)
  have hmaps : ∀ t ∈ Ot, t.1 ∪ t.2.1 ∪ t.2.2 ∈ Vset := by
    intro t ht
    have htT := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    have hmem := Finset.mem_product.mp htT.1
    have hmem2 := Finset.mem_product.mp hmem.2
    have hc1 := (Finset.mem_powersetCard.mp hmem.1).2
    have hc2 := (Finset.mem_powersetCard.mp hmem2.1).2
    have hc3 := (Finset.mem_powersetCard.mp hmem2.2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := Finset.card_union_le (t.1 ∪ t.2.1) t.2.2
    have h2 := Finset.card_union_le t.1 t.2.1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos_r : (0 : ℝ) < (Mbound : ℝ) := Nat.cast_pos.mpr hMpos
  have hfiber : ∀ V ∈ Vset,
      ∑ t ∈ Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V),
        p ^ (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card ≤
      ((8 ^ (3 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) := by
    intro V hV
    have hVle : V.card ≤ 3 * k := (Finset.mem_filter.mp hV).2
    have hterm : ∀ t ∈ Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V),
        p ^ (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card ≤
        1 / ((Mbound : ℝ) * (N : ℝ) ^ V.card) := by
      intro t ht
      have htOt := (Finset.mem_filter.mp ht).1
      have htV : t.1 ∪ t.2.1 ∪ t.2.2 = V := (Finset.mem_filter.mp ht).2
      have htT := Finset.mem_filter.mp (Finset.mem_filter.mp htOt).1
      have hov := (Finset.mem_filter.mp htOt).2
      have hmem := Finset.mem_product.mp htT.1
      have hmem2 := Finset.mem_product.mp hmem.2
      have hc1 : t.1.card = k := (Finset.mem_powersetCard.mp hmem.1).2
      have hc2 : t.2.1.card = k := (Finset.mem_powersetCard.mp hmem2.1).2
      have hc3 : t.2.2.card = k := (Finset.mem_powersetCard.mp hmem2.2).2
      have he_ge : (k - 1) * V.card + 1 ≤
          2 * (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card := by
        rw [← htV]
        exact overlapping_triple_edges hc1 hc2 hc3 htT.2.1 htT.2.2.1 htT.2.2.2 hov
      have he_le : (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card ≤
          3 * (k * (k - 1) / 2) := by
        have h1 := Finset.card_union_le (cliqueEdges t.1 ∪ cliqueEdges t.2.1) (cliqueEdges t.2.2)
        have h2 := Finset.card_union_le (cliqueEdges t.1) (cliqueEdges t.2.1)
        rw [card_cliqueEdges, hc3] at h1
        rw [card_cliqueEdges, card_cliqueEdges, hc1, hc2] at h2
        omega
      have hbd := overlapping_term_le hk hNk hp0 hchoose he_ge he_le hMpos hNbig
      rw [le_div_iff₀ (mul_pos hMpos_r (pow_pos hNpos V.card))]
      have hbd' := (le_div_iff₀ hMpos_r).mp hbd
      linarith
    have hsub : Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V) ⊆
        V.powerset ×ˢ (V.powerset ×ˢ V.powerset) := by
      intro t ht
      have htV : t.1 ∪ t.2.1 ∪ t.2.2 = V := (Finset.mem_filter.mp ht).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_,
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩⟩
      · rw [← htV]; exact Finset.subset_union_left.trans Finset.subset_union_left
      · rw [← htV]; exact Finset.subset_union_right.trans Finset.subset_union_left
      · rw [← htV]; exact Finset.subset_union_right
    have hcard_fib : (Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V)).card ≤ 8 ^ (3 * k) := by
      calc (Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V)).card
          ≤ (V.powerset ×ˢ (V.powerset ×ˢ V.powerset)).card := Finset.card_le_card hsub
        _ = 2 ^ V.card * (2 ^ V.card * 2 ^ V.card) := by
            rw [Finset.card_product, Finset.card_product, Finset.card_powerset]
        _ = 8 ^ V.card := by
            have : (2 * (2 * 2) : ℕ) = 8 := by norm_num
            rw [← mul_pow, ← mul_pow, this]
        _ ≤ 8 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) hVle
    calc ∑ t ∈ Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V),
          p ^ (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card
        ≤ ∑ _t ∈ Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V),
            (1 / ((Mbound : ℝ) * (N : ℝ) ^ V.card)) := Finset.sum_le_sum hterm
      _ = ((Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V)).card : ℝ) *
            (1 / ((Mbound : ℝ) * (N : ℝ) ^ V.card)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((8 ^ (3 * k) : ℕ) : ℝ) * (1 / ((Mbound : ℝ) * (N : ℝ) ^ V.card)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fib) (by positivity)
      _ = ((8 ^ (3 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) := by ring
  calc ∑ V ∈ Vset, ∑ t ∈ Ot.filter (fun t => t.1 ∪ t.2.1 ∪ t.2.2 = V),
        p ^ (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card
      ≤ ∑ V ∈ Vset, ((8 ^ (3 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) :=
        Finset.sum_le_sum hfiber
    _ = ∑ v ∈ Finset.range (3 * k + 1),
          ∑ V ∈ Vset.filter (fun V => V.card = v),
            ((8 ^ (3 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
        intro V hV
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hV).2; omega)
    _ ≤ ∑ _v ∈ Finset.range (3 * k + 1), (((8 ^ (3 * k) : ℕ) : ℝ) / (Mbound : ℝ)) := by
        apply Finset.sum_le_sum
        intro v hv
        have hfeq : Vset.filter (fun V => V.card = v) =
            (Finset.univ : Finset (Fin N)).powersetCard v := by
          ext V
          have hvle : v ≤ 3 * k := by
            have := Finset.mem_range.mp hv; omega
          simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          constructor
          · rintro ⟨_, hvc⟩; exact hvc
          · intro hvc; exact ⟨hvc.le.trans hvle, hvc⟩
        rw [hfeq]
        have hconst : ∀ V ∈ (Finset.univ : Finset (Fin N)).powersetCard v,
            ((8 ^ (3 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ V.card) =
            ((8 ^ (3 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ v) := by
          intro V hV
          rw [(Finset.mem_powersetCard.mp hV).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_fin]
        have hch : (N.choose v : ℝ) ≤ (N : ℝ) ^ v := by exact_mod_cast choose_le_pow_self N v
        have hNv_pos : (0 : ℝ) < (N : ℝ) ^ v := pow_pos hNpos v
        calc (N.choose v : ℝ) * (((8 ^ (3 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ v))
            ≤ (N : ℝ) ^ v * (((8 ^ (3 * k) : ℕ) : ℝ) / ((Mbound : ℝ) * (N : ℝ) ^ v)) :=
              mul_le_mul_of_nonneg_right hch (by positivity)
          _ = ((8 ^ (3 * k) : ℕ) : ℝ) / (Mbound : ℝ) := by
              field_simp [ne_of_gt hNv_pos, ne_of_gt hMpos_r]
    _ = ((3 * k + 1 : ℕ) : ℝ) * ((8 ^ (3 * k) : ℕ) : ℝ) / (Mbound : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma moment1_bounds {N k m : ℕ} {p : ℝ}
    (hk : 3 ≤ k) (hN2k : 2 * k ≤ N) (hmn : m ≤ N * (N - 1) / 2)
    (hm_ge_3d : 3 * (k * (k - 1) / 2) + 1 ≤ m)
    (hp_pos : 0 < p) (hchoose : (N.choose k : ℝ) * p ^ (k * (k - 1) / 2) = 1)
    (hm_le : (m : ℝ) ≤ p * ((N * (N - 1) / 2 : ℕ) : ℝ))
    (hm_lt : p * ((N * (N - 1) / 2 : ℕ) : ℝ) < (m : ℝ) + 1)
    (hpn_ge : 100 * (3 * ((k * (k - 1) / 2 : ℕ) : ℝ) + 1) ^ 2 + 1 ≤
      p * ((N * (N - 1) / 2 : ℕ) : ℝ)) :
    (9 / 10 : ℝ) * ((levelSet (N * (N - 1) / 2) m).card : ℝ) ≤
      ∑ z ∈ levelSet (N * (N - 1) / 2) m, (cliqueCount N k z : ℝ) ∧
    ∑ z ∈ levelSet (N * (N - 1) / 2) m, (cliqueCount N k z : ℝ) ≤
      ((levelSet (N * (N - 1) / 2) m).card : ℝ) := by
  set n := N * (N - 1) / 2
  set d := k * (k - 1) / 2
  set Lm := levelSet n m
  set Kset := (Finset.univ : Finset (Fin N)).powersetCard k
  have hn_pos : 0 < n := by
    have h2n := two_mul_edge_div N
    have hN2 : 2 ≤ N := by omega
    have hNm1 : 1 ≤ N - 1 := by omega
    have : 2 ≤ N * (N - 1) := Nat.mul_le_mul hN2 hNm1
    omega
  have hLm_card : Lm.card = n.choose m := card_levelSet n m
  have hsum1_nat : ∑ z ∈ Lm, cliqueCount N k z = N.choose k * (n - d).choose (m - d) := by
    have hswap : ∑ z ∈ Lm, cliqueCount N k z =
        ∑ K ∈ Kset, (Lm.filter (fun z => ∀ b ∈ cliqueEdges K, z b = true)).card := by
      simp only [cliqueCount, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hterm : ∀ K ∈ Kset,
        (Lm.filter (fun z => ∀ b ∈ cliqueEdges K, z b = true)).card =
          (n - d).choose (m - d) := by
      intro K hK
      have hKc : K.card = k := (Finset.mem_powersetCard.mp hK).2
      have hEc : (cliqueEdges K).card = d := by rw [card_cliqueEdges, hKc]
      rw [card_levelSet_with (cliqueEdges K) (by omega), hEc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_fin]
  have hcast : ∑ z ∈ Lm, (cliqueCount N k z : ℝ) =
      (N.choose k : ℝ) * ((n - d).choose (m - d) : ℝ) := by
    exact_mod_cast hsum1_nat
  constructor
  · rw [hcast, hLm_card]
    have hd_small : ((d : ℝ) + 1) ≤ p * (n : ℝ) := by
      have : (d : ℝ) + 1 ≤ 100 * (3 * (d : ℝ) + 1) ^ 2 + 1 := by nlinarith
      linarith
    have hbd := choose_sub_ge_real (s := d) (by omega) hmn hn_pos hp_pos hm_lt hd_small
    have hpn_pos : 0 < p * (n : ℝ) := mul_pos hp_pos (Nat.cast_pos.mpr hn_pos)
    have herr_d : (d : ℝ) * ((d : ℝ) + 1) / (p * (n : ℝ)) ≤ 1 / 100 := by
      rw [div_le_iff₀ hpn_pos]
      have : (d : ℝ) * ((d : ℝ) + 1) ≤ (3 * (d : ℝ) + 1) ^ 2 := by nlinarith
      linarith
    calc (9 / 10 : ℝ) * (n.choose m : ℝ)
        ≤ (1 - (d : ℝ) * ((d : ℝ) + 1) / (p * (n : ℝ))) * (n.choose m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (N.choose k : ℝ) * ((n.choose m : ℝ) * p ^ d *
            (1 - (d : ℝ) * ((d : ℝ) + 1) / (p * (n : ℝ)))) := by
          have hre : (N.choose k : ℝ) * ((n.choose m : ℝ) * p ^ d *
              (1 - (d : ℝ) * ((d : ℝ) + 1) / (p * (n : ℝ)))) =
              ((N.choose k : ℝ) * p ^ d) * (1 - (d : ℝ) * ((d : ℝ) + 1) / (p * (n : ℝ))) *
                (n.choose m : ℝ) := by ring
          rw [hre, hchoose, one_mul]
      _ ≤ (N.choose k : ℝ) * ((n - d).choose (m - d) : ℝ) :=
          mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
  · rw [hcast, hLm_card]
    have hbd := choose_sub_le_real (s := d) (by omega) hmn hn_pos hm_le
    calc (N.choose k : ℝ) * ((n - d).choose (m - d) : ℝ)
        ≤ (N.choose k : ℝ) * ((n.choose m : ℝ) * p ^ d) :=
          mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
      _ = ((N.choose k : ℝ) * p ^ d) * (n.choose m : ℝ) := by ring
      _ = (n.choose m : ℝ) := by rw [hchoose, one_mul]

private lemma moment2_bounds {N k m Mbound : ℕ} {p : ℝ}
    (hk : 3 ≤ k) (hN_40k2 : 40 * k ^ 2 ≤ N) (hN2k : 2 * k ≤ N)
    (hmn : m ≤ N * (N - 1) / 2)
    (hm_ge_3d : 3 * (k * (k - 1) / 2) + 1 ≤ m)
    (hp_pos : 0 < p) (hchoose : (N.choose k : ℝ) * p ^ (k * (k - 1) / 2) = 1)
    (hm_le : (m : ℝ) ≤ p * ((N * (N - 1) / 2 : ℕ) : ℝ))
    (hm_lt : p * ((N * (N - 1) / 2 : ℕ) : ℝ) < (m : ℝ) + 1)
    (hpn_ge : 100 * (3 * ((k * (k - 1) / 2 : ℕ) : ℝ) + 1) ^ 2 + 1 ≤
      p * ((N * (N - 1) / 2 : ℕ) : ℝ))
    (hMdef : Mbound = 10 * (3 * k + 1) * 8 ^ (3 * k))
    (hN_ov : (2 ^ k * k.factorial) ^ (6 * (k * (k - 1) / 2)) *
      Mbound ^ (2 * (k * (k - 1) / 2)) ≤ N) :
    (9 / 10 : ℝ) * ((levelSet (N * (N - 1) / 2) m).card : ℝ) ≤
      ∑ z ∈ levelSet (N * (N - 1) / 2) m,
        ((cliqueCount N k z * (cliqueCount N k z - 1) : ℕ) : ℝ) ∧
    ∑ z ∈ levelSet (N * (N - 1) / 2) m,
        ((cliqueCount N k z * (cliqueCount N k z - 1) : ℕ) : ℝ) ≤
      (11 / 10 : ℝ) * ((levelSet (N * (N - 1) / 2) m).card : ℝ) := by
  set n := N * (N - 1) / 2
  set d := k * (k - 1) / 2
  set Lm := levelSet n m
  set Kset := (Finset.univ : Finset (Fin N)).powersetCard k
  have hn_pos : 0 < n := by
    have h2n := two_mul_edge_div N
    have hN2 : 2 ≤ N := by omega
    have hNm1 : 1 ≤ N - 1 := by omega
    have : 2 ≤ N * (N - 1) := Nat.mul_le_mul hN2 hNm1
    omega
  have hLm_card : Lm.card = n.choose m := card_levelSet n m
  have hp0 : 0 ≤ p := le_of_lt hp_pos
  have hsum2_nat : ∑ z ∈ Lm, cliqueCount N k z * (cliqueCount N k z - 1) =
      ∑ q ∈ Kset.offDiag,
        (Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card := by
    have hpt : ∀ z : Fin n → Bool,
        cliqueCount N k z * (cliqueCount N k z - 1) =
        (Kset.offDiag.filter (fun q =>
          ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card := by
      intro z
      set S := Kset.filter (fun K => ∀ b ∈ cliqueEdges K, z b = true)
      have hcard : S.card * (S.card - 1) = S.offDiag.card := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
      change S.card * (S.card - 1) = _
      rw [hcard]
      congr 1
      ext ⟨K₁, K₂⟩
      simp only [S, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, hall1⟩, ⟨h2, hall2⟩, hne⟩
        refine ⟨⟨h1, h2, hne⟩, ?_⟩
        intro b hb
        rcases hb with hb1 | hb2
        · exact hall1 b hb1
        · exact hall2 b hb2
      · rintro ⟨⟨h1, h2, hne⟩, hall⟩
        exact ⟨⟨h1, fun b hb => hall b (Or.inl hb)⟩, ⟨h2, fun b hb => hall b (Or.inr hb)⟩, hne⟩
    simp only [hpt, Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum2_split :
      (∑ z ∈ Lm, ((cliqueCount N k z * (cliqueCount N k z - 1) : ℕ) : ℝ)) =
      (∑ q ∈ Kset.offDiag.filter (fun q => Disjoint q.1 q.2),
        ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ)) +
      (∑ q ∈ Kset.offDiag.filter (fun q => ¬ Disjoint q.1 q.2),
        ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ)) := by
    have hcast : (∑ z ∈ Lm, ((cliqueCount N k z * (cliqueCount N k z - 1) : ℕ) : ℝ)) =
        ∑ q ∈ Kset.offDiag,
          ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ) := by
      exact_mod_cast hsum2_nat
    rw [hcast, ← Finset.sum_filter_add_sum_filter_not Kset.offDiag (fun q => Disjoint q.1 q.2)]
  have hdisj2_eq :
      (∑ q ∈ Kset.offDiag.filter (fun q => Disjoint q.1 q.2),
        ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ)) =
      (N.choose k : ℝ) * ((N - k).choose k : ℝ) * ((n - 2 * d).choose (m - 2 * d) : ℝ) := by
    have hconst : ∀ q ∈ Kset.offDiag.filter (fun q => Disjoint q.1 q.2),
        ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ) =
        ((n - 2 * d).choose (m - 2 * d) : ℝ) := by
      intro q hq
      have hqOff := Finset.mem_offDiag.mp (Finset.mem_filter.mp hq).1
      have hdisj := (Finset.mem_filter.mp hq).2
      have hc1 : q.1.card = k := (Finset.mem_powersetCard.mp hqOff.1).2
      have hc2 : q.2.card = k := (Finset.mem_powersetCard.mp hqOff.2.1).2
      have hEcard : (cliqueEdges q.1 ∪ cliqueEdges q.2).card = 2 * d := by
        rw [Finset.card_union_of_disjoint (cliqueEdges_disjoint hdisj),
          card_cliqueEdges, card_cliqueEdges, hc1, hc2]
        omega
      rw [card_levelSet_with _ (by omega), hEcard]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hc := card_disjoint_pairs (N := N) (k := k) (by omega)
    rw [hc]
    push_cast
    ring
  have hp2d_eq : (N.choose k : ℝ) ^ 2 * p ^ (2 * d) = 1 := by
    calc (N.choose k : ℝ) ^ 2 * p ^ (2 * d)
        = (N.choose k : ℝ) ^ 2 * (p ^ d) ^ 2 := by rw [← pow_mul, mul_comm d 2]
      _ = ((N.choose k : ℝ) * p ^ d) ^ 2 := (mul_pow _ _ _).symm
      _ = 1 := by rw [hchoose, one_pow]
  have hMbound_pos : 0 < Mbound := by rw [hMdef]; positivity
  constructor
  · have hov_nn : 0 ≤ ∑ q ∈ Kset.offDiag.filter (fun q => ¬ Disjoint q.1 q.2),
        ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    rw [hsum2_split, hdisj2_eq, hLm_card]
    have h2d_small : ((2 * d : ℕ) : ℝ) + 1 ≤ p * (n : ℝ) := by
      push_cast
      have : 2 * (d : ℝ) + 1 ≤ 100 * (3 * (d : ℝ) + 1) ^ 2 + 1 := by nlinarith
      linarith
    have hbd := choose_sub_ge_real (s := 2 * d) (by omega) hmn hn_pos hp_pos hm_lt h2d_small
    have hpn_pos : 0 < p * (n : ℝ) := mul_pos hp_pos (Nat.cast_pos.mpr hn_pos)
    have herr_2d : ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ)) ≤ 1 / 100 := by
      rw [div_le_iff₀ hpn_pos]
      push_cast
      have : 2 * (d : ℝ) * (2 * (d : ℝ) + 1) ≤ (3 * (d : ℝ) + 1) ^ 2 := by nlinarith
      linarith
    have hshift_r : (N.choose k : ℝ) * ((N - 2 * k : ℕ) : ℝ) ^ k ≤
        ((N - k).choose k : ℝ) * (N : ℝ) ^ k := by
      exact_mod_cast choose_shift_ge N k hN2k
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : (19 / 20 : ℝ) * (N.choose k : ℝ) ≤ ((N - k).choose k : ℝ) := by
      set x : ℝ := (2 * (k : ℝ)) / (N : ℝ)
      have hx1 : x ≤ 1 := by
        rw [div_le_one hNpos]
        have : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2k
        linarith
      have hkx : (k : ℝ) * x ≤ 1 / 20 := by
        dsimp [x]
        rw [mul_div_assoc', div_le_iff₀ hNpos]
        have h40 : (40 : ℝ) * (k : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN_40k2
        nlinarith
      have h1x : (19 / 20 : ℝ) ≤ (1 - x) ^ k :=
        (by linarith : (19 / 20 : ℝ) ≤ 1 - (k : ℝ) * x).trans (bernoulli_sub x hx1 k)
      have hbase_eq : (N : ℝ) * (1 - x) = ((N - 2 * k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hN2k]
        dsimp [x]
        field_simp [ne_of_gt hNpos]
        push_cast
        ring
      have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hNpos k
      have hmul : (19 / 20 : ℝ) * (N.choose k : ℝ) * (N : ℝ) ^ k ≤
          ((N - k).choose k : ℝ) * (N : ℝ) ^ k := by
        calc (19 / 20 : ℝ) * (N.choose k : ℝ) * (N : ℝ) ^ k
            ≤ (1 - x) ^ k * (N.choose k : ℝ) * (N : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1x (Nat.cast_nonneg _)) (le_of_lt hNk_pos)
          _ = (N.choose k : ℝ) * ((N : ℝ) * (1 - x)) ^ k := by rw [mul_pow]; ring
          _ = (N.choose k : ℝ) * ((N - 2 * k : ℕ) : ℝ) ^ k := by rw [hbase_eq]
          _ ≤ ((N - k).choose k : ℝ) * (N : ℝ) ^ k := hshift_r
      exact le_of_mul_le_mul_right hmul hNk_pos
    have hmain : (9 / 10 : ℝ) * (n.choose m : ℝ) ≤
        (N.choose k : ℝ) * ((N - k).choose k : ℝ) * ((n - 2 * d).choose (m - 2 * d) : ℝ) := by
      have hfac : (9 / 10 : ℝ) ≤ (19 / 20 : ℝ) *
          (1 - ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ))) := by
        nlinarith
      calc (9 / 10 : ℝ) * (n.choose m : ℝ)
          ≤ (19 / 20 : ℝ) * (1 - ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ))) *
              (n.choose m : ℝ) := mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)
        _ = (19 / 20 : ℝ) * (N.choose k : ℝ) *
              ((N.choose k : ℝ) * ((n.choose m : ℝ) * p ^ (2 * d) *
                (1 - ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ))))) := by
            have hre : (19 / 20 : ℝ) * (N.choose k : ℝ) *
                ((N.choose k : ℝ) * ((n.choose m : ℝ) * p ^ (2 * d) *
                  (1 - ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ))))) =
                ((N.choose k : ℝ) ^ 2 * p ^ (2 * d)) *
                ((19 / 20 : ℝ) * (1 - ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ))) *
                  (n.choose m : ℝ)) := by ring
            rw [hre, hp2d_eq, one_mul]
        _ ≤ ((N - k).choose k : ℝ) *
              ((N.choose k : ℝ) * ((n.choose m : ℝ) * p ^ (2 * d) *
                (1 - ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ))))) :=
            mul_le_mul_of_nonneg_right hratio (by
              have : 0 ≤ 1 - ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ)) := by linarith
              positivity)
        _ = (N.choose k : ℝ) * ((N - k).choose k : ℝ) *
              ((n.choose m : ℝ) * p ^ (2 * d) *
                (1 - ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) / (p * (n : ℝ)))) := by ring
        _ ≤ (N.choose k : ℝ) * ((N - k).choose k : ℝ) * ((n - 2 * d).choose (m - 2 * d) : ℝ) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
    linarith
  · rw [hsum2_split, hdisj2_eq, hLm_card]
    have hdisj_le : (N.choose k : ℝ) * ((N - k).choose k : ℝ) * ((n - 2 * d).choose (m - 2 * d) : ℝ) ≤
        (n.choose m : ℝ) := by
      have hch_le : ((N - k).choose k : ℝ) ≤ (N.choose k : ℝ) := by
        exact_mod_cast Nat.choose_le_choose k (Nat.sub_le N k)
      have hbd := choose_sub_le_real (s := 2 * d) (by omega) hmn hn_pos hm_le
      calc (N.choose k : ℝ) * ((N - k).choose k : ℝ) * ((n - 2 * d).choose (m - 2 * d) : ℝ)
          ≤ (N.choose k : ℝ) * (N.choose k : ℝ) * ((n.choose m : ℝ) * p ^ (2 * d)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hch_le (Nat.cast_nonneg _)) hbd
              (Nat.cast_nonneg _) (by positivity)
        _ = ((N.choose k : ℝ) ^ 2 * p ^ (2 * d)) * (n.choose m : ℝ) := by ring
        _ = (n.choose m : ℝ) := by rw [hp2d_eq, one_mul]
    have hov_le : ∑ q ∈ Kset.offDiag.filter (fun q => ¬ Disjoint q.1 q.2),
        ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ) ≤
        (1 / 10 : ℝ) * (n.choose m : ℝ) := by
      have hpt : ∀ q ∈ Kset.offDiag.filter (fun q => ¬ Disjoint q.1 q.2),
          ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ) ≤
          (n.choose m : ℝ) * p ^ (cliqueEdges q.1 ∪ cliqueEdges q.2).card := by
        intro q hq
        have hqOff := Finset.mem_offDiag.mp (Finset.mem_filter.mp hq).1
        have hc1 : q.1.card = k := (Finset.mem_powersetCard.mp hqOff.1).2
        have hc2 : q.2.card = k := (Finset.mem_powersetCard.mp hqOff.2.1).2
        have hEle : (cliqueEdges q.1 ∪ cliqueEdges q.2).card ≤ m := by
          have h1 := Finset.card_union_le (cliqueEdges q.1) (cliqueEdges q.2)
          rw [card_cliqueEdges, card_cliqueEdges, hc1, hc2] at h1
          omega
        rw [card_levelSet_with _ hEle]
        exact choose_sub_le_real hEle hmn hn_pos hm_le
      have hsum_ov := sum_overlapping_pairs_le hk hN2k hp0 hchoose hMbound_pos hN_ov
      have hfrac : ((2 * k + 1 : ℕ) : ℝ) * ((4 ^ (2 * k) : ℕ) : ℝ) / (Mbound : ℝ) ≤ 1 / 10 := by
        have hM_pos_r : (0 : ℝ) < (Mbound : ℝ) := Nat.cast_pos.mpr hMbound_pos
        rw [div_le_iff₀ hM_pos_r]
        have h4le8 : 4 ^ (2 * k) ≤ 8 ^ (3 * k) := by
          calc 4 ^ (2 * k) ≤ 8 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
            _ ≤ 8 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hnat_ineq : (2 * k + 1) * 4 ^ (2 * k) ≤ (3 * k + 1) * 8 ^ (3 * k) :=
          Nat.mul_le_mul (by omega) h4le8
        have hreal_ineq : ((2 * k + 1 : ℕ) : ℝ) * ((4 ^ (2 * k) : ℕ) : ℝ) ≤
            ((3 * k + 1 : ℕ) : ℝ) * ((8 ^ (3 * k) : ℕ) : ℝ) := by
          exact_mod_cast hnat_ineq
        have hM_cast : (Mbound : ℝ) = 10 * ((3 * k + 1 : ℕ) : ℝ) * ((8 ^ (3 * k) : ℕ) : ℝ) := by
          rw [hMdef]; push_cast; ring
        linarith
      calc ∑ q ∈ Kset.offDiag.filter (fun q => ¬ Disjoint q.1 q.2),
            ((Lm.filter (fun z => ∀ b ∈ cliqueEdges q.1 ∪ cliqueEdges q.2, z b = true)).card : ℝ)
          ≤ ∑ q ∈ Kset.offDiag.filter (fun q => ¬ Disjoint q.1 q.2),
              (n.choose m : ℝ) * p ^ (cliqueEdges q.1 ∪ cliqueEdges q.2).card :=
            Finset.sum_le_sum hpt
        _ = (n.choose m : ℝ) * ∑ q ∈ Kset.offDiag.filter (fun q => ¬ Disjoint q.1 q.2),
              p ^ (cliqueEdges q.1 ∪ cliqueEdges q.2).card := by rw [← Finset.mul_sum]
        _ ≤ (n.choose m : ℝ) * (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left (hsum_ov.trans hfrac) (Nat.cast_nonneg _)
        _ = (1 / 10 : ℝ) * (n.choose m : ℝ) := by ring
    linarith

private lemma moment3_upper {N k m Mbound : ℕ} {p : ℝ}
    (hk : 3 ≤ k) (hN2k : 2 * k ≤ N)
    (hmn : m ≤ N * (N - 1) / 2)
    (hm_ge_3d : 3 * (k * (k - 1) / 2) + 1 ≤ m)
    (hp0 : 0 ≤ p) (hchoose : (N.choose k : ℝ) * p ^ (k * (k - 1) / 2) = 1)
    (hm_le : (m : ℝ) ≤ p * ((N * (N - 1) / 2 : ℕ) : ℝ))
    (hMdef : Mbound = 10 * (3 * k + 1) * 8 ^ (3 * k))
    (hN_ov : (2 ^ k * k.factorial) ^ (6 * (k * (k - 1) / 2)) *
      Mbound ^ (2 * (k * (k - 1) / 2)) ≤ N) :
    ∑ z ∈ levelSet (N * (N - 1) / 2) m,
      ((cliqueCount N k z * (cliqueCount N k z - 1) * (cliqueCount N k z - 2) : ℕ) : ℝ) ≤
      (11 / 10 : ℝ) * ((levelSet (N * (N - 1) / 2) m).card : ℝ) := by
  set n := N * (N - 1) / 2
  set d := k * (k - 1) / 2
  set Lm := levelSet n m
  set Kset := (Finset.univ : Finset (Fin N)).powersetCard k
  have hn_pos : 0 < n := by
    have h2n := two_mul_edge_div N
    have hN2 : 2 ≤ N := by omega
    have hNm1 : 1 ≤ N - 1 := by omega
    have : 2 ≤ N * (N - 1) := Nat.mul_le_mul hN2 hNm1
    omega
  have hLm_card : Lm.card = n.choose m := card_levelSet n m
  have hMbound_pos : 0 < Mbound := by rw [hMdef]; positivity
  set T := (Kset ×ˢ (Kset ×ˢ Kset)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hsum3_nat : ∑ z ∈ Lm, cliqueCount N k z * (cliqueCount N k z - 1) * (cliqueCount N k z - 2) =
      ∑ t ∈ T, (Lm.filter (fun z =>
        ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card := by
    have hpt : ∀ z : Fin n → Bool,
        cliqueCount N k z * (cliqueCount N k z - 1) * (cliqueCount N k z - 2) =
        (T.filter (fun t =>
          ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card := by
      intro z
      set S := Kset.filter (fun K => ∀ b ∈ cliqueEdges K, z b = true)
      change S.card * (S.card - 1) * (S.card - 2) = _
      rw [← card_distinct_triples S]
      congr 1
      ext ⟨K₁, K₂, K₃⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
      constructor
      · rintro ⟨⟨⟨h1, ha1⟩, ⟨h2, ha2⟩, ⟨h3, ha3⟩⟩, hne12, hne13, hne23⟩
        refine ⟨⟨⟨h1, h2, h3⟩, hne12, hne13, hne23⟩, ?_⟩
        intro b hb
        rcases hb with (hb1 | hb2) | hb3
        · exact ha1 b hb1
        · exact ha2 b hb2
        · exact ha3 b hb3
      · rintro ⟨⟨⟨h1, h2, h3⟩, hne12, hne13, hne23⟩, hall⟩
        exact ⟨⟨⟨h1, fun b hb => hall b (Or.inl (Or.inl hb))⟩,
                ⟨h2, fun b hb => hall b (Or.inl (Or.inr hb))⟩,
                ⟨h3, fun b hb => hall b (Or.inr hb)⟩⟩, hne12, hne13, hne23⟩
    simp only [hpt, Finset.card_filter]
    rw [Finset.sum_comm]
  have hcast : (∑ z ∈ Lm,
      ((cliqueCount N k z * (cliqueCount N k z - 1) * (cliqueCount N k z - 2) : ℕ) : ℝ)) =
      ∑ t ∈ T, ((Lm.filter (fun z =>
        ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card : ℝ) := by
    exact_mod_cast hsum3_nat
  rw [hcast, ← Finset.sum_filter_add_sum_filter_not T
    (fun t => Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2), hLm_card]
  have hdisj3_le : ∑ t ∈ T.filter (fun t =>
      Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2),
      ((Lm.filter (fun z =>
        ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card : ℝ) ≤
      (n.choose m : ℝ) := by
    have hterm : ∀ t ∈ T.filter (fun t =>
        Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2),
        ((Lm.filter (fun z =>
          ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card : ℝ) ≤
        (n.choose m : ℝ) * p ^ (3 * d) := by
      intro t ht
      have htT := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
      have hdisj := (Finset.mem_filter.mp ht).2
      have hmem := Finset.mem_product.mp htT.1
      have hmem2 := Finset.mem_product.mp hmem.2
      have hc1 : t.1.card = k := (Finset.mem_powersetCard.mp hmem.1).2
      have hc2 : t.2.1.card = k := (Finset.mem_powersetCard.mp hmem2.1).2
      have hc3 : t.2.2.card = k := (Finset.mem_powersetCard.mp hmem2.2).2
      have hd12 := cliqueEdges_disjoint hdisj.1
      have hd13 := cliqueEdges_disjoint hdisj.2.1
      have hd23 := cliqueEdges_disjoint hdisj.2.2
      have hd12_3 : Disjoint (cliqueEdges t.1 ∪ cliqueEdges t.2.1) (cliqueEdges t.2.2) :=
        Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
      have hEcard : (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card = 3 * d := by
        rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
          card_cliqueEdges, card_cliqueEdges, card_cliqueEdges, hc1, hc2, hc3]
        omega
      rw [card_levelSet_with _ (by omega), hEcard]
      exact choose_sub_le_real (by omega) hmn hn_pos hm_le
    have hcard_le : (T.filter (fun t =>
        Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2)).card ≤
        (N.choose k) ^ 3 := by
      calc (T.filter _).card
          ≤ T.card := Finset.card_filter_le _ _
        _ ≤ (Kset ×ˢ (Kset ×ˢ Kset)).card := Finset.card_filter_le _ _
        _ = Kset.card * (Kset.card * Kset.card) := by
            rw [Finset.card_product, Finset.card_product]
        _ = (N.choose k) ^ 3 := by
            rw [Finset.card_powersetCard, Finset.card_fin]; ring
    have hp3d_eq : (N.choose k : ℝ) ^ 3 * p ^ (3 * d) = 1 := by
      calc (N.choose k : ℝ) ^ 3 * p ^ (3 * d)
          = (N.choose k : ℝ) ^ 3 * (p ^ d) ^ 3 := by rw [← pow_mul, mul_comm d 3]
        _ = ((N.choose k : ℝ) * p ^ d) ^ 3 := (mul_pow _ _ _).symm
        _ = 1 := by rw [hchoose, one_pow]
    calc ∑ t ∈ T.filter (fun t =>
          Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2),
          ((Lm.filter (fun z =>
            ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card : ℝ)
        ≤ ∑ _t ∈ T.filter (fun t =>
            Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2),
            ((n.choose m : ℝ) * p ^ (3 * d)) := Finset.sum_le_sum hterm
      _ = ((T.filter _).card : ℝ) * ((n.choose m : ℝ) * p ^ (3 * d)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N.choose k : ℝ) ^ 3 * ((n.choose m : ℝ) * p ^ (3 * d)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
      _ = ((N.choose k : ℝ) ^ 3 * p ^ (3 * d)) * (n.choose m : ℝ) := by ring
      _ = (n.choose m : ℝ) := by rw [hp3d_eq, one_mul]
  have hov3_eq : T.filter (fun t => ¬ (Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2)) =
      T.filter (fun t => ¬ Disjoint t.1 t.2.1 ∨ ¬ Disjoint t.1 t.2.2 ∨ ¬ Disjoint t.2.1 t.2.2) := by
    ext t
    simp only [Finset.mem_filter]
    tauto
  rw [hov3_eq]
  have hov3_le : ∑ t ∈ T.filter (fun t =>
      ¬ Disjoint t.1 t.2.1 ∨ ¬ Disjoint t.1 t.2.2 ∨ ¬ Disjoint t.2.1 t.2.2),
      ((Lm.filter (fun z =>
        ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card : ℝ) ≤
      (1 / 10 : ℝ) * (n.choose m : ℝ) := by
    have hpt : ∀ t ∈ T.filter (fun t =>
        ¬ Disjoint t.1 t.2.1 ∨ ¬ Disjoint t.1 t.2.2 ∨ ¬ Disjoint t.2.1 t.2.2),
        ((Lm.filter (fun z =>
          ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card : ℝ) ≤
        (n.choose m : ℝ) * p ^ (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card := by
      intro t ht
      have htT := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
      have hmem := Finset.mem_product.mp htT.1
      have hmem2 := Finset.mem_product.mp hmem.2
      have hc1 : t.1.card = k := (Finset.mem_powersetCard.mp hmem.1).2
      have hc2 : t.2.1.card = k := (Finset.mem_powersetCard.mp hmem2.1).2
      have hc3 : t.2.2.card = k := (Finset.mem_powersetCard.mp hmem2.2).2
      have hEle : (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card ≤ m := by
        have h1 := Finset.card_union_le (cliqueEdges t.1 ∪ cliqueEdges t.2.1) (cliqueEdges t.2.2)
        have h2 := Finset.card_union_le (cliqueEdges t.1) (cliqueEdges t.2.1)
        rw [card_cliqueEdges, hc3] at h1
        rw [card_cliqueEdges, card_cliqueEdges, hc1, hc2] at h2
        omega
      rw [card_levelSet_with _ hEle]
      exact choose_sub_le_real hEle hmn hn_pos hm_le
    have hsum_ov := sum_overlapping_triples_le hk hN2k hp0 hchoose hMbound_pos hN_ov
    have hfrac : ((3 * k + 1 : ℕ) : ℝ) * ((8 ^ (3 * k) : ℕ) : ℝ) / (Mbound : ℝ) = 1 / 10 := by
      have hM_cast : (Mbound : ℝ) = 10 * ((3 * k + 1 : ℕ) : ℝ) * ((8 ^ (3 * k) : ℕ) : ℝ) := by
        rw [hMdef]; push_cast; ring
      rw [hM_cast]
      have hne1 : ((3 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((8 ^ (3 * k) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    calc ∑ t ∈ T.filter (fun t =>
          ¬ Disjoint t.1 t.2.1 ∨ ¬ Disjoint t.1 t.2.2 ∨ ¬ Disjoint t.2.1 t.2.2),
          ((Lm.filter (fun z =>
            ∀ b ∈ cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2, z b = true)).card : ℝ)
        ≤ ∑ t ∈ T.filter (fun t =>
            ¬ Disjoint t.1 t.2.1 ∨ ¬ Disjoint t.1 t.2.2 ∨ ¬ Disjoint t.2.1 t.2.2),
            (n.choose m : ℝ) * p ^ (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card :=
          Finset.sum_le_sum hpt
      _ = (n.choose m : ℝ) * ∑ t ∈ T.filter (fun t =>
            ¬ Disjoint t.1 t.2.1 ∨ ¬ Disjoint t.1 t.2.2 ∨ ¬ Disjoint t.2.1 t.2.2),
            p ^ (cliqueEdges t.1 ∪ cliqueEdges t.2.1 ∪ cliqueEdges t.2.2).card := by
          rw [← Finset.mul_sum]
      _ ≤ (n.choose m : ℝ) * (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = (1 / 10 : ℝ) * (n.choose m : ℝ) := by ring
  linarith

end PEqualNP.Outside.L_clb_653_aux

open PEqualNP.Outside.L_clb_653_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_clb_653 :
∀ a : ℝ, 0 < a → a < 1 / 2 →
∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
  ∀ p : ℝ, 0 ≤ p → (Nat.choose N k : ℝ) * p ^ (k * (k - 1) / 2) = 1 →
  ∀ m W : ℕ, (m : ℝ) ≤ p * ((N * (N - 1) / 2 : ℕ) : ℝ) →
    p * ((N * (N - 1) / 2 : ℕ) : ℝ) < (m : ℝ) + 1 →
    (W : ℝ) ≤ (m : ℝ) ^ a → (m : ℝ) ^ a < (W : ℝ) + 1 →
  ∀ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M →
    (∀ e : ℕ, m ≤ e → e < m + W →
      (Finset.univ.filter (fun z : Fin (N * (N - 1) / 2) → Bool =>
          (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card = e ∧
          ¬ (M.eval (List.ofFn z) = true ↔
            ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
              (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))).card * 10 ≤
        (Finset.univ.filter (fun z : Fin (N * (N - 1) / 2) → Bool =>
          (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card = e)).card) →
    (N : ℝ) ^ (c * (k : ℝ)) ≤ (M.size : ℝ) := by
  intro a ha0 _
  refine ⟨3, ?_⟩
  intro k hk
  refine ⟨1 / ((k : ℝ) * (k : ℝ)), by positivity,
    40 * k ^ 2 + 4 * (100 * (3 * (k * (k - 1) / 2) + 1) ^ 2 + 1) +
    (2 ^ k * k.factorial) ^ (6 * (k * (k - 1) / 2)) *
      (10 * (3 * k + 1) * 8 ^ (3 * k)) ^ (2 * (k * (k - 1) / 2)) +
    100 ^ (2 * (k * (k - 1) / 2)) * 3 ^ (2 * (k * (k - 1) / 2)) * (2 ^ k * k.factorial) ^ 2, ?_⟩
  intro N hN p hp0 hchoose m W hm_le hm_lt _ hW_lt M hM herr
  have hd_pos : 0 < k * (k - 1) / 2 := by
    have h2d := two_mul_edge_div k
    have hk1 : 2 ≤ k - 1 := by omega
    have : 6 ≤ k * (k - 1) := Nat.mul_le_mul hk hk1
    omega
  have hN_40k2 : 40 * k ^ 2 ≤ N := by omega
  have hN_2k : 2 * k ≤ N := by
    have : 2 * k ≤ 40 * k ^ 2 := by nlinarith
    omega
  have hN_pn : 4 * (100 * (3 * (k * (k - 1) / 2) + 1) ^ 2 + 1) ≤ N := by omega
  have hN_ov : (2 ^ k * k.factorial) ^ (6 * (k * (k - 1) / 2)) *
      (10 * (3 * k + 1) * 8 ^ (3 * k)) ^ (2 * (k * (k - 1) / 2)) ≤ N := by omega
  have hN_circ : 100 ^ (2 * (k * (k - 1) / 2)) * 3 ^ (2 * (k * (k - 1) / 2)) *
      (2 ^ k * k.factorial) ^ 2 ≤ N := by omega
  clear hN
  have hN2 : 2 ≤ N := by omega
  set n : ℕ := N * (N - 1) / 2
  have hn_pos : 0 < n := by
    have h2n := two_mul_edge_div N
    have hNm1 : 1 ≤ N - 1 := by omega
    have : 2 ≤ N * (N - 1) := Nat.mul_le_mul hN2 hNm1
    omega
  have hpn_ge : 100 * (3 * ((k * (k - 1) / 2 : ℕ) : ℝ) + 1) ^ 2 + 1 ≤ p * (n : ℝ) := by
    have hq := pn_ge_quarter_N hk hN2 hp0 hchoose
    have hN_pn_r : (4 : ℝ) * (100 * (3 * ((k * (k - 1) / 2 : ℕ) : ℝ) + 1) ^ 2 + 1) ≤ (N : ℝ) := by
      exact_mod_cast hN_pn
    linarith
  have hp_pos : 0 < p := by
    by_contra hp_le
    have hpz : p = 0 := le_antisymm (not_lt.mp hp_le) hp0
    rw [hpz, zero_pow (ne_of_gt hd_pos), mul_zero] at hchoose
    norm_num at hchoose
  have hp_le1 : p ≤ 1 := by
    have hC1 : (1 : ℝ) ≤ (N.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ N)
    have hpd_le1 : p ^ (k * (k - 1) / 2) ≤ 1 := by nlinarith [pow_nonneg hp0 (k * (k - 1) / 2)]
    exact le_of_pow_le_pow_left₀ (ne_of_gt hd_pos) zero_le_one (by simpa using hpd_le1)
  have hmn : m ≤ n := by
    have h1 : (m : ℝ) ≤ (n : ℝ) := calc
      (m : ℝ) ≤ p * (n : ℝ) := hm_le
      _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hp_le1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := one_mul _
    exact_mod_cast h1
  have hm_ge_3d : 3 * (k * (k - 1) / 2) + 1 ≤ m := by
    have h1 : (3 * ((k * (k - 1) / 2 : ℕ) : ℝ) + 1) < (m : ℝ) + 1 := by
      have h2 : (3 * ((k * (k - 1) / 2 : ℕ) : ℝ) + 1) ≤
          100 * (3 * ((k * (k - 1) / 2 : ℕ) : ℝ) + 1) ^ 2 + 1 := by nlinarith
      linarith
    have h3 : ((3 * (k * (k - 1) / 2) + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h4 : 3 * (k * (k - 1) / 2) + 1 < m + 1 := by exact_mod_cast h3
    omega
  have hm1 : 1 ≤ m := by omega
  have hW1 : 1 ≤ W := by
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hpow1 : (1 : ℝ) ≤ (m : ℝ) ^ a := Real.one_le_rpow hm1_r (le_of_lt ha0)
    have hWpos_r : (0 : ℝ) < (W : ℝ) := by linarith
    have hWpos : 0 < W := by exact_mod_cast hWpos_r
    omega
  have herr_m := herr m le_rfl (by omega)
  by_contra hlt_size
  replace hlt_size : (M.size : ℝ) < (N : ℝ) ^ (1 / ((k : ℝ) * (k : ℝ)) * (k : ℝ)) :=
    lt_of_not_ge hlt_size
  have hck : 1 / ((k : ℝ) * (k : ℝ)) * (k : ℝ) = 1 / (k : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  rw [hck] at hlt_size
  have hMk_lt_N : (M.size : ℝ) ^ k < (N : ℝ) := by
    have h1 := pow_lt_pow_left₀ hlt_size (Nat.cast_nonneg M.size) (by omega : k ≠ 0)
    have hrhs : ((N : ℝ) ^ (1 / (k : ℝ))) ^ k = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hk_ne, Real.rpow_one]
    rw [hrhs] at h1
    exact h1
  have hsupp_p : ((2 * M.size + 1 : ℕ) : ℝ) * p ≤ 1 / 100 :=
    circuit_support_prob_le hk hN_2k hchoose hMk_lt_N hN_circ
  set Lm : Finset (Fin n → Bool) := levelSet n m
  have hLm_card : Lm.card = n.choose m := card_levelSet n m
  have hLm_pos : (0 : ℝ) < (Lm.card : ℝ) := by
    rw [hLm_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have ⟨hmu1_ge, hmu1_le⟩ :=
    moment1_bounds hk hN_2k hmn hm_ge_3d hp_pos hchoose hm_le hm_lt hpn_ge
  have ⟨hmu2_ge, hmu2_le⟩ :=
    moment2_bounds hk hN_40k2 hN_2k hmn hm_ge_3d hp_pos hchoose hm_le hm_lt hpn_ge rfl hN_ov
  have hmu3_le :=
    moment3_upper hk hN_2k hmn hm_ge_3d hp0 hchoose hm_le rfl hN_ov
  -- Bounds on clique / non-clique counts on level m
  set Lm_pos := Lm.filter (fun z => 1 ≤ cliqueCount N k z)
  set Lm_zero := Lm.filter (fun z => cliqueCount N k z = 0)
  have hpos_ge : (27 / 70 : ℝ) * (Lm.card : ℝ) ≤ (Lm_pos.card : ℝ) := by
    have hsum_pos : ∑ z ∈ Lm, (cliqueCount N k z : ℝ) = ∑ z ∈ Lm_pos, (cliqueCount N k z : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Lm (fun z => 1 ≤ cliqueCount N k z)]
      have hzero : ∑ z ∈ Lm.filter (fun z => ¬ 1 ≤ cliqueCount N k z), (cliqueCount N k z : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro z hz
        have h0 : cliqueCount N k z = 0 := by have := (Finset.mem_filter.mp hz).2; omega
        simp [h0]
      rw [hzero, add_zero]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Lm_pos (fun _ => (1 : ℝ)) (fun z => (cliqueCount N k z : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_le : ∑ z ∈ Lm_pos, (cliqueCount N k z : ℝ) ^ 2 ≤
        ∑ z ∈ Lm, (cliqueCount N k z : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hsq_eq : ∑ z ∈ Lm, (cliqueCount N k z : ℝ) ^ 2 =
        (∑ z ∈ Lm, (cliqueCount N k z : ℝ)) +
        (∑ z ∈ Lm, ((cliqueCount N k z * (cliqueCount N k z - 1) : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      cases h : cliqueCount N k z with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    have hsq_bd : ∑ z ∈ Lm, (cliqueCount N k z : ℝ) ^ 2 ≤ (21 / 10 : ℝ) * (Lm.card : ℝ) := by
      linarith
    have h1 : ((9 / 10 : ℝ) * (Lm.card : ℝ)) ^ 2 ≤ (Lm_pos.card : ℝ) * ((21 / 10 : ℝ) * (Lm.card : ℝ)) := by
      calc ((9 / 10 : ℝ) * (Lm.card : ℝ)) ^ 2
          ≤ (∑ z ∈ Lm_pos, (cliqueCount N k z : ℝ)) ^ 2 := by
            rw [← hsum_pos]
            exact pow_le_pow_left₀ (by positivity) hmu1_ge 2
        _ ≤ (Lm_pos.card : ℝ) * (∑ z ∈ Lm_pos, (cliqueCount N k z : ℝ) ^ 2) := hcs
        _ ≤ (Lm_pos.card : ℝ) * ((21 / 10 : ℝ) * (Lm.card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsq_le.trans hsq_bd) (Nat.cast_nonneg _)
    nlinarith
  have hzero_ge : (4 / 15 : ℝ) * (Lm.card : ℝ) ≤ (Lm_zero.card : ℝ) := by
    have hie : ∑ z ∈ Lm, (6 * (if 1 ≤ cliqueCount N k z then (1 : ℝ) else 0)) ≤
        ∑ z ∈ Lm, (6 * (cliqueCount N k z : ℝ) -
          3 * ((cliqueCount N k z * (cliqueCount N k z - 1) : ℕ) : ℝ) +
          ((cliqueCount N k z * (cliqueCount N k z - 1) * (cliqueCount N k z - 2) : ℕ) : ℝ)) :=
      Finset.sum_le_sum (fun z _ => ie3_pointwise (cliqueCount N k z))
    have hlhs : ∑ z ∈ Lm, (6 * (if 1 ≤ cliqueCount N k z then (1 : ℝ) else 0)) =
        6 * (Lm_pos.card : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_boole]
    have hrhs : ∑ z ∈ Lm, (6 * (cliqueCount N k z : ℝ) -
          3 * ((cliqueCount N k z * (cliqueCount N k z - 1) : ℕ) : ℝ) +
          ((cliqueCount N k z * (cliqueCount N k z - 1) * (cliqueCount N k z - 2) : ℕ) : ℝ)) =
        6 * (∑ z ∈ Lm, (cliqueCount N k z : ℝ)) -
        3 * (∑ z ∈ Lm, ((cliqueCount N k z * (cliqueCount N k z - 1) : ℕ) : ℝ)) +
        (∑ z ∈ Lm, ((cliqueCount N k z * (cliqueCount N k z - 1) * (cliqueCount N k z - 2) : ℕ) : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hpos_le : (Lm_pos.card : ℝ) ≤ (11 / 15 : ℝ) * (Lm.card : ℝ) := by
      linarith
    have hpart : Lm_pos.card + Lm_zero.card = Lm.card := by
      have hdisj : Disjoint Lm_pos Lm_zero := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have h1 := (Finset.mem_filter.mp hz1).2
        have h2 := (Finset.mem_filter.mp hz2).2
        omega
      have hunion : Lm_pos ∪ Lm_zero = Lm := by
        ext z
        simp only [Lm_pos, Lm_zero, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hc : 1 ≤ cliqueCount N k z
          · exact Or.inl ⟨h, hc⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hpart_r : (Lm_pos.card : ℝ) + (Lm_zero.card : ℝ) = (Lm.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  -- Circuit is constant b0 on >= 99/100 of level m
  set b0 : Bool := M.eval (List.ofFn (fun _ : Fin n => false))
  set Lm_diff := Lm.filter (fun z => M.eval (List.ofFn z) ≠ b0)
  have hdiff_le : (Lm_diff.card : ℝ) ≤ (1 / 100 : ℝ) * (Lm.card : ℝ) := by
    have hsub : Lm_diff ⊆ (circuitSupport n M).biUnion
        (fun b => Lm.filter (fun z => z b = true)) := by
      intro z hz
      have hzL := (Finset.mem_filter.mp hz).1
      have hne := (Finset.mem_filter.mp hz).2
      by_contra hnot
      rw [Finset.mem_biUnion] at hnot
      have hall_false : ∀ b ∈ circuitSupport n M, z b = false := by
        intro b hb
        cases hzb : z b with
        | false => rfl
        | true => exact absurd ⟨b, hb, Finset.mem_filter.mpr ⟨hzL, hzb⟩⟩ hnot
      exact hne (eval_eq_of_support_false hall_false)
    have hcard_bd : (Lm_diff.card : ℝ) ≤
        ∑ b ∈ circuitSupport n M, ((Lm.filter (fun z => z b = true)).card : ℝ) := by
      have hnat : Lm_diff.card ≤
          ∑ b ∈ circuitSupport n M, (Lm.filter (fun z => z b = true)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hterm : ∀ b ∈ circuitSupport n M,
        ((Lm.filter (fun z => z b = true)).card : ℝ) ≤ (Lm.card : ℝ) * p := by
      intro b _
      have hfeq : Lm.filter (fun z => z b = true) =
          Lm.filter (fun z => ∀ x ∈ ({b} : Finset (Fin n)), z x = true) := by
        ext z; simp
      rw [hfeq, card_levelSet_with {b} (by simpa using hm1), Finset.card_singleton, hLm_card]
      have hbd := choose_sub_le_real (s := 1) hm1 hmn hn_pos hm_le
      simpa using hbd
    have hsupp_card : ((circuitSupport n M).card : ℝ) ≤ ((2 * M.size + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_circuitSupport hM
    calc (Lm_diff.card : ℝ)
        ≤ ∑ b ∈ circuitSupport n M, ((Lm.filter (fun z => z b = true)).card : ℝ) := hcard_bd
      _ ≤ ∑ _b ∈ circuitSupport n M, ((Lm.card : ℝ) * p) := Finset.sum_le_sum hterm
      _ = ((circuitSupport n M).card : ℝ) * ((Lm.card : ℝ) * p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * M.size + 1 : ℕ) : ℝ) * ((Lm.card : ℝ) * p) :=
          mul_le_mul_of_nonneg_right hsupp_card (by positivity)
      _ = (((2 * M.size + 1 : ℕ) : ℝ) * p) * (Lm.card : ℝ) := by ring
      _ ≤ (1 / 100 : ℝ) * (Lm.card : ℝ) :=
          mul_le_mul_of_nonneg_right hsupp_p (Nat.cast_nonneg _)
  -- Rewrite herr_m in terms of cliqueCount
  set Lm_err := Lm.filter (fun z => ¬ (M.eval (List.ofFn z) = true ↔ 1 ≤ cliqueCount N k z))
  have herr_le : (Lm_err.card : ℝ) ≤ (1 / 10 : ℝ) * (Lm.card : ℝ) := by
    have hfeq : Lm_err = Finset.univ.filter (fun z : Fin n → Bool =>
        (Finset.univ.filter (fun b : Fin n => z b = true)).card = m ∧
        ¬ (M.eval (List.ofFn z) = true ↔
          ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
            (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
      ext z
      simp only [Lm_err, Lm, levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff : (1 ≤ cliqueCount N k z) ↔
          ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
            (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
        rw [clique_iff_edges, cliqueCount, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
        simp [Finset.Nonempty]
      rw [hiff]
    have hnat : Lm_err.card * 10 ≤ Lm.card := by
      rw [hfeq]
      exact herr_m
    have hreal : (Lm_err.card : ℝ) * 10 ≤ (Lm.card : ℝ) := by exact_mod_cast hnat
    linarith
  cases hb0 : b0 with
  | true =>
    have hsub : Lm_zero ⊆ Lm_diff ∪ Lm_err := by
      intro z hz
      have hzL := (Finset.mem_filter.mp hz).1
      have hz0 := (Finset.mem_filter.mp hz).2
      rw [Finset.mem_union]
      by_cases hev : M.eval (List.ofFn z) = true
      · right
        refine Finset.mem_filter.mpr ⟨hzL, ?_⟩
        intro hiff
        have := hiff.mp hev
        omega
      · left
        refine Finset.mem_filter.mpr ⟨hzL, ?_⟩
        rw [hb0]
        exact hev
    have hcard_le : (Lm_zero.card : ℝ) ≤ (Lm_diff.card : ℝ) + (Lm_err.card : ℝ) := by
      have hnat : Lm_zero.card ≤ Lm_diff.card + Lm_err.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    linarith
  | false =>
    have hsub : Lm_pos ⊆ Lm_diff ∪ Lm_err := by
      intro z hz
      have hzL := (Finset.mem_filter.mp hz).1
      have hzp := (Finset.mem_filter.mp hz).2
      rw [Finset.mem_union]
      by_cases hev : M.eval (List.ofFn z) = false
      · right
        refine Finset.mem_filter.mpr ⟨hzL, ?_⟩
        intro hiff
        have htr := hiff.mpr hzp
        rw [hev] at htr
        exact Bool.false_ne_true htr
      · left
        refine Finset.mem_filter.mpr ⟨hzL, ?_⟩
        rw [hb0]
        exact hev
    have hcard_le : (Lm_pos.card : ℝ) ≤ (Lm_diff.card : ℝ) + (Lm_err.card : ℝ) := by
      have hnat : Lm_pos.card ≤ Lm_diff.card + Lm_err.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    linarith

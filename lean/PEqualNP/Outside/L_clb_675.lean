import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_675

private lemma lem_671 (n l g e d : ℕ) (A B : Finset (Finset (Fin n))) (W : Finset (Fin n)) (γ : Fin n)
    (φ : Fin d → Fin n) (x y : Fin d → Finset (Fin n))
    (hA : ∀ a ∈ A, a.card = l) (_hB : ∀ b ∈ B, b.card = l + g)
    (hno1 : ∀ a ∈ A, ∀ b ∈ B, (a \ b).card ≠ 1)
    (hW : W.card = l + e) (hγ : γ ∉ W) (hφ : Function.Injective φ)
    (hprop : ∀ j : Fin d, φ j ∈ W ∧ x j ∈ A ∧ y j ∈ B ∧ x j ⊆ insert γ (W.erase (φ j)) ∧
      insert γ (W.erase (φ j)) ⊆ y j ∧ φ j ∉ y j) : d ≤ e + 1 := by
  classical
  by_cases hd : d = 0
  · omega
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let j0 : Fin d := ⟨0, hdpos⟩
  have h0 := hprop j0
  have hnotx0 : ∀ j : Fin d, φ j ∉ x j0 := by
    intro j
    by_cases hj : j = j0
    · subst hj
      intro hmem
      rcases Finset.mem_insert.mp (h0.2.2.2.1 hmem) with heq | her
      · exact hγ (heq ▸ h0.1)
      · exact (Finset.mem_erase.mp her).1 rfl
    · have hjprop := hprop j
      have hsd_sub : x j0 \ y j ⊆ {φ j} := by
        intro u hu
        have hux := (Finset.mem_sdiff.mp hu).1
        have huny := (Finset.mem_sdiff.mp hu).2
        rw [Finset.mem_singleton]
        rcases Finset.mem_insert.mp (h0.2.2.2.1 hux) with heq | huW
        · subst heq
          exact absurd (hjprop.2.2.2.2.1 (Finset.mem_insert_self _ _)) huny
        · have huW' : u ∈ W := (Finset.mem_erase.mp huW).2
          by_contra hune
          have hmem' : u ∈ insert γ (W.erase (φ j)) :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hune, huW'⟩)
          exact huny (hjprop.2.2.2.2.1 hmem')
      have hle : (x j0 \ y j).card ≤ 1 := by
        calc (x j0 \ y j).card ≤ ({φ j} : Finset (Fin n)).card := Finset.card_le_card hsd_sub
          _ = 1 := Finset.card_singleton (φ j)
      have hne1 : (x j0 \ y j).card ≠ 1 := hno1 (x j0) h0.2.1 (y j) hjprop.2.2.1
      have h0c : (x j0 \ y j).card = 0 := by omega
      have hsub : x j0 ⊆ y j := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0c)
      exact fun hmem => hjprop.2.2.2.2.2 (hsub hmem)
  let S : Finset (Fin n) := Finset.univ.image φ
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint S (x j0) := by
    rw [Finset.disjoint_left]
    intro u huS
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp huS
    exact hnotx0 j
  have hunion_sub : S ∪ x j0 ⊆ insert γ W := by
    refine Finset.union_subset ?_ ?_
    · intro u huS
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp huS
      exact Finset.mem_insert_of_mem (hprop j).1
    · intro u hux
      rcases Finset.mem_insert.mp (h0.2.2.2.1 hux) with heq | huW
      · subst heq; exact Finset.mem_insert_self _ W
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp huW).2
  have hcard_le := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, hScard, hA (x j0) h0.2.1,
      Finset.card_insert_of_notMem hγ, hW] at hcard_le
  omega

private lemma lem_672 (n l g e d : ℕ) (A B : Finset (Finset (Fin n))) (W : Finset (Fin n)) (φ : Fin n)
    (γ : Fin d → Fin n) (x y : Fin d → Finset (Fin n))
    (_hA : ∀ a ∈ A, a.card = l) (hB : ∀ b ∈ B, b.card = l + g)
    (hno1 : ∀ a ∈ A, ∀ b ∈ B, (a \ b).card ≠ 1)
    (hW : W.card = l + e) (hφ : φ ∈ W) (hγ : Function.Injective γ)
    (hprop : ∀ j : Fin d, γ j ∉ W ∧ x j ∈ A ∧ y j ∈ B ∧ x j ⊆ insert (γ j) (W.erase φ) ∧
      insert (γ j) (W.erase φ) ⊆ y j ∧ γ j ∈ x j) : d ≤ g - e + 1 := by
  classical
  by_cases hd : d = 0
  · omega
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let j0 : Fin d := ⟨0, hdpos⟩
  have h0 := hprop j0
  have hmemy0 : ∀ j : Fin d, γ j ∈ y j0 := by
    intro j
    by_cases hj : j = j0
    · subst hj
      exact h0.2.2.2.2.1 (h0.2.2.2.1 h0.2.2.2.2.2)
    · have hjprop := hprop j
      have hsd_sub : x j \ y j0 ⊆ {γ j} := by
        intro u hu
        have hux := (Finset.mem_sdiff.mp hu).1
        have huny := (Finset.mem_sdiff.mp hu).2
        rw [Finset.mem_singleton]
        rcases Finset.mem_insert.mp (hjprop.2.2.2.1 hux) with heq | huW
        · exact heq
        · exact absurd (h0.2.2.2.2.1 (Finset.mem_insert_of_mem huW)) huny
      have hle : (x j \ y j0).card ≤ 1 := by
        calc (x j \ y j0).card ≤ ({γ j} : Finset (Fin n)).card := Finset.card_le_card hsd_sub
          _ = 1 := Finset.card_singleton (γ j)
      have hne1 : (x j \ y j0).card ≠ 1 := hno1 (x j) hjprop.2.1 (y j0) h0.2.2.1
      have h0c : (x j \ y j0).card = 0 := by omega
      have hsub : x j ⊆ y j0 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0c)
      exact hsub hjprop.2.2.2.2.2
  have hWpos : 0 < W.card := Finset.card_pos.mpr ⟨φ, hφ⟩
  have herase_card : (W.erase φ).card = l + e - 1 := by
    rw [Finset.card_erase_of_mem hφ, hW]
  have hγ0_nmem : γ j0 ∉ W.erase φ := fun hm => h0.1 (Finset.mem_erase.mp hm).2
  have heg : l + e ≤ l + g := by
    have hc := Finset.card_le_card h0.2.2.2.2.1
    rw [Finset.card_insert_of_notMem hγ0_nmem, herase_card, hB (y j0) h0.2.2.1] at hc
    omega
  let S : Finset (Fin n) := Finset.univ.image γ
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hγ, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint S (W.erase φ) := by
    rw [Finset.disjoint_left]
    intro u huS huW
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp huS
    exact (hprop j).1 (Finset.mem_erase.mp huW).2
  have hunion_sub : S ∪ W.erase φ ⊆ y j0 := by
    refine Finset.union_subset ?_ ?_
    · intro u huS
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp huS
      exact hmemy0 j
    · intro u huW
      exact h0.2.2.2.2.1 (Finset.mem_insert_of_mem huW)
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, hScard, herase_card, hB (y j0) h0.2.2.1] at hle
  omega

private lemma lem_670 :
    ∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))),
      (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
      (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
      ∀ x₀ ∈ A, ∀ y₀ ∈ B, x₀ ⊆ y₀ →
        ∃ M : Finset (Fin n), x₀ ⊆ M ∧ M ⊆ y₀ ∧ (∀ x ∈ A, x ⊆ M → x = x₀) ∧ (∀ y ∈ B, M ⊆ y → y = y₀) := by
  classical
  intro n l g A B hA hB hno1 x₀ hx₀A y₀ hy₀B hx₀y₀
  let F : Finset (Finset (Fin n)) :=
    y₀.powerset.filter (fun M => x₀ ⊆ M ∧ ∀ x ∈ A, x ⊆ M → x = x₀)
  have hx₀F : x₀ ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hx₀y₀, Finset.Subset.rfl, ?_⟩
    intro x hxA hxx₀
    exact Finset.eq_of_subset_of_card_le hxx₀ (by rw [hA x hxA, hA x₀ hx₀A])
  obtain ⟨M, hMF, hMmax⟩ := Finset.exists_max_image F Finset.card ⟨x₀, hx₀F⟩
  have hM' := Finset.mem_filter.mp hMF
  have hMy₀ : M ⊆ y₀ := Finset.mem_powerset.mp hM'.1
  refine ⟨M, hM'.2.1, hMy₀, hM'.2.2, ?_⟩
  intro y hyB hMy
  by_contra hyne
  have hnsub : ¬ y₀ ⊆ y := by
    intro hsub
    exact hyne (Finset.eq_of_subset_of_card_le hsub (by rw [hB y hyB, hB y₀ hy₀B])).symm
  obtain ⟨v, hvy₀, hvny⟩ := Finset.not_subset.mp hnsub
  have hvnM : v ∉ M := fun hvM => hvny (hMy hvM)
  let M' : Finset (Fin n) := insert v M
  have hM'sub : M' ⊆ y₀ := Finset.insert_subset hvy₀ hMy₀
  have hx₀M' : x₀ ⊆ M' := hM'.2.1.trans (Finset.subset_insert v M)
  have hM'card : M.card < M'.card := by
    rw [Finset.card_insert_of_notMem hvnM]
    omega
  have hM'notF : M' ∉ F := by
    intro hmem
    have hle := hMmax M' hmem
    omega
  have hex : ∃ x ∈ A, x ⊆ M' ∧ x ≠ x₀ := by
    by_contra hno
    push Not at hno
    exact hM'notF (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'sub, hx₀M', hno⟩)
  obtain ⟨x, hxA, hxM', hxne⟩ := hex
  have hvx : v ∈ x := by
    by_contra hvnx
    have hxM : x ⊆ M := by
      intro u hu
      rcases Finset.mem_insert.mp (hxM' hu) with rfl | huM
      · exact absurd hu hvnx
      · exact huM
    exact hxne (hM'.2.2 x hxA hxM)
  have hsd : x \ y = {v} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hux, huny⟩
      rcases Finset.mem_insert.mp (hxM' hux) with rfl | huM
      · rfl
      · exact absurd (hMy huM) huny
    · rintro rfl
      exact ⟨hvx, hvny⟩
  have hcard1 : (x \ y).card = 1 := by rw [hsd, Finset.card_singleton]
  exact hno1 x hxA y hyB hcard1

private lemma lem_674 :
    ∀ (n l g e : ℕ) (A B : Finset (Finset (Fin n))) (M : Finset (Fin n) × Finset (Fin n) → Finset (Fin n)),
      1 ≤ l → l + g + 1 ≤ n → e ≤ g →
      (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
      (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
      (∀ p ∈ A ×ˢ B, p.1 ⊆ p.2 →
        p.1 ⊆ M p ∧ M p ⊆ p.2 ∧ (∀ x ∈ A, x ⊆ M p → x = p.1) ∧ (∀ y ∈ B, M p ⊆ y → y = p.2)) →
      ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2 ∧ (M p).card = l + e)).card *
          (l * (n - l - g)) ≤
        Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)) := by
  classical
  intro n l g e A B M hl hlg heg hA hB hno1 hM
  let S : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (A ×ˢ B).filter (fun p => p.1 ⊆ p.2 ∧ (M p).card = l + e)
  let I : Finset ((Finset (Fin n) × Finset (Fin n)) × Fin n × Fin n) :=
    (S ×ˢ (Finset.univ ×ˢ Finset.univ)).filter (fun t => t.2.1 ∈ t.1.1 ∧ t.2.2 ∉ t.1.2)
  have hI_lhs : I.card = S.card * (l * (n - l - g)) := by
    have h1 : I.card = ∑ p ∈ S, ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
        (fun q => q.1 ∈ p.1 ∧ q.2 ∉ p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    have h2 : ∀ p ∈ S, ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
        (fun q => q.1 ∈ p.1 ∧ q.2 ∉ p.2)).card = l * (n - l - g) := by
      intro p hp
      have hpS := Finset.mem_filter.mp hp
      have hpAB := Finset.mem_product.mp hpS.1
      have heq : (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
          (fun q => q.1 ∈ p.1 ∧ q.2 ∉ p.2) = p.1 ×ˢ (Finset.univ \ p.2) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_sdiff]
      rw [heq, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hA p.1 hpAB.1, hB p.2 hpAB.2]
      have : n - (l + g) = n - l - g := by omega
      rw [this]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  let Q : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (l + e)
  let toW : ((Finset (Fin n) × Finset (Fin n)) × Fin n × Fin n) → Finset (Fin n) :=
    fun t => insert t.2.2 ((M t.1).erase t.2.1)
  have htoW_props : ∀ t ∈ I,
      toW t ∈ Q ∧ t.2.1 ∉ toW t ∧ t.2.2 ∈ toW t ∧
      M t.1 = insert t.2.1 ((toW t).erase t.2.2) := by
    intro t ht
    have htf := Finset.mem_filter.mp ht
    have htP := Finset.mem_product.mp htf.1
    have hpS := Finset.mem_filter.mp htP.1
    have hpM := hM t.1 hpS.1 hpS.2.1
    have hφM : t.2.1 ∈ M t.1 := hpM.1 htf.2.1
    have hγnM : t.2.2 ∉ M t.1 := fun hm => htf.2.2 (hpM.2.1 hm)
    have hne : t.2.1 ≠ t.2.2 := fun heq => hγnM (heq ▸ hφM)
    have hγner : t.2.2 ∉ (M t.1).erase t.2.1 := fun hm => hγnM (Finset.mem_erase.mp hm).2
    have hcardW : (toW t).card = l + e := by
      rw [Finset.card_insert_of_notMem hγner, Finset.card_erase_of_mem hφM, hpS.2.2]
      omega
    have hWmem : toW t ∈ Q := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardW⟩
    have hφnW : t.2.1 ∉ toW t := by
      intro hm
      rcases Finset.mem_insert.mp hm with heq | her
      · exact hne heq
      · exact (Finset.mem_erase.mp her).1 rfl
    have hγW : t.2.2 ∈ toW t := Finset.mem_insert_self _ _
    have hMeq : M t.1 = insert t.2.1 ((toW t).erase t.2.2) := by
      ext u
      simp only [toW, Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hu
        by_cases h1 : u = t.2.1
        · exact Or.inl h1
        · refine Or.inr ⟨fun h2 => hγnM (h2 ▸ hu), Or.inr ⟨h1, hu⟩⟩
      · rintro (rfl | ⟨h1, rfl | ⟨_, hu⟩⟩)
        · exact hφM
        · exact absurd rfl h1
        · exact hu
    exact ⟨hWmem, hφnW, hγW, hMeq⟩
  have huniq : ∀ t1 ∈ I, ∀ t2 ∈ I, toW t1 = toW t2 → t1.2 = t2.2 → t1 = t2 := by
    intro t1 ht1 t2 ht2 hW h2
    have h1p := htoW_props t1 ht1
    have h2p := htoW_props t2 ht2
    have hM12 : M t1.1 = M t2.1 := by
      rw [h1p.2.2.2, h2p.2.2.2, hW, h2]
    have ht1S := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht1).1).1
    have ht2S := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht2).1).1
    have ht1AB := Finset.mem_product.mp ht1S.1
    have ht2AB := Finset.mem_product.mp ht2S.1
    have hM1 := hM t1.1 ht1S.1 ht1S.2.1
    have hM2 := hM t2.1 ht2S.1 ht2S.2.1
    have hx : t1.1.1 = t2.1.1 := hM2.2.2.1 t1.1.1 ht1AB.1 (hM12 ▸ hM1.1)
    have hy : t1.1.2 = t2.1.2 := hM2.2.2.2 t1.1.2 ht1AB.2 (hM12.symm ▸ hM1.2.1)
    exact Prod.ext (Prod.ext hx hy) h2
  have hI_rhs : I.card ≤ Q.card * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := toW) (s := I) (t := Q) (fun t ht => (htoW_props t ht).1)]
    calc ∑ W ∈ Q, (I.filter (fun t => toW t = W)).card
        ≤ ∑ W ∈ Q, min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)) := by
          refine Finset.sum_le_sum fun W hWQ => ?_
          have hWcard : W.card = l + e := (Finset.mem_powersetCard.mp hWQ).2
          let Iw := I.filter (fun t => toW t = W)
          refine le_min ?_ ?_
          ·
            have hmaps : Set.MapsTo (fun t : ((Finset (Fin n) × Finset (Fin n)) × Fin n × Fin n) => t.2.1)
                (Iw : Set _) ((Finset.univ \ W : Finset (Fin n)) : Set _) := by
              intro t ht
              have htf := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
              refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
              rw [← htf.2]; exact (htoW_props t htf.1).2.1
            rw [Finset.card_eq_sum_card_fiberwise hmaps]
            calc ∑ φ ∈ Finset.univ \ W, (Iw.filter (fun t => t.2.1 = φ)).card
                ≤ ∑ φ ∈ Finset.univ \ W, (e + 1) := by
                  refine Finset.sum_le_sum fun φ hφ => ?_
                  let F := Iw.filter (fun t => t.2.1 = φ)
                  have hφnW : φ ∉ W := (Finset.mem_sdiff.mp hφ).2
                  let eqv := F.equivFin
                  have hinj : Function.Injective (fun j : Fin F.card => (eqv.symm j).1.2.2) := by
                    intro j1 j2 heq
                    have hm1 := Finset.mem_filter.mp (eqv.symm j1).2
                    have hm2 := Finset.mem_filter.mp (eqv.symm j2).2
                    have hi1 := Finset.mem_filter.mp hm1.1
                    have hi2 := Finset.mem_filter.mp hm2.1
                    have ht_eq := huniq _ hi1.1 _ hi2.1 (hi1.2.trans hi2.2.symm)
                      (Prod.ext (hm1.2.trans hm2.2.symm) heq)
                    exact eqv.symm.injective (Subtype.ext ht_eq)
                  refine lem_671 n l g e F.card A B W φ
                    (fun j => (eqv.symm j).1.2.2) (fun j => (eqv.symm j).1.1.1) (fun j => (eqv.symm j).1.1.2)
                    hA hB hno1 hWcard hφnW hinj ?_
                  intro j
                  have hm := Finset.mem_filter.mp (eqv.symm j).2
                  have hi := Finset.mem_filter.mp hm.1
                  have hp := htoW_props _ hi.1
                  have htf := Finset.mem_filter.mp hi.1
                  have hpS := Finset.mem_filter.mp (Finset.mem_product.mp htf.1).1
                  have hpAB := Finset.mem_product.mp hpS.1
                  have hpM := hM _ hpS.1 hpS.2.1
                  have hMeq : M (eqv.symm j).1.1 = insert φ (W.erase (eqv.symm j).1.2.2) := by
                    rw [hp.2.2.2, hi.2, hm.2]
                  refine ⟨hi.2 ▸ hp.2.2.1, hpAB.1, hpAB.2, hMeq ▸ hpM.1, hMeq ▸ hpM.2.1, htf.2.2⟩
              _ = (e + 1) * (n - l - e) := by
                  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                      Finset.card_univ, Fintype.card_fin, hWcard, smul_eq_mul]
                  have : n - (l + e) = n - l - e := by omega
                  rw [this, mul_comm]
          ·
            have hmaps : Set.MapsTo (fun t : ((Finset (Fin n) × Finset (Fin n)) × Fin n × Fin n) => t.2.2)
                (Iw : Set _) (W : Set _) := by
              intro t ht
              have htf := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
              refine Finset.mem_coe.mpr ?_
              rw [← htf.2]; exact (htoW_props t htf.1).2.2.1
            rw [Finset.card_eq_sum_card_fiberwise hmaps]
            calc ∑ γ ∈ W, (Iw.filter (fun t => t.2.2 = γ)).card
                ≤ ∑ γ ∈ W, (g - e + 1) := by
                  refine Finset.sum_le_sum fun γ hγW => ?_
                  let F := Iw.filter (fun t => t.2.2 = γ)
                  let eqv := F.equivFin
                  have hinj : Function.Injective (fun j : Fin F.card => (eqv.symm j).1.2.1) := by
                    intro j1 j2 heq
                    have hm1 := Finset.mem_filter.mp (eqv.symm j1).2
                    have hm2 := Finset.mem_filter.mp (eqv.symm j2).2
                    have hi1 := Finset.mem_filter.mp hm1.1
                    have hi2 := Finset.mem_filter.mp hm2.1
                    have ht_eq := huniq _ hi1.1 _ hi2.1 (hi1.2.trans hi2.2.symm)
                      (Prod.ext heq (hm1.2.trans hm2.2.symm))
                    exact eqv.symm.injective (Subtype.ext ht_eq)
                  refine lem_672 n l g e F.card A B W γ
                    (fun j => (eqv.symm j).1.2.1) (fun j => (eqv.symm j).1.1.1) (fun j => (eqv.symm j).1.1.2)
                    hA hB hno1 hWcard hγW hinj ?_
                  intro j
                  have hm := Finset.mem_filter.mp (eqv.symm j).2
                  have hi := Finset.mem_filter.mp hm.1
                  have hp := htoW_props _ hi.1
                  have htf := Finset.mem_filter.mp hi.1
                  have hpS := Finset.mem_filter.mp (Finset.mem_product.mp htf.1).1
                  have hpAB := Finset.mem_product.mp hpS.1
                  have hpM := hM _ hpS.1 hpS.2.1
                  have hMeq : M (eqv.symm j).1.1 = insert (eqv.symm j).1.2.1 (W.erase γ) := by
                    rw [hp.2.2.2, hi.2, hm.2]
                  refine ⟨hi.2 ▸ hp.2.1, hpAB.1, hpAB.2, hMeq ▸ hpM.1, hMeq ▸ hpM.2.1, htf.2.1⟩
              _ = (g - e + 1) * (l + e) := by
                  rw [Finset.sum_const, hWcard, smul_eq_mul, mul_comm]
      _ = Q.card * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hQcard : Q.card = Nat.choose n (l + e) := by
    simp only [Q, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hI_lhs, hQcard] at hI_rhs
  exact hI_rhs

private lemma lem_673 :
    ∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))), 1 ≤ l → l + g + 1 ≤ n →
      (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
      (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
      ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card * (l * (n - l - g)) ≤
        (Finset.range (g + 1)).sum (fun e : ℕ =>
          Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e))) := by
  classical
  intro n l g A B hl hlg hA hB hno1
  let M : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) := fun p =>
    if h : p ∈ A ×ˢ B ∧ p.1 ⊆ p.2 then
      Classical.choose (lem_670 n l g A B hA hB hno1 p.1 (Finset.mem_product.mp h.1).1
        p.2 (Finset.mem_product.mp h.1).2 h.2)
    else ∅
  have hM : ∀ p ∈ A ×ˢ B, p.1 ⊆ p.2 →
      p.1 ⊆ M p ∧ M p ⊆ p.2 ∧ (∀ x ∈ A, x ⊆ M p → x = p.1) ∧ (∀ y ∈ B, M p ⊆ y → y = p.2) := by
    intro p hp hsub
    simp only [M, hp, hsub, and_self, ↓reduceDIte]
    exact Classical.choose_spec (lem_670 n l g A B hA hB hno1 p.1 (Finset.mem_product.mp hp).1
      p.2 (Finset.mem_product.mp hp).2 hsub)
  let Y : Finset (Finset (Fin n) × Finset (Fin n)) := (A ×ˢ B).filter (fun p => p.1 ⊆ p.2)
  have hmaps : Set.MapsTo (fun p : Finset (Fin n) × Finset (Fin n) => (M p).card - l)
      (Y : Set _) ((Finset.range (g + 1)) : Set _) := by
    intro p hp
    have hpf := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hpAB := Finset.mem_product.mp hpf.1
    have hpM := hM p hpf.1 hpf.2
    have hle : (M p).card ≤ l + g := by
      calc (M p).card ≤ p.2.card := Finset.card_le_card hpM.2.1
        _ = l + g := hB p.2 hpAB.2
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have heg : e ≤ g := by have := Finset.mem_range.mp he; omega
  have hfeq : Y.filter (fun p => (M p).card - l = e) =
      (A ×ˢ B).filter (fun p => p.1 ⊆ p.2 ∧ (M p).card = l + e) := by
    ext p
    simp only [Y, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpAB, hsub⟩, hce⟩
      have hpM := hM p hpAB hsub
      have hge : l ≤ (M p).card := by
        calc l = p.1.card := (hA p.1 (Finset.mem_product.mp hpAB).1).symm
          _ ≤ (M p).card := Finset.card_le_card hpM.1
      exact ⟨hpAB, hsub, by omega⟩
    · rintro ⟨hpAB, hsub, hce⟩
      exact ⟨⟨hpAB, hsub⟩, by omega⟩
  rw [hfeq]
  exact lem_674 n l g e A B M hl hlg heg hA hB hno1 hM

private lemma sum_min_eq : ∀ g : ℕ,
    (Finset.range (g + 1)).sum (fun e : ℕ => min (e + 1) (g - e + 1)) = (g + 2) ^ 2 / 4 := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    match g with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : (Finset.range (k + 1)).sum (fun e : ℕ => min (e + 1 + 1) (k + 2 - (e + 1) + 1)) =
          (Finset.range (k + 1)).sum (fun e : ℕ => min (e + 1) (k - e + 1) + 1) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hek : e ≤ k := by have := Finset.mem_range.mp he; omega
        omega
      rw [hmid, Finset.sum_add_distrib, ih k (by omega), Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hmin0 : min (0 + 1) (k + 2 - 0 + 1) = 1 := by omega
      have hminLast : min (k + 1 + 1 + 1) (k + 2 - (k + 1 + 1) + 1) = 1 := by omega
      rw [hmin0, hminLast]
      have hsq : (k + 2 + 2) ^ 2 = (k + 2) ^ 2 + (k + 3) * 4 := by ring
      rw [hsq, Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
      omega

private lemma fact_mul_pow_le (a k μ : ℕ) (hμ : μ ≤ a) :
    Nat.factorial a * μ ^ k ≤ Nat.factorial (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.add_succ, Nat.factorial_succ, mul_comm (a + k + 1)]
    exact Nat.mul_le_mul ih (by omega)

private lemma choose_prod_fact (n l g : ℕ) (hlg : l + g ≤ n) :
    Nat.choose n l * Nat.choose (n - l) g * Nat.factorial l * Nat.factorial g * Nat.factorial (n - l - g) =
      Nat.factorial n := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show l ≤ n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show g ≤ n - l by omega)
  calc Nat.choose n l * Nat.choose (n - l) g * Nat.factorial l * Nat.factorial g * Nat.factorial (n - l - g)
      = Nat.choose n l * Nat.factorial l * (Nat.choose (n - l) g * Nat.factorial g * Nat.factorial (n - l - g)) := by ring
    _ = Nat.choose n l * Nat.factorial l * Nat.factorial (n - l) := by rw [h2]
    _ = Nat.factorial n := h1

end PEqualNP.Outside.L_clb_675

open PEqualNP.Outside.L_clb_675 in
theorem PEqualNP.Outside.L_clb_675 :
∀ (n l g : ℕ) (A B : Finset (Finset (Fin n))), 1 ≤ l → l + g + 1 ≤ n →
  (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
  (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
  ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)).card *
      (2 * (min l (n - l - g)) ^ (g + 1)) ≤
    Nat.factorial g * (g ^ 2 + g + 2) * Nat.choose n l * Nat.choose (n - l) g := by
  classical
  intro n l g A B hl hlg hA hB hno1
  let μ := min l (n - l - g)
  have hμ_pos : 1 ≤ μ := by simp only [μ]; omega
  have hμl : μ ≤ l := Nat.min_le_left _ _
  have hμm : μ ≤ n - l - g := Nat.min_le_right _ _
  let Y := (A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2)
  have h673 := lem_673 n l g A B hl hlg hA hB hno1
  by_cases hg0 : g = 0
  · subst hg0
    simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.sub_zero,
      Nat.zero_add, one_mul, Nat.factorial_zero,
      Nat.choose_zero_right, mul_one, pow_one] at h673 ⊢
    have hmin : min (n - l) l = μ := by simp only [μ, Nat.sub_zero]; exact Nat.min_comm (n - l) l
    rw [hmin] at h673
    have hmul : Y.card * (2 * μ) * μ ≤ (2 * Nat.choose n l) * μ := by
      calc Y.card * (2 * μ) * μ = 2 * (Y.card * (μ * μ)) := by ring
        _ ≤ 2 * (Y.card * (l * (n - l))) := by
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Y.card (Nat.mul_le_mul hμl hμm))
        _ ≤ 2 * (Nat.choose n l * μ) := Nat.mul_le_mul_left 2 h673
        _ = (2 * Nat.choose n l) * μ := by ring
    have hcancel := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < μ)
    simpa only [Y, μ, Nat.sub_zero, Nat.zero_pow (by decide : 0 < 2), Nat.zero_add] using hcancel
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
  have hterm : ∀ e ∈ Finset.range (g + 1),
      μ ^ (g - 1) * (Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e))) ≤
        min (e + 1) (g - e + 1) * (Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g) := by
    intro e he
    have heg : e ≤ g := by have := Finset.mem_range.mp he; omega
    have hcpf := choose_prod_fact n l g (by omega)
    have hcn := Nat.choose_mul_factorial_mul_factorial (show l + e ≤ n by omega)
    have hne_eq : n - (l + e) = n - l - e := by omega
    rw [hne_eq] at hcn
    by_cases hcmp : e + 1 ≤ g - e + 1
    · have hmin_rhs : min (e + 1) (g - e + 1) = e + 1 := min_eq_left hcmp
      rw [hmin_rhs]
      have hstep : μ ^ (g - 1) * Nat.choose n (l + e) * (n - l - e) ≤
          Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g := by
        have hpos : 0 < Nat.factorial (l + e) * Nat.factorial (n - l - e - 1) *
            Nat.factorial l * Nat.factorial (n - l - g) := by positivity
        refine Nat.le_of_mul_le_mul_right ?_ hpos
        have hfp : (n - l - e) * Nat.factorial (n - l - e - 1) = Nat.factorial (n - l - e) :=
          Nat.mul_factorial_pred (by omega)
        have hlhs : μ ^ (g - 1) * Nat.choose n (l + e) * (n - l - e) *
            (Nat.factorial (l + e) * Nat.factorial (n - l - e - 1) * Nat.factorial l * Nat.factorial (n - l - g)) =
            Nat.factorial n * (Nat.factorial l * Nat.factorial (n - l - g) * μ ^ (g - 1)) := by
          calc _ = μ ^ (g - 1) * (Nat.choose n (l + e) * Nat.factorial (l + e) *
                  ((n - l - e) * Nat.factorial (n - l - e - 1))) *
                  (Nat.factorial l * Nat.factorial (n - l - g)) := by ring
            _ = μ ^ (g - 1) * Nat.factorial n * (Nat.factorial l * Nat.factorial (n - l - g)) := by
                  rw [hfp, hcn]
            _ = Nat.factorial n * (Nat.factorial l * Nat.factorial (n - l - g) * μ ^ (g - 1)) := by ring
        have hrhs : Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g *
            (Nat.factorial (l + e) * Nat.factorial (n - l - e - 1) * Nat.factorial l * Nat.factorial (n - l - g)) =
            Nat.factorial n * (Nat.factorial (l + e) * Nat.factorial (n - l - e - 1)) := by
          calc _ = (Nat.choose n l * Nat.choose (n - l) g * Nat.factorial l * Nat.factorial g *
                  Nat.factorial (n - l - g)) * (Nat.factorial (l + e) * Nat.factorial (n - l - e - 1)) := by ring
            _ = Nat.factorial n * (Nat.factorial (l + e) * Nat.factorial (n - l - e - 1)) := by rw [hcpf]
        rw [hlhs, hrhs]
        refine Nat.mul_le_mul_left (Nat.factorial n) ?_
        have hfl := fact_mul_pow_le l e μ hμl
        have hfm := fact_mul_pow_le (n - l - g) (g - e - 1) μ hμm
        have hmeq : n - l - g + (g - e - 1) = n - l - e - 1 := by omega
        rw [hmeq] at hfm
        have hpow : μ ^ (g - 1) = μ ^ e * μ ^ (g - e - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        calc Nat.factorial l * Nat.factorial (n - l - g) * (μ ^ e * μ ^ (g - e - 1))
            = (Nat.factorial l * μ ^ e) * (Nat.factorial (n - l - g) * μ ^ (g - e - 1)) := by ring
          _ ≤ Nat.factorial (l + e) * Nat.factorial (n - l - e - 1) := Nat.mul_le_mul hfl hfm
      calc μ ^ (g - 1) * (Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)))
          ≤ μ ^ (g - 1) * (Nat.choose n (l + e) * ((e + 1) * (n - l - e))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
        _ = (e + 1) * (μ ^ (g - 1) * Nat.choose n (l + e) * (n - l - e)) := by ring
        _ ≤ (e + 1) * (Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g) :=
            Nat.mul_le_mul_left _ hstep
    · have hmin_rhs : min (e + 1) (g - e + 1) = g - e + 1 := min_eq_right (by omega)
      rw [hmin_rhs]
      have hstep : μ ^ (g - 1) * Nat.choose n (l + e) * (l + e) ≤
          Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g := by
        have hpos : 0 < Nat.factorial (l + e - 1) * Nat.factorial (n - l - e) *
            Nat.factorial l * Nat.factorial (n - l - g) := by positivity
        refine Nat.le_of_mul_le_mul_right ?_ hpos
        have hfp : (l + e) * Nat.factorial (l + e - 1) = Nat.factorial (l + e) :=
          Nat.mul_factorial_pred (by omega)
        have hlhs : μ ^ (g - 1) * Nat.choose n (l + e) * (l + e) *
            (Nat.factorial (l + e - 1) * Nat.factorial (n - l - e) * Nat.factorial l * Nat.factorial (n - l - g)) =
            Nat.factorial n * (Nat.factorial l * Nat.factorial (n - l - g) * μ ^ (g - 1)) := by
          calc _ = μ ^ (g - 1) * (Nat.choose n (l + e) * ((l + e) * Nat.factorial (l + e - 1)) *
                  Nat.factorial (n - l - e)) * (Nat.factorial l * Nat.factorial (n - l - g)) := by ring
            _ = μ ^ (g - 1) * Nat.factorial n * (Nat.factorial l * Nat.factorial (n - l - g)) := by
                  rw [hfp, hcn]
            _ = Nat.factorial n * (Nat.factorial l * Nat.factorial (n - l - g) * μ ^ (g - 1)) := by ring
        have hrhs : Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g *
            (Nat.factorial (l + e - 1) * Nat.factorial (n - l - e) * Nat.factorial l * Nat.factorial (n - l - g)) =
            Nat.factorial n * (Nat.factorial (l + e - 1) * Nat.factorial (n - l - e)) := by
          calc _ = (Nat.choose n l * Nat.choose (n - l) g * Nat.factorial l * Nat.factorial g *
                  Nat.factorial (n - l - g)) * (Nat.factorial (l + e - 1) * Nat.factorial (n - l - e)) := by ring
            _ = Nat.factorial n * (Nat.factorial (l + e - 1) * Nat.factorial (n - l - e)) := by rw [hcpf]
        rw [hlhs, hrhs]
        refine Nat.mul_le_mul_left (Nat.factorial n) ?_
        have hfl := fact_mul_pow_le l (e - 1) μ hμl
        have hleq : l + (e - 1) = l + e - 1 := by omega
        rw [hleq] at hfl
        have hfm := fact_mul_pow_le (n - l - g) (g - e) μ hμm
        have hmeq : n - l - g + (g - e) = n - l - e := by omega
        rw [hmeq] at hfm
        have hpow : μ ^ (g - 1) = μ ^ (e - 1) * μ ^ (g - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        calc Nat.factorial l * Nat.factorial (n - l - g) * (μ ^ (e - 1) * μ ^ (g - e))
            = (Nat.factorial l * μ ^ (e - 1)) * (Nat.factorial (n - l - g) * μ ^ (g - e)) := by ring
          _ ≤ Nat.factorial (l + e - 1) * Nat.factorial (n - l - e) := Nat.mul_le_mul hfl hfm
      calc μ ^ (g - 1) * (Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)))
          ≤ μ ^ (g - 1) * (Nat.choose n (l + e) * ((g - e + 1) * (l + e))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
        _ = (g - e + 1) * (μ ^ (g - 1) * Nat.choose n (l + e) * (l + e)) := by ring
        _ ≤ (g - e + 1) * (Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g) :=
            Nat.mul_le_mul_left _ hstep
  have h2sum : 2 * ((g + 2) ^ 2 / 4) ≤ g ^ 2 + g + 2 := by
    match g with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have : 2 * ((k + 2 + 2) ^ 2) ≤ 4 * ((k + 2) ^ 2 + (k + 2) + 2) := by nlinarith
      omega
  have hpow2 : μ ^ (g + 1) = μ ^ (g - 1) * (μ * μ) := by
    calc μ ^ (g + 1) = μ ^ ((g - 1) + 2) := by congr 1; omega
      _ = μ ^ (g - 1) * μ ^ 2 := pow_add μ (g - 1) 2
      _ = μ ^ (g - 1) * (μ * μ) := by ring
  calc Y.card * (2 * μ ^ (g + 1))
      = 2 * (μ ^ (g - 1) * (Y.card * (μ * μ))) := by rw [hpow2]; ring
    _ ≤ 2 * (μ ^ (g - 1) * (Y.card * (l * (n - l - g)))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hμl hμm)))
    _ ≤ 2 * (μ ^ (g - 1) * (Finset.range (g + 1)).sum (fun e : ℕ =>
          Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h673)
    _ = 2 * (Finset.range (g + 1)).sum (fun e : ℕ =>
          μ ^ (g - 1) * (Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)))) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (Finset.range (g + 1)).sum (fun e : ℕ =>
          min (e + 1) (g - e + 1) * (Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g)) :=
        Nat.mul_le_mul_left 2 (Finset.sum_le_sum hterm)
    _ = 2 * ((g + 2) ^ 2 / 4) * (Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g) := by
        rw [← Finset.sum_mul, sum_min_eq]; ring
    _ ≤ (g ^ 2 + g + 2) * (Nat.factorial g * Nat.choose n l * Nat.choose (n - l) g) :=
        Nat.mul_le_mul_right _ h2sum
    _ = Nat.factorial g * (g ^ 2 + g + 2) * Nat.choose n l * Nat.choose (n - l) g := by ring

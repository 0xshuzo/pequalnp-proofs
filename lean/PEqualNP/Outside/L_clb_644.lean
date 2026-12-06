import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_644_aux

open scoped Classical

private def Good {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  (∀ J ∈ H, J.card = r) ∧
  ∀ S : Finset (Fin n), S.card ≤ r - 2 →
    ∀ J₁ ∈ H, ∀ J₂ ∈ H, ∀ J₃ ∈ H, S ⊆ J₁ → S ⊆ J₂ → S ⊆ J₃ → Disjoint (J₁ \ S) (J₂ \ S) →
      ¬ (((J₃ \ S) ∩ (J₁ \ S)).Nonempty ∧ ((J₃ \ S) ∩ (J₂ \ S)).Nonempty)

private lemma good_subset {n r : ℕ} {H H' : Finset (Finset (Fin n))}
    (hG : Good r H) (hsub : H' ⊆ H) : Good r H' :=
  ⟨fun J hJ => hG.1 J (hsub hJ),
   fun S hS J₁ h1 J₂ h2 J₃ h3 => hG.2 S hS J₁ (hsub h1) J₂ (hsub h2) J₃ (hsub h3)⟩

private lemma split_disjoint_verts {n r : ℕ} {H : Finset (Finset (Fin n))}
    (hG : Good r H) {J₀ : Finset (Fin n)} (hJ₀ : J₀ ∈ H) :
    let C := H.filter (fun J => (J ∩ J₀).Nonempty)
    let H' := H \ C
    Disjoint (C.biUnion id) (H'.biUnion id) ∧
    (H.biUnion id).card = (C.biUnion id).card + (H'.biUnion id).card ∧
    H.card = C.card + H'.card := by
  intro C H'
  have hdisj : Disjoint (C.biUnion id) (H'.biUnion id) := by
    rw [Finset.disjoint_left]
    intro v hvC hvH'
    rw [Finset.mem_biUnion] at hvC hvH'
    obtain ⟨J, hJC, hvJ⟩ := hvC
    obtain ⟨K, hKH', hvK⟩ := hvH'
    have hJH : J ∈ H := (Finset.mem_filter.mp hJC).1
    have hJJ₀ : (J ∩ J₀).Nonempty := (Finset.mem_filter.mp hJC).2
    have hKH : K ∈ H := (Finset.mem_sdiff.mp hKH').1
    have hnotC : K ∉ C := (Finset.mem_sdiff.mp hKH').2
    have hdisjKJ₀ : Disjoint K J₀ := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      intro hne
      exact hnotC (Finset.mem_filter.mpr ⟨hKH, hne⟩)
    have hJK : (J ∩ K).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvJ, hvK⟩⟩
    have hforb := hG.2 ∅ (by simp) J₀ hJ₀ K hKH J hJH
      (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
      (by simpa using hdisjKJ₀.symm)
    exact hforb ⟨by simpa using hJJ₀, by simpa using hJK⟩
  have hCsub : C ⊆ H := Finset.filter_subset _ _
  have hunion : H = C ∪ H' := (Finset.union_sdiff_of_subset hCsub).symm
  have hdisj_sets : Disjoint C H' := disjoint_sdiff_self_right
  refine ⟨hdisj, ?_, ?_⟩
  · have hb : H.biUnion id = C.biUnion id ∪ H'.biUnion id := by
      rw [hunion]; ext u; simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨J, h1 | h2, hu⟩
        · exact Or.inl ⟨J, h1, hu⟩
        · exact Or.inr ⟨J, h2, hu⟩
      · rintro (⟨J, h1, hu⟩ | ⟨J, h2, hu⟩)
        · exact ⟨J, Or.inl h1, hu⟩
        · exact ⟨J, Or.inr h2, hu⟩
    rw [hb, Finset.card_union_of_disjoint hdisj]
  · rw [hunion, Finset.card_union_of_disjoint hdisj_sets]

private lemma base_two_cluster {n : ℕ} {C : Finset (Finset (Fin n))}
    (hG : Good 2 C) {J₀ : Finset (Fin n)} (hJ₀ : J₀ ∈ C)
    (hmeet : ∀ J ∈ C, (J ∩ J₀).Nonempty) :
    C.card ≤ (C.biUnion id).card := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hG.1 J₀ hJ₀)
  by_cases ha_all : ∀ J ∈ C, a ∈ J
  ·
    have hcard_er : ∀ J ∈ C, (J.erase a).card = 1 := by
      intro J hJ
      rw [Finset.card_erase_of_mem (ha_all J hJ), hG.1 J hJ]
    let f : Finset (Fin n) → Fin n := fun J =>
      if h : (J.erase a).card = 1 then (Finset.card_eq_one.mp h).choose else a
    have hf_mem : ∀ J ∈ C, f J ∈ (C.biUnion id).erase a := by
      intro J hJ
      have hc := hcard_er J hJ
      have hfeq : J.erase a = {f J} := by
        dsimp only [f]; rw [dif_pos hc]; exact (Finset.card_eq_one.mp hc).choose_spec
      have hmem : f J ∈ J.erase a := hfeq ▸ Finset.mem_singleton_self _
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1,
        Finset.mem_biUnion.mpr ⟨J, hJ, (Finset.mem_erase.mp hmem).2⟩⟩
    have hf_inj : Set.InjOn f (C : Set (Finset (Fin n))) := by
      intro J₁ h1 J₂ h2 heq
      have hc1 := hcard_er J₁ h1
      have hc2 := hcard_er J₂ h2
      have he1 : J₁.erase a = {f J₁} := by
        dsimp only [f]; rw [dif_pos hc1]; exact (Finset.card_eq_one.mp hc1).choose_spec
      have he2 : J₂.erase a = {f J₂} := by
        dsimp only [f]; rw [dif_pos hc2]; exact (Finset.card_eq_one.mp hc2).choose_spec
      rw [← Finset.insert_erase (ha_all J₁ h1), ← Finset.insert_erase (ha_all J₂ h2),
          he1, he2, heq]
    calc C.card = (C.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ ((C.biUnion id).erase a).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
      _ ≤ (C.biUnion id).card := Finset.card_le_card (Finset.erase_subset a _)
  · by_cases hb_all : ∀ J ∈ C, b ∈ J
    ·
      have hcard_er : ∀ J ∈ C, (J.erase b).card = 1 := by
        intro J hJ
        rw [Finset.card_erase_of_mem (hb_all J hJ), hG.1 J hJ]
      let f : Finset (Fin n) → Fin n := fun J =>
        if h : (J.erase b).card = 1 then (Finset.card_eq_one.mp h).choose else b
      have hf_mem : ∀ J ∈ C, f J ∈ (C.biUnion id).erase b := by
        intro J hJ
        have hc := hcard_er J hJ
        have hfeq : J.erase b = {f J} := by
          dsimp only [f]; rw [dif_pos hc]; exact (Finset.card_eq_one.mp hc).choose_spec
        have hmem : f J ∈ J.erase b := hfeq ▸ Finset.mem_singleton_self _
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1,
          Finset.mem_biUnion.mpr ⟨J, hJ, (Finset.mem_erase.mp hmem).2⟩⟩
      have hf_inj : Set.InjOn f (C : Set (Finset (Fin n))) := by
        intro J₁ h1 J₂ h2 heq
        have hc1 := hcard_er J₁ h1
        have hc2 := hcard_er J₂ h2
        have he1 : J₁.erase b = {f J₁} := by
          dsimp only [f]; rw [dif_pos hc1]; exact (Finset.card_eq_one.mp hc1).choose_spec
        have he2 : J₂.erase b = {f J₂} := by
          dsimp only [f]; rw [dif_pos hc2]; exact (Finset.card_eq_one.mp hc2).choose_spec
        rw [← Finset.insert_erase (hb_all J₁ h1), ← Finset.insert_erase (hb_all J₂ h2),
            he1, he2, heq]
      calc C.card = (C.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ ((C.biUnion id).erase b).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
        _ ≤ (C.biUnion id).card := Finset.card_le_card (Finset.erase_subset b _)
    ·
      push Not at ha_all hb_all
      obtain ⟨J₁, hJ₁, ha_not1⟩ := ha_all
      obtain ⟨J₂, hJ₂, hb_not2⟩ := hb_all
      have hb1 : b ∈ J₁ := by
        obtain ⟨v, hv⟩ := hmeet J₁ hJ₁
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl
        · exact (ha_not1 hv.1).elim
        · exact hv.1
      have ha2 : a ∈ J₂ := by
        obtain ⟨v, hv⟩ := hmeet J₂ hJ₂
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with rfl | rfl
        · exact hv.1
        · exact (hb_not2 hv.1).elim
      have hne_inter : (J₁ ∩ J₂).Nonempty := by
        by_contra hemp
        have hdisj : Disjoint J₁ J₂ :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
        have hforb := hG.2 ∅ (by simp) J₁ hJ₁ J₂ hJ₂ {a, b} hJ₀
          (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
          (by simpa using hdisj)
        exact hforb ⟨⟨b, by simp [hb1]⟩, ⟨a, by simp [ha2]⟩⟩
      obtain ⟨c, hc⟩ := hne_inter
      have hc1 : c ∈ J₁ := (Finset.mem_inter.mp hc).1
      have hc2 : c ∈ J₂ := (Finset.mem_inter.mp hc).2
      have hca : c ≠ a := fun h => ha_not1 (h ▸ hc1)
      have hcb : c ≠ b := fun h => hb_not2 (h ▸ hc2)

      have hsub_tri : ∀ J ∈ C, J ⊆ {a, b, c} := by
        intro J hJ x hx
        by_contra hxnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxnot
        push Not at hxnot
        obtain ⟨v, hv⟩ := hmeet J hJ
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.2 with hva | hvb
        ·
          have haJ : a ∈ J := hva ▸ hv.1
          have hJeq : J = ({a, x} : Finset (Fin n)) := by
            have hsub : ({a, x} : Finset (Fin n)) ⊆ J := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact haJ; exact hx
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [hG.1 J hJ, Finset.card_pair hxnot.1.symm])).symm
          have hJ1eq : J₁ = ({b, c} : Finset (Fin n)) := by
            have hsub : ({b, c} : Finset (Fin n)) ⊆ J₁ := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hb1; exact hc1
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [hG.1 J₁ hJ₁, Finset.card_pair hcb.symm])).symm
          have hdisj : Disjoint J J₁ := by
            rw [hJeq, hJ1eq, Finset.disjoint_left]
            intro u hu1 hu2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
            rcases hu1 with rfl | rfl <;> rcases hu2 with h | h <;> first | exact hab h | exact hca h.symm | exact hxnot.2.1 h | exact hxnot.2.2 h
          exact hG.2 ∅ (by simp) J hJ J₁ hJ₁ {a, b} hJ₀
            (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
            (by simpa using hdisj) ⟨⟨a, by simp [hJeq]⟩, ⟨b, by simp [hJ1eq]⟩⟩
        ·
          have hbJ : b ∈ J := hvb ▸ hv.1
          have hJeq : J = ({b, x} : Finset (Fin n)) := by
            have hsub : ({b, x} : Finset (Fin n)) ⊆ J := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hbJ; exact hx
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [hG.1 J hJ, Finset.card_pair hxnot.2.1.symm])).symm
          have hJ2eq : J₂ = ({a, c} : Finset (Fin n)) := by
            have hsub : ({a, c} : Finset (Fin n)) ⊆ J₂ := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact ha2; exact hc2
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [hG.1 J₂ hJ₂, Finset.card_pair hca.symm])).symm
          have hdisj : Disjoint J J₂ := by
            rw [hJeq, hJ2eq, Finset.disjoint_left]
            intro u hu1 hu2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
            rcases hu1 with rfl | rfl <;> rcases hu2 with h | h <;> first | exact hab h.symm | exact hcb h.symm | exact hxnot.1 h | exact hxnot.2.2 h
          exact hG.2 ∅ (by simp) J hJ J₂ hJ₂ {a, b} hJ₀
            (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
            (by simpa using hdisj) ⟨⟨b, by simp [hJeq]⟩, ⟨a, by simp [hJ2eq]⟩⟩
      have hC_sub_pow : C ⊆ ({a, b, c} : Finset (Fin n)).powersetCard 2 := by
        intro J hJ
        exact Finset.mem_powersetCard.mpr ⟨hsub_tri J hJ, hG.1 J hJ⟩
      have hV_sub : ({a, b, c} : Finset (Fin n)) ⊆ C.biUnion id := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hua | hub | huc
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin n)), hJ₀, by simp [hua]⟩
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin n)), hJ₀, by simp [hub]⟩
        · exact Finset.mem_biUnion.mpr ⟨J₁, hJ₁, huc ▸ hc1⟩
      have htri_card : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
        simp [hab, hca.symm]
      calc C.card ≤ (({a, b, c} : Finset (Fin n)).powersetCard 2).card := Finset.card_le_card hC_sub_pow
        _ = 3 := by rw [Finset.card_powersetCard, htri_card]; decide
        _ = ({a, b, c} : Finset (Fin n)).card := htri_card.symm
        _ ≤ (C.biUnion id).card := Finset.card_le_card hV_sub

private lemma main_ind {n : ℕ} :
    ∀ r : ℕ, 2 ≤ r → ∀ (H : Finset (Finset (Fin n))), Good r H →
      2 * H.card ≤ r.factorial * (H.biUnion id).card := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro hr
    by_cases hr2 : r + 1 = 2
    · rw [hr2]
      have hrec : ∀ (k : ℕ) (H : Finset (Finset (Fin n))), H.card = k → Good 2 H →
          2 * H.card ≤ Nat.factorial 2 * (H.biUnion id).card := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          intro H hcard hG
          by_cases hH : H = ∅
          · subst hH; simp
          · obtain ⟨J₀, hJ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hH
            let C := H.filter (fun J => (J ∩ J₀).Nonempty)
            let H' := H \ C
            have hJ₀C : J₀ ∈ C := Finset.mem_filter.mpr ⟨hJ₀, by
              rw [Finset.inter_self, Finset.nonempty_iff_ne_empty]
              intro he; have := hG.1 J₀ hJ₀; rw [he] at this; simp at this⟩
            obtain ⟨_, hVeq, hHeq⟩ := split_disjoint_verts hG hJ₀
            have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨J₀, hJ₀C⟩
            have hH'lt : H'.card < k := by dsimp only [C, H'] at hHeq hCpos ⊢; omega
            have hCbd := base_two_cluster (good_subset hG (Finset.filter_subset _ _)) hJ₀C
              (fun J hJ => (Finset.mem_filter.mp hJ).2)
            have hH'bd := ihk H'.card hH'lt H' rfl (good_subset hG Finset.sdiff_subset)
            have hf2 : Nat.factorial 2 = 2 := by decide
            rw [hf2] at hH'bd ⊢
            rw [hHeq, hVeq]
            dsimp only [C, H'] at hCbd hH'bd ⊢
            omega
      intro H hG
      exact hrec H.card H rfl hG
    · have hr_ge2 : 2 ≤ r := by omega
      have hrec : ∀ (k : ℕ) (H : Finset (Finset (Fin n))), H.card = k → Good (r + 1) H →
          2 * H.card ≤ (r + 1).factorial * (H.biUnion id).card := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
          intro H hcard hG
          by_cases hH : H = ∅
          · subst hH; simp
          · obtain ⟨J₀, hJ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hH
            let C := H.filter (fun J => (J ∩ J₀).Nonempty)
            let H' := H \ C
            have hJ₀C : J₀ ∈ C := Finset.mem_filter.mpr ⟨hJ₀, by
              rw [Finset.inter_self, Finset.nonempty_iff_ne_empty]
              intro he; have := hG.1 J₀ hJ₀; rw [he] at this; simp at this⟩
            obtain ⟨_, hVeq, hHeq⟩ := split_disjoint_verts hG hJ₀
            have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨J₀, hJ₀C⟩
            have hH'lt : H'.card < k := by dsimp only [C, H'] at hHeq hCpos ⊢; omega
            have hGC : Good (r + 1) C := good_subset hG (Finset.filter_subset _ _)

            have hlink_bd : ∀ v ∈ J₀,
                2 * (C.filter (fun J => v ∈ J)).card ≤ r.factorial * (C.biUnion id).card := by
              intro v _
              let Cv : Finset (Finset (Fin n)) := (C.filter (fun J => v ∈ J)).image (fun J => J.erase v)
              have hinj : Set.InjOn (fun J : Finset (Fin n) => J.erase v)
                  ((C.filter (fun J => v ∈ J) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
                intro J₁ h1 J₂ h2 heq
                have hv1 : v ∈ J₁ := (Finset.mem_filter.mp h1).2
                have hv2 : v ∈ J₂ := (Finset.mem_filter.mp h2).2
                dsimp only at heq
                rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
              have hCv_card : Cv.card = (C.filter (fun J => v ∈ J)).card :=
                Finset.card_image_of_injOn hinj
              have hGCv : Good r Cv := by
                refine ⟨?_, ?_⟩
                · intro K hK
                  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
                  rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hJ).2,
                      hGC.1 J (Finset.mem_filter.mp hJ).1]
                  omega
                · intro S hS K₁ h1 K₂ h2 K₃ h3 hSK₁ hSK₂ hSK₃ hdisj
                  obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.mp h2
                  obtain ⟨J₃, hJ₃, rfl⟩ := Finset.mem_image.mp h3
                  have hv1 : v ∈ J₁ := (Finset.mem_filter.mp hJ₁).2
                  have hv2 : v ∈ J₂ := (Finset.mem_filter.mp hJ₂).2
                  have hv3 : v ∈ J₃ := (Finset.mem_filter.mp hJ₃).2
                  have hvnotS : v ∉ S := fun hvS => (Finset.mem_erase.mp (hSK₁ hvS)).1 rfl
                  let S' := insert v S
                  have hS'card : S'.card ≤ r + 1 - 2 := by
                    rw [Finset.card_insert_of_notMem hvnotS]; omega
                  have hsub' : ∀ J, v ∈ J → S ⊆ J.erase v → S' ⊆ J := by
                    intro J hvJ hsub u hu
                    simp only [S', Finset.mem_insert] at hu
                    rcases hu with rfl | hu
                    · exact hvJ
                    · exact (Finset.mem_erase.mp (hsub hu)).2
                  have hsdiff' : ∀ J, J \ S' = (J.erase v) \ S := by
                    intro J; ext u
                    simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
                    tauto
                  have hforb := hGC.2 S' hS'card
                    J₁ (Finset.mem_filter.mp hJ₁).1
                    J₂ (Finset.mem_filter.mp hJ₂).1
                    J₃ (Finset.mem_filter.mp hJ₃).1
                    (hsub' J₁ hv1 hSK₁) (hsub' J₂ hv2 hSK₂) (hsub' J₃ hv3 hSK₃)
                    (by rw [hsdiff', hsdiff']; exact hdisj)
                  simpa [hsdiff'] using hforb
              have hVsub : Cv.biUnion id ⊆ C.biUnion id := by
                intro u hu
                rw [Finset.mem_biUnion] at hu ⊢
                obtain ⟨K, hK, huK⟩ := hu
                obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
                exact ⟨J, (Finset.mem_filter.mp hJ).1, (Finset.mem_erase.mp huK).2⟩
              calc 2 * (C.filter (fun J => v ∈ J)).card
                  = 2 * Cv.card := by rw [hCv_card]
                _ ≤ r.factorial * (Cv.biUnion id).card := ih hr_ge2 Cv hGCv
                _ ≤ r.factorial * (C.biUnion id).card := Nat.mul_le_mul_left _ (Finset.card_le_card hVsub)
            have hCsub : C ⊆ J₀.biUnion (fun v => C.filter (fun J => v ∈ J)) := by
              intro J hJ
              obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hJ).2
              exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).2,
                Finset.mem_filter.mpr ⟨hJ, (Finset.mem_inter.mp hv).1⟩⟩
            have hCbd : 2 * C.card ≤ (r + 1).factorial * (C.biUnion id).card := by
              calc 2 * C.card
                  ≤ 2 * (J₀.biUnion (fun v => C.filter (fun J => v ∈ J))).card :=
                      Nat.mul_le_mul_left 2 (Finset.card_le_card hCsub)
                _ ≤ 2 * ∑ v ∈ J₀, (C.filter (fun J => v ∈ J)).card :=
                      Nat.mul_le_mul_left 2 Finset.card_biUnion_le
                _ = ∑ v ∈ J₀, 2 * (C.filter (fun J => v ∈ J)).card := Finset.mul_sum _ _ _
                _ ≤ ∑ _v ∈ J₀, r.factorial * (C.biUnion id).card := Finset.sum_le_sum hlink_bd
                _ = J₀.card * (r.factorial * (C.biUnion id).card) := by simp
                _ = (r + 1).factorial * (C.biUnion id).card := by
                      rw [hG.1 J₀ hJ₀, Nat.factorial_succ, mul_assoc]
            have hH'bd := ihk H'.card hH'lt H' rfl (good_subset hG Finset.sdiff_subset)
            rw [hHeq, hVeq, mul_add, mul_add]
            dsimp only [C, H'] at hCbd hH'bd ⊢
            omega
      intro H hG
      exact hrec H.card H rfl hG

end PEqualNP.Outside.L_clb_644_aux

theorem PEqualNP.Outside.L_clb_644 : ∀ (n r : ℕ) (H : Finset (Finset (Fin n))),
  2 ≤ r → (∀ J ∈ H, J.card = r) →
  (∀ S : Finset (Fin n), S.card ≤ r - 2 →
    ∀ J₁ ∈ H, ∀ J₂ ∈ H, ∀ J₃ ∈ H, S ⊆ J₁ → S ⊆ J₂ → S ⊆ J₃ → Disjoint (J₁ \ S) (J₂ \ S) →
      ¬ (((J₃ \ S) ∩ (J₁ \ S)).Nonempty ∧ ((J₃ \ S) ∩ (J₂ \ S)).Nonempty)) →
  2 * H.card ≤ r.factorial * (H.biUnion (fun J : Finset (Fin n) => J)).card := by
  intro n r H hr hcard hforb
  exact PEqualNP.Outside.L_clb_644_aux.main_ind r hr H ⟨hcard, hforb⟩

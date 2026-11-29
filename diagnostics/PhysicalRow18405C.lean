import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18405

open PEqualNP.HeptadCover

lemma sL_card : ∀ l : Fin 13, (singerLines3 l).card = 4 := by decide

lemma sL_inter_eq_one : ∀ l1 l2 : Fin 13, l1 ≠ l2 → (singerLines3 l1 ∩ singerLines3 l2).card = 1 := by
  decide

lemma unique_line_of_ne :
    ∀ a b : Fin 13, a ≠ b → ∃ l : Fin 13, a ∈ singerLines3 l ∧ b ∈ singerLines3 l ∧
      ∀ l' : Fin 13, a ∈ singerLines3 l' → b ∈ singerLines3 l' → l' = l := by
  decide

lemma card_union_three_lines (l1 l2 l3 : Fin 13)
    (h12 : l1 ≠ l2) (h13 : l1 ≠ l3) (h23 : l2 ≠ l3)
    (hnc : ∀ p : Fin 13, ¬(p ∈ singerLines3 l1 ∧ p ∈ singerLines3 l2 ∧ p ∈ singerLines3 l3)) :
    (singerLines3 l1 ∪ singerLines3 l2 ∪ singerLines3 l3).card = 9 := by
  have c1 := sL_card l1
  have c2 := sL_card l2
  have c3 := sL_card l3
  have i12 := sL_inter_eq_one l1 l2 h12
  have i13 := sL_inter_eq_one l1 l3 h13
  have i23 := sL_inter_eq_one l2 l3 h23
  have h12u : (singerLines3 l1 ∪ singerLines3 l2).card = 7 := by
    have := Finset.card_union_add_card_inter (singerLines3 l1) (singerLines3 l2)
    omega
  have hdisj : Disjoint (singerLines3 l1 ∩ singerLines3 l3) (singerLines3 l2 ∩ singerLines3 l3) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_inter] at hp1 hp2
    exact hnc p ⟨hp1.1, hp2.1, hp1.2⟩
  have hi123 : ((singerLines3 l1 ∪ singerLines3 l2) ∩ singerLines3 l3).card = 2 := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj, i13, i23]
  have := Finset.card_union_add_card_inter (singerLines3 l1 ∪ singerLines3 l2) (singerLines3 l3)
  omega

lemma card_biUnion_lines_le (x2 : Finset (Fin 13))
    (hcard : x2.card ≤ 3)
    (hnc : ∀ p : Fin 13, (x2.filter (fun l => p ∈ singerLines3 l)).card ≤ 2) :
    (x2.biUnion singerLines3).card ≤ 9 := by
  by_cases h0 : x2.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp
  by_cases h1 : x2.card = 1
  · obtain ⟨l1, rfl⟩ := Finset.card_eq_one.mp h1
    simp [sL_card]
  by_cases h2 : x2.card = 2
  · obtain ⟨l1, l2, hne, rfl⟩ := Finset.card_eq_two.mp h2
    have hbi : ({l1, l2} : Finset (Fin 13)).biUnion singerLines3 = singerLines3 l1 ∪ singerLines3 l2 := by
      ext p; simp
    rw [hbi]
    have := Finset.card_union_add_card_inter (singerLines3 l1) (singerLines3 l2)
    have := sL_card l1; have := sL_card l2; have := sL_inter_eq_one l1 l2 hne
    omega
  · have h3 : x2.card = 3 := by omega
    obtain ⟨l1, l2, l3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3
    have hbi : ({l1, l2, l3} : Finset (Fin 13)).biUnion singerLines3 =
        singerLines3 l1 ∪ singerLines3 l2 ∪ singerLines3 l3 := by
      ext p; simp [or_assoc]
    rw [hbi]
    have hnc3 : ∀ p : Fin 13, ¬(p ∈ singerLines3 l1 ∧ p ∈ singerLines3 l2 ∧ p ∈ singerLines3 l3) := by
      intro p ⟨hp1, hp2, hp3⟩
      have hsub : ({l1, l2, l3} : Finset (Fin 13)) ⊆
          ({l1, l2, l3} : Finset (Fin 13)).filter (fun l => p ∈ singerLines3 l) := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hl ⊢
        rcases hl with rfl | rfl | rfl
        · exact ⟨Or.inl rfl, hp1⟩
        · exact ⟨Or.inr (Or.inl rfl), hp2⟩
        · exact ⟨Or.inr (Or.inr rfl), hp3⟩
      have hc := Finset.card_le_card hsub
      have h3c : ({l1, l2, l3} : Finset (Fin 13)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hle2 := hnc p
      omega
    rw [card_union_three_lines l1 l2 l3 h12 h13 h23 hnc3]

lemma mem_missLines_iff (X : Finset (Fin 13)) (l : Fin 13) :
    l ∈ missLines singerLines3 X ↔ ∀ p ∈ X, p ∉ singerLines3 l := by
  simp only [missLines, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left]
  exact ⟨fun h p hp hpl => h hpl hp, fun h p hpl hp => h p hp hpl⟩

lemma extend_one (x1 x2 : Finset (Fin 13))
    (h1 : x1.card ≤ 3) (h2 : x2.card ≤ 3)
    (hcol : ∀ l : Fin 13, (x1 ∩ singerLines3 l).card ≤ 2)
    (hcon : ∀ p : Fin 13, (x2.filter (fun l => p ∈ singerLines3 l)).card ≤ 2)
    (hmiss : x2 ⊆ missLines singerLines3 x1) :
    ∃ p : Fin 13, p ∉ x1 ∧
      (∀ l : Fin 13, (insert p x1 ∩ singerLines3 l).card ≤ 2) ∧
      x2 ⊆ missLines singerLines3 (insert p x1) := by
  let U := x2.biUnion singerLines3
  have hU9 : U.card ≤ 9 := card_biUnion_lines_le x2 h2 hcon
  have hU_miss : ∀ p : Fin 13, p ∉ U → x2 ⊆ missLines singerLines3 (insert p x1) := by
    intro p hpU l hl
    rw [mem_missLines_iff]
    intro q hq
    rw [Finset.mem_insert] at hq
    rcases hq with rfl | hqx1
    · intro hpl
      exact hpU (Finset.mem_biUnion.mpr ⟨l, hl, hpl⟩)
    · exact (mem_missLines_iff x1 l).mp (hmiss hl) q hqx1
  by_cases hc0 : x1.card = 0
  · have hx1 : x1 = ∅ := Finset.card_eq_zero.mp hc0
    subst hx1
    have hlt : U.card < (Finset.univ : Finset (Fin 13)).card := by simp; omega
    obtain ⟨p, _, hpU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨p, by simp, ?_, hU_miss p hpU⟩
    intro l
    change ({p} ∩ singerLines3 l).card ≤ 2
    have hle : ({p} ∩ singerLines3 l).card ≤ ({p} : Finset (Fin 13)).card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_singleton] at hle
    omega
  by_cases hc1 : x1.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    have hlt : (insert a U).card < (Finset.univ : Finset (Fin 13)).card := by
      have := Finset.card_insert_le a U; simp; omega
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, not_or] at hp
    refine ⟨p, by simp [hp.1], ?_, hU_miss p hp.2⟩
    intro l
    have hle : (insert p {a} ∩ singerLines3 l).card ≤ (insert p {a} : Finset (Fin 13)).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hle2 : (insert p {a} : Finset (Fin 13)).card ≤ 2 := by
      have := Finset.card_insert_le p ({a} : Finset (Fin 13)); simp at this; omega
    omega
  by_cases hc2 : x1.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨lab, halab, hblab, hlab_uniq⟩ := unique_line_of_ne a b hab
    let F := singerLines3 lab ∪ U
    have hFlt : F.card < (Finset.univ : Finset (Fin 13)).card := by
      by_cases hx2e : x2 = ∅
      · have hUe : U = ∅ := by simp [U, hx2e]
        simp [F, hUe, sL_card]
      · obtain ⟨l0, hl0⟩ := Finset.nonempty_iff_ne_empty.mpr hx2e
        have hl0_ne : l0 ≠ lab := by
          intro heq; subst heq
          exact (mem_missLines_iff {a, b} l0).mp (hmiss hl0) a (by simp) halab
        have hi : (singerLines3 lab ∩ singerLines3 l0).card = 1 := sL_inter_eq_one lab l0 hl0_ne.symm
        have hsub : singerLines3 lab ∩ singerLines3 l0 ⊆ singerLines3 lab ∩ U := by
          intro q hq
          simp only [Finset.mem_inter] at hq ⊢
          exact ⟨hq.1, Finset.mem_biUnion.mpr ⟨l0, hl0, hq.2⟩⟩
        have hiU : 1 ≤ (singerLines3 lab ∩ U).card := by
          have := Finset.card_le_card hsub; omega
        have huc := Finset.card_union_add_card_inter (singerLines3 lab) U
        have hlc := sL_card lab
        change (singerLines3 lab ∪ U).card < (Finset.univ : Finset (Fin 13)).card
        rw [Finset.card_univ, Fintype.card_fin]
        omega
    obtain ⟨p, _, hpF⟩ := Finset.exists_mem_notMem_of_card_lt_card hFlt
    simp only [F, Finset.mem_union, not_or] at hpF
    have hpa : p ≠ a := fun h => hpF.1 (h ▸ halab)
    have hpb : p ≠ b := fun h => hpF.1 (h ▸ hblab)
    refine ⟨p, by simp [hpa, hpb], ?_, hU_miss p hpF.2⟩
    intro l
    by_cases hpl : p ∈ singerLines3 l
    · have hlne : l ≠ lab := fun h => hpF.1 (h ▸ hpl)
      have hnotboth : ¬(a ∈ singerLines3 l ∧ b ∈ singerLines3 l) := fun ⟨ha, hb⟩ => hlne (hlab_uniq l ha hb)
      have hsub : insert p {a, b} ∩ singerLines3 l ⊆ insert p ({a, b} ∩ singerLines3 l) := by
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq.1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inl rfl, hq.2⟩
        · exact Or.inr ⟨Or.inr rfl, hq.2⟩
      have hc1' : ({a, b} ∩ singerLines3 l).card ≤ 1 := by
        by_cases ha : a ∈ singerLines3 l
        · have hb : b ∉ singerLines3 l := fun hb => hnotboth ⟨ha, hb⟩
          have heq : ({a, b} : Finset (Fin 13)) ∩ singerLines3 l = {a} := by
            ext q; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hq⟩
              · rfl
              · exact (hb hq).elim
            · rintro rfl; exact ⟨Or.inl rfl, ha⟩
          rw [heq]; simp
        · have hsubb : ({a, b} : Finset (Fin 13)) ∩ singerLines3 l ⊆ {b} := by
            intro q hq
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
            rcases hq.1 with rfl | rfl
            · exact (ha hq.2).elim
            · rfl
          exact Nat.le_trans (Finset.card_le_card hsubb) (by simp)
      have := Finset.card_le_card hsub
      have := Finset.card_insert_le p ({a, b} ∩ singerLines3 l)
      omega
    · have heq : insert p {a, b} ∩ singerLines3 l = {a, b} ∩ singerLines3 l := by
        ext q; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hql⟩
          · exact (hpl hql).elim
          · exact ⟨hq, hql⟩
        · rintro ⟨hq, hql⟩; exact ⟨Or.inr hq, hql⟩
      rw [heq]
      exact hcol l
  · have hc3 : x1.card = 3 := by omega
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc3
    obtain ⟨l1, ha1, hb1, h1uniq⟩ := unique_line_of_ne a b hab
    obtain ⟨l2, hb2, hc2', h2uniq⟩ := unique_line_of_ne b c hbc
    obtain ⟨l3, ha3, hc3', h3uniq⟩ := unique_line_of_ne a c hac
    have hnotcol : ∀ l : Fin 13, ¬(a ∈ singerLines3 l ∧ b ∈ singerLines3 l ∧ c ∈ singerLines3 l) := by
      intro l ⟨ha, hb, hc⟩
      have hsub : ({a, b, c} : Finset (Fin 13)) ⊆ ({a, b, c} : Finset (Fin 13)) ∩ singerLines3 l := by
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with rfl | rfl | rfl
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr (Or.inl rfl), hb⟩
        · exact ⟨Or.inr (Or.inr rfl), hc⟩
      have hle := hcol l
      have h3c : ({a, b, c} : Finset (Fin 13)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      have := Finset.card_le_card hsub
      omega
    have hl12 : l1 ≠ l2 := fun h => hnotcol l1 ⟨ha1, hb1, h ▸ hc2'⟩
    have hl13 : l1 ≠ l3 := fun h => hnotcol l1 ⟨ha1, hb1, h ▸ hc3'⟩
    have hl23 : l2 ≠ l3 := fun h => hnotcol l2 ⟨h ▸ ha3, hb2, hc2'⟩
    have hnc_tri : ∀ p : Fin 13, ¬(p ∈ singerLines3 l1 ∧ p ∈ singerLines3 l2 ∧ p ∈ singerLines3 l3) := by
      intro p ⟨hp1, hp2, hp3⟩
      have hpb : p = b := by
        by_contra hne
        exact hl12 ((h1uniq l2 (by
          -- wait: b is in both l1 and l2; unique point of l1 cap l2 is b!
          exfalso
          have hsub : ({p, b} : Finset (Fin 13)) ⊆ singerLines3 l1 ∩ singerLines3 l2 := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hp1, hp2⟩
            · exact Finset.mem_inter.mpr ⟨hb1, hb2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne, sL_inter_eq_one l1 l2 hl12] at hc
          omega) hb2).symm)
      subst hpb
      exact hnotcol l3 ⟨ha3, hp3, hc3'⟩
    let T := singerLines3 l1 ∪ singerLines3 l2 ∪ singerLines3 l3
    have hTcard : T.card = 9 := card_union_three_lines l1 l2 l3 hl12 hl13 hl23 hnc_tri
    let R := Finset.univ \ T
    have hRcard : R.card = 4 := by
      dsimp only [R]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTcard]
    have hline_R : ∀ l ∈ x2, (R ∩ singerLines3 l).card ≤ 1 := by
      intro l hl
      have ha_not : a ∉ singerLines3 l := (mem_missLines_iff _ l).mp (hmiss hl) a (by simp)
      have hb_not : b ∉ singerLines3 l := (mem_missLines_iff _ l).mp (hmiss hl) b (by simp)
      have hc_not : c ∉ singerLines3 l := (mem_missLines_iff _ l).mp (hmiss hl) c (by simp)
      have hll1 : l ≠ l1 := fun h => ha_not (h ▸ ha1)
      have hll2 : l ≠ l2 := fun h => hb_not (h ▸ hb2)
      have hll3 : l ≠ l3 := fun h => hc_not (h ▸ hc3')
      obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by rw [sL_inter_eq_one l l1 hll1]; omega)
      obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by rw [sL_inter_eq_one l l2 hll2]; omega)
      obtain ⟨p3, hp3⟩ := Finset.card_pos.mp (by rw [sL_inter_eq_one l l3 hll3]; omega)
      simp only [Finset.mem_inter] at hp1 hp2 hp3
      have hp12 : p1 ≠ p2 := by
        intro heq; subst heq
        have hsub : ({p1, b} : Finset (Fin 13)) ⊆ singerLines3 l1 ∩ singerLines3 l2 := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp1.2, hp2.2⟩
          · exact Finset.mem_inter.mpr ⟨hb1, hb2⟩
        have hne : p1 ≠ b := fun h => hb_not (h ▸ hp1.1)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne, sL_inter_eq_one l1 l2 hl12] at hc; omega
      have hp13 : p1 ≠ p3 := by
        intro heq; subst heq
        have hsub : ({p1, a} : Finset (Fin 13)) ⊆ singerLines3 l1 ∩ singerLines3 l3 := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp1.2, hp3.2⟩
          · exact Finset.mem_inter.mpr ⟨ha1, ha3⟩
        have hne : p1 ≠ a := fun h => ha_not (h ▸ hp1.1)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne, sL_inter_eq_one l1 l3 hl13] at hc; omega
      have hp23 : p2 ≠ p3 := by
        intro heq; subst heq
        have hsub : ({p2, c} : Finset (Fin 13)) ⊆ singerLines3 l2 ∩ singerLines3 l3 := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hp2.2, hp3.2⟩
          · exact Finset.mem_inter.mpr ⟨hc2', hc3'⟩
        have hne : p2 ≠ c := fun h => hc_not (h ▸ hp2.1)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne, sL_inter_eq_one l2 l3 hl23] at hc; omega
      have hsubT : ({p1, p2, p3} : Finset (Fin 13)) ⊆ T ∩ singerLines3 l := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hp1.2), hp1.1⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hp2.2), hp2.1⟩
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hp3.2, hp3.1⟩
      have h3in : 3 ≤ (T ∩ singerLines3 l).card := by
        have h3c : ({p1, p2, p3} : Finset (Fin 13)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]),
            Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]
        have := Finset.card_le_card hsubT; omega
      have hdisjRT : Disjoint (R ∩ singerLines3 l) (T ∩ singerLines3 l) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [R, Finset.mem_inter, Finset.mem_sdiff] at hq1 hq2
        exact hq1.1.2 hq2.1
      have hunion_sub : (R ∩ singerLines3 l) ∪ (T ∩ singerLines3 l) ⊆ singerLines3 l :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hle4 := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisjRT, sL_card l] at hle4
      omega
    have hRU_le : (R ∩ U).card ≤ 3 := by
      have hsub : R ∩ U ⊆ x2.biUnion (fun l => R ∩ singerLines3 l) := by
        intro q hq
        simp only [U, Finset.mem_inter, Finset.mem_biUnion] at hq ⊢
        rcases hq.2 with ⟨l, hl, hql⟩
        exact ⟨l, hl, hq.1, hql⟩
      calc (R ∩ U).card
          ≤ (x2.biUnion (fun l => R ∩ singerLines3 l)).card := Finset.card_le_card hsub
        _ ≤ ∑ l ∈ x2, (R ∩ singerLines3 l).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ x2, 1 := Finset.sum_le_sum hline_R
        _ = x2.card := by simp
        _ ≤ 3 := h2
    have hlt : (R ∩ U).card < R.card := by omega
    obtain ⟨p, hpR, hpnotRU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hpU : p ∉ U := fun h => hpnotRU (Finset.mem_inter.mpr ⟨hpR, h⟩)
    have hpT : p ∉ T := (Finset.mem_sdiff.mp hpR).2
    have hpa : p ≠ a := fun h => hpT (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ ha1))
    have hpb : p ≠ b := fun h => hpT (h ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hb1))
    have hpc : p ≠ c := fun h => hpT (h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hc2'))
    refine ⟨p, by simp [hpa, hpb, hpc], ?_, hU_miss p hpU⟩
    intro l
    by_cases hpl : p ∈ singerLines3 l
    · have hlne1 : l ≠ l1 := fun h => hpT (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ hpl)))
      have hlne2 : l ≠ l2 := fun h => hpT (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hpl)))
      have hlne3 : l ≠ l3 := fun h => hpT (Finset.mem_union_right _ (h ▸ hpl))
      have h1_le : ({a, b, c} ∩ singerLines3 l).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hge2 : 2 ≤ ({a, b, c} ∩ singerLines3 l).card := by omega
        obtain ⟨u, v, huv, huvsub⟩ : ∃ u v, u ≠ v ∧ u ∈ ({a, b, c} ∩ singerLines3 l) ∧ v ∈ ({a, b, c} ∩ singerLines3 l) := by
          obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq hge2
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS2card
          exact ⟨u, v, huv, hS2sub (by simp), hS2sub (by simp)⟩
        rcases huvsub with ⟨hu, hv⟩
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu.1 with rfl | rfl | rfl <;> rcases hv.1 with rfl | rfl | rfl
        · exact huv rfl
        · exact hlne1 (h1uniq l hu.2 hv.2)
        · exact hlne3 (h3uniq l hu.2 hv.2)
        · exact hlne1 (h1uniq l hv.2 hu.2)
        · exact huv rfl
        · exact hlne2 (h2uniq l hu.2 hv.2)
        · exact hlne3 (h3uniq l hv.2 hu.2)
        · exact hlne2 (h2uniq l hv.2 hu.2)
        · exact huv rfl
      have hsub : insert p {a, b, c} ∩ singerLines3 l ⊆ insert p ({a, b, c} ∩ singerLines3 l) := by
        intro q hq
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq.1 with rfl | hq'
        · exact Or.inl rfl
        · exact Or.inr ⟨hq', hq.2⟩
      have := Finset.card_le_card hsub
      have := Finset.card_insert_le p ({a, b, c} ∩ singerLines3 l)
      omega
    · have heq : insert p {a, b, c} ∩ singerLines3 l = {a, b, c} ∩ singerLines3 l := by
        ext q; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hql⟩
          · exact (hpl hql).elim
          · exact ⟨hq, hql⟩
        · rintro ⟨hq, hql⟩; exact ⟨Or.inr hq, hql⟩
      rw [heq]
      exact hcol l

lemma extend_to_quad :
    ∀ k : ℕ, ∀ x1 x2 : Finset (Fin 13),
      4 - x1.card = k → x1.card ≤ 4 → x2.card ≤ 3 →
      (∀ l : Fin 13, (x1 ∩ singerLines3 l).card ≤ 2) →
      (∀ p : Fin 13, (x2.filter (fun l => p ∈ singerLines3 l)).card ≤ 2) →
      x2 ⊆ missLines singerLines3 x1 →
      ∃ Q ∈ quadrangles singerLines3, x1 ⊆ Q ∧ x2 ⊆ missLines singerLines3 Q := by
  intro k
  induction k with
  | zero =>
    intro x1 x2 hk h1 _ hcol _ hmiss
    have h4 : x1.card = 4 := by omega
    refine ⟨x1, ?_, Finset.Subset.refl x1, hmiss⟩
    simp only [quadrangles, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨h4, hcol⟩
  | succ k ih =>
    intro x1 x2 hk h1 h2 hcol hcon hmiss
    have hle3 : x1.card ≤ 3 := by omega
    obtain ⟨p, hpnot, hcol', hmiss'⟩ := extend_one x1 x2 hle3 h2 hcol hcon hmiss
    have hcard' : (insert p x1).card = x1.card + 1 := Finset.card_insert_of_notMem hpnot
    obtain ⟨Q, hQ, hsubQ, hmissQ⟩ := ih (insert p x1) x2 (by omega) (by omega) h2 hcol' hcon hmiss'
    exact ⟨Q, hQ, Finset.Subset.trans (Finset.subset_insert p x1) hsubQ, hmissQ⟩

open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover PEqualNP.GenericRejection

abbrev I := Fin 13
abbrev lines := singerLines3

def faults (p l : I) (C : Circuit) :=
  (quadrangles lines).filter fun Q =>
    C.eval (incidenceInput (Q.erase p) ((missLines lines Q).erase l)) = true

theorem incidenceUp (C : Circuit) (mc : Monotone2 C)
    {A B A' B' : Finset I} (aa : A ⊆ A') (bb : B ⊆ B') :
    C.eval (incidenceInput A B) = true → C.eval (incidenceInput A' B') = true := by
  unfold incidenceInput
  rw [← List.ofFn_fin_append,← List.ofFn_fin_append]
  apply cmono C mc
  intro j
  induction j using Fin.addCases with
  | left i => simpa only [Fin.append, Fin.addCases_left, Fin.addCases_right] using (show decide (i ∈ A) ≤ decide (i ∈ A') by
                          by_cases h : i ∈ A
                          · simp [h,aa h]
                          · simp [h])
  | right i => simpa only [Fin.append, Fin.addCases_left, Fin.addCases_right] using (show decide (i ∈ B) ≤ decide (i ∈ B') by
                          by_cases h : i ∈ B
                          · simp [h,bb h]
                          · simp [h])


def Edge (X Y : Finset I) := ∃ p∈X,∃ l∈Y,p∈lines l
def PArc (X : Finset I) := ∀ l : I,(X∩lines l).card≤2
def LArc (Y : Finset I) := ∀ p : I,(Y.filter fun l => p∈lines l).card≤2
def Good (C : Circuit) :=
  (∀ p l : I,p∈lines l → C.eval (incidenceInput {p} {l})=true) ∧
  ∀ Q∈quadrangles lines,C.eval (incidenceInput Q (missLines lines Q))=false

namespace Geometry5254

abbrev D : Finset (Fin 13) := {0,1,3,9}
abbrev Arc (S : Finset (Fin 13)) : Prop := ∀ l : Fin 13, (S.filter (fun p => p-l ∈ D)).card ≤ 2

abbrev Inc (p w : Fin 13) : Prop := ∃ d ∈ ({0, 1, 3, 9} : Finset (Fin 13)), p = w + d

def pt (w d : ℕ) : ℕ := (w + d) % 13

def missB (a w : ℕ) : Bool :=
  !a.testBit (pt w 0) && !a.testBit (pt w 1) && !a.testBit (pt w 3) && !a.testBit (pt w 9)

def no3 (x y z : Bool) : Bool := !(x && y && z)

def arcB (a : ℕ) : Bool :=
  (List.range 13).all fun w =>
    no3 (a.testBit (pt w 0)) (a.testBit (pt w 1)) (a.testBit (pt w 3)) &&
    no3 (a.testBit (pt w 0)) (a.testBit (pt w 1)) (a.testBit (pt w 9)) &&
    no3 (a.testBit (pt w 0)) (a.testBit (pt w 3)) (a.testBit (pt w 9)) &&
    no3 (a.testBit (pt w 1)) (a.testBit (pt w 3)) (a.testBit (pt w 9))

def lm (w : ℕ) : ℕ := 2 ^ pt w 0 + 2 ^ pt w 1 + 2 ^ pt w 3 + 2 ^ pt w 9

def ncB (l m n : ℕ) : Bool := (lm l &&& lm m &&& lm n) == 0

def onB (p w : ℕ) : Bool := p == pt w 0 || p == pt w 1 || p == pt w 3 || p == pt w 9

def goodB (a : ℕ) : Bool :=
  (List.range 13).any (fun l => missB a l) &&
  (List.range 13).all (fun l => !missB a l ||
    (List.range 13).any fun m => missB a m && (List.range 13).any fun n => missB a n && ncB l m n)

def chk (a : ℕ) : Bool := !arcB a || goodB a

theorem chk_all : ∀ k < 64, ∀ j < 128, chk (128 * k + j) = true := by decide +kernel

theorem chk_at (a : ℕ) (h : a < 8192) : chk a = true := by
  have := chk_all (a / 128) (by omega) (a % 128) (by omega)
  rwa [Nat.div_add_mod] at this

def msk (f : Fin 13 → Bool) : ℕ := Nat.ofBits f

theorem msk_bit (f : Fin 13 → Bool) (i : ℕ) (h : i < 13) : (msk f).testBit i = f ⟨i, h⟩ :=
  Nat.testBit_ofBits_lt f i h

theorem msk_lt (f : Fin 13 → Bool) : msk f < 8192 :=
  lt_of_lt_of_eq (Nat.ofBits_lt_two_pow f) (by norm_num)

theorem miss_complete (f : Fin 13 → Bool) (w : Fin 13) (h : ∀ p, Inc p w → f p = false) :
    missB (msk f) w.val = true := by
  have key : ∀ k : Fin 13, k ∈ ({0, 1, 3, 9} : Finset (Fin 13)) →
      (msk f).testBit (pt w.val k.val) = false := by
    intro k hk
    have hlt : pt w.val k.val < 13 := Nat.mod_lt _ (by norm_num)
    rw [msk_bit f _ hlt]
    apply h
    exact ⟨k, hk, Fin.ext (by simp [Fin.val_add, pt])⟩
  have h0 := key 0 (by decide)
  have h1 := key 1 (by decide)
  have h3 := key 3 (by decide)
  have h9 := key 9 (by decide)
  simp only [missB, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨h0, h1⟩, h3⟩, h9⟩

theorem miss_sound (f : Fin 13 → Bool) (w p : Fin 13) (hm : missB (msk f) w.val = true)
    (hp : Inc p w) : f p = false := by
  obtain ⟨d, hd, rfl⟩ := hp
  simp only [missB, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨⟨⟨h0, h1⟩, h3⟩, h9⟩ := hm
  have key : ∀ k : Fin 13, (msk f).testBit (pt w.val k.val) = false → f (w + k) = false := by
    intro k h
    have hlt : pt w.val k.val < 13 := Nat.mod_lt _ (by norm_num)
    rw [msk_bit f _ hlt] at h
    have e : (w + k : Fin 13) = ⟨pt w.val k.val, hlt⟩ := Fin.ext (by simp [Fin.val_add, pt])
    rw [e]; exact h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact key 0 h0
  · exact key 1 h1
  · exact key 3 h3
  · exact key 9 h9

theorem good_spec (a : ℕ) (h : goodB a = true) :
    (∃ l, l < 13 ∧ missB a l = true) ∧
      ∀ l, l < 13 → missB a l = true →
        ∃ m, m < 13 ∧ missB a m = true ∧ ∃ n, n < 13 ∧ missB a n = true ∧ ncB l m n = true := by
  simp only [goodB, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨l, hl, hm⟩, h2⟩ := h
  refine ⟨⟨l, hl, hm⟩, fun l hl hm => ?_⟩
  rcases h2 l hl with h | ⟨m, hm1, hm2, n, hn1, hn2, hn3⟩
  · rw [hm] at h; exact Bool.noConfusion h
  · exact ⟨m, hm1, hm2, n, hn1, hn2, hn3⟩

theorem arc_bridge (x : Fin 26 → Bool)
    (harc : ∀ wa : Fin 13, (Finset.univ.filter (fun pa : Fin 13 => (∃ da : ℕ, da ∈ ({0, 1, 3, 9} : Finset ℕ) ∧ (wa.val + da) % 13 = pa.val) ∧ x (Fin.castAdd 13 pa) = true)).card ≤ 2) :
    arcB (msk (fun p => x (Fin.castAdd 13 p))) = true := by
  have key : ∀ (w : ℕ) (hw : w < 13) (d1 d2 d3 : ℕ), d1 ∈ ({0, 1, 3, 9} : Finset ℕ) →
      d2 ∈ ({0, 1, 3, 9} : Finset ℕ) → d3 ∈ ({0, 1, 3, 9} : Finset ℕ) → d1 < d2 → d2 < d3 →
      no3 ((msk (fun p => x (Fin.castAdd 13 p))).testBit (pt w d1))
        ((msk (fun p => x (Fin.castAdd 13 p))).testBit (pt w d2))
        ((msk (fun p => x (Fin.castAdd 13 p))).testBit (pt w d3)) = true := by
    intro w hw d1 d2 d3 h1 h2 h3 h12 h23
    have l1 : pt w d1 < 13 := Nat.mod_lt _ (by norm_num)
    have l2 : pt w d2 < 13 := Nat.mod_lt _ (by norm_num)
    have l3 : pt w d3 < 13 := Nat.mod_lt _ (by norm_num)
    rw [msk_bit _ _ l1, msk_bit _ _ l2, msk_bit _ _ l3]
    by_cases hb : x (Fin.castAdd 13 ⟨pt w d1, l1⟩) = true ∧ x (Fin.castAdd 13 ⟨pt w d2, l2⟩) = true ∧
        x (Fin.castAdd 13 ⟨pt w d3, l3⟩) = true
    · exfalso
      obtain ⟨b1, b2, b3⟩ := hb
      have hcard : ({⟨pt w d1, l1⟩, ⟨pt w d2, l2⟩, ⟨pt w d3, l3⟩} : Finset (Fin 13)).card = 3 := by
        have g1 := h1
        have g2 := h2
        have g3 := h3
        simp only [Finset.mem_insert, Finset.mem_singleton] at g1 g2 g3
        apply Finset.card_eq_three.mpr
        refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
          (intro h; have hv := congrArg Fin.val h; simp only [pt] at hv; omega)
      have hle : ({⟨pt w d1, l1⟩, ⟨pt w d2, l2⟩, ⟨pt w d3, l3⟩} : Finset (Fin 13)).card ≤ 2 := by
        refine le_trans (Finset.card_le_card ?_) (harc ⟨w, hw⟩)
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hq with rfl | rfl | rfl
        · exact ⟨⟨d1, h1, rfl⟩, b1⟩
        · exact ⟨⟨d2, h2, rfl⟩, b2⟩
        · exact ⟨⟨d3, h3, rfl⟩, b3⟩
      omega
    · revert hb
      generalize x (Fin.castAdd 13 ⟨pt w d1, l1⟩) = u1
      generalize x (Fin.castAdd 13 ⟨pt w d2, l2⟩) = u2
      generalize x (Fin.castAdd 13 ⟨pt w d3, l3⟩) = u3
      revert u1 u2 u3
      decide
  unfold arcB
  rw [List.all_eq_true]
  intro w hw
  have hwlt : w < 13 := List.mem_range.mp hw
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨key w hwlt 0 1 3 (by decide) (by decide) (by decide) (by norm_num) (by norm_num),
    key w hwlt 0 1 9 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)⟩,
    key w hwlt 0 3 9 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)⟩,
    key w hwlt 1 3 9 (by decide) (by decide) (by decide) (by norm_num) (by norm_num)⟩

theorem inc_iff : ∀ p w : Fin 13, Inc p w ↔ p-w ∈ D := by decide +kernel

theorem incNat_iff : ∀ p w : Fin 13,
    (∃ d : ℕ, d ∈ ({0,1,3,9} : Finset ℕ) ∧ (w.val+d)%13 = p.val) ↔ p-w ∈ D := by
  decide +kernel

def tri (a b c : Fin 13) : Finset (Fin 13) :=
  Finset.univ.filter fun p => p-a ∉ D ∧ p-b ∉ D ∧ p-c ∉ D

set_option maxRecDepth 8000 in
theorem tri_arc : ∀ a b c : Fin 13, ncB a.val b.val c.val = true →
    (tri a b c).card = 4 ∧ Arc (tri a b c) := by decide +kernel

theorem geometry_check (S : Finset (Fin 13)) (h : Arc S) :
    goodB (msk (fun p => decide (p ∈ S))) = true := by
  let x (j : Fin 26) : Bool := Fin.addCases (motive := fun _ : Fin (13+13) => Bool) (fun p : Fin 13 => decide (p ∈ S)) (fun _ : Fin 13 => false) j
  have ar := arc_bridge x (by
    intro w
    have eq : (Finset.univ.filter (fun p : Fin 13 => (∃ d : ℕ, d ∈ ({0,1,3,9} : Finset ℕ) ∧
        (w.val+d)%13=p.val) ∧ x (Fin.castAdd 13 p) = true)) = S.filter (fun p => p-w ∈ D) := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,x,Fin.addCases_left,decide_eq_true_eq,incNat_iff]
      exact and_comm
    rw [eq]; exact h w)
  have eq : (fun p : Fin 13 => x (Fin.castAdd 13 p)) = (fun p => decide (p ∈ S)) := by
    funext p
    exact Fin.addCases_left ..
  rw [eq] at ar
  have ok := chk_at _ (msk_lt fun p => decide (p ∈ S))
  simpa [chk,ar] using ok

theorem extend_avoiding (S : Finset (Fin 13)) (l : Fin 13) (h : Arc S) (off : ∀ p ∈ S, p-l ∉ D) :
    ∃ Q, S ⊆ Q ∧ Q.card = 4 ∧ Arc Q ∧ ∀ p ∈ Q, p-l ∉ D := by
  let f (p : Fin 13) := decide (p ∈ S)
  have miss : missB (msk f) l.val = true := miss_complete f l (by
    intro p hp
    exact decide_eq_false (fun hm => off p hm ((inc_iff p l).mp hp)))
  obtain ⟨m,hm,sm,n,hn,sn,ok⟩ := (good_spec _ (geometry_check S h)).2 _ l.isLt miss
  let b : Fin 13 := ⟨m,hm⟩
  let c : Fin 13 := ⟨n,hn⟩
  have shape := tri_arc l b c ok
  refine ⟨tri l b c,?_,shape.1,shape.2,fun p hp => (Finset.mem_filter.mp hp).2.1⟩
  intro p hp
  have hit : f p = true := decide_eq_true hp
  have away (w : Fin 13) (hw : missB (msk f) w.val = true) : p-w ∉ D := by
    intro inc
    have ex := miss_sound f w p hw ((inc_iff p w).mpr inc)
    rw [hit] at ex
    cases ex
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away l miss,away b sm,away c sn⟩

theorem extend (S : Finset (Fin 13)) (h : Arc S) : ∃ Q, S ⊆ Q ∧ Q.card = 4 ∧ Arc Q := by
  obtain ⟨l,hl,sm⟩ := (good_spec _ (geometry_check S h)).1
  let w : Fin 13 := ⟨l,hl⟩
  obtain ⟨Q,ss,sz,aq,_⟩ := extend_avoiding S w h (by
    intro p hp inc
    have ex := miss_sound (fun t => decide (t ∈ S)) w p sm ((inc_iff p w).mpr inc)
    simp [hp] at ex)
  exact ⟨Q,ss,sz,aq⟩

end Geometry5254

open Geometry5254

lemma singer_mem : ∀ p l : I, p∈lines l ↔ p-l∈D := by decide +kernel
lemma arc_normal {S : Finset I} (hs : PArc S) : Arc S := by
  intro l
  have eq : S.filter (fun p => p-l ∈ D) = S∩lines l := by ext p; simp [singer_mem]
  rw [eq]; exact hs l

lemma point_arc_four (X : Finset I) (hx : PArc X) : X.card≤4 := by
  obtain ⟨Q,sub,sz,_⟩ := Geometry5254.extend X (arc_normal hx)
  simpa only [sz] using Finset.card_le_card sub

lemma represent (S : Finset I) (hs : PArc S) (card : S.card=4) :
    ∃ a b c : I, ncB a.val b.val c.val = true ∧ S = tri a b c := by
  let f := fun p : I => decide (p∈S)
  have good := good_spec _ (geometry_check S (arc_normal hs))
  obtain ⟨l,hl,ml⟩ := good.1
  obtain ⟨m,hm,mm,n,hn,mn,ok⟩ := good.2 l hl ml
  let a : I := ⟨l,hl⟩
  let b : I := ⟨m,hm⟩
  let c : I := ⟨n,hn⟩
  refine ⟨a,b,c,ok,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    have away (w : I) (hw : missB (msk f) w.val=true) : p-w ∉ D := by
      intro hit
      have bad := miss_sound f w p hw ((inc_iff p w).mpr hit)
      simp [f,hp] at bad
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away a ml,away b mm,away c mn⟩
  · rw [(tri_arc a b c ok).1,card]

-- Translate the fourth line to zero. Its four points cannot be covered
-- by three different lines: the finite decision ranges over only 13³ triples.
lemma fourth_point : ∀ a b c : I, a≠0 → b≠0 → c≠0 →
    ∃ r : I, r∈D ∧ r-a∉D ∧ r-b∉D ∧ r-c∉D := by decide +kernel

lemma triangle_missed (a b c : I) : missLines lines (tri a b c) = {a,b,c} := by
  classical
  ext k
  rw [mem_missLines_iff]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    by_contra! ne
    have ka : a-k≠0 := sub_ne_zero.mpr ne.1.symm
    have kb : b-k≠0 := sub_ne_zero.mpr ne.2.1.symm
    have kc : c-k≠0 := sub_ne_zero.mpr ne.2.2.symm
    obtain ⟨r,rr,ra,rb,rc⟩ := fourth_point (a-k) (b-k) (c-k) ka kb kc
    have eq (u : I) : (r+k)-u = r-(u-k) := by abel
    have p : r+k∈tri a b c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [eq] using And.intro ra (And.intro rb rc)⟩
    exact h (r+k) p ((singer_mem _ _).mpr (by simpa using rr))
  · rintro (rfl|rfl|rfl) p hp <;> rcases (Finset.mem_filter.mp hp).2 with ⟨ha,hb,hc⟩ <;>
      first | exact fun e => ha ((singer_mem _ _).mp e) | exact fun e => hb ((singer_mem _ _).mp e) | exact fun e => hc ((singer_mem _ _).mp e)

lemma triangle_shape : ∀ a b c : I, ncB a.val b.val c.val=true →
    a≠b ∧ a≠c ∧ b≠c ∧ ∀ p : I, ¬(p-a∈D ∧ p-b∈D ∧ p-c∈D) := by decide +kernel

theorem quad_shadow (Q : Finset I) (hq : Q∈quadrangles lines) :
    (missLines lines Q).card=3 ∧ LArc (missLines lines Q) := by
  have qq := Finset.mem_filter.mp hq
  obtain ⟨a,b,c,ok,rfl⟩ := represent Q qq.2 (Finset.mem_powersetCard.mp qq.1).2
  rw [triangle_missed]
  obtain ⟨ab,ac,bc,non⟩ := triangle_shape a b c ok
  constructor
  · exact Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  · intro p
    let T : Finset I := {a,b,c}
    let F := T.filter (fun l => p∈lines l)
    change F.card≤2
    by_contra! large
    have sz : T.card=3 := Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
    have eq : F=T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hit (l : I) (hl : l∈T) : p-l∈D := by
      have h : l∈F := eq.symm ▸ hl
      exact (singer_mem p l).mp (Finset.mem_filter.mp h).2
    exact non p ⟨hit a (by simp [T]),hit b (by simp [T]),hit c (by simp [T])⟩

theorem missed_covers (Q : Finset I) (hq : Q∈quadrangles lines) (p : I) (hp : p∉Q) :
    ∃ l∈missLines lines Q,p∈lines l := by
  have qq := Finset.mem_filter.mp hq
  obtain ⟨a,b,c,ok,rfl⟩ := represent Q qq.2 (Finset.mem_powersetCard.mp qq.1).2
  rw [triangle_missed]
  by_contra! no
  apply hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h=>no a (by simp) ((singer_mem _ _).mpr h),
    fun h=>no b (by simp) ((singer_mem _ _).mpr h),fun h=>no c (by simp) ((singer_mem _ _).mpr h)⟩

def Covers (U V : Finset I) : Prop := ∀ p l : I, p∈lines l → p∈U ∨ l∈V
def Blocks (U V Q : Finset I) : Prop := Disjoint U Q ∧ Disjoint V (missLines lines Q)

theorem exactGuard (U V Q : Finset I) (cov : Covers U V) (hq : Q∈quadrangles lines) :
    Blocks U V Q ↔ U=Qᶜ ∧ V=(missLines lines Q)ᶜ := by
  classical
  constructor
  · rintro ⟨pp,ll⟩
    constructor
    · ext p
      constructor
      · exact fun h=>Finset.mem_compl.mpr (Finset.disjoint_left.mp pp h)
      · intro hp
        obtain ⟨l,hl,e⟩ := missed_covers Q hq p (Finset.mem_compl.mp hp)
        exact (cov p l e).resolve_right (fun hv => Finset.disjoint_left.mp ll hv hl)
    · ext l
      constructor
      · exact fun h=>Finset.mem_compl.mpr (Finset.disjoint_left.mp ll h)
      · intro hl
        by_contra lv
        apply Finset.mem_compl.mp hl
        rw [mem_missLines_iff]
        intro p hp e
        exact Finset.disjoint_left.mp pp ((cov p l e).resolve_right lv) hp
  · rintro ⟨rfl,rfl⟩
    constructor <;> exact disjoint_compl_left

theorem oneClause (U V Q R : Finset I) (cov : Covers U V)
    (hq : Q∈quadrangles lines) (hr : R∈quadrangles lines) (q : Blocks U V Q) (r : Blocks U V R) : Q=R := by
  have eq := ((exactGuard _ _ _ cov hq).mp q).1.symm.trans ((exactGuard _ _ _ cov hr).mp r).1
  simpa using congrArg (fun A : Finset I=>Aᶜ) eq

theorem nineteen (U V Q : Finset I) (cov : Covers U V) (hq : Q∈quadrangles lines) (b : Blocks U V Q) :
    U.card=9 ∧ V.card=10 := by
  obtain ⟨rfl,rfl⟩ := (exactGuard _ _ _ cov hq).mp b
  have sz : Q.card=4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
  have sl := (quad_shadow Q hq).1
  simp [Finset.card_compl,sz,sl]

theorem cnfPrice {k : Nat} (U V : Fin k→Finset I) (cov : ∀ i,Covers (U i) (V i))
    (separate : ∀ Q∈quadrangles lines,∃ i,Blocks (U i) (V i) Q) :
    (quadrangles lines).card ≤ k := by
  classical
  let pick (Q : {x // x∈quadrangles lines}) := (separate Q.val Q.property).choose
  have ok (Q : {x // x∈quadrangles lines}) : Blocks (U (pick Q)) (V (pick Q)) Q :=
    (separate Q.val Q.property).choose_spec
  have inj : Function.Injective pick := by
    intro Q R e
    apply Subtype.ext
    apply oneClause (U (pick Q)) (V (pick Q)) _ _ (cov _) Q.property R.property (ok Q)
    simpa only [e] using ok R
  simpa using Fintype.card_le_of_injective pick inj


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Bank := Nat → Bool
def gateValue (g : Gate) (x : Bank) : Bool := g.op.eval (g.inputs.map x)

def step (n : Nat) (g : Gate) (x : Bank) : Bank :=
  fun j => if j = n then gateValue g x else x j

def execute : (n : Nat) → List Gate → Bank → Bank
  | _, [], x => x
  | n, g :: gs, x => execute (n+1) gs (step n g x)


def pullList (l : List Bool) : Bank := fun i => l.getD i false

def listGate (l : List Bool) (g : Gate) : List Bool :=
  l ++ [gateValue g (pullList l)]

theorem pullStep (l : List Bool) (g : Gate) :
    pullList (listGate l g) = step l.length g (pullList l) := by
  funext i
  by_cases eq : i = l.length
  · subst i
    simp [pullList, listGate, step, List.getD_eq_getElem?_getD]
  · by_cases lt : i < l.length
    · simpa only [pullList, listGate, step, if_neg eq] using
        List.getD_append l [gateValue g (pullList l)] false i lt
    · have hlo : l.length ≤ i := by omega
      have hhi : (listGate l g).length ≤ i := by simp [listGate]; omega
      simp only [pullList, step, if_neg eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hlo, List.getElem?_eq_none hhi, Option.getD_none]

theorem pullExecute (gs : List Gate) (l : List Bool) :
    pullList (gs.foldl listGate l) = execute l.length gs (pullList l) := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih, execute, pullStep]
    simp [listGate]

def ZeroOn (A : Finset Nat) (x : Bank) := ∀ i∈A,x i=false
noncomputable def price (g : Gate) (x : Bank) : Nat := by
  classical
  exact if g.op=.or ∧ gateValue g x=false then 1 else 0
noncomputable def scores : Nat → List Gate → Bank → Nat
  | _,[],_ => 0
  | n,g::gs,x => price g x + scores (n+1) gs (step n g x)

theorem smallGate (g : Gate) (x : Bank) (off : gateValue g x=false)
    (kind : g.op=.and ∨ g.op=.or) (sz : g.inputs.length≤2) :
    ∃ A : Finset Nat, A.card≤1+price g x ∧ ZeroOn A x ∧
      ∀ y : Bank, ZeroOn A y → gateValue g y=false := by
  classical
  rcases kind with op|op
  · have miss : ∃ i∈g.inputs,x i=false := by
      by_contra! h
      have t : gateValue g x=true := by
        simp only [gateValue,op,GateOp.eval,List.all_eq_true,List.mem_map]
        rintro z ⟨i,hi,rfl⟩
        simpa using h i hi
      simp [off] at t
    obtain ⟨i,hi,hf⟩ := miss
    refine ⟨{i},by simp [price,op],by simpa [ZeroOn] using hf,?_⟩
    intro y hz
    have no := hz i (Finset.mem_singleton_self _)
    cases e : gateValue g y with
    | false => rfl
    | true =>
      have t : (g.inputs.map y).all id=true := by simpa [gateValue,op,GateOp.eval] using e
      have bad := List.all_eq_true.mp t (y i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
      simp [no] at bad
  · have rule (y : Bank) : gateValue g y=false ↔ ∀ i∈g.inputs,y i=false := by
      simp [gateValue,op,GateOp.eval,List.any_map,Function.comp_def]
    refine ⟨g.inputs.toFinset,?_,?_,?_⟩
    · have hc := List.toFinset_card_le g.inputs
      simp [price,op,off];omega
    · intro i hi; exact (rule x).mp off i (List.mem_toFinset.mp hi)
    · intro y hz; exact (rule y).mpr (fun i hi=>hz i (List.mem_toFinset.mpr hi))

theorem oneBack (n : Nat) (g : Gate) (x : Bank) (A : Finset Nat)
    (good : ZeroOn A (step n g x)) (kind : g.op=.and ∨ g.op=.or) (sz : g.inputs.length≤2) :
    ∃ B : Finset Nat, B.card≤A.card+price g x ∧ ZeroOn B x ∧
      ∀ y : Bank, ZeroOn B y → ZeroOn A (step n g y) := by
  classical
  by_cases used : n∈A
  · have off := good n used
    simp only [step,if_pos rfl] at off
    obtain ⟨K,ck,hk,keep⟩ := smallGate g x off kind sz
    refine ⟨A.erase n ∪ K,?_,?_,?_⟩
    · have c := Finset.card_union_le (A.erase n) K
      have a := Finset.card_erase_add_one used
      omega
    · intro i hi
      rcases Finset.mem_union.mp hi with ha|hb
      · obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
        simpa [step,ne] using good i ha
      · exact hk i hb
    · intro y hz i hi
      by_cases same : i=n
      · subst i
        exact (show step n g y n=gateValue g y from if_pos rfl).trans
          (keep y (fun j hj=>hz j (Finset.mem_union_right _ hj)))
      · simpa [step,same] using hz i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨same,hi⟩))
  · refine ⟨A,by omega,?_,?_⟩
    · intro i hi;have ne : i≠n := fun e=>used (e ▸ hi)
      simpa [step,ne] using good i hi
    · intro y hy i hi;have ne : i≠n := fun e=>used (e ▸ hi)
      simpa [step,ne] using hy i hi

theorem zeroTrace (n : Nat) (gs : List Gate) (x : Bank) (o : Nat)
    (ok : ∀ g∈gs,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2)
    (off : execute n gs x o=false) :
    ∃ A : Finset Nat, A.card≤scores n gs x+1 ∧ ZeroOn A x ∧
      ∀ y : Bank, ZeroOn A y → execute n gs y o=false := by
  induction gs generalizing n x with
  | nil => exact ⟨{o},by simp [scores],by simpa [execute,ZeroOn] using off,fun y h=>h o (by simp)⟩
  | cons g gs ih =>
    obtain ⟨A,sz,good,rec⟩ := ih (n+1) (step n g x) (fun t ht=>ok t (List.mem_cons_of_mem _ ht)) off
    obtain ⟨B,cb,hb,pres⟩ := oneBack n g x A good (ok g List.mem_cons_self).1 (ok g List.mem_cons_self).2
    exact ⟨B,by simp only [scores];omega,hb,fun y h=>rec _ (pres y h)⟩

theorem essentialZeroPrice (n : Nat) (gs : List Gate) (x : Bank) (o : Nat) (s : Finset Nat)
    (ok : ∀ g∈gs,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2)
    (off : execute n gs x o=false)
    (sense : ∀ i∈s,execute n gs (Function.update x i true) o=true) :
    s.card≤scores n gs x+1 := by
  obtain ⟨A,sz,zero,keep⟩ := zeroTrace n gs x o ok off
  have sub : s⊆A := by
    intro i hi
    by_contra mis
    have eq := keep (Function.update x i true) (fun j hj=>by
      have ne : j≠i := fun same=>mis (same ▸ hj)
      simpa [Function.update_of_ne ne] using zero j hj)
    rw [sense i hi] at eq
    contradiction
  exact (Finset.card_le_card sub).trans sz

open PEqualNP.GenericRejection PEqualNP.HeptadCover

def raw (X Y : Finset I) : Bank := pullList (incidenceInput X Y)

theorem readFin {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (List.ofFn f).getD i.val false = f i := by
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem rawP (X Y : Finset I) (p : I) : raw X Y p.val = decide (p∈X) := by
  unfold raw pullList incidenceInput
  rw [← List.ofFn_fin_append]
  exact (readFin _ (Fin.castAdd 13 p)).trans (Fin.addCases_left ..)

theorem rawL (X Y : Finset I) (l : I) : raw X Y (13+l.val) = decide (l∈Y) := by
  unfold raw pullList incidenceInput
  rw [← List.ofFn_fin_append]
  exact (readFin _ (Fin.natAdd 13 l)).trans (Fin.addCases_right ..)

theorem rawEnd (X Y : Finset I) (i : Nat) (hi : 26 ≤ i) : raw X Y i=false := by
  apply List.getD_eq_default
  simpa [incidenceInput] using hi

theorem addSite (X Y : Finset I) (v : I) :
    raw (insert v X) Y = Function.update (raw X Y) v.val true ∧
    raw X (insert v Y) = Function.update (raw X Y) (13+v.val) true := by
  constructor <;> funext i
  all_goals
    by_cases hp : i<13
    · let p : I := ⟨i,hp⟩
      have vp := v.isLt
      rw [show i = p.val from rfl,rawP]
      by_cases eq : p=v
      · subst v
        simp [Function.update,rawP]
      · have ne : p.val≠v.val := fun e=>eq (Fin.ext e)
        have ne' : p.val≠13+v.val := by have := p.isLt;omega
        simp [Function.update,ne,ne',rawP,eq]
    · by_cases hl : i<26
      · let l : I := ⟨i-13,by omega⟩
        have e : i=13+l.val := by dsimp [l];omega
        rw [e,rawL]
        have n : 13+l.val≠v.val := by have := v.isLt;omega
        by_cases eq : l=v
        · subst v
          simp [Function.update,n,rawL]
        · have ne : l.val≠v.val := fun e=>eq (Fin.ext e)
          simp [Function.update,n,rawL,ne,eq]
      · have e₁ : i≠v.val := by have := v.isLt;omega
        have e₂ : i≠13+v.val := by have := v.isLt;omega
        have bound : 26 ≤ i := by omega
        simp only [Function.update_of_ne e₁,Function.update_of_ne e₂,rawEnd _ _ i bound]

theorem evalRaw (C : Circuit) (X Y : Finset I) :
    C.eval (incidenceInput X Y) = execute 26 C.gates (raw X Y) C.output := by
  have h := pullExecute C.gates (incidenceInput X Y)
  have len : (incidenceInput X Y).length=26 := by simp [incidenceInput]
  rw [len] at h
  exact congrFun h _

def supportPins (Q : Finset I) : Finset Nat :=
  (Qᶜ).image Fin.val ∪ ((missLines lines Q)ᶜ).image (fun l=>13+l.val)

theorem supportCount (Q : Finset I) (hq : Q∈quadrangles lines) : (supportPins Q).card=19 := by
  classical
  have dis : Disjoint ((Qᶜ).image Fin.val) (((missLines lines Q)ᶜ).image (fun l=>13+l.val)) := by
    apply Finset.disjoint_left.mpr
    rintro i h t
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,_,e⟩ := Finset.mem_image.mp t
    have := p.isLt;omega
  have lp : Function.Injective (fun l : I=>13+l.val) := fun a b e=>Fin.ext (by change 13 + a.val = 13 + b.val at e;omega)
  have sz : Q.card=4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
  have ss := (quad_shadow Q hq).1
  simp [supportPins,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective,
    Fin.val_injective,lp,Finset.card_compl,sz,ss]

theorem quadrangleBudget (C : Circuit) (hm : Monotone2 C) (ok : Good C) (Q : Finset I)
    (hq : Q∈quadrangles lines) : 18≤scores 26 C.gates (raw Q (missLines lines Q)) := by
  let L := missLines lines Q
  have bound := essentialZeroPrice 26 C.gates (raw Q L) C.output (supportPins Q)
    (fun g hg=>⟨by simpa using (hm g hg).1,(hm g hg).2⟩) (by
      rw [←evalRaw];exact ok.2 Q hq)
  have up (X Y : Finset I) (p l : I) (hp : p∈X) (hl : l∈Y) (e : p∈lines l) :
      C.eval (incidenceInput X Y)=true :=
    incidenceUp C hm (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_subset_iff.mpr hl) (ok.1 p l e)
  have hj := bound (by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨l,hl,e⟩ := missed_covers _ hq p (Finset.mem_compl.mp hp)
      rw [←(addSite Q L p).1,←evalRaw]
      exact up _ _ p l (by simp) hl e
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
      have away := Finset.mem_compl.mp hl
      rw [mem_missLines_iff] at away
      push_neg at away
      obtain ⟨p,hp,e⟩ := away
      rw [←(addSite Q L l).2,←evalRaw]
      exact up _ _ p l hp (by simp) e)
  rw [supportCount _ hq] at hj
  change 18≤scores 26 C.gates (raw Q L)
  omega

end PEqualNP.Outside.L_meta_18405

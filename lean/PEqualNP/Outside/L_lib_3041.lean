import Mathlib

namespace PEqualNP.Outside.L_lib_3041

def endsOf {m : ℕ} (p : {ij : Fin m × Fin m // ij.1 < ij.2}) : Finset (Fin m) :=
  {p.val.1, p.val.2}

def colorClass {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun z => ban z = c)

lemma fin3_third_of_ne {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

lemma fin3_pair_exists : ∀ c bu bv : Fin 3, (bu = bv → bu = c) →
    ∃ a b : Fin 3, a ≠ c ∧ b ≠ c ∧ a ≠ b ∧ a ≠ bu ∧ b ≠ bv := by
  decide

lemma fin3_eq_of_ne_two : ∀ c c' x y : Fin 3,
    c' ≠ c → x ≠ y → x ≠ c → y ≠ c → x = c' ∨ y = c' := by
  decide

lemma fin3_other_two (c : Fin 3) :
    ∃ c1 c2 : Fin 3, c1 ≠ c ∧ c2 ≠ c ∧ c1 ≠ c2 ∧ ∀ x : Fin 3, x = c ∨ x = c1 ∨ x = c2 := by
  fin_cases c
  · exact ⟨1, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩

lemma sum_colorClass_card {m : ℕ} (ban : Fin m → Fin 3) :
    (colorClass ban 0).card + (colorClass ban 1).card + (colorClass ban 2).card = m := by
  have hpart : (Finset.univ : Finset (Fin m)).card =
      ∑ c : Fin 3, (colorClass ban c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ban) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rfl
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at hpart
  exact hpart.symm

lemma sum_colorClass_card_perm {m : ℕ} (ban : Fin m → Fin 3) {c0 c1 c2 : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    (colorClass ban c0).card + (colorClass ban c1).card + (colorClass ban c2).card = m := by
  have h := sum_colorClass_card ban
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all <;> omega

lemma mkK_of_ne {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    ∃ e : {ij : Fin m × Fin m // ij.1 < ij.2}, endsOf e = {x, y} := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨⟨(x, y), hlt⟩, rfl⟩
  · exact ⟨⟨(y, x), hgt⟩, Finset.pair_comm y x⟩

lemma fits_iff {m : ℕ} (hm : 6 ≤ m) (ban : Fin m → Fin 3)
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ c : Fin 3, colorClass ban c ⊆ endsOf p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) := by
  let u := p.val.1
  let v := p.val.2
  have huv : u ≠ v := ne_of_lt p.property
  constructor
  · rintro ⟨col, hban, hcol⟩
    have hnot_sub : ¬ (Finset.univ : Finset (Fin m)) ⊆ endsOf p := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z0, _, hz0⟩ := Finset.not_subset.mp hnot_sub
    let c := col z0
    have hcol_out : ∀ z : Fin m, z ∉ endsOf p → col z = c := by
      intro z hz
      by_cases hzz : z = z0
      · rw [hzz]
      · obtain ⟨e, he⟩ := mkK_of_ne hzz
        have hdisj : Disjoint (endsOf e) (endsOf p) := by
          rw [he, Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hz
          · exact hz0
        have heq := (hcol e).mpr hdisj
        have hmem1 : e.val.1 ∈ ({z, z0} : Finset (Fin m)) := by
          rw [← he]; exact Finset.mem_insert_self _ _
        have hmem2 : e.val.2 ∈ ({z, z0} : Finset (Fin m)) := by
          rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_e
        · rw [h1, h2] at heq; exact heq
        · rw [h1, h2] at heq; exact heq.symm
        · exact absurd (h1.trans h2.symm) hne_e
    have hcu : col u ≠ c := by
      have huz : u ≠ z0 := fun hEq => hz0 (hEq ▸ Finset.mem_insert_self u {v})
      obtain ⟨e, he⟩ := mkK_of_ne huz
      have hnd : ¬ Disjoint (endsOf e) (endsOf p) := by
        rw [he, Finset.not_disjoint_iff]
        exact ⟨u, Finset.mem_insert_self u {z0}, Finset.mem_insert_self u {v}⟩
      have hne := (hcol e).not.mpr hnd
      have hmem1 : e.val.1 ∈ ({u, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_self _ _
      have hmem2 : e.val.2 ∈ ({u, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rw [h1, h2] at hne; exact hne
      · rw [h1, h2] at hne; exact Ne.symm hne
      · exact absurd (h1.trans h2.symm) hne_e
    have hcv : col v ≠ c := by
      have hvz : v ≠ z0 := fun hEq => hz0 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨e, he⟩ := mkK_of_ne hvz
      have hnd : ¬ Disjoint (endsOf e) (endsOf p) := by
        rw [he, Finset.not_disjoint_iff]
        exact ⟨v, Finset.mem_insert_self v {z0}, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      have hne := (hcol e).not.mpr hnd
      have hmem1 : e.val.1 ∈ ({v, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_self _ _
      have hmem2 : e.val.2 ∈ ({v, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rw [h1, h2] at hne; exact hne
      · rw [h1, h2] at hne; exact Ne.symm hne
      · exact absurd (h1.trans h2.symm) hne_e
    have hcuv : col u ≠ col v := by
      have hnd : ¬ Disjoint (endsOf p) (endsOf p) := by
        rw [Finset.not_disjoint_iff]
        exact ⟨u, Finset.mem_insert_self u {v}, Finset.mem_insert_self u {v}⟩
      exact (hcol p).not.mpr hnd
    refine ⟨c, ?_, ?_⟩
    · intro z hz
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_contra hnot
      exact hban z ((hcol_out z hnot).trans hz.symm)
    · intro hbuv
      exact fin3_third_of_ne hcuv hcu hcv (hban u).symm (hbuv ▸ (hban v).symm)
  · rintro ⟨c, hsub, hbuv⟩
    obtain ⟨a, b, hac, hbc, hab, hau, hbv⟩ := fin3_pair_exists c (ban u) (ban v) hbuv
    let col : Fin m → Fin 3 := fun z => if z = u then a else if z = v then b else c
    refine ⟨col, ?_, ?_⟩
    · intro z
      dsimp only [col]
      by_cases hzu : z = u
      · subst hzu; simp [hau]
      · simp only [hzu, ↓reduceIte]
        by_cases hzv : z = v
        · subst hzv; simp [hbv]
        · simp only [hzv, ↓reduceIte]
          intro hcz
          have hmem : z ∈ colorClass ban c := by
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcz.symm
          have hin := hsub hmem
          simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with rfl | rfl
          · exact hzu rfl
          · exact hzv rfl
    · intro e
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      have hdisj_iff : Disjoint (endsOf e) (endsOf p) ↔
          e.val.1 ≠ u ∧ e.val.1 ≠ v ∧ e.val.2 ≠ u ∧ e.val.2 ≠ v := by
        rw [Finset.disjoint_left]
        simp only [endsOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          refine ⟨fun h1 => h (Or.inl rfl) (Or.inl h1),
                  fun h1 => h (Or.inl rfl) (Or.inr h1),
                  fun h2 => h (Or.inr rfl) (Or.inl h2),
                  fun h2 => h (Or.inr rfl) (Or.inr h2)⟩
        · rintro ⟨h1u, h1v, h2u, h2v⟩ x (rfl | rfl) (hx | hx)
          · exact h1u hx
          · exact h1v hx
          · exact h2u hx
          · exact h2v hx
      rw [hdisj_iff]
      dsimp only [col]
      by_cases h1u : e.val.1 = u
      · have h2u : e.val.2 ≠ u := fun h => hne_e (h1u.trans h.symm)
        by_cases h2v : e.val.2 = v
        · simp [h1u, h2v, huv.symm, hab]
        · simp [h1u, h2u, h2v, hac]
      · by_cases h1v : e.val.1 = v
        · have h2v : e.val.2 ≠ v := fun h => hne_e (h1v.trans h.symm)
          by_cases h2u : e.val.2 = u
          · simp [h1v, h2u, huv.symm, hab.symm]
          · simp [h1v, h2u, h2v, huv.symm, hbc]
        · by_cases h2u : e.val.2 = u
          · simp [h1u, h1v, h2u, hac.symm]
          · by_cases h2v : e.val.2 = v
            · simp [h1u, h1v, h2v, huv.symm, hbc.symm]
            · simp [h1u, h1v, h2u, h2v]

lemma main_iff {m : ℕ} (hm : 6 ≤ m) (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ ban : Fin m → Fin 3, ∀ p ∈ F,
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    (∃ bit : Fin m → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
    (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (endsOf p)) := by
  constructor
  · rintro ⟨ban, hban⟩
    have hfit : ∀ p ∈ F, ∃ c : Fin 3,
        colorClass ban c ⊆ endsOf p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) :=
      fun p hp => (fits_iff hm ban p).mp (hban p hp)
    by_cases hempty : ∃ c : Fin 3, (colorClass ban c).card = 0
    · rcases hempty with ⟨c, hc0⟩
      obtain ⟨c1, c2, hc1c, hc2c, hc12, hall3⟩ := fin3_other_two c
      have hsum := sum_colorClass_card_perm ban hc1c.symm hc2c.symm hc12
      rw [hc0, zero_add] at hsum
      have hno_c : ∀ z : Fin m, ban z ≠ c := by
        intro z hzc
        have hmem : z ∈ colorClass ban c := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hzc
        have hpos : 0 < (colorClass ban c).card := Finset.card_pos.mpr ⟨z, hmem⟩
        omega
      by_cases hsmall : ∃ c' : Fin 3, c' ≠ c ∧ 1 ≤ (colorClass ban c').card ∧ (colorClass ban c').card ≤ 2
      · rcases hsmall with ⟨c', hc'ne, hc'1, hc'2⟩
        right
        refine ⟨colorClass ban c', hc'2, fun p hp => ?_⟩
        obtain ⟨cp, hsubp, hbuvp⟩ := hfit p hp
        by_cases hcpc : cp = c
        · have hne_b : ban p.val.1 ≠ ban p.val.2 := fun hEq => hno_c p.val.1 ((hbuvp hEq).trans hcpc)
          have hne_c1 : ban p.val.1 ≠ c := hno_c p.val.1
          have hne_c2 : ban p.val.2 ≠ c := hno_c p.val.2
          have hor : ban p.val.1 = c' ∨ ban p.val.2 = c' :=
            fin3_eq_of_ne_two c c' (ban p.val.1) (ban p.val.2) hc'ne hne_b hne_c1 hne_c2
          rw [Finset.not_disjoint_iff]
          rcases hor with h1 | h2
          · refine ⟨p.val.1, ?_, Finset.mem_insert_self _ _⟩
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
          · refine ⟨p.val.2, ?_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact h2
        · by_cases hcpc' : cp = c'
          · subst hcpc'
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (colorClass ban cp).card)
            rw [Finset.not_disjoint_iff]
            exact ⟨x, hx, hsubp hx⟩
          · exfalso
            have hbig : 3 ≤ (colorClass ban cp).card := by
              have hsum_p := sum_colorClass_card_perm ban hc'ne.symm (Ne.symm hcpc) (Ne.symm hcpc')
              rw [hc0, zero_add] at hsum_p
              omega
            have hle := Finset.card_le_card hsubp
            have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
            omega
      · left
        refine ⟨fun z => decide (ban z = c1), fun p hp => ?_⟩
        obtain ⟨cp, hsubp, hbuvp⟩ := hfit p hp
        have hcp0 : (colorClass ban cp).card = 0 := by
          have hle := Finset.card_le_card hsubp
          have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
          by_contra hpos
          have hge1 : 1 ≤ (colorClass ban cp).card := by omega
          have hcp_ne : cp ≠ c := fun hEq => by rw [hEq, hc0] at hge1; omega
          exact hsmall ⟨cp, hcp_ne, hge1, by omega⟩
        have hno_cp : ban p.val.1 ≠ cp := by
          intro hEq
          have hmem : p.val.1 ∈ colorClass ban cp := by
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hEq
          have := Finset.card_pos.mpr ⟨p.val.1, hmem⟩
          omega
        have hne_b : ban p.val.1 ≠ ban p.val.2 := fun hEq => hno_cp (hbuvp hEq)
        have h1 := hall3 (ban p.val.1)
        have h2 := hall3 (ban p.val.2)
        have h1c := hno_c p.val.1
        have h2c := hno_c p.val.2
        rcases h1 with h1 | h1 | h1
        · exact absurd h1 h1c
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 h2c
          · exact absurd (h1.trans h2.symm) hne_b
          · simp [h1, h2, hc12.symm]
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 h2c
          · simp [h1, h2, hc12.symm]
          · exact absurd (h1.trans h2.symm) hne_b
    · push Not at hempty
      have hpos_all : ∀ c : Fin 3, 1 ≤ (colorClass ban c).card := fun c => Nat.pos_of_ne_zero (hempty c)
      let Small : Finset (Fin 3) := Finset.univ.filter (fun c => (colorClass ban c).card ≤ 2)
      have hmem_small : ∀ p ∈ F, ∃ c ∈ Small, colorClass ban c ⊆ endsOf p := by
        intro p hp
        obtain ⟨c, hsub, _⟩ := hfit p hp
        have hle := Finset.card_le_card hsub
        have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩, hsub⟩
      by_cases hcard1 : ∃ c0 ∈ Small, (colorClass ban c0).card = 1
      · rcases hcard1 with ⟨c0, hc0S, hc01⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc01
        obtain ⟨c1, c2, hc10, hc20, hc12, hall3⟩ := fin3_other_two c0
        have hsum := sum_colorClass_card_perm ban hc10.symm hc20.symm hc12
        rw [hc01] at hsum
        have hnot_both : ¬ (c1 ∈ Small ∧ c2 ∈ Small) := by
          rintro ⟨h1, h2⟩
          simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        right
        by_cases hc1S : c1 ∈ Small
        · have hc2nS : c2 ∉ Small := fun h2 => hnot_both ⟨hc1S, h2⟩
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (hpos_all c1)
          refine ⟨{a, b}, Finset.card_le_two, fun p hp => ?_⟩
          obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
          rw [Finset.not_disjoint_iff]
          rcases hall3 cp with rfl | rfl | rfl
          · exact ⟨a, Finset.mem_insert_self a {b}, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
          · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hsubp hb⟩
          · exact absurd hcpS hc2nS
        · by_cases hc2S : c2 ∈ Small
          · obtain ⟨b, hb⟩ := Finset.card_pos.mp (hpos_all c2)
            refine ⟨{a, b}, Finset.card_le_two, fun p hp => ?_⟩
            obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
            rw [Finset.not_disjoint_iff]
            rcases hall3 cp with rfl | rfl | rfl
            · exact ⟨a, Finset.mem_insert_self a {b}, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
            · exact absurd hcpS hc1S
            · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hsubp hb⟩
          · refine ⟨{a}, by simp, fun p hp => ?_⟩
            obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
            rw [Finset.not_disjoint_iff]
            rcases hall3 cp with rfl | rfl | rfl
            · exact ⟨a, Finset.mem_singleton_self a, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
            · exact absurd hcpS hc1S
            · exact absurd hcpS hc2S
      · push Not at hcard1
        have hall2 : ∀ c ∈ Small, (colorClass ban c).card = 2 := by
          intro c hc
          have h1 := hpos_all c
          have h2 : (colorClass ban c).card ≤ 2 := (Finset.mem_filter.mp hc).2
          have hne1 := hcard1 c hc
          omega
        left
        let rep : Fin 3 → Fin m := fun c => Classical.choose (Finset.card_pos.mp (hpos_all c))
        have hrep_mem : ∀ c : Fin 3, rep c ∈ colorClass ban c :=
          fun c => Classical.choose_spec (Finset.card_pos.mp (hpos_all c))
        have hrep_ban : ∀ c : Fin 3, ban (rep c) = c := fun c =>
          (Finset.mem_filter.mp (hrep_mem c)).2
        refine ⟨fun z => decide (z = rep (ban z)), fun p hp => ?_⟩
        obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
        have hcard_p : (endsOf p).card = 2 := Finset.card_pair (ne_of_lt p.property)
        have hEq_set : colorClass ban cp = endsOf p :=
          Finset.eq_of_subset_of_card_le hsubp (by rw [hcard_p, hall2 cp hcpS])
        have h1_mem : p.val.1 ∈ colorClass ban cp := hEq_set.symm ▸ Finset.mem_insert_self _ _
        have h2_mem : p.val.2 ∈ colorClass ban cp :=
          hEq_set.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hb1 : ban p.val.1 = cp := (Finset.mem_filter.mp h1_mem).2
        have hb2 : ban p.val.2 = cp := (Finset.mem_filter.mp h2_mem).2
        have hrep_in : rep cp ∈ endsOf p := hEq_set ▸ hrep_mem cp
        simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hrep_in
        have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        rcases hrep_in with h1 | h2
        · dsimp only; rw [hb1, hb2, h1]; simp [hne_p.symm]
        · dsimp only; rw [hb1, hb2, h2]; simp [hne_p]
  · rintro (⟨bit, hbit⟩ | ⟨D, hDcard, hDhit⟩)
    · let ban : Fin m → Fin 3 := fun z => if bit z then 0 else 1
      refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ⟨2, ?_, ?_⟩⟩
      · intro z hz
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
        cases hbz : bit z <;> simp [hbz] at hz
      · intro hEq
        exfalso
        have hne := hbit p hp
        dsimp only [ban] at hEq
        cases h1 : bit p.val.1 <;> cases h2 : bit p.val.2 <;> simp_all
    · have hcases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hD0 : D = ∅ := Finset.card_eq_zero.mp h0
        refine ⟨fun _ => 0, fun p hp => ?_⟩
        exfalso
        have := hDhit p hp
        rw [hD0] at this
        exact this (Finset.disjoint_empty_left _)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        let ban : Fin m → Fin 3 := fun z => if z = a then 0 else 1
        refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ⟨0, ?_, ?_⟩⟩
        · have ha_in : a ∈ endsOf p := by
            have hnd := hDhit p hp
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨x, hx1, hx2⟩
            rw [Finset.mem_singleton.mp hx1] at hx2
            exact hx2
          intro z hz
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
          by_cases hza : z = a
          · exact hza ▸ ha_in
          · simp [hza] at hz
        · intro hEq
          have ha_in : a ∈ endsOf p := by
            have hnd := hDhit p hp
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨x, hx1, hx2⟩
            rw [Finset.mem_singleton.mp hx1] at hx2
            exact hx2
          simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
          have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
          dsimp only [ban] at hEq
          rcases ha_in with h1a | h2a
          · have h2ne : p.val.2 ≠ a := fun h => hne_p (h1a.symm.trans h.symm)
            rw [← h1a] at hEq; simp [h2ne] at hEq
          · have h1ne : p.val.1 ≠ a := fun h => hne_p (h.trans h2a)
            rw [← h2a] at hEq; simp [h1ne] at hEq
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        let ban : Fin m → Fin 3 := fun z => if z = a then 0 else if z = b then 1 else 2
        refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ?_⟩
        have hhit : a ∈ endsOf p ∨ b ∈ endsOf p := by
          have hnd := hDhit p hp
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨x, hx1, hx2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact Or.inl hx2
          · exact Or.inr hx2
        have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        rcases hhit with ha_in | hb_in
        · refine ⟨0, ?_, ?_⟩
          · intro z hz
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
            by_cases hza : z = a
            · exact hza ▸ ha_in
            · by_cases hzb : z = b
              · simp [hzb, hab.symm] at hz
              · simp [hza, hzb] at hz
          · intro hEq
            simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
            dsimp only [ban] at hEq
            rcases ha_in with h1a | h2a
            · have h2ne : p.val.2 ≠ a := fun h => hne_p (h1a.symm.trans h.symm)
              rw [← h1a] at hEq
              by_cases h2b : p.val.2 = b
              · simp [h2b, hab.symm] at hEq
              · simp [h2ne, h2b] at hEq
            · have h1ne : p.val.1 ≠ a := fun h => hne_p (h.trans h2a)
              rw [← h2a] at hEq
              by_cases h1b : p.val.1 = b
              · simp [h1b, hab.symm] at hEq
              · simp [h1ne, h1b] at hEq
        · refine ⟨1, ?_, ?_⟩
          · intro z hz
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
            by_cases hza : z = a
            · simp [hza] at hz
            · by_cases hzb : z = b
              · exact hzb ▸ hb_in
              · simp [hza, hzb] at hz
          · intro hEq
            simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hb_in
            dsimp only [ban] at hEq
            rcases hb_in with h1b | h2b
            · have h2ne : p.val.2 ≠ b := fun h => hne_p (h1b.symm.trans h.symm)
              rw [← h1b] at hEq
              by_cases h2a : p.val.2 = a
              · simp [hab.symm, h2a] at hEq
              · simp [hab.symm, h2a, h2ne] at hEq
            · have h1ne : p.val.1 ≠ b := fun h => hne_p (h.trans h2b)
              rw [← h2b] at hEq
              by_cases h1a : p.val.1 = a
              · simp [hab.symm, h1a] at hEq
              · simp [hab.symm, h1a, h1ne] at hEq


lemma dite_t {α : Type*} {P : Prop} {d : Decidable P} {t : P → α} {e : ¬P → α} (h : P) :
    @dite α P d t e = t h := by
  cases d with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

lemma dite_f {α : Type*} {P : Prop} {d : Decidable P} {t : P → α} {e : ¬P → α} (h : ¬P) :
    @dite α P d t e = e h := by
  cases d with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

lemma exists_testBit_ne_lt_two_pow : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k → a ≠ b →
    ∃ r : Fin k, a.testBit r.val ≠ b.testBit r.val := by
  intro k
  induction k with
  | zero =>
      intro a b ha hb hne
      simp at ha hb
      omega
  | succ k ih =>
      intro a b ha hb hne
      by_cases h0 : a.testBit 0 ≠ b.testBit 0
      · exact ⟨⟨0, Nat.succ_pos k⟩, h0⟩
      · push Not at h0
        have hmod : a % 2 = b % 2 := by
          have ha0 := Nat.testBit_zero a
          have hb0 := Nat.testBit_zero b
          rw [ha0, hb0] at h0
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
        have hdiv_ne : a / 2 ≠ b / 2 := by omega
        have ha_div : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
        have hb_div : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
        obtain ⟨r, hr⟩ := ih (a / 2) (b / 2) ha_div hb_div hdiv_ne
        refine ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, ?_⟩
        dsimp only
        rw [Nat.testBit_succ, Nat.testBit_succ]
        exact hr

lemma partition_finset_pairs {α : Type*} [DecidableEq α] :
    ∀ (s : ℕ) (D : Finset α), D.card ≤ 2 * s →
      ∃ P : Fin s → Finset α, (∀ j, (P j).card ≤ 2) ∧ ∀ x ∈ D, ∃ j : Fin s, x ∈ P j := by
  intro s
  induction s with
  | zero =>
      intro D hD
      have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun x hx => ?_⟩
      rw [hD0] at hx; exact absurd hx (Finset.notMem_empty x)
  | succ s ih =>
      intro D hD
      by_cases hle2 : D.card ≤ 2
      · refine ⟨fun j => if j.val = 0 then D else ∅, ?_, ?_⟩
        · intro j
          by_cases h0 : j.val = 0
          · simp [h0, hle2]
          · simp [h0]
        · intro x hx
          exact ⟨⟨0, Nat.succ_pos s⟩, by simp [hx]⟩
      · have hpos1 : 0 < D.card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos1
        let D1 := D.erase a
        have hpos2 : 0 < D1.card := by rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
        let D2 := D1.erase b
        have hD2_card : D2.card ≤ 2 * s := by
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
        obtain ⟨P', hP'card, hP'cov⟩ := ih D2 hD2_card
        refine ⟨fun j => if hlt : j.val < s then P' ⟨j.val, hlt⟩ else {a, b}, ?_, ?_⟩
        · intro j
          dsimp only
          by_cases hlt : j.val < s
          · rw [dite_t hlt]; exact hP'card ⟨j.val, hlt⟩
          · rw [dite_f hlt]; exact Finset.card_le_two
        · intro x hx
          by_cases hxa : x = a
          · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
            dsimp only
            have hnot : ¬ (s < s) := Nat.lt_irrefl s
            rw [dite_f hnot, hxa]; exact Finset.mem_insert_self a {b}
          · by_cases hxb : x = b
            · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
              dsimp only
              have hnot : ¬ (s < s) := Nat.lt_irrefl s
              rw [dite_f hnot, hxb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            · have hx2 : x ∈ D2 := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
              obtain ⟨j, hj⟩ := hP'cov x hx2
              refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
              dsimp only
              rw [dite_t j.isLt]
              exact hj

lemma main_2980 {m t : ℕ} (hm : 6 ≤ m) (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ ban : Fin t → Fin m → Fin 3, ∀ p ∈ F, ∃ j : Fin t,
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban j z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ s ≤ t, ∃ D : Finset (Fin m), D.card ≤ 2 * s ∧
      ∃ code : Fin m → Fin (2 ^ (t - s)), ∀ p ∈ F, Disjoint D (endsOf p) →
        code p.val.1 ≠ code p.val.2 := by
  classical
  constructor
  · rintro ⟨ban, hban⟩
    let fitsB : (Fin m → Fin 3) → {ij : Fin m × Fin m // ij.1 < ij.2} → Prop :=
      fun b p => ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))
    let Fj : Fin t → Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      fun j => F.filter (fun p => fitsB (ban j) p)
    have hsplit : ∀ j : Fin t,
        (∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2) ∨
        (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p)) := by
      intro j
      apply (main_iff hm (Fj j)).mp
      refine ⟨ban j, fun p hp => ?_⟩
      exact (Finset.mem_filter.mp hp).2
    let S : Finset (Fin t) := Finset.univ.filter (fun j =>
      ¬ ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2)
    let R : Finset (Fin t) := Finset.univ \ S
    let s := S.card
    have hs_le : s ≤ t := by
      calc s = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = t := by rw [Finset.card_univ, Fintype.card_fin]
    have hR_card : R.card = t - s := by
      have hdisj : Disjoint S R := disjoint_sdiff_self_right
      have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
      omega
    let Dj : Fin t → Finset (Fin m) := fun j =>
      if h : ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p) then
        Classical.choose h
      else ∅
    have hDj : ∀ j ∈ S, (Dj j).card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint (Dj j) (endsOf p) := by
      intro j hj
      have hnb : ¬ ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 :=
        (Finset.mem_filter.mp hj).2
      have hex : ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p) :=
        (hsplit j).resolve_left hnb
      dsimp only [Dj]
      rw [dite_t hex]
      exact Classical.choose_spec hex
    let D : Finset (Fin m) := S.biUnion Dj
    have hD_card : D.card ≤ 2 * s := by
      calc D.card ≤ ∑ j ∈ S, (Dj j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ S, 2 := Finset.sum_le_sum fun j hj => (hDj j hj).1
        _ = 2 * s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    let bitj : Fin t → Fin m → Bool := fun j =>
      if h : ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 then
        Classical.choose h
      else fun _ => false
    have hbitj : ∀ j ∈ R, ∀ p ∈ Fj j, bitj j p.val.1 ≠ bitj j p.val.2 := by
      intro j hj
      have hnotS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hex : ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 := by
        by_contra hnb
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnb⟩)
      dsimp only [bitj]
      rw [dite_t hex]
      exact Classical.choose_spec hex
    let eR : Fin (t - s) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
    let ePow : (Fin (t - s) → Bool) ≃ Fin (2 ^ (t - s)) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    let code : Fin m → Fin (2 ^ (t - s)) := fun z =>
      ePow (fun idx => bitj (eR idx).val z)
    refine ⟨s, hs_le, D, hD_card, code, fun p hp hdisj => ?_⟩
    obtain ⟨j, hj⟩ := hban p hp
    have hpFj : p ∈ Fj j := Finset.mem_filter.mpr ⟨hp, hj⟩
    have hjR : j ∈ R := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ j, fun hjS => ?_⟩
      have hnd := (hDj j hjS).2 p hpFj
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxDj, hxp⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨j, hjS, hxDj⟩) hxp
    intro hcodeEq
    have hvecEq : (fun idx => bitj (eR idx).val p.val.1) = (fun idx => bitj (eR idx).val p.val.2) :=
      ePow.injective hcodeEq
    let idx0 : Fin (t - s) := eR.symm ⟨j, hjR⟩
    have hbitEq := congrFun hvecEq idx0
    have heR0 : (eR idx0).val = j := congrArg Subtype.val (Equiv.apply_symm_apply eR ⟨j, hjR⟩)
    rw [heR0] at hbitEq
    exact hbitj j hjR p hpFj hbitEq
  · rintro ⟨s, hs_le, D, hD_card, code, hcode⟩
    obtain ⟨P, hPcard, hPcov⟩ := partition_finset_pairs s D hD_card
    have hban_cov : ∀ j : Fin s, ∃ b : Fin m → Fin 3,
        ∀ p ∈ F.filter (fun p => ¬ Disjoint (P j) (endsOf p)),
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro j
      apply (main_iff hm _).mpr
      right
      exact ⟨P j, hPcard j, fun p hp => (Finset.mem_filter.mp hp).2⟩
    have hban_bit : ∀ r : Fin (t - s), ∃ b : Fin m → Fin 3,
        ∀ p ∈ F.filter (fun p => (code p.val.1).val.testBit r.val ≠ (code p.val.2).val.testBit r.val),
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro r
      apply (main_iff hm _).mpr
      left
      exact ⟨fun z => (code z).val.testBit r.val, fun p hp => (Finset.mem_filter.mp hp).2⟩
    let ban : Fin t → Fin m → Fin 3 := fun j =>
      if hlt : j.val < s then Classical.choose (hban_cov ⟨j.val, hlt⟩)
      else Classical.choose (hban_bit ⟨j.val - s, by omega⟩)
    refine ⟨ban, fun p hp => ?_⟩
    by_cases hdisj : Disjoint D (endsOf p)
    · have hne : (code p.val.1).val ≠ (code p.val.2).val :=
        fun h => hcode p hp hdisj (Fin.ext h)
      obtain ⟨r, hr⟩ := exists_testBit_ne_lt_two_pow (t - s)
        (code p.val.1).val (code p.val.2).val (code p.val.1).isLt (code p.val.2).isLt hne
      let j : Fin t := ⟨s + r.val, by omega⟩
      refine ⟨j, ?_⟩
      dsimp only [ban]
      have hnot : ¬ (j.val < s) := by dsimp only [j]; omega
      rw [dite_f hnot]
      have hr' : (code p.val.1).val.testBit (j.val - s) ≠ (code p.val.2).val.testBit (j.val - s) := by
        have hval : j.val - s = r.val := by dsimp only [j]; omega
        rw [hval]; exact hr
      exact Classical.choose_spec (hban_bit ⟨j.val - s, by omega⟩) p (Finset.mem_filter.mpr ⟨hp, hr'⟩)
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x, hxD, hxp⟩
      obtain ⟨j0, hj0⟩ := hPcov x hxD
      let j : Fin t := ⟨j0.val, by omega⟩
      refine ⟨j, ?_⟩
      dsimp only [ban]
      have hlt : j.val < s := j0.isLt
      rw [dite_t hlt]
      have hjEq : (⟨j.val, hlt⟩ : Fin s) = j0 := Fin.ext rfl
      rw [hjEq]
      have hnd : ¬ Disjoint (P j0) (endsOf p) := Finset.not_disjoint_iff.mpr ⟨x, hj0, hxp⟩
      exact Classical.choose_spec (hban_cov j0) p (Finset.mem_filter.mpr ⟨hp, hnd⟩)

lemma main_3034 {m q t : ℕ} (hm : 6 ≤ m) (ht : 1 ≤ t)
    (H : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ (ask : Fin q → Finset (Fin q) → Finset {ij : Fin m × Fin m // ij.1 < ij.2})
        (menu : Finset (Fin q) → Fin t → Fin m → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ X : Finset {ij : Fin m × Fin m // ij.1 < ij.2},
        (∃ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ e ∈ X, ¬ Disjoint (endsOf e) (endsOf p)) →
        ∀ A : Finset (Fin q),
          (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), e ∈ X) →
          ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
            (∀ e ∈ X, ¬ Disjoint (endsOf e) (endsOf p)) ∧
            ∃ j : Fin t, ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu A j z) ∧
              ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ Q : {Q : Finset {ij : Fin m × Fin m // ij.1 < ij.2} // Q ⊆ H}, Q.val.card ≤ q ∧
      ∃ s ≤ t, ∃ D : Finset (Fin m), D.card ≤ 2 * s ∧
      ∃ code : Fin m → Fin (2 ^ (t - s)), ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
        ∃ r : {ij : Fin m × Fin m // ij.1 < ij.2},
          (¬ Disjoint D (endsOf r) ∨ code r.val.1 ≠ code r.val.2) ∧
          ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2}, e ∉ Q.val →
            ¬ Disjoint (endsOf e) (endsOf p) → ¬ Disjoint (endsOf e) (endsOf r) := by
  classical
  constructor
  · rintro ⟨ask, menu, hask, hcov⟩
    let Q : Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      Finset.univ.biUnion (fun i : Fin q => ask i ∅)
    have hQH : Q ⊆ H := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      exact (hask i ∅).1 hi
    have hQcard : Q.card ≤ q := by
      calc Q.card ≤ ∑ i : Fin q, (ask i ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin q, 1 := Finset.sum_le_sum (fun i _ => (hask i ∅).2)
        _ = q := by simp
    let Fgood : Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      Finset.univ.filter (fun r => ∃ j : Fin t,
        ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu ∅ j z) ∧
          ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
            (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf r)))
    obtain ⟨s, hs, D, hDcard, code, hcode⟩ :=
      (main_2980 hm Fgood).mp ⟨menu ∅, fun r hr => (Finset.mem_filter.mp hr).2⟩
    refine ⟨⟨Q, hQH⟩, hQcard, s, hs, D, hDcard, code, fun p => ?_⟩
    let Xp : Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      Finset.univ.filter (fun e => e ∉ Q ∧ ¬ Disjoint (endsOf e) (endsOf p))
    have hcovXp : ∀ e ∈ Xp, ¬ Disjoint (endsOf e) (endsOf p) :=
      fun e he => (Finset.mem_filter.mp he).2.2
    have hA0 : ∀ i : Fin q, i ∈ (∅ : Finset (Fin q)) ↔
        ∃ e ∈ ask i ((∅ : Finset (Fin q)).filter (fun j => j < i)), e ∈ Xp := by
      intro i
      constructor
      · intro hi; exact False.elim (Finset.notMem_empty i hi)
      · rintro ⟨e, he, heXp⟩
        have hfilt : (∅ : Finset (Fin q)).filter (fun j => j < i) = ∅ := by simp
        rw [hfilt] at he
        have heQ : e ∈ Q := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩
        exact False.elim ((Finset.mem_filter.mp heXp).2.1 heQ)
    obtain ⟨r, hcovXr, hrFits⟩ := hcov Xp ⟨p, hcovXp⟩ ∅ hA0
    have hrGood : r ∈ Fgood := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrFits⟩
    refine ⟨r, ?_, fun e heNotQ hnd => hcovXr e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heNotQ, hnd⟩)⟩
    by_cases hD : Disjoint D (endsOf r)
    · exact Or.inr (hcode r hrGood hD)
    · exact Or.inl hD
  · rintro ⟨⟨Q, hQH⟩, hQcard, s, hs, D, hDcard, code, hgood⟩
    let eQ : Fin Q.card ≃ Q := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
    let ask : Fin q → Finset (Fin q) → Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      fun i _ => if hlt : i.val < Q.card then {(eQ ⟨i.val, hlt⟩).val} else ∅
    have hask : ∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1 := by
      intro i _
      dsimp only [ask]
      by_cases hlt : i.val < Q.card
      · rw [dite_t hlt]
        exact ⟨Finset.singleton_subset_iff.mpr (hQH (eQ ⟨i.val, hlt⟩).property), by simp⟩
      · rw [dite_f hlt]
        exact ⟨Finset.empty_subset H, by simp⟩
    let F0 : Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      Finset.univ.filter (fun r => ¬ Disjoint D (endsOf r) ∨ code r.val.1 ≠ code r.val.2)
    have hcode0 : ∀ r ∈ F0, Disjoint D (endsOf r) → code r.val.1 ≠ code r.val.2 := by
      intro r hr hD
      rcases (Finset.mem_filter.mp hr).2 with hnd | hne
      · exact False.elim (hnd hD)
      · exact hne
    obtain ⟨menu0, hmenu0⟩ := (main_2980 hm F0).mpr ⟨s, hs, D, hDcard, code, hcode0⟩
    have hban_idx : ∀ i : Fin q, ∃ b : Fin m → Fin 3,
        ∀ e ∈ ask i ∅, ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
          ¬ Disjoint (endsOf e) (endsOf p) →
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e' : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e'.val.1 = col e'.val.2 ↔ Disjoint (endsOf e') (endsOf p)) := by
      intro i
      by_cases hlt : i.val < Q.card
      · let e0 := (eQ ⟨i.val, hlt⟩).val
        obtain ⟨b, hb⟩ :=
          (main_iff hm (Finset.univ.filter (fun p => ¬ Disjoint (endsOf e0) (endsOf p)))).mpr
            (Or.inr ⟨endsOf e0, Finset.card_le_two, fun p hp => (Finset.mem_filter.mp hp).2⟩)
        refine ⟨b, fun e he p hnd => ?_⟩
        dsimp only [ask] at he
        rw [dite_t hlt] at he
        rw [Finset.mem_singleton.mp he] at hnd
        exact hb p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnd⟩)
      · refine ⟨fun _ => 0, fun e he => ?_⟩
        dsimp only [ask] at he
        rw [dite_f hlt] at he
        exact False.elim (Finset.notMem_empty e he)
    let menu : Finset (Fin q) → Fin t → Fin m → Fin 3 := fun A =>
      if hne : A.Nonempty then fun _ => Classical.choose (hban_idx (Classical.choose hne))
      else menu0
    refine ⟨ask, menu, hask, fun X ⟨p, hcovXp⟩ A hA => ?_⟩
    by_cases hne : A.Nonempty
    · let i0 : Fin q := Classical.choose hne
      have hi0 : i0 ∈ A := Classical.choose_spec hne
      obtain ⟨e, he_ask, heX⟩ := (hA i0).mp hi0
      refine ⟨p, hcovXp, ⟨0, by omega⟩, ?_⟩
      dsimp only [menu]
      rw [dite_t hne]
      exact Classical.choose_spec (hban_idx i0) e he_ask p (hcovXp e heX)
    · have hXdisj : ∀ e ∈ X, e ∉ Q := by
        intro e heX heQ
        let k : Fin Q.card := eQ.symm ⟨e, heQ⟩
        let i : Fin q := ⟨k.val, lt_of_lt_of_le k.isLt hQcard⟩
        have he_ask : e ∈ ask i (A.filter (fun j => j < i)) := by
          dsimp only [ask]
          have hlt : i.val < Q.card := k.isLt
          rw [dite_t hlt]
          have heq : (eQ ⟨i.val, hlt⟩).val = e := by
            have hk : (⟨i.val, hlt⟩ : Fin Q.card) = k := Fin.ext rfl
            rw [hk]
            exact congrArg Subtype.val (eQ.apply_symm_apply ⟨e, heQ⟩)
          rw [heq]
          exact Finset.mem_singleton_self e
        have hiA : i ∈ A := (hA i).mpr ⟨e, he_ask, heX⟩
        exact hne ⟨i, hiA⟩
      obtain ⟨r, hr0, hr_cov⟩ := hgood p
      have hcovXr : ∀ e ∈ X, ¬ Disjoint (endsOf e) (endsOf r) :=
        fun e heX => hr_cov e (hXdisj e heX) (hcovXp e heX)
      have hrF0 : r ∈ F0 := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩
      obtain ⟨j, hj⟩ := hmenu0 r hrF0
      refine ⟨r, hcovXr, j, ?_⟩
      dsimp only [menu]
      rw [dite_f hne]
      exact hj

lemma endsOf_inj {m : ℕ} {p q : {ij : Fin m × Fin m // ij.1 < ij.2}}
    (h : endsOf p = endsOf q) : p = q := by
  have hp1 : p.val.1 ∈ endsOf q := h ▸ Finset.mem_insert_self p.val.1 {p.val.2}
  have hp2 : p.val.2 ∈ endsOf q := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.val.2)
  have h1 : p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 := by simpa [endsOf] using hp1
  have h2 : p.val.2 = q.val.1 ∨ p.val.2 = q.val.2 := by simpa [endsOf] using hp2
  have hplt : p.val.1.val < p.val.2.val := p.property
  have hqlt : q.val.1.val < q.val.2.val := q.property
  apply Subtype.ext
  apply Prod.ext
  · rcases h1 with h1a | h1b
    · exact h1a
    · rcases h2 with h2a | h2b
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.2.val := congrArg Fin.val h2b
        omega
  · rcases h2 with h2a | h2b
    · rcases h1 with h1a | h1b
      · have : p.val.1.val = q.val.1.val := congrArg Fin.val h1a
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
    · exact h2b

def mkPair {m : ℕ} (u v : Fin m) (huv : u ≠ v) : {ij : Fin m × Fin m // ij.1 < ij.2} :=
  if h : u < v then ⟨(u, v), h⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h) huv.symm⟩

lemma endsOf_mkPair {m : ℕ} (u v : Fin m) (huv : u ≠ v) :
    endsOf (mkPair u v huv) = {u, v} := by
  dsimp only [mkPair]
  by_cases h : u < v
  · rw [dite_t h]; rfl
  · rw [dite_f h]; exact Finset.pair_comm v u

lemma card_K (m : ℕ) :
    (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card = m.choose 2 := by
  have h1 : (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card =
      ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => endsOf p) ?_ ?_ ?_
    · intro p _
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.property)⟩
    · intro p _ q _ h
      exact endsOf_inj h
    · intro S hS
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
      exact ⟨mkPair x y hxy, Finset.mem_univ _, endsOf_mkPair x y hxy⟩
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma two_mul_add_two_pow_le_two_pow (s r : ℕ) (hr : 1 ≤ r) :
    2 * s + 2 ^ r ≤ 2 ^ (s + r) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hpow : 2 ≤ 2 ^ (s + r) := by
      have h1 : 1 ≤ s + r := by omega
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (s + r) := Nat.pow_le_pow_right (by omega) h1
    have hstep : 2 ^ (s + 1 + r) = 2 ^ (s + r) + 2 ^ (s + r) := by
      rw [show s + 1 + r = (s + r) + 1 by omega, pow_succ, mul_two]
    omega

lemma two_mul_add_two_pow_le_max (t s : ℕ) (hs : s ≤ t) :
    2 * s + 2 ^ (t - s) ≤ max (2 ^ t) (2 * t + 1) := by
  by_cases hst : s = t
  · subst hst; simp
  · have hr : 1 ≤ t - s := by omega
    have h1 := two_mul_add_two_pow_le_two_pow s (t - s) hr
    rw [show s + (t - s) = t by omega] at h1
    exact le_trans h1 (le_max_left _ _)

def nbrOf {m : ℕ} (T : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) (z : Fin m) : Finset (Fin m) :=
  ((T.filter (fun e => z ∈ endsOf e)).biUnion endsOf).erase z

lemma mem_nbrOf_iff {m : ℕ} (T : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) (z w : Fin m) :
    w ∈ nbrOf T z ↔ ∃ h : z ≠ w, mkPair z w h ∈ T := by
  constructor
  · intro hw
    have hne : w ≠ z := (Finset.mem_erase.mp hw).1
    have hmem := Finset.mem_biUnion.mp (Finset.mem_erase.mp hw).2
    rcases hmem with ⟨e, heF, hwe⟩
    have heT : e ∈ T := (Finset.mem_filter.mp heF).1
    have hze : z ∈ endsOf e := (Finset.mem_filter.mp heF).2
    have hsub : ({z, w} : Finset (Fin m)) ⊆ endsOf e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hze
      · rw [Finset.mem_singleton.mp hx2]; exact hwe
    have heqEnds : ({z, w} : Finset (Fin m)) = endsOf e := by
      have h1 : ({z, w} : Finset (Fin m)).card = 2 := Finset.card_pair hne.symm
      have h2 : (endsOf e).card = 2 := Finset.card_pair (ne_of_lt e.property)
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have heqPair : mkPair z w hne.symm = e := endsOf_inj (by rw [endsOf_mkPair, heqEnds])
    exact ⟨hne.symm, heqPair ▸ heT⟩
  · rintro ⟨hzw, hmem⟩
    refine Finset.mem_erase.mpr ⟨hzw.symm, Finset.mem_biUnion.mpr ⟨mkPair z w hzw, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      rw [endsOf_mkPair]; exact Finset.mem_insert_self z {w}
    · rw [endsOf_mkPair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)

lemma card_nbrOf_eq_card_inc {m : ℕ} (T : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) (z : Fin m) :
    (nbrOf T z).card = (T.filter (fun e => z ∈ endsOf e)).card := by
  refine Finset.card_bij (fun w hw => mkPair z w (Finset.mem_erase.mp hw).1.symm) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hzw, hmem⟩ := (mem_nbrOf_iff T z w).mp hw
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    rw [endsOf_mkPair]; exact Finset.mem_insert_self z {w}
  · intro w1 hw1 w2 hw2 h
    have h1 := endsOf_mkPair z w1 (Finset.mem_erase.mp hw1).1.symm
    have h2 := endsOf_mkPair z w2 (Finset.mem_erase.mp hw2).1.symm
    have hsets : ({z, w1} : Finset (Fin m)) = {z, w2} := by
      rw [← h1, ← h2, h]
    have hw1In : w1 ∈ ({z, w2} : Finset (Fin m)) :=
      hsets ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1)
    rcases Finset.mem_insert.mp hw1In with hz | hEq
    · exact False.elim ((Finset.mem_erase.mp hw1).1 hz)
    · exact Finset.mem_singleton.mp hEq
  · intro e he
    have heT : e ∈ T := (Finset.mem_filter.mp he).1
    have hze : z ∈ endsOf e := (Finset.mem_filter.mp he).2
    have hne12 : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    dsimp only [endsOf] at hze
    rcases Finset.mem_insert.mp hze with h1 | h2
    · refine ⟨e.val.2, ?_, ?_⟩
      · refine (mem_nbrOf_iff T z e.val.2).mpr ⟨h1 ▸ hne12, ?_⟩
        have heq : mkPair z e.val.2 (h1 ▸ hne12) = e := by
          apply endsOf_inj; rw [endsOf_mkPair, h1]; rfl
        rw [heq]; exact heT
      · apply endsOf_inj; rw [endsOf_mkPair, h1]; rfl
    · have h2' : z = e.val.2 := Finset.mem_singleton.mp h2
      refine ⟨e.val.1, ?_, ?_⟩
      · refine (mem_nbrOf_iff T z e.val.1).mpr ⟨h2' ▸ hne12.symm, ?_⟩
        have heq : mkPair z e.val.1 (h2' ▸ hne12.symm) = e := by
          apply endsOf_inj; rw [endsOf_mkPair, h2', Finset.pair_comm]; rfl
        rw [heq]; exact heT
      · apply endsOf_inj; rw [endsOf_mkPair, h2', Finset.pair_comm]; rfl

lemma card_nbrOf_le_pred {m : ℕ} (T : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) (z : Fin m) :
    (nbrOf T z).card ≤ m - 1 := by
  have hsub : nbrOf T z ⊆ (Finset.univ : Finset (Fin m)).erase z :=
    Finset.erase_subset_erase z (Finset.subset_univ _)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin] at hle
  exact hle

lemma handshaking_nbrOf {m : ℕ} (T : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    ∑ z : Fin m, (nbrOf T z).card = 2 * T.card := by
  rw [Finset.sum_congr rfl (fun z _ => card_nbrOf_eq_card_inc T z)]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ e ∈ T, ∑ z : Fin m, (if z ∈ endsOf e then 1 else 0) = 2 := by
    intro e _
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ : Finset (Fin m)).filter (fun z => z ∈ endsOf e) = endsOf e := by
      ext z; simp
    rw [hfilt]
    exact Finset.card_pair (ne_of_lt e.property)
  rw [Finset.sum_congr rfl hinner]
  simp [mul_comm]

lemma card_T_edge_split {m : ℕ} (T : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    (A : Finset (Fin m)) :
    T.card + (T.filter (fun e => Disjoint (endsOf e) A)).card =
      (T.filter (fun e => endsOf e ⊆ A)).card +
      ∑ z ∈ (Finset.univ : Finset (Fin m)) \ A, (nbrOf T z).card := by
  rw [Finset.sum_congr rfl (fun z _ => card_nbrOf_eq_card_inc T z)]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hcard1 : T.card = ∑ _e ∈ T, 1 := by simp
  have hsum : ∑ e ∈ T, (1 + if Disjoint (endsOf e) A then 1 else 0) =
      ∑ e ∈ T, ((if endsOf e ⊆ A then 1 else 0) +
        ∑ z ∈ (Finset.univ : Finset (Fin m)) \ A, if z ∈ endsOf e then 1 else 0) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have hinner : ∑ z ∈ (Finset.univ : Finset (Fin m)) \ A, (if z ∈ endsOf e then 1 else 0) =
        ((endsOf e) \ A).card := by
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp [and_comm]
    rw [hinner]
    have h1 : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    by_cases h1A : e.val.1 ∈ A <;> by_cases h2A : e.val.2 ∈ A
    · have hsub : endsOf e ⊆ A := by
        intro v hv
        dsimp only [endsOf] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact h1A
        · rw [Finset.mem_singleton.mp hv2]; exact h2A
      have hnd : ¬ Disjoint (endsOf e) A :=
        Finset.not_disjoint_iff.mpr ⟨e.val.1, Finset.mem_insert_self _ _, h1A⟩
      have hdiff : endsOf e \ A = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
      simp [hsub, hnd, hdiff]
    · have hnsub : ¬ (endsOf e ⊆ A) := fun h => h2A (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hnd : ¬ Disjoint (endsOf e) A :=
        Finset.not_disjoint_iff.mpr ⟨e.val.1, Finset.mem_insert_self _ _, h1A⟩
      have hdiff : endsOf e \ A = {e.val.2} := by
        ext v
        simp only [Finset.mem_sdiff, endsOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hvA⟩
          · exact False.elim (hvA h1A)
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h2A⟩
      simp [hnsub, hnd, hdiff]
    · have hnsub : ¬ (endsOf e ⊆ A) := fun h => h1A (h (Finset.mem_insert_self _ _))
      have hnd : ¬ Disjoint (endsOf e) A :=
        Finset.not_disjoint_iff.mpr ⟨e.val.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h2A⟩
      have hdiff : endsOf e \ A = {e.val.1} := by
        ext v
        simp only [Finset.mem_sdiff, endsOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hvA⟩
          · rfl
          · exact False.elim (hvA h2A)
        · rintro rfl; exact ⟨Or.inl rfl, h1A⟩
      simp [hnsub, hnd, hdiff]
    · have hnsub : ¬ (endsOf e ⊆ A) := fun h => h1A (h (Finset.mem_insert_self _ _))
      have hd : Disjoint (endsOf e) A := by
        rw [Finset.disjoint_left]
        intro v hv hvA
        dsimp only [endsOf] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact h1A hvA
        · rw [Finset.mem_singleton.mp hv2] at hvA; exact h2A hvA
      have hdiff : endsOf e \ A = endsOf e := Finset.sdiff_eq_self_of_disjoint hd
      have hcard2 : (endsOf e).card = 2 := Finset.card_pair h1
      simp [hnsub, hd, hdiff, hcard2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsum1 : ∑ _e ∈ T, (1 : ℕ) = T.card := by simp
  rw [hsum1] at hsum
  exact hsum

lemma card_in_A_le {m : ℕ} (T : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) (A : Finset (Fin m)) :
    (T.filter (fun e => endsOf e ⊆ A)).card ≤ A.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 A]
  refine Finset.card_le_card_of_injOn endsOf ?_ ?_
  · intro e he
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, Finset.card_pair (ne_of_lt e.property)⟩
  · intro e1 _ e2 _ h
    exact endsOf_inj h

lemma bound_mono (m a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbm : b ≤ m) :
    a.choose 2 + 2 * (m - a) ≤ b.choose 2 + 2 * (m - b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact le_refl _
    · have hab' : a ≤ b := by omega
      have h1 := ih hab' (by omega)
      have hch : (b + 1).choose 2 = b.choose 2 + b := by
        rw [Nat.choose_succ_succ]; simp [add_comm]
      omega

lemma exists_core_of_cover {m t s : ℕ}
    (T : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    (D : Finset (Fin m)) (code : Fin m → Fin (2 ^ (t - s)))
    (hcover : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
      ∃ r : {ij : Fin m × Fin m // ij.1 < ij.2},
        (¬ Disjoint D (endsOf r) ∨ code r.val.1 ≠ code r.val.2) ∧
        ∀ e ∈ T, ¬ Disjoint (endsOf e) (endsOf p) → ¬ Disjoint (endsOf e) (endsOf r)) :
    ∃ A : Finset (Fin m), D ⊆ A ∧ A.card ≤ D.card + 2 ^ (t - s) ∧
      ∀ z ∉ A, (nbrOf T z).card ≤ 2 := by
  classical
  let C : Fin (2 ^ (t - s)) → Finset (Fin m) := fun i =>
    ((Finset.univ : Finset (Fin m)) \ D).filter (fun v => code v = i)
  let pick : Fin (2 ^ (t - s)) → Finset (Fin m) := fun i =>
    if h : (C i).Nonempty then
      {Classical.choose (Finset.exists_max_image (C i) (fun v => (nbrOf T v).card) h)}
    else ∅
  let A : Finset (Fin m) := D ∪ (Finset.univ : Finset (Fin (2 ^ (t - s)))).biUnion pick
  refine ⟨A, Finset.subset_union_left, ?_, ?_⟩
  · have hpickCard : ((Finset.univ : Finset (Fin (2 ^ (t - s)))).biUnion pick).card ≤ 2 ^ (t - s) := by
      calc ((Finset.univ : Finset (Fin (2 ^ (t - s)))).biUnion pick).card
          ≤ ∑ i : Fin (2 ^ (t - s)), (pick i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin (2 ^ (t - s)), 1 := Finset.sum_le_sum (fun i _ => by
            dsimp only [pick]
            by_cases h : (C i).Nonempty
            · rw [dite_t h]; simp
            · rw [dite_f h]; simp)
        _ = 2 ^ (t - s) := by simp
    have hun : A.card ≤ D.card + ((Finset.univ : Finset (Fin (2 ^ (t - s)))).biUnion pick).card :=
      Finset.card_union_le D ((Finset.univ : Finset (Fin (2 ^ (t - s)))).biUnion pick)
    omega
  · intro z hzA
    have hzNotD : z ∉ D := fun h => hzA (Finset.mem_union_left _ h)
    let i := code z
    have hzCi : z ∈ C i := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzNotD⟩, rfl⟩
    have hne : (C i).Nonempty := ⟨z, hzCi⟩
    let a := Classical.choose (Finset.exists_max_image (C i) (fun v => (nbrOf T v).card) hne)
    have haSpec := Classical.choose_spec (Finset.exists_max_image (C i) (fun v => (nbrOf T v).card) hne)
    have haCi : a ∈ C i := haSpec.1
    have hmax : (nbrOf T z).card ≤ (nbrOf T a).card := haSpec.2 z hzCi
    have haA : a ∈ A := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      dsimp only [pick]
      rw [dite_t hne]
      exact Finset.mem_singleton_self a
    have hza : z ≠ a := fun h => hzA (h ▸ haA)
    let p := mkPair z a hza
    have hpEnds : endsOf p = {z, a} := endsOf_mkPair z a hza
    obtain ⟨r, hrGood, hrCov⟩ := hcover p
    have haNotD : a ∉ D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haCi).1).2
    have hcode_a : code a = i := (Finset.mem_filter.mp haCi).2
    have hpBad : Disjoint D (endsOf p) ∧ code p.val.1 = code p.val.2 := by
      constructor
      · rw [hpEnds, Finset.disjoint_right]
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact hzNotD
        · rw [Finset.mem_singleton.mp hv2]; exact haNotD
      · have hp1 : p.val.1 ∈ ({z, a} : Finset (Fin m)) := hpEnds ▸ Finset.mem_insert_self _ _
        have hp2 : p.val.2 ∈ ({z, a} : Finset (Fin m)) :=
          hpEnds ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hc1 : code p.val.1 = i := by
          rcases Finset.mem_insert.mp hp1 with h | h
          · rw [h]
          · rw [Finset.mem_singleton.mp h]; exact hcode_a
        have hc2 : code p.val.2 = i := by
          rcases Finset.mem_insert.mp hp2 with h | h
          · rw [h]
          · rw [Finset.mem_singleton.mp h]; exact hcode_a
        exact hc1.trans hc2.symm
    have hrNeP : r ≠ p := by
      intro heq
      rw [heq] at hrGood
      rcases hrGood with hnd | hneq
      · exact hnd hpBad.1
      · exact hneq hpBad.2
    have hnotBoth : z ∉ endsOf r ∨ a ∉ endsOf r := by
      by_contra hboth
      push Not at hboth
      have hsub : ({z, a} : Finset (Fin m)) ⊆ endsOf r := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact hboth.1
        · rw [Finset.mem_singleton.mp hv2]; exact hboth.2
      have hEq : ({z, a} : Finset (Fin m)) = endsOf r := by
        have h1 : ({z, a} : Finset (Fin m)).card = 2 := Finset.card_pair hza
        have h2 : (endsOf r).card = 2 := Finset.card_pair (ne_of_lt r.property)
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hrNeP (endsOf_inj (hEq.symm.trans hpEnds.symm))
    have hnbrSub : ∀ x ∈ endsOf p, x ∉ endsOf r → nbrOf T x ⊆ endsOf r := by
      intro x hxp hxr w hw
      obtain ⟨hxw, heT⟩ := (mem_nbrOf_iff T x w).mp hw
      have hndP : ¬ Disjoint (endsOf (mkPair x w hxw)) (endsOf p) :=
        Finset.not_disjoint_iff.mpr ⟨x, by rw [endsOf_mkPair]; exact Finset.mem_insert_self x {w}, hxp⟩
      have hndR := hrCov (mkPair x w hxw) heT hndP
      rw [endsOf_mkPair, Finset.not_disjoint_iff] at hndR
      rcases hndR with ⟨v, hvxw, hvr⟩
      rcases Finset.mem_insert.mp hvxw with rfl | hv2
      · exact False.elim (hxr hvr)
      · rw [Finset.mem_singleton.mp hv2] at hvr; exact hvr
    rcases hnotBoth with hzNotR | haNotR
    · have hsub := hnbrSub z (hpEnds ▸ Finset.mem_insert_self z {a}) hzNotR
      calc (nbrOf T z).card ≤ (endsOf r).card := Finset.card_le_card hsub
        _ = 2 := Finset.card_pair (ne_of_lt r.property)
    · have hsub := hnbrSub a (hpEnds ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)) haNotR
      have hale : (nbrOf T a).card ≤ 2 := by
        calc (nbrOf T a).card ≤ (endsOf r).card := Finset.card_le_card hsub
          _ = 2 := Finset.card_pair (ne_of_lt r.property)
      omega

lemma main_3041 {m q t : ℕ} (hm : 6 ≤ m) (ht : 1 ≤ t) :
    let H := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    let c := min m (max (2 ^ t) (2 * t + 1))
    (∃ (ask : Fin q → Finset (Fin q) → Finset {ij : Fin m × Fin m // ij.1 < ij.2})
        (menu : Finset (Fin q) → Fin t → Fin m → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ X : Finset {ij : Fin m × Fin m // ij.1 < ij.2},
        (∃ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ e ∈ X, ¬ Disjoint (endsOf e) (endsOf p)) →
        ∀ A : Finset (Fin q),
          (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), e ∈ X) →
          ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
            (∀ e ∈ X, ¬ Disjoint (endsOf e) (endsOf p)) ∧
            ∃ j : Fin t, ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu A j z) ∧
              ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    m.choose 2 ≤ q + c.choose 2 + 2 * (m - c) := by
  dsimp only
  let H := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
  let c0 := max (2 ^ t) (2 * t + 1)
  let c := min m c0
  have hc3 : 3 ≤ c := by
    have h1 : 3 ≤ 2 * t + 1 := by omega
    have h2 : 3 ≤ c0 := le_trans h1 (le_max_right _ _)
    exact le_min (by omega) h2
  have hcm : c ≤ m := min_le_left _ _
  rw [main_3034 hm ht H]
  constructor
  · rintro ⟨⟨Q, _⟩, hQcard, s, hs, D, hDcard, code, hgood⟩
    let T := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) \ Q
    have hTQ : T.card + Q.card = m.choose 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
      rw [card_K m] at h1
      exact h1
    have hcover : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
        ∃ r : {ij : Fin m × Fin m // ij.1 < ij.2},
          (¬ Disjoint D (endsOf r) ∨ code r.val.1 ≠ code r.val.2) ∧
          ∀ e ∈ T, ¬ Disjoint (endsOf e) (endsOf p) → ¬ Disjoint (endsOf e) (endsOf r) := by
      intro p
      obtain ⟨r, hr1, hr2⟩ := hgood p
      exact ⟨r, hr1, fun e heT hnd => hr2 e (Finset.mem_sdiff.mp heT).2 hnd⟩
    obtain ⟨A, _, hAcard_le, hdeg⟩ := exists_core_of_cover T D code hcover
    have hA_le_c : A.card ≤ c := by
      have h1 : A.card ≤ c0 := by
        have hst := two_mul_add_two_pow_le_max t s hs
        omega
      have h2 : A.card ≤ m := by
        have h3 := Finset.card_le_univ A
        simpa using h3
      exact le_min h2 h1
    have hTle : T.card ≤ c.choose 2 + 2 * (m - c) := by
      by_cases hA2 : 2 ≤ A.card
      · have hsplit := card_T_edge_split T A
        have hin := card_in_A_le T A
        have hout : ∑ z ∈ (Finset.univ : Finset (Fin m)) \ A, (nbrOf T z).card ≤ 2 * (m - A.card) := by
          have h1 : ∑ z ∈ (Finset.univ : Finset (Fin m)) \ A, (nbrOf T z).card ≤
              ∑ _z ∈ (Finset.univ : Finset (Fin m)) \ A, 2 :=
            Finset.sum_le_sum (fun z hz => hdeg z (Finset.mem_sdiff.mp hz).2)
          have hcardDiff : ((Finset.univ : Finset (Fin m)) \ A).card = m - A.card := by
            have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
            have h3 : (Finset.univ : Finset (Fin m)).card = m := by simp
            omega
          simp only [Finset.sum_const, smul_eq_mul, hcardDiff] at h1
          omega
        have hmono := bound_mono m A.card c hA2 hA_le_c hcm
        omega
      · have hhs := handshaking_nbrOf T
        have hsumSplit : ∑ z : Fin m, (nbrOf T z).card =
            ∑ z ∈ A, (nbrOf T z).card + ∑ z ∈ (Finset.univ : Finset (Fin m)) \ A, (nbrOf T z).card := by
          rw [← Finset.sum_union Finset.disjoint_sdiff]
          congr 1
          ext z; simp
        have hsumA : ∑ z ∈ A, (nbrOf T z).card ≤ A.card * (m - 1) := by
          calc ∑ z ∈ A, (nbrOf T z).card ≤ ∑ _z ∈ A, (m - 1) :=
                Finset.sum_le_sum (fun z _ => card_nbrOf_le_pred T z)
            _ = A.card * (m - 1) := by simp
        have hsumOut : ∑ z ∈ (Finset.univ : Finset (Fin m)) \ A, (nbrOf T z).card ≤ 2 * (m - A.card) := by
          have h1 : ∑ z ∈ (Finset.univ : Finset (Fin m)) \ A, (nbrOf T z).card ≤
              ∑ _z ∈ (Finset.univ : Finset (Fin m)) \ A, 2 :=
            Finset.sum_le_sum (fun z hz => hdeg z (Finset.mem_sdiff.mp hz).2)
          have hcardDiff : ((Finset.univ : Finset (Fin m)) \ A).card = m - A.card := by
            have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
            have h3 : (Finset.univ : Finset (Fin m)).card = m := by simp
            omega
          simp only [Finset.sum_const, smul_eq_mul, hcardDiff] at h1
          omega
        have hA1 : A.card ≤ 1 := by omega
        have h3T : 2 * T.card ≤ 2 * ((3 : ℕ).choose 2 + 2 * (m - 3)) := by
          have h3c : (3 : ℕ).choose 2 = 3 := by decide
          have hmulA : A.card * (m - 1) ≤ m - 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA1 with h0 | h1
            · simp [h0]
            · simp [h1]
          omega
        have hmono := bound_mono m 3 c (by omega) hc3 hcm
        omega
    change m.choose 2 ≤ q + c.choose 2 + 2 * (m - c)
    have hQc : Q.card ≤ q := hQcard
    omega
  · intro hineq
    change m.choose 2 ≤ q + c.choose 2 + 2 * (m - c) at hineq
    by_cases hmc0 : m ≤ c0
    · refine ⟨⟨∅, Finset.empty_subset _⟩, by simp, ?_⟩
      by_cases hcmp : 2 ^ t ≤ 2 * t + 1
      · have hmle : m ≤ 2 * t + 1 := by
          have hmax : c0 = 2 * t + 1 := max_eq_right hcmp
          omega
        let D : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => v.val < 2 * t)
        have hDcard : D.card ≤ 2 * t := by
          have hbij : D.card ≤ (Finset.range (2 * t)).card := by
            refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
            · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
            · intro v1 _ v2 _ h; exact Fin.ext h
          simpa using hbij
        refine ⟨t, le_refl t, D, hDcard, fun _ => ⟨0, by simp⟩, fun p => ⟨p, Or.inl ?_, fun _ _ h => h⟩⟩
        rw [Finset.not_disjoint_iff]
        refine ⟨p.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
        have hlt : p.val.1.val < p.val.2.val := p.property
        have h2 : p.val.2.val < m := p.val.2.isLt
        omega
      · have hmle : m ≤ 2 ^ (t - 0) := by
          have hmax : c0 = 2 ^ t := max_eq_left (le_of_not_ge hcmp)
          simp only [Nat.sub_zero]
          omega
        let code : Fin m → Fin (2 ^ (t - 0)) := fun v => ⟨v.val, lt_of_lt_of_le v.isLt hmle⟩
        refine ⟨0, Nat.zero_le t, ∅, by simp, code, fun p => ⟨p, Or.inr ?_, fun _ _ h => h⟩⟩
        intro heq
        exact ne_of_lt p.property (Fin.ext (congrArg (Fin.val : Fin (2 ^ (t - 0)) → ℕ) heq))
    · have hcEq : c = c0 := min_eq_right (le_of_not_ge hmc0)
      have hcm_lt : c < m := by omega
      let A : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => v.val < c)
      have hAcard : A.card = c := by
        have hbij : A.card = (Finset.range c).card := by
          refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
          · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
          · intro v1 _ v2 _ h; exact Fin.ext h
          · intro i hi
            have hic : i < c := Finset.mem_range.mp hi
            exact ⟨⟨i, lt_trans hic hcm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic⟩, rfl⟩
        rw [hbij, Finset.card_range]
      let a0 : Fin m := ⟨c - 1, by omega⟩
      let a1 : Fin m := ⟨0, by omega⟩
      have ha01 : a0 ≠ a1 := by
        intro h
        have hval := congrArg Fin.val h
        dsimp only [a0, a1] at hval
        omega
      have ha0A : a0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [a0]; omega⟩
      have ha1A : a1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [a1]; omega⟩
      let r0 := mkPair a0 a1 ha01
      have hr0Ends : endsOf r0 = {a0, a1} := endsOf_mkPair a0 a1 ha01
      let T : Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
        Finset.univ.filter (fun e => endsOf e ⊆ A ∨
          (e.val.1 ∈ ({a0, a1} : Finset (Fin m)) ∧ e.val.2 ∉ A))
      have hTcard : T.card = c.choose 2 + 2 * (m - c) := by
        let Tin := Finset.univ.filter (fun e : {ij : Fin m × Fin m // ij.1 < ij.2} => endsOf e ⊆ A)
        let Tcr := Finset.univ.filter (fun e : {ij : Fin m × Fin m // ij.1 < ij.2} =>
          e.val.1 ∈ ({a0, a1} : Finset (Fin m)) ∧ e.val.2 ∉ A)
        have hTun : T = Tin ∪ Tcr := by
          ext e; simp [T, Tin, Tcr]
        have hTdisj : Disjoint Tin Tcr := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          have hsub : endsOf e ⊆ A := (Finset.mem_filter.mp he1).2
          have h2not : e.val.2 ∉ A := (Finset.mem_filter.mp he2).2.2
          exact h2not (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hTinCard : Tin.card = c.choose 2 := by
          rw [← hAcard, ← Finset.card_powersetCard 2 A]
          refine Finset.card_bij (fun e _ => endsOf e) ?_ ?_ ?_
          · intro e he
            exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, Finset.card_pair (ne_of_lt e.property)⟩
          · intro e1 _ e2 _ h; exact endsOf_inj h
          · intro S hS
            have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
            refine ⟨mkPair x y hxy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, endsOf_mkPair x y hxy⟩
            rw [endsOf_mkPair]; exact hSA
        have hTcrCard : Tcr.card = 2 * (m - c) := by
          have hbij : Tcr.card = (({a0, a1} : Finset (Fin m)) ×ˢ ((Finset.univ : Finset (Fin m)) \ A)).card := by
            refine Finset.card_bij (fun e _ => (e.val.1, e.val.2)) ?_ ?_ ?_
            · intro e he
              have h := (Finset.mem_filter.mp he).2
              exact Finset.mem_product.mpr ⟨h.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.2⟩⟩
            · intro e1 _ e2 _ h
              exact Subtype.ext h
            · intro uv huv
              rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
              have hvNotA : uv.2 ∉ A := (Finset.mem_sdiff.mp hv).2
              have huA : uv.1 ∈ A := by
                rcases Finset.mem_insert.mp hu with hu1 | hu2
                · rw [hu1]; exact ha0A
                · rw [Finset.mem_singleton.mp hu2]; exact ha1A
              have huLt : uv.1.val < c := (Finset.mem_filter.mp huA).2
              have hvGe : ¬ (uv.2.val < c) := fun h => hvNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hlt : uv.1 < uv.2 := by
                change uv.1.val < uv.2.val; omega
              exact ⟨⟨uv, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hvNotA⟩, rfl⟩
          rw [hbij, Finset.card_product, Finset.card_pair ha01]
          have hdiff : ((Finset.univ : Finset (Fin m)) \ A).card = m - c := by
            have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
            have h2 : (Finset.univ : Finset (Fin m)).card = m := by simp
            omega
          rw [hdiff]
        rw [hTun, Finset.card_union_of_disjoint hTdisj, hTinCard, hTcrCard]
      let Q := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) \ T
      have hQcard : Q.card ≤ q := by
        have h1 : Q.card + T.card = m.choose 2 := by
          have h0 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
          rw [card_K m] at h0
          exact h0
        rw [hTcard] at h1
        omega
      have hhitR0 : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
          (∀ v ∈ endsOf p, v = a0 ∨ v ∉ A) →
          ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2}, e ∉ Q →
            ¬ Disjoint (endsOf e) (endsOf p) → ¬ Disjoint (endsOf e) (endsOf r0) := by
        intro p hp e heNotQ hnd
        have heT : e ∈ T := by
          by_contra h
          exact heNotQ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩)
        rcases Finset.not_disjoint_iff.mp hnd with ⟨v, hve, hvp⟩
        rcases hp v hvp with rfl | hvNotA
        · exact Finset.not_disjoint_iff.mpr ⟨a0, hve, hr0Ends ▸ Finset.mem_insert_self a0 {a1}⟩
        · rcases (Finset.mem_filter.mp heT).2 with hsubA | ⟨h1in, _⟩
          · exact False.elim (hvNotA (hsubA hve))
          · exact Finset.not_disjoint_iff.mpr ⟨e.val.1, Finset.mem_insert_self _ _, hr0Ends ▸ h1in⟩
      refine ⟨⟨Q, Finset.subset_univ Q⟩, hQcard, ?_⟩
      by_cases hcmp : 2 ^ t ≤ 2 * t + 1
      · have hcVal : c = 2 * t + 1 := by
          have hmax : c0 = 2 * t + 1 := max_eq_right hcmp
          omega
        let D : Finset (Fin m) := A.erase a0
        have hDcard : D.card ≤ 2 * t := by
          rw [Finset.card_erase_of_mem ha0A, hAcard]; omega
        refine ⟨t, le_refl t, D, hDcard, fun _ => ⟨0, by simp⟩, fun p => ?_⟩
        by_cases hD : Disjoint D (endsOf p)
        · refine ⟨r0, Or.inl ?_, hhitR0 p ?_⟩
          · refine Finset.not_disjoint_iff.mpr ⟨a1, ?_, hr0Ends ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a1)⟩
            exact Finset.mem_erase.mpr ⟨ha01.symm, ha1A⟩
          · intro v hvp
            by_cases hva0 : v = a0
            · exact Or.inl hva0
            · refine Or.inr (fun hvA => ?_)
              exact Finset.disjoint_right.mp hD hvp (Finset.mem_erase.mpr ⟨hva0, hvA⟩)
        · exact ⟨p, Or.inl hD, fun _ _ h => h⟩
      · have hcVal : c = 2 ^ (t - 0) := by
          have hmax : c0 = 2 ^ t := max_eq_left (le_of_not_ge hcmp)
          simp only [Nat.sub_zero]
          omega
        let code : Fin m → Fin (2 ^ (t - 0)) := fun v =>
          if hv : v.val < c then ⟨v.val, by omega⟩ else ⟨c - 1, by omega⟩
        refine ⟨0, Nat.zero_le t, ∅, by simp, code, fun p => ?_⟩
        by_cases hne : code p.val.1 ≠ code p.val.2
        · exact ⟨p, Or.inr hne, fun _ _ h => h⟩
        · push Not at hne
          refine ⟨r0, Or.inr ?_, hhitR0 p ?_⟩
          · intro heq
            have h1 : a0.val < c := by dsimp only [a0]; omega
            have h2 : a1.val < c := by dsimp only [a1]; omega
            have hcode0 : (code a0).val = c - 1 := by
              dsimp only [code]; rw [dite_t h1]
            have hcode1 : (code a1).val = 0 := by
              dsimp only [code]; rw [dite_t h2]
            have hr0eq : endsOf r0 = {a0, a1} := hr0Ends
            have hmem1 : r0.val.1 ∈ ({a0, a1} : Finset (Fin m)) :=
              hr0eq ▸ Finset.mem_insert_self _ _
            have hmem2 : r0.val.2 ∈ ({a0, a1} : Finset (Fin m)) :=
              hr0eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hval := congrArg Fin.val heq
            rcases Finset.mem_insert.mp hmem1 with h1a | h1b
            · rcases Finset.mem_insert.mp hmem2 with h2a | h2b
              · exact ne_of_lt r0.property (h1a.trans h2a.symm)
              · rw [h1a, Finset.mem_singleton.mp h2b, hcode0, hcode1] at hval; omega
            · have h1b' := Finset.mem_singleton.mp h1b
              rcases Finset.mem_insert.mp hmem2 with h2a | h2b
              · rw [h1b', h2a, hcode0, hcode1] at hval; omega
              · exact ne_of_lt r0.property (h1b'.trans (Finset.mem_singleton.mp h2b).symm)
          · have hcode_t : ∀ v : Fin m, v.val < c → (code v).val = v.val := fun v hv => by
              dsimp only [code]; rw [dite_t hv]
            have hcode_f : ∀ v : Fin m, ¬ v.val < c → (code v).val = c - 1 := fun v hv => by
              dsimp only [code]; rw [dite_f hv]
            have h1ne2 : p.val.1 ≠ p.val.2 := ne_of_lt p.property
            have hval : (code p.val.1).val = (code p.val.2).val := congrArg Fin.val hne
            have hbad : ∀ v : Fin m, (code v).val = c - 1 → v = a0 ∨ v ∉ A := by
              intro v hv
              by_cases hlt : v.val < c
              · rw [hcode_t v hlt] at hv
                exact Or.inl (Fin.ext hv)
              · exact Or.inr (fun hA => hlt (Finset.mem_filter.mp hA).2)
            have hboth : (code p.val.1).val = c - 1 ∧ (code p.val.2).val = c - 1 := by
              by_cases h1 : p.val.1.val < c <;> by_cases h2 : p.val.2.val < c
              · rw [hcode_t p.val.1 h1, hcode_t p.val.2 h2] at hval
                exact False.elim (h1ne2 (Fin.ext hval))
              · rw [hcode_f p.val.2 h2] at hval
                exact ⟨hval, hcode_f p.val.2 h2⟩
              · rw [hcode_f p.val.1 h1] at hval
                exact ⟨hcode_f p.val.1 h1, hval.symm⟩
              · exact ⟨hcode_f p.val.1 h1, hcode_f p.val.2 h2⟩
            intro v hvp
            dsimp only [endsOf] at hvp
            rcases Finset.mem_insert.mp hvp with rfl | hv2
            · exact hbad p.val.1 hboth.1
            · rw [Finset.mem_singleton.mp hv2]; exact hbad p.val.2 hboth.2

end PEqualNP.Outside.L_lib_3041

theorem PEqualNP.Outside.L_lib_3041 : ∀ m q t : ℕ, 6 ≤ m → 1 ≤ t →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let covers := fun (X : Finset K) (p : K) => ∀ e ∈ X, ¬ Disjoint (ends e) (ends p)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  let H := (Finset.univ : Finset K)
    let policy := ∃ (ask : Fin q → Finset (Fin q) → Finset K)
        (menu : Finset (Fin q) → Fin t → V → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ X : Finset K, (∃ p : K, covers X p) → ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)), e ∈ X) →
        ∃ p : K, covers X p ∧ ∃ j : Fin t, fits (menu A j) p
    let c := min m (max (2^t) (2*t+1))
    policy ↔ m.choose 2 ≤ q + c.choose 2 + 2*(m-c) := by
  intro m q t hm ht _ _ _ _ _ _ _ _
  exact PEqualNP.Outside.L_lib_3041.main_3041 hm ht

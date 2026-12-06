import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28269 : (
  let N : List (List ℕ) := [[1, 2, 3, 4, 5, 6, 7, 8], [0, 2, 9, 10, 11, 12, 13], [0, 1, 14, 15, 16, 17, 18], [1, 2, 4, 5, 6, 7, 8], [1, 2, 5, 6, 7, 8], [1, 2, 6, 7, 8], [1, 2, 7, 8], [1, 2, 8], [1, 2], [0, 2, 10, 11, 12, 13], [0, 2, 11, 12, 13], [0, 2, 12, 13], [0, 2, 13], [0, 2], [0, 1, 15, 16, 17, 18], [0, 1, 16, 17, 18], [0, 1, 17, 18], [0, 1, 18], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩

  have hNbound : ∀ u : Fin 19, ∀ v : ℕ, v ∈ N.getD (u : ℕ) [] → v < 19 := by decide

  have hr01 : ∀ u v : Fin 19, (v : ℕ) ∈ N.getD (u : ℕ) [] →
      (u : ℕ) ≠ 0 → (u : ℕ) ≠ 1 → (v : ℕ) ≠ 0 → (v : ℕ) ≠ 1 →
      (![0, 0, 11, 0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16] : Fin 19 → ℕ) u <
      (![0, 0, 11, 0, 2, 4, 6, 8, 10, 1, 3, 5, 7, 9, 12, 13, 14, 15, 16] : Fin 19 → ℕ) v := by decide
  have hr02 : ∀ u v : Fin 19, (v : ℕ) ∈ N.getD (u : ℕ) [] →
      (u : ℕ) ≠ 0 → (u : ℕ) ≠ 2 → (v : ℕ) ≠ 0 → (v : ℕ) ≠ 2 →
      (![0, 11, 0, 0, 2, 4, 6, 8, 10, 12, 13, 14, 15, 16, 1, 3, 5, 7, 9] : Fin 19 → ℕ) u <
      (![0, 11, 0, 0, 2, 4, 6, 8, 10, 12, 13, 14, 15, 16, 1, 3, 5, 7, 9] : Fin 19 → ℕ) v := by decide
  have hr12 : ∀ u v : Fin 19, (v : ℕ) ∈ N.getD (u : ℕ) [] →
      (u : ℕ) ≠ 1 → (u : ℕ) ≠ 2 → (v : ℕ) ≠ 1 → (v : ℕ) ≠ 2 →
      (![10, 0, 0, 11, 12, 13, 14, 15, 16, 0, 2, 4, 6, 8, 1, 3, 5, 7, 9] : Fin 19 → ℕ) u <
      (![10, 0, 0, 11, 12, 13, 14, 15, 16, 0, 2, 4, 6, 8, 1, 3, 5, 7, 9] : Fin 19 → ℕ) v := by decide

  have key : ∀ w : ℕ → ℕ, w 0 < 19 → (∀ i, w (i + 1) ∈ N.getD (w i) []) →
      ∃ x y : ℕ, x ∈ ({0, 1, 2} : Finset ℕ) ∧ y ∈ ({0, 1, 2} : Finset ℕ) ∧ x ≠ y ∧
        (∃ k, w k = x) ∧ (∃ k, w k = y) := by
    intro w hw0 hstepw
    have hwb : ∀ i, w i < 19 := by
      intro i
      induction i with
      | zero => exact hw0
      | succ i ih => exact hNbound ⟨w i, ih⟩ _ (hstepw i)

    obtain ⟨i, hi, j, hj, hij, hwij⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range 20) (t := Finset.range 19)
        (by decide) (by intro a ha; exact Finset.mem_range.mpr (hwb a))

    have core : ∀ i j : ℕ, i < j → w i = w j →
        ∃ x y : ℕ, x ∈ ({0, 1, 2} : Finset ℕ) ∧ y ∈ ({0, 1, 2} : Finset ℕ) ∧ x ≠ y ∧
          (∃ k, w k = x) ∧ (∃ k, w k = y) := by
      intro i j hij hwij
      have hmem : ∀ v : ℕ, v ∈ (Finset.Ico i (j + 1)).image w ↔
          ∃ k, i ≤ k ∧ k ≤ j ∧ w k = v := by
        intro v
        rw [Finset.mem_image]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rw [Finset.mem_Ico] at hk
          exact ⟨k, hk.1, Nat.le_of_lt_succ hk.2, rfl⟩
        · rintro ⟨k, hik, hkj, rfl⟩
          exact ⟨k, by rw [Finset.mem_Ico]; exact ⟨hik, Nat.lt_succ_of_le hkj⟩, rfl⟩

      have chain_contra : ∀ (r : Fin 19 → ℕ) (a b : ℕ),
          (∀ u v : Fin 19, (v : ℕ) ∈ N.getD (u : ℕ) [] → (u : ℕ) ≠ a → (u : ℕ) ≠ b →
            (v : ℕ) ≠ a → (v : ℕ) ≠ b → r u < r v) →
          (∀ k, i ≤ k → k ≤ j → w k ≠ a ∧ w k ≠ b) → False := by
        intro r a b hr havoid
        have step : ∀ k, i ≤ k → k + 1 ≤ j →
            r ⟨w k, hwb k⟩ < r ⟨w (k + 1), hwb (k + 1)⟩ := by
          intro k hk1 hk2
          apply hr
          · exact hstepw k
          · exact (havoid k hk1 (Nat.le_trans (Nat.le_succ k) hk2)).1
          · exact (havoid k hk1 (Nat.le_trans (Nat.le_succ k) hk2)).2
          · exact (havoid (k + 1) (Nat.le_trans hk1 (Nat.le_succ k)) hk2).1
          · exact (havoid (k + 1) (Nat.le_trans hk1 (Nat.le_succ k)) hk2).2
        have chain : ∀ d, i + d ≤ j →
            r ⟨w i, hwb i⟩ < r ⟨w (i + d), hwb (i + d)⟩ ∨ d = 0 := by
          intro d
          induction d with
          | zero => intro _; right; rfl
          | succ d ih =>
            intro hd
            rcases ih (Nat.le_trans (Nat.le_succ (i + d)) hd) with hlt | h0
            · left
              exact Nat.lt_trans hlt (step (i + d) (Nat.le_add_right i d) hd)
            · subst h0
              left
              exact step i (le_refl i) hd
        have hfin := chain (j - i) (Nat.add_sub_cancel' (Nat.le_of_lt hij)).le
        have hji : 1 ≤ j - i := Nat.sub_pos_of_lt hij
        rcases hfin with hlt | h0
        · have e : i + (j - i) = j := Nat.add_sub_cancel' (Nat.le_of_lt hij)
          rw [e] at hlt
          have heq : (⟨w i, hwb i⟩ : Fin 19) = ⟨w j, hwb j⟩ := Fin.ext hwij
          rw [heq] at hlt
          exact Nat.lt_irrefl _ hlt
        · rw [h0] at hji
          exact Nat.not_succ_le_zero 0 hji
      by_cases h0 : (0 : ℕ) ∈ (Finset.Ico i (j + 1)).image w <;>
        by_cases h1 : (1 : ℕ) ∈ (Finset.Ico i (j + 1)).image w <;>
        by_cases h2 : (2 : ℕ) ∈ (Finset.Ico i (j + 1)).image w
      · obtain ⟨k0, -, -, hk0⟩ := (hmem 0).mp h0
        obtain ⟨k1, -, -, hk1⟩ := (hmem 1).mp h1
        exact ⟨0, 1, by decide, by decide, by decide, ⟨k0, hk0⟩, ⟨k1, hk1⟩⟩
      · obtain ⟨k0, -, -, hk0⟩ := (hmem 0).mp h0
        obtain ⟨k1, -, -, hk1⟩ := (hmem 1).mp h1
        exact ⟨0, 1, by decide, by decide, by decide, ⟨k0, hk0⟩, ⟨k1, hk1⟩⟩
      · obtain ⟨k0, -, -, hk0⟩ := (hmem 0).mp h0
        obtain ⟨k2, -, -, hk2⟩ := (hmem 2).mp h2
        exact ⟨0, 2, by decide, by decide, by decide, ⟨k0, hk0⟩, ⟨k2, hk2⟩⟩
      · exfalso
        exact chain_contra _ 1 2 hr12 (fun k hik hkj =>
          ⟨fun hwk => h1 ((hmem 1).mpr ⟨k, hik, hkj, hwk⟩),
           fun hwk => h2 ((hmem 2).mpr ⟨k, hik, hkj, hwk⟩)⟩)
      · obtain ⟨k1, -, -, hk1⟩ := (hmem 1).mp h1
        obtain ⟨k2, -, -, hk2⟩ := (hmem 2).mp h2
        exact ⟨1, 2, by decide, by decide, by decide, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
      · exfalso
        exact chain_contra _ 0 2 hr02 (fun k hik hkj =>
          ⟨fun hwk => h0 ((hmem 0).mpr ⟨k, hik, hkj, hwk⟩),
           fun hwk => h2 ((hmem 2).mpr ⟨k, hik, hkj, hwk⟩)⟩)
      · exfalso
        exact chain_contra _ 0 1 hr01 (fun k hik hkj =>
          ⟨fun hwk => h0 ((hmem 0).mpr ⟨k, hik, hkj, hwk⟩),
           fun hwk => h1 ((hmem 1).mpr ⟨k, hik, hkj, hwk⟩)⟩)
      · exfalso
        exact chain_contra _ 0 1 hr01 (fun k hik hkj =>
          ⟨fun hwk => h0 ((hmem 0).mpr ⟨k, hik, hkj, hwk⟩),
           fun hwk => h1 ((hmem 1).mpr ⟨k, hik, hkj, hwk⟩)⟩)
    rcases Nat.lt_or_ge i j with hlt | hge
    · exact core i j hlt hwij
    · exact core j i (Nat.lt_of_le_of_ne hge (Ne.symm hij)) hwij.symm

  obtain ⟨x1, y1, hx1, hy1, hne1, ⟨k1, hk1⟩, ⟨l1, hl1⟩⟩ :=
    key p (by rw [hp0]; decide) (fun i => (hstep i).1)
  obtain ⟨x2, y2, hx2, hy2, hne2, ⟨k2, hk2⟩, ⟨l2, hl2⟩⟩ :=
    key q (by rw [hq0]; decide) (fun i => (hstep i).2)
  have hAcard : ({x1, y1} : Finset ℕ).card = 2 := by
    have h : x1 ∉ ({y1} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; exact hne1
    rw [Finset.card_insert_of_notMem h, Finset.card_singleton]
  have hBcard : ({x2, y2} : Finset ℕ).card = 2 := by
    have h : x2 ∉ ({y2} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; exact hne2
    rw [Finset.card_insert_of_notMem h, Finset.card_singleton]
  have hAsub : ({x1, y1} : Finset ℕ) ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hx1
    · exact hy1
  have hBsub : ({x2, y2} : Finset ℕ) ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hx2
    · exact hy2
  have hdisjAB : Disjoint ({x1, y1} : Finset ℕ) ({x2, y2} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvA hvB
    rcases hvA with h | h <;> rcases hvB with h' | h'
    · exact hdisj k1 k2 (hk1.trans h.symm |>.trans h' |>.trans hk2.symm)
    · exact hdisj k1 l2 (hk1.trans h.symm |>.trans h' |>.trans hl2.symm)
    · exact hdisj l1 k2 (hl1.trans h.symm |>.trans h' |>.trans hk2.symm)
    · exact hdisj l1 l2 (hl1.trans h.symm |>.trans h' |>.trans hl2.symm)
  have hunion : (({x1, y1} : Finset ℕ) ∪ {x2, y2}).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisjAB, hAcard, hBcard]
  have hle : (({x1, y1} : Finset ℕ) ∪ {x2, y2}).card ≤ ({0, 1, 2} : Finset ℕ).card := by
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact hAsub hv
    · exact hBsub hv
  have h3 : (({0, 1, 2} : Finset ℕ)).card = 3 := by decide
  rw [hunion, h3] at hle
  exact Nat.not_succ_le_self 3 hle

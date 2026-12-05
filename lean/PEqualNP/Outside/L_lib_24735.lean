import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24735 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ u v w, u ≠ w → adj u v = true → adj v w = true → adj u w = true) →
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ∀ v, (Finset.univ.filter fun y : Fin n => adj v y = true).card ≤ 2) := by
  intro n adj hsym hirr htr
  constructor
  · rintro ⟨c, hc⟩ v
    have hvN : v ∉ (Finset.univ.filter fun y : Fin n => adj v y = true) := by
      simp [hirr]
    have hinj : Set.InjOn c ↑(insert v (Finset.univ.filter fun y : Fin n => adj v y = true)) := by
      intro a ha b hb hab
      by_contra hne
      have hadj : adj a b = true := by
        simp only [Finset.coe_insert, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_insert_iff, Set.mem_setOf_eq] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hne
        · subst ha; exact hb
        · subst hb; rw [hsym]; exact ha
        · exact htr a v b hne (by rw [hsym]; exact ha) hb
      exact hc a b hadj hab
    have hmaps : Set.MapsTo c ↑(insert v (Finset.univ.filter fun y : Fin n => adj v y = true))
        ↑(Finset.univ : Finset (Fin 3)) := by
      intro a _
      simp
    have hcard := Finset.card_le_card_of_injOn c hmaps hinj
    rw [Finset.card_insert_of_notMem hvN, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · intro hdeg
    obtain ⟨L, hL⟩ : ∃ L : Fin n → Finset (Fin n),
        ∀ u, L u = Finset.univ.filter fun y => adj u y = true ∧ y < u := ⟨_, fun _ => rfl⟩
    have hL3 : ∀ u, (L u).card < 3 := by
      intro u
      have hsub : L u ⊆ Finset.univ.filter fun y : Fin n => adj u y = true := by
        intro y hy
        rw [hL] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy.1
      have h1 := Finset.card_le_card hsub
      have h2 := hdeg u
      omega
    have hmono : ∀ u v, adj u v = true → u < v → (L u).card < (L v).card := by
      intro u v huv hlt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u, ?_, ?_⟩
        · rw [hL]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [hsym]; exact huv, hlt⟩
        · rw [hL]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h => lt_irrefl u h.2
      · intro y hy
        rw [hL] at hy ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨htr v u y (lt_trans hy.2 hlt).ne' (by rw [hsym]; exact huv) hy.1, lt_trans hy.2 hlt⟩
    refine ⟨fun u => ⟨(L u).card, hL3 u⟩, ?_⟩
    intro u v huv heq
    have hne : u ≠ v := by
      rintro rfl
      simp [hirr] at huv
    have hval : (L u).card = (L v).card := congrArg Fin.val heq
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono u v huv h
      omega
    · have := hmono v u (by rw [hsym]; exact huv) h
      omega

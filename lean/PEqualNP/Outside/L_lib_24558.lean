import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24558 : (
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u : Fin n => adj v u = true)).card ≤ d) →
    ∃ c : Fin n → Fin (d + 1), ∀ u v, adj u v = true → c u ≠ c v
  ) := by
  intro n d adj hsym hloop hdeg
  have key : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      ∃ c : Fin n → Fin (d + 1), ∀ u ∈ S, ∀ v ∈ S, adj u v = true → c u ≠ c v := by
    intro k
    induction k with
    | zero =>
      intro S hS
      refine ⟨fun _ => 0, ?_⟩
      intro u hu
      simp [Finset.card_eq_zero.mp hS] at hu
    | succ k ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvS, hv⟩ := hdeg S hne
      obtain ⟨c, hc⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hvS]; omega)
      have hcard : ((S.filter (fun u => adj v u = true)).image c).card
          < (Finset.univ : Finset (Fin (d + 1))).card := by
        calc ((S.filter (fun u => adj v u = true)).image c).card
            ≤ (S.filter (fun u => adj v u = true)).card := Finset.card_image_le
          _ ≤ d := hv
          _ < d + 1 := Nat.lt_succ_self d
          _ = _ := by simp
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update c v col, ?_⟩
      intro a ha b hb hab
      by_cases hav : a = v
      · subst hav
        have hba : b ≠ a := by
          rintro rfl
          simp [hloop] at hab
        rw [Function.update_self, Function.update_of_ne hba]
        intro h
        apply hcol
        rw [h]
        exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hb, hab⟩)
      · by_cases hbv : b = v
        · subst hbv
          rw [Function.update_self, Function.update_of_ne hav]
          intro h
          apply hcol
          rw [← h]
          have hba : adj b a = true := by rw [hsym]; exact hab
          exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨ha, hba⟩)
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hc a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  obtain ⟨c, hc⟩ := key _ Finset.univ rfl
  exact ⟨c, fun u v h => hc u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩

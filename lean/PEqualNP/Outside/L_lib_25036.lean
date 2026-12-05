import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25036

theorem aux :
    ∀ (n k d : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin k)),
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
      (∀ S : Finset (Fin n), S.Nonempty →
        ∃ v ∈ S, (S.filter (fun u : Fin n => adj v u = true)).card ≤ d) →
      (∀ v, d < (L v).card) →
      ∀ m : ℕ, ∀ S : Finset (Fin n), S.card ≤ m →
        ∃ c : Fin n → Fin k, (∀ v ∈ S, c v ∈ L v) ∧
          ∀ u ∈ S, ∀ v ∈ S, adj u v = true → c u ≠ c v := by
  intro n k d adj L hsymm hloop hdeg hlist m
  induction m with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    by_cases hk : 0 < k
    · exact ⟨fun _ => ⟨0, hk⟩, by simp [hSe], by simp [hSe]⟩
    · have hk0 : k = 0 := by omega
      subst hk0
      by_cases hn : 0 < n
      · exfalso
        have hc := hlist ⟨0, hn⟩
        have h0 : (Finset.univ : Finset (Fin 0)).card = 0 := by
          rw [Finset.card_univ, Fintype.card_fin]
        have h1 : (L ⟨0, hn⟩).card ≤ (Finset.univ : Finset (Fin 0)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [h0] at h1
        omega
      · have hn0 : n = 0 := by omega
        subst hn0
        exact ⟨fun i => Fin.elim0 i, fun v _ => Fin.elim0 v,
          fun u _ v _ _ => Fin.elim0 u⟩
  | succ m ih =>
    intro S hS
    by_cases hSe : S = ∅
    · refine ih S ?_
      rw [hSe, Finset.card_empty]
      exact Nat.zero_le m
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      obtain ⟨v, hvS, hvdeg⟩ := hdeg S hne
      have hvcard : (S.erase v).card ≤ m := by
        rw [Finset.card_erase_of_mem hvS]
        omega
      obtain ⟨c0, hc0mem, hc0prop⟩ := ih (S.erase v) hvcard
      set N := S.filter (fun u : Fin n => adj v u = true) with hNdef
      have hNcard : N.card ≤ d := hvdeg
      set B := N.image c0 with hBdef
      have hBcard : B.card ≤ d := by
        rw [hBdef]
        exact Finset.card_image_le.trans hNcard
      have havoid : ∃ color ∈ L v, ∀ u ∈ N, c0 u ≠ color := by
        by_contra hcon
        push_neg at hcon
        have hsub : L v ⊆ B := by
          intro c hc
          obtain ⟨u, hu, hu'⟩ := hcon c hc
          rw [hBdef]
          exact Finset.mem_image.mpr ⟨u, hu, hu'⟩
        have hle := Finset.card_le_card hsub
        have hlv := hlist v
        omega
      obtain ⟨color, hcl, hb⟩ := havoid
      let c : Fin n → Fin k := fun w => if h : w = v then color else c0 w
      have hcv : c v = color := dif_pos (rfl : v = v)
      have hcx : ∀ x : Fin n, x ≠ v → c x = c0 x := fun x hx => dif_neg hx
      refine ⟨c, ?_, ?_⟩
      · intro w hw
        by_cases hwv : w = v
        · subst hwv
          rw [hcv]
          exact hcl
        · rw [hcx w hwv]
          exact hc0mem w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
      · intro u hu w hw hadj
        have huw : u ≠ w := by
          intro h
          rw [h] at hadj
          rw [hloop w] at hadj
          exact absurd hadj (by decide)
        by_cases huv : u = v
        · have hwv : w ≠ v := fun hh => huw (huv.trans hh.symm)
          have hadj' : adj v w = true := by rw [← huv]; exact hadj
          have hwN : w ∈ N := Finset.mem_filter.mpr ⟨hw, hadj'⟩
          have h1 : c u = color := by rw [huv]; exact hcv
          have h2 : c w = c0 w := hcx w hwv
          rw [h1, h2]
          exact Ne.symm (hb w hwN)
        · by_cases hwv : w = v
          · have hadj' : adj u v = true := by rw [← hwv]; exact hadj
            have hvu : adj v u = true := by rw [← hsymm u v]; exact hadj'
            have huN : u ∈ N := Finset.mem_filter.mpr ⟨hu, hvu⟩
            have h1 : c u = c0 u := hcx u huv
            have h3 : c w = color := by rw [hwv]; exact hcv
            rw [h1, h3]
            exact hb u huN
          · have h1 : c u = c0 u := hcx u huv
            have h2 : c w = c0 w := hcx w hwv
            rw [h1, h2]
            exact hc0prop u (Finset.mem_erase.mpr ⟨huv, hu⟩) w
              (Finset.mem_erase.mpr ⟨hwv, hw⟩) hadj

end PEqualNP.Outside.L_lib_25036

theorem PEqualNP.Outside.L_lib_25036 : (
  ∀ (n k d : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin k)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u : Fin n => adj v u = true)).card ≤ d) →
    (∀ v, d < (L v).card) →
    ∃ c : Fin n → Fin k, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v
  ) := by
  intro n k d adj L hsymm hloop hdeg hlist
  obtain ⟨c, hcmem, hcprop⟩ :=
    PEqualNP.Outside.L_lib_25036.aux n k d adj L hsymm hloop hdeg hlist n
      Finset.univ (by rw [Finset.card_univ, Fintype.card_fin])
  exact ⟨c, fun v => hcmem v (Finset.mem_univ v),
    fun u v hadj => hcprop u (Finset.mem_univ u) v (Finset.mem_univ v) hadj⟩
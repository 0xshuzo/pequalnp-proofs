import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24462 : (
  ∀ (n q : ℕ), 0 < q → ∀ (adj : Fin n → Fin n → Bool),
      (∀ v, n ≤ q * (Finset.univ.filter fun u => u = v ∨ adj u v = true).card) →
      ∃ D : Finset (Fin n), (∀ v, v ∉ D → ∃ u ∈ D, adj u v = true) ∧
        D.card ≤ q * (Nat.log 2 n + 1)
  ) := by
  intro n q hq adj hdom

  have key : ∀ U : Finset (Fin n), U.Nonempty →
      ∃ u, U.card ≤ q * (U.filter (fun v => u = v ∨ adj u v = true)).card := by
    intro U hU
    by_contra hcon
    have hlt : ∀ u, q * (U.filter (fun v => u = v ∨ adj u v = true)).card < U.card := by
      intro u
      have := not_exists.mp hcon u
      omega
    have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨hU.choose, Finset.mem_univ _⟩
    have h1 : ∑ u : Fin n, q * (U.filter (fun v => u = v ∨ adj u v = true)).card < ∑ _u : Fin n, U.card :=
      Finset.sum_lt_sum_of_nonempty hn (fun u _ => hlt u)
    have h2 : ∑ u : Fin n, (U.filter (fun v => u = v ∨ adj u v = true)).card =
        ∑ v ∈ U, (Finset.univ.filter (fun u => u = v ∨ adj u v = true)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have h3 : ∑ _v ∈ U, n ≤ ∑ v ∈ U, q * (Finset.univ.filter (fun u => u = v ∨ adj u v = true)).card :=
      Finset.sum_le_sum (fun v _ => hdom v)
    rw [← Finset.mul_sum] at h1 h3
    rw [h2] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h3
    have h4 : U.card * n = n * U.card := Nat.mul_comm _ _
    omega

  have block : ∀ U : Finset (Fin n), ∃ B : Finset (Fin n), B.card ≤ q ∧
      2 * (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card ≤ U.card := by
    intro U
    have inner : ∀ j : ℕ, ∃ B : Finset (Fin n), B.card ≤ j ∧
        (2 * (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card ≤ U.card ∨
         j * U.card ≤ 2 * q * (U.card - (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card)) := by
      intro j
      induction j with
      | zero => exact ⟨∅, by simp, Or.inr (by simp)⟩
      | succ j ih =>
        obtain ⟨B, hB, hcase⟩ := ih
        by_cases hhalf : 2 * (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card ≤ U.card
        · exact ⟨B, by omega, Or.inl hhalf⟩
        · have hRne : (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            rw [h] at hhalf
            simp at hhalf
          obtain ⟨u, hu⟩ := key _ hRne
          refine ⟨insert u B, ?_, Or.inr ?_⟩
          · calc (insert u B).card ≤ B.card + 1 := Finset.card_insert_le _ _
              _ ≤ j + 1 := by omega
          · have hsplit : U.filter (fun v => ¬ (v ∈ insert u B ∨ ∃ w ∈ insert u B, adj w v = true)) =
                (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).filter
                  (fun v => ¬ (u = v ∨ adj u v = true)) := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hv, hnot⟩
                refine ⟨⟨hv, ?_⟩, ?_⟩
                · intro h
                  apply hnot
                  rcases h with h | ⟨w, hw, hadj⟩
                  · exact Or.inl (Or.inr h)
                  · exact Or.inr ⟨w, Or.inr hw, hadj⟩
                · intro h
                  apply hnot
                  rcases h with h | h
                  · exact Or.inl (Or.inl h.symm)
                  · exact Or.inr ⟨u, Or.inl rfl, h⟩
              · rintro ⟨⟨hv, hnotB⟩, hnotu⟩
                refine ⟨hv, ?_⟩
                rintro ((h | h) | ⟨w, hw | hw, hadj⟩)
                · exact hnotu (Or.inl h.symm)
                · exact hnotB (Or.inl h)
                · subst hw
                  exact hnotu (Or.inr hadj)
                · exact hnotB (Or.inr ⟨w, hw, hadj⟩)
            rw [hsplit]
            have hcard := Finset.card_filter_add_card_filter_not
              (s := U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true)))
              (fun v => u = v ∨ adj u v = true)
            have hRle : (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card ≤ U.card :=
              Finset.card_filter_le _ _
            rcases hcase with h | h
            · exact absurd h hhalf
            · generalize (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card = r at *
              generalize ((U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).filter
                (fun v => u = v ∨ adj u v = true)).card = c at *
              generalize ((U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).filter
                (fun v => ¬ (u = v ∨ adj u v = true))).card = r' at *
              generalize U.card = m at *
              have e1 : m - r' = (m - r) + c := by omega
              rw [e1, mul_add]
              have hm : m ≤ 2 * q * c := by
                have : 2 * r ≤ 2 * (q * c) := by omega
                have e2 : 2 * (q * c) = 2 * q * c := by ring
                omega
              have e3 : (j + 1) * m = j * m + m := by ring
              rw [e3]
              omega
    obtain ⟨B, hB, hcase⟩ := inner q
    refine ⟨B, hB, ?_⟩
    have hrle : (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card ≤ U.card :=
      Finset.card_filter_le _ _
    rcases hcase with h | h
    · exact h
    · generalize (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card = r at *
      have e : 2 * q * (U.card - r) = q * (2 * (U.card - r)) := by ring
      rw [e] at h
      have h' := Nat.le_of_mul_le_mul_left h hq
      omega

  have iter : ∀ k : ℕ, ∀ U : Finset (Fin n), U.card < 2 ^ k →
      ∃ D : Finset (Fin n), D.card ≤ q * k ∧ ∀ v ∈ U, v ∈ D ∨ ∃ u ∈ D, adj u v = true := by
    intro k
    induction k with
    | zero =>
      intro U hU
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (by simpa using hU)
      refine ⟨∅, by simp, ?_⟩
      intro v hv
      rw [hU0] at hv
      simp at hv
    | succ k ih =>
      intro U hU
      obtain ⟨B, hB, hhalf⟩ := block U
      have hRk : (U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true))).card < 2 ^ k := by
        rw [pow_succ] at hU
        omega
      obtain ⟨D', hD', hdom'⟩ := ih _ hRk
      refine ⟨B ∪ D', ?_, ?_⟩
      · calc (B ∪ D').card ≤ B.card + D'.card := Finset.card_union_le _ _
          _ ≤ q + q * k := by omega
          _ = q * (k + 1) := by ring
      · intro v hv
        by_cases hvB : v ∈ B ∨ ∃ u ∈ B, adj u v = true
        · rcases hvB with h | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_union_left _ h)
          · exact Or.inr ⟨u, Finset.mem_union_left _ hu, hadj⟩
        · have hvR : v ∈ U.filter (fun v => ¬ (v ∈ B ∨ ∃ u ∈ B, adj u v = true)) :=
            Finset.mem_filter.mpr ⟨hv, hvB⟩
          rcases hdom' v hvR with h | ⟨u, hu, hadj⟩
          · exact Or.inl (Finset.mem_union_right _ h)
          · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hadj⟩
  obtain ⟨D, hD, hdomD⟩ := iter (Nat.log 2 n + 1) Finset.univ
    (by simpa using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
  refine ⟨D, ?_, hD⟩
  intro v hvD
  rcases hdomD v (Finset.mem_univ v) with h | h
  · exact absurd h hvD
  · exact h

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24474 :
  ∀ {α : Type} [DecidableEq α] (W A : Finset α) (s : ℕ), A ⊆ W → s ≤ W.card →
    ((((W.powersetCard s).filter (fun Y => A ⊆ Y)).card : ℚ)) ≤
      (W.card.choose s : ℚ) * ((s : ℚ) / W.card) ^ A.card := by
  intro α _ W A s hAW hsW
  have hdesc : ∀ (a b : ℕ), a ≤ b → ∀ d : ℕ, a.descFactorial d * b ^ d ≤ a ^ d * b.descFactorial d := by
    intro a b hab d
    induction d with
    | zero => simp
    | succ d ih =>
      have hk : (a - d) * b ≤ a * (b - d) := by
        by_cases hda : d ≤ a
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hda
          obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hab
          subst hw
          have e1 : d + t - d = t := by omega
          have e2 : d + t + w - d = t + w := by omega
          rw [e1, e2]
          nlinarith [Nat.zero_le (d * w)]
        · have : a - d = 0 := by omega
          rw [this]
          simp
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc (a - d) * a.descFactorial d * (b ^ d * b) = ((a - d) * b) * (a.descFactorial d * b ^ d) := by ring
        _ ≤ (a * (b - d)) * (a ^ d * b.descFactorial d) := Nat.mul_le_mul hk ih
        _ = a ^ d * a * ((b - d) * b.descFactorial d) := by ring
  have hratio : ∀ (a b d : ℕ), a ≤ b → a.choose d * b ^ d ≤ a ^ d * b.choose d := by
    intro a b d hab
    have h := hdesc a b hab d
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
    have hf : 0 < d.factorial := Nat.factorial_pos d
    have h' : d.factorial * (a.choose d * b ^ d) ≤ d.factorial * (a ^ d * b.choose d) := by
      calc d.factorial * (a.choose d * b ^ d) = d.factorial * a.choose d * b ^ d := by ring
        _ ≤ a ^ d * (d.factorial * b.choose d) := h
        _ = d.factorial * (a ^ d * b.choose d) := by ring
    exact Nat.le_of_mul_le_mul_left h' hf
  have hnn : (0 : ℚ) ≤ (W.card.choose s : ℚ) * ((s : ℚ) / W.card) ^ A.card := by positivity
  by_cases hds : A.card ≤ s
  · have hcount : ((W.powersetCard s).filter (fun Y => A ⊆ Y)).card = (W.card - A.card).choose (s - A.card) := by
      have hcard : ((W \ A).powersetCard (s - A.card)).card = (W.card - A.card).choose (s - A.card) := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hAW]
      rw [← hcard]
      refine Finset.card_nbij' (fun Y => Y \ A) (fun Z => Z ∪ A) ?_ ?_ ?_ ?_
      · intro Y hY
        simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hY
        obtain ⟨⟨hYW, hYs⟩, hAY⟩ := hY
        simp only [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff hYW (le_refl A), ?_⟩
        rw [Finset.card_sdiff_of_subset hAY, hYs]
      · intro Z hZ
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hZ
        obtain ⟨hZW, hZs⟩ := hZ
        have hdis : Disjoint Z A := by
          rw [Finset.disjoint_left]
          intro x hx hxA
          exact (Finset.mem_sdiff.mp (hZW hx)).2 hxA
        simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq]
        refine ⟨⟨Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (hZW hx)).1) hAW, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdis, hZs]
        omega
      · intro Y hY
        simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hY
        exact Finset.sdiff_union_of_subset hY.2
      · intro Z hZ
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hZ
        have hdis : Disjoint Z A := by
          rw [Finset.disjoint_left]
          intro x hx hxA
          exact (Finset.mem_sdiff.mp (hZ.1 hx)).2 hxA
        exact Finset.union_sdiff_cancel_right hdis
    rw [hcount]
    have hdb : A.card ≤ W.card := Finset.card_le_card hAW
    have hmul := Nat.choose_mul (n := W.card) (k := s) (s := A.card) hds
    have hr := hratio s W.card A.card hsW
    have hcpos : 0 < W.card.choose A.card := Nat.choose_pos hdb
    have key : (W.card - A.card).choose (s - A.card) * W.card ^ A.card ≤ W.card.choose s * s ^ A.card := by
      have h1 : W.card.choose A.card * ((W.card - A.card).choose (s - A.card) * W.card ^ A.card) ≤ W.card.choose A.card * (W.card.choose s * s ^ A.card) := by
        calc W.card.choose A.card * ((W.card - A.card).choose (s - A.card) * W.card ^ A.card)
            = (W.card.choose A.card * (W.card - A.card).choose (s - A.card)) * W.card ^ A.card := by ring
          _ = (W.card.choose s * s.choose A.card) * W.card ^ A.card := by rw [hmul]
          _ = W.card.choose s * (s.choose A.card * W.card ^ A.card) := by ring
          _ ≤ W.card.choose s * (s ^ A.card * W.card.choose A.card) := Nat.mul_le_mul_left _ hr
          _ = W.card.choose A.card * (W.card.choose s * s ^ A.card) := by ring
      exact Nat.le_of_mul_le_mul_left h1 hcpos
    rcases Nat.eq_zero_or_pos W.card with h0 | hpos
    · have hs0 : s = 0 := by omega
      have hA0 : A.card = 0 := by omega
      rw [hs0, hA0, h0]
      simp
    · have hbq : (0 : ℚ) < (W.card : ℚ) ^ A.card := by positivity
      have keyq : ((W.card - A.card).choose (s - A.card) : ℚ) * (W.card : ℚ) ^ A.card ≤ (W.card.choose s : ℚ) * (s : ℚ) ^ A.card := by
        exact_mod_cast key
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ hbq]
      exact keyq
  · have hz : ((W.powersetCard s).filter (fun Y => A ⊆ Y)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro Y hY hAY
      have := Finset.card_le_card hAY
      rw [(Finset.mem_powersetCard.mp hY).2] at this
      omega
    rw [hz]
    simpa using hnn

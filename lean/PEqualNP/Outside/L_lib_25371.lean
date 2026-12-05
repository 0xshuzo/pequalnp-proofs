import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25371

lemma weight_sup {α : Type*} [DecidableEq α] (B U : Finset α) (p : ℝ) (h : U ⊆ B) :
    ∑ S ∈ B.powerset, (p ^ S.card * (1 - p) ^ (B \ S).card) * (if U ⊆ S then (1 : ℝ) else 0)
      = p ^ U.card := by
  have key := Finset.prod_add (fun _ : α => p) (fun x => if x ∈ U then (0:ℝ) else 1 - p) B
  have lhs : ∏ x ∈ B, (p + if x ∈ U then (0:ℝ) else 1 - p) = p ^ U.card := by
    have : ∀ x ∈ B, (p + if x ∈ U then (0:ℝ) else 1 - p) = if x ∈ U then p else 1 := by
      intro x _
      split <;> ring
    rw [Finset.prod_congr rfl this, Finset.prod_ite_mem, Finset.inter_eq_right.mpr h,
      Finset.prod_const]
  rw [lhs] at key
  rw [key]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_const]
  by_cases hU : U ⊆ S
  · rw [if_pos hU, mul_one]
    have : ∀ x ∈ B \ S, (if x ∈ U then (0:ℝ) else 1 - p) = 1 - p := by
      intro x hx
      rw [if_neg]
      intro hxU
      exact (Finset.mem_sdiff.mp hx).2 (hU hxU)
    rw [Finset.prod_congr rfl this, Finset.prod_const]
  · rw [if_neg hU, mul_zero]
    obtain ⟨x, hxU, hxS⟩ := Finset.not_subset.mp hU
    have h0 : ∏ y ∈ B \ S, (if y ∈ U then (0:ℝ) else 1 - p) = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨h hxU, hxS⟩) (by simp [hxU])
    rw [h0, mul_zero]

lemma pow_add_one_sum {β : Type*} [DecidableEq β] (W : Finset β) (c : ℝ) :
    (c + 1) ^ W.card = ∑ T ∈ W.powerset, c ^ T.card := by
  rw [← Finset.prod_const, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  simp

lemma mgf {α β : Type*} [DecidableEq α] [DecidableEq β] (B : Finset α) (W : Finset β)
    (f g : β → α) (hf : ∀ w ∈ W, f w ∈ B) (hg : ∀ w ∈ W, g w ∈ B)
    (hc : ∀ T ⊆ W, (T.image f ∪ T.image g).card = 2 * T.card) (p y : ℝ) :
    ∑ S ∈ B.powerset, (p ^ S.card * (1 - p) ^ (B \ S).card) *
        (y + 1) ^ (W.filter (fun w => f w ∈ S ∧ g w ∈ S)).card
      = (y * p ^ 2 + 1) ^ W.card := by
  have expand : ∀ S : Finset α, (y + 1) ^ (W.filter (fun w => f w ∈ S ∧ g w ∈ S)).card
      = ∑ T ∈ W.powerset, y ^ T.card * (if T.image f ∪ T.image g ⊆ S then (1:ℝ) else 0) := by
    intro S
    have h1 : (y + 1) ^ (W.filter (fun w => f w ∈ S ∧ g w ∈ S)).card
        = ∏ w ∈ W, (y * (if f w ∈ S ∧ g w ∈ S then (1:ℝ) else 0) + 1) := by
      rw [← Finset.prod_const, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro w _
      split <;> simp
    rw [h1, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_boole]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [Finset.union_subset_iff, Finset.image_subset_iff]
    exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
      fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  simp only [expand, Finset.mul_sum]
  rw [Finset.sum_comm, pow_add_one_sum W (y * p ^ 2)]
  apply Finset.sum_congr rfl
  intro T hT
  have hT' := Finset.mem_powerset.mp hT
  have hsub : T.image f ∪ T.image g ⊆ B := by
    simp only [Finset.union_subset_iff, Finset.image_subset_iff]
    exact ⟨fun x hx => hf x (hT' hx), fun x hx => hg x (hT' hx)⟩
  have := weight_sup B _ p hsub
  rw [hc T hT'] at this
  rw [mul_pow, ← pow_mul, ← this, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

lemma chernoff {α β : Type*} [DecidableEq α] [DecidableEq β] (B : Finset α) (W : Finset β)
    (f g : β → α) (hf : ∀ w ∈ W, f w ∈ B) (hg : ∀ w ∈ W, g w ∈ B)
    (hc : ∀ T ⊆ W, (T.image f ∪ T.image g).card = 2 * T.card)
    (p l t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ∑ S ∈ B.powerset.filter (fun S =>
        t < |((W.filter (fun w => f w ∈ S ∧ g w ∈ S)).card : ℝ) - (W.card : ℝ) * p ^ 2|),
        (p ^ S.card * (1 - p) ^ (B \ S).card)
      ≤ 2 * Real.exp ((W.card : ℝ) * l ^ 2 - l * t) := by
  set X : Finset α → ℕ := fun S => (W.filter (fun w => f w ∈ S ∧ g w ∈ S)).card with hX
  set wt : Finset α → ℝ := fun S => p ^ S.card * (1 - p) ^ (B \ S).card with hwt
  set μ : ℝ := (W.card : ℝ) * p ^ 2 with hμ
  have hwt0 : ∀ S, 0 ≤ wt S := fun S =>
    mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have side : ∀ m : ℝ, |m| ≤ 1 →
      ∑ S ∈ B.powerset, wt S * Real.exp (m * ((X S : ℝ) - μ))
        ≤ Real.exp ((W.card : ℝ) * m ^ 2) := by
    intro m hm
    have h1 : ∑ S ∈ B.powerset, wt S * Real.exp (m * ((X S : ℝ) - μ))
        = (∑ S ∈ B.powerset, wt S * ((Real.exp m - 1) + 1) ^ X S) * Real.exp (-(m * μ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S _
      have e : Real.exp (m * ((X S : ℝ) - μ))
          = Real.exp ((X S : ℝ) * m) * Real.exp (-(m * μ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [sub_add_cancel, ← Real.exp_nat_mul, e]
      simp only [hwt]
      ring
    have h2 := mgf B W f g hf hg hc p (Real.exp m - 1)
    rw [h1]
    simp only [hwt, hX]
    rw [h2]
    have hq0 : 0 ≤ p ^ 2 := sq_nonneg p
    have hq1 : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
    have hbase0 : 0 ≤ (Real.exp m - 1) * p ^ 2 + 1 := by
      have : 0 ≤ Real.exp m * p ^ 2 := mul_nonneg (Real.exp_pos m).le hq0
      nlinarith
    have hbase : (Real.exp m - 1) * p ^ 2 + 1 ≤ Real.exp (m * p ^ 2 + m ^ 2) := by
      refine le_trans (Real.add_one_le_exp _) (Real.exp_le_exp.mpr ?_)
      have h3 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hm)).2
      have h4 : (Real.exp m - 1) * p ^ 2 ≤ (m + m ^ 2) * p ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hq0
      have h5 : m ^ 2 * p ^ 2 ≤ m ^ 2 * 1 := mul_le_mul_of_nonneg_left hq1 (sq_nonneg m)
      nlinarith
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase0 hbase _)
      (Real.exp_pos _).le) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    apply le_of_eq
    simp only [hμ]
    ring
  have hA := side l (by rw [abs_of_nonneg hl0]; exact hl1)
  have hB := side (-l) (by rw [abs_neg, abs_of_nonneg hl0]; exact hl1)
  rw [neg_sq] at hB
  have main : (∑ S ∈ B.powerset.filter (fun S => t < |(X S : ℝ) - μ|), wt S) * Real.exp (l * t)
      ≤ 2 * Real.exp ((W.card : ℝ) * l ^ 2) := by
    have step : (∑ S ∈ B.powerset.filter (fun S => t < |(X S : ℝ) - μ|), wt S) * Real.exp (l * t)
        ≤ ∑ S ∈ B.powerset, (wt S * Real.exp (l * ((X S : ℝ) - μ))
            + wt S * Real.exp (-l * ((X S : ℝ) - μ))) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro S _
      have n1 := mul_nonneg (hwt0 S) (Real.exp_pos (l * ((X S : ℝ) - μ))).le
      have n2 := mul_nonneg (hwt0 S) (Real.exp_pos (-l * ((X S : ℝ) - μ))).le
      split
      · rename_i h
        rcases lt_abs.mp h with h | h
        · have : wt S * Real.exp (l * t) ≤ wt S * Real.exp (l * ((X S : ℝ) - μ)) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hl0)) (hwt0 S)
          linarith
        · have : wt S * Real.exp (l * t) ≤ wt S * Real.exp (-l * ((X S : ℝ) - μ)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hwt0 S)
            have := mul_le_mul_of_nonneg_left h.le hl0
            linarith
          linarith
      · linarith
    rw [Finset.sum_add_distrib] at step
    linarith
  have : Real.exp ((W.card : ℝ) * l ^ 2 - l * t)
      = Real.exp ((W.card : ℝ) * l ^ 2) / Real.exp (l * t) := Real.exp_sub _ _
  rw [this, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  exact main

lemma mode (N s : ℕ) (hs : 0 < s) (hsN : s < N) :
    N ^ N ≤ (N + 1) * (N.choose s * s ^ s * (N - s) ^ (N - s)) := by
  set a : ℕ → ℕ := fun j => N.choose j * s ^ j * (N - s) ^ (N - j) with ha
  obtain ⟨r, hr⟩ : ∃ r, N = s + r := ⟨N - s, by omega⟩
  have hr0 : 0 < r := by omega
  have hNs : N - s = r := by omega
  have rec_eq : ∀ j, j < N → a (j + 1) * ((j + 1) * r) = a j * ((N - j) * s) := by
    intro j hj
    have h1 := Nat.choose_succ_right_eq N j
    have h2 : N - j = (N - (j + 1)) + 1 := by omega
    have h3 : r ^ (N - j) = r ^ (N - (j + 1)) * r := by rw [h2, pow_succ]
    simp only [ha, hNs]
    rw [h3, pow_succ]
    calc N.choose (j + 1) * (s ^ j * s) * r ^ (N - (j + 1)) * ((j + 1) * r)
        = (N.choose (j + 1) * (j + 1)) * (s ^ j * s * r ^ (N - (j + 1)) * r) := by ring
      _ = (N.choose j * (N - j)) * (s ^ j * s * r ^ (N - (j + 1)) * r) := by rw [h1]
      _ = N.choose j * s ^ j * (r ^ (N - (j + 1)) * r) * ((N - j) * s) := by ring
  have up : ∀ j, j < s → a j ≤ a (j + 1) := by
    intro j hj
    have hjN : j < N := by omega
    have hle : (j + 1) * r ≤ (N - j) * s := by
      rw [mul_comm (N - j) s]
      exact Nat.mul_le_mul (by omega) (by omega)
    have : a j * ((j + 1) * r) ≤ a (j + 1) * ((j + 1) * r) := by
      rw [rec_eq j hjN]
      exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos (by omega) hr0)
  have down : ∀ j, s ≤ j → j < N → a (j + 1) ≤ a j := by
    intro j hj hjN
    have hle : (N - j) * s ≤ (j + 1) * r := by
      rw [mul_comm (j + 1) r]
      exact Nat.mul_le_mul (by omega) (by omega)
    have : a (j + 1) * ((j + 1) * r) ≤ a j * ((j + 1) * r) := by
      rw [rec_eq j hjN]
      exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos (by omega) hr0)
  have low : ∀ d j, j + d = s → a j ≤ a s := by
    intro d
    induction d with
    | zero =>
      intro j h
      have : j = s := by omega
      rw [this]
    | succ d ih =>
      intro j h
      exact le_trans (up j (by omega)) (ih (j + 1) (by omega))
  have high : ∀ d, s + d ≤ N → a (s + d) ≤ a s := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro h
      exact le_trans (down (s + d) (by omega) (by omega)) (ih (by omega))
  have maxa : ∀ j ∈ Finset.range (N + 1), a j ≤ a s := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rcases le_total j s with h | h
    · exact low (s - j) j (by omega)
    · have := high (j - s) (by omega)
      rwa [Nat.add_sub_cancel' h] at this
  have total : ∑ j ∈ Finset.range (N + 1), a j = N ^ N := by
    have := add_pow s (N - s) N
    rw [Nat.add_sub_cancel' hsN.le] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ha, Nat.cast_id]
    ring
  have := Finset.sum_le_card_nsmul _ _ _ maxa
  rw [total, Finset.card_range, smul_eq_mul] at this
  exact this

lemma slice {α : Type*} [DecidableEq α] (B : Finset α) (s : ℕ) (hs : 0 < s) (hsN : s < B.card)
    (Q : Finset α → Prop) [DecidablePred Q] (b : ℝ)
    (h : ∑ S ∈ B.powerset.filter Q,
        (((s : ℝ) / B.card) ^ S.card * (1 - (s : ℝ) / B.card) ^ (B \ S).card) ≤ b) :
    (((B.powersetCard s).filter Q).card : ℝ)
      ≤ b * ((B.card : ℝ) + 1) * (B.card.choose s : ℝ) := by
  set N := B.card with hN
  set p : ℝ := (s : ℝ) / N with hp
  have hNpos : (0:ℝ) < N := by exact_mod_cast (lt_trans hs hsN)
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hsNR : (s:ℝ) < N := by exact_mod_cast hsN
  have hp0 : 0 < p := div_pos hsR hNpos
  have hp1 : p < 1 := (div_lt_one hNpos).mpr hsNR
  have hq : 0 < 1 - p := by linarith
  set w : ℝ := p ^ s * (1 - p) ^ (N - s) with hw
  have hw0 : 0 < w := mul_pos (pow_pos hp0 _) (pow_pos hq _)
  have h1 : (((B.powersetCard s).filter Q).card : ℝ) * w ≤ b := by
    refine le_trans ?_ h
    have e : (((B.powersetCard s).filter Q).card : ℝ) * w
        = ∑ S ∈ (B.powersetCard s).filter Q, (p ^ S.card * (1 - p) ^ (B \ S).card) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
      rw [Finset.card_sdiff_of_subset hsub, hcard]
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h1).1, h2⟩
    · intro S _ _
      exact mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq.le _)
  have h2 : 1 ≤ ((N:ℝ) + 1) * ((N.choose s : ℝ) * w) := by
    have m := mode N s hs hsN
    have mR : (N:ℝ) ^ N ≤ ((N:ℝ) + 1) * ((N.choose s : ℝ) * (s:ℝ) ^ s * ((N:ℝ) - s) ^ (N - s)) := by
      rw [← Nat.cast_sub hsN.le]
      exact_mod_cast m
    have e : w = (s:ℝ) ^ s * ((N:ℝ) - s) ^ (N - s) / (N:ℝ) ^ N := by
      have e1 : 1 - p = ((N:ℝ) - s) / N := by
        rw [hp, sub_div, div_self hNpos.ne']
      have e2 : (N:ℝ) ^ N = (N:ℝ) ^ s * (N:ℝ) ^ (N - s) := by
        rw [← pow_add, Nat.add_sub_cancel' hsN.le]
      rw [hw, e1, hp, div_pow, div_pow, e2, div_mul_div_comm]
    have e3 : ((N:ℝ) + 1) * ((N.choose s : ℝ) * w)
        = ((N:ℝ) + 1) * ((N.choose s : ℝ) * (s:ℝ) ^ s * ((N:ℝ) - s) ^ (N - s)) / (N:ℝ) ^ N := by
      rw [e]
      ring
    rw [e3, le_div_iff₀ (pow_pos hNpos _), one_mul]
    exact mR
  have hb : 0 ≤ b := le_trans (mul_nonneg (Nat.cast_nonneg _) hw0.le) h1
  calc (((B.powersetCard s).filter Q).card : ℝ)
      = (((B.powersetCard s).filter Q).card : ℝ) * 1 := (mul_one _).symm
    _ ≤ (((B.powersetCard s).filter Q).card : ℝ) * (((N:ℝ) + 1) * ((N.choose s : ℝ) * w)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((((B.powersetCard s).filter Q).card : ℝ) * w) * ((N:ℝ) + 1) * (N.choose s : ℝ) := by ring
    _ ≤ b * ((N:ℝ) + 1) * (N.choose s : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma delete_count {v : ℕ} (G M : Finset (Finset (Fin v)))
    (hM : ∀ e ∈ M, e.card = 2) (hd : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) :
    (((Finset.univ : Finset (Fin v)).powersetCard 3).filter
        (fun τ => τ.powersetCard 2 ⊆ G \ M)).card
      + ∑ e ∈ M, (((Finset.univ : Finset (Fin v)).powersetCard 3).filter
          (fun τ => τ.powersetCard 2 ⊆ G ∧ e ⊆ τ)).card
    = (((Finset.univ : Finset (Fin v)).powersetCard 3).filter
        (fun τ => τ.powersetCard 2 ⊆ G)).card := by
  set U := (Finset.univ : Finset (Fin v)).powersetCard 3 with hU
  have hdisj : (M : Set (Finset (Fin v))).PairwiseDisjoint
      (fun e => U.filter (fun τ => τ.powersetCard 2 ⊆ G ∧ e ⊆ τ)) := by
    intro e he f hf hne
    rw [Function.onFun, Finset.disjoint_left]
    intro τ h1 h2
    obtain ⟨hτ, _, he'⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hf'⟩ := Finset.mem_filter.mp h2
    have h3 := Finset.card_le_card (Finset.union_subset he' hf')
    rw [Finset.card_union_of_disjoint (hd e he f hf hne), hM e he, hM f hf,
      (Finset.mem_powersetCard.mp hτ).2] at h3
    omega
  rw [← Finset.card_biUnion hdisj, ← Finset.card_union_of_disjoint]
  · congr 1
    ext τ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨e, _, h1, h2, _⟩)
      · exact ⟨h1, h2.trans Finset.sdiff_subset⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : ∃ e ∈ M, e ⊆ τ
      · obtain ⟨e, he, het⟩ := h
        exact Or.inr ⟨e, he, h1, h2, het⟩
      · refine Or.inl ⟨h1, fun x hx => Finset.mem_sdiff.mpr ⟨h2 hx, fun hxM => ?_⟩⟩
        exact h ⟨x, hxM, (Finset.mem_powersetCard.mp hx).1⟩
  · rw [Finset.disjoint_left]
    intro τ h1 h2
    obtain ⟨e, he, h3⟩ := Finset.mem_biUnion.mp h2
    have h4 := (Finset.mem_filter.mp h1).2
    have h5 := (Finset.mem_filter.mp h3).2.2
    have : e ∈ τ.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨h5, hM e he⟩
    exact (Finset.mem_sdiff.mp (h4 this)).2 he

lemma triangles_at {v : ℕ} (G : Finset (Finset (Fin v))) (a b : Fin v) (hab : a ≠ b)
    (habG : ({a, b} : Finset (Fin v)) ∈ G) :
    (((Finset.univ : Finset (Fin v)).powersetCard 3).filter
        (fun τ => τ.powersetCard 2 ⊆ G ∧ {a, b} ⊆ τ)).card
    = ((Finset.univ : Finset (Fin v)).filter
        (fun w => w ≠ a ∧ w ≠ b ∧ {a, w} ∈ G ∧ {b, w} ∈ G)).card := by
  symm
  have hab2 : ({a, b} : Finset (Fin v)).card = 2 := Finset.card_pair hab
  apply Finset.card_bij (fun w _ => insert w ({a, b} : Finset (Fin v)))
  · intro w hw
    obtain ⟨_, hwa, hwb, h1, h2⟩ := Finset.mem_filter.mp hw
    have hw' : w ∉ ({a, b} : Finset (Fin v)) := by simp [hwa, hwb]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_,
      Finset.subset_insert _ _⟩
    · rw [Finset.card_insert_of_notMem hw', hab2]
    · intro e he
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp he
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      have hx := hsub (Finset.mem_insert_self x {y})
      have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst x <;> subst y <;>
        first
          | exact absurd rfl hxy
          | assumption
          | (rw [Finset.pair_comm]; assumption)
  · intro w hw w' _ h
    obtain ⟨_, hwa, hwb, _, _⟩ := Finset.mem_filter.mp hw
    have : w ∈ insert w' ({a, b} : Finset (Fin v)) := h ▸ Finset.mem_insert_self _ _
    simpa [hwa, hwb] using this
  · intro τ hτ
    obtain ⟨hτ3, hG, hsub⟩ := Finset.mem_filter.mp hτ
    have h3 := (Finset.mem_powersetCard.mp hτ3).2
    have h1 : (τ \ {a, b}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, h3, hab2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hwm : w ∈ τ \ {a, b} := by rw [hw]; exact Finset.mem_singleton_self _
    obtain ⟨hwτ, hwab⟩ := Finset.mem_sdiff.mp hwm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwab
    have haτ : a ∈ τ := hsub (by simp)
    have hbτ : b ∈ τ := hsub (by simp)
    have mem : ∀ x ∈ τ, x ≠ w → ({x, w} : Finset (Fin v)) ∈ G := by
      intro x hx hxw
      apply hG
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxw⟩
      simp [Finset.insert_subset_iff, hx, hwτ]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwab.1, hwab.2,
      mem a haτ (Ne.symm hwab.1), mem b hbτ (Ne.symm hwab.2)⟩, ?_⟩
    rw [Finset.insert_eq, ← hw, Finset.sdiff_union_of_subset hsub]

end PEqualNP.Outside.L_lib_25371

theorem PEqualNP.Outside.L_lib_25371 : (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ v₀ : ℕ,
  ∀ v : ℕ, v₀ ≤ v → ∀ k : ℕ,
  ∀ P : Fin 3 → Finset (Fin v), (∀ i, (P i).card = k) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
  let E : Finset (Finset (Fin v)) := (Finset.univ : Finset (Fin v)).powersetCard 2
  let F : Finset (Finset (Fin v)) := E.filter (fun e => ∃ i, e ⊆ P i)
  let B : Finset (Finset (Fin v)) := E \ F
  let T : Finset (Finset (Fin v)) → ℕ := fun G =>
    (((Finset.univ : Finset (Fin v)).powersetCard 3).filter (fun τ => τ.powersetCard 2 ⊆ G)).card
  ∀ s : ℕ, δ * (B.card : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (1 - δ) * (B.card : ℝ) →
    ((@Finset.filter _ (fun S =>
        ∃ M ∈ F.powersetCard 6, ∃ M' ∈ F.powersetCard 6,
          (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
          (∀ e ∈ M', ∀ f ∈ M', e ≠ f → Disjoint e f) ∧
          C * Real.sqrt ((v : ℝ) * Real.log (v : ℝ))
            < |((T ((F \ M) ∪ S) : ℕ) : ℝ) - ((T ((F \ M') ∪ S) : ℕ) : ℝ)|) (Classical.decPred _) (B.powersetCard s)).card : ℝ)
      ≤ C / (v : ℝ) ^ A * ((B.card.choose s : ℕ) : ℝ)) := by
  intro δ hδ hδ2 A
  set K : ℝ := (A : ℝ) + 5 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨12 * K, by positivity, 1, ?_⟩
  intro v hv k P hPk hPd E F B T s hs1 hs2
  classical
  have hv1 : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (0:ℝ) < v := by linarith
  have rhs0 : 0 ≤ 12 * K / (v : ℝ) ^ A * ((B.card.choose s : ℕ) : ℝ) := by positivity
  set bigS := (@Finset.filter _ (fun S =>
        ∃ M ∈ F.powersetCard 6, ∃ M' ∈ F.powersetCard 6,
          (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
          (∀ e ∈ M', ∀ f ∈ M', e ≠ f → Disjoint e f) ∧
          12 * K * Real.sqrt ((v : ℝ) * Real.log (v : ℝ))
            < |((T ((F \ M) ∪ S) : ℕ) : ℝ) - ((T ((F \ M') ∪ S) : ℕ) : ℝ)|) (Classical.decPred _) (B.powersetCard s)) with hbig
  rcases bigS.eq_empty_or_nonempty with hem | ⟨S0, hS0⟩
  · rw [hem, Finset.card_empty, Nat.cast_zero]
    exact rhs0
  have memF : ∀ e ∈ F, e.card = 2 ∧ ∃ i, e ⊆ P i := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_powersetCard.mp h1).2, h2⟩
  have uniq : ∀ (x : Fin v) i j, x ∈ P i → x ∈ P j → i = j := by
    intro x i j hi hj
    by_contra h
    exact Finset.disjoint_left.mp (hPd i j h) hi hj
  have crossB : ∀ (x w : Fin v) i, x ∈ P i → w ∉ P i → ({x, w} : Finset (Fin v)) ∈ B := by
    intro x w i hx hw
    have hxw : x ≠ w := fun h => hw (h ▸ hx)
    have hE : ({x, w} : Finset (Fin v)) ∈ E :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxw⟩
    refine Finset.mem_sdiff.mpr ⟨hE, fun hF => ?_⟩
    obtain ⟨_, j, hj⟩ := memF _ hF
    have h1 : x ∈ P j := hj (by simp)
    have h2 : w ∈ P j := hj (by simp)
    rw [uniq x j i h1 hx] at h2
    exact hw h2
  have hBpos : 0 < B.card := by
    obtain ⟨_, M, hM, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS0
    obtain ⟨hMF, hM6⟩ := Finset.mem_powersetCard.mp hM
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
    obtain ⟨he2, i, hei⟩ := memF e (hMF he)
    have hk : 2 ≤ k := by
      have := Finset.card_le_card hei
      rw [he2, hPk i] at this
      exact this
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (P 0).card by rw [hPk]; omega)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (P 1).card by rw [hPk]; omega)
    have hw0 : w ∉ P 0 := fun h => absurd (uniq w 0 1 h hw) (by decide)
    exact Finset.card_pos.mpr ⟨_, crossB x w 0 hx hw0⟩
  have hBR : (0:ℝ) < B.card := by exact_mod_cast hBpos
  have hs0 : 0 < s := by
    have : (0:ℝ) < s := lt_of_lt_of_le (mul_pos hδ hBR) hs1
    exact_mod_cast this
  have hsB : s < B.card := by
    have : (s:ℝ) < B.card := by
      have := mul_pos hδ hBR
      nlinarith
    exact_mod_cast this
  set p : ℝ := (s:ℝ) / B.card with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hBR]
    exact_mod_cast hsB.le
  set L := Real.log (v:ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hv1
  have hLv : L ≤ v := Real.log_le_self hv0.le
  set t : ℝ := K * Real.sqrt ((v:ℝ) * L) with ht
  set l : ℝ := Real.sqrt (L / v) with hl
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hl1 : l ≤ 1 := by
    rw [hl, Real.sqrt_le_one, div_le_one hv0]
    exact hLv
  have hl2 : l ^ 2 = L / v := Real.sq_sqrt (div_nonneg hL0 hv0.le)
  have hlt : l * t = K * L := by
    have : l * Real.sqrt ((v:ℝ) * L) = L := by
      rw [hl, ← Real.sqrt_mul (div_nonneg hL0 hv0.le)]
      have : L / v * ((v:ℝ) * L) = L ^ 2 := by field_simp
      rw [this, Real.sqrt_sq hL0]
    calc l * t = K * (l * Real.sqrt ((v:ℝ) * L)) := by rw [ht]; ring
      _ = K * L := by rw [this]
  set μ : ℝ := ((v - k : ℕ) : ℝ) * p ^ 2 with hμ
  let part : Finset (Fin v) → Fin 3 := fun e => if h : ∃ i, e ⊆ P i then h.choose else 0
  let X : Finset (Fin v) → Finset (Finset (Fin v)) → ℕ := fun e S =>
    ((Finset.univ \ P (part e)).filter (fun w => ∀ x ∈ e, ({x, w} : Finset (Fin v)) ∈ S)).card
  have part_spec : ∀ e ∈ F, e ⊆ P (part e) := by
    intro e he
    have h := (memF e he).2
    simp only [part, dif_pos h]
    exact h.choose_spec
  set bad : Finset (Fin v) → Finset (Finset (Finset (Fin v))) := fun e =>
    (B.powersetCard s).filter (fun S => t < |(X e S : ℝ) - μ|) with hbad
  have cover : bigS ⊆ F.biUnion bad := by
    intro S hS
    obtain ⟨hSs, M, hM, M', hM', hMd, hMd', hlarge⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS
    rw [Finset.mem_biUnion]
    by_contra hcon
    push Not at hcon
    have good : ∀ e ∈ F, |(X e S : ℝ) - μ| ≤ t := by
      intro e he
      by_contra h
      exact hcon e he (Finset.mem_filter.mpr ⟨hSs, not_le.mp h⟩)
    have hSB : S ⊆ B := (Finset.mem_powersetCard.mp hSs).1
    set G := F ∪ S with hG
    let D : Finset (Fin v) → ℕ := fun e => (((Finset.univ : Finset (Fin v)).powersetCard 3).filter
          (fun τ => τ.powersetCard 2 ⊆ G ∧ e ⊆ τ)).card
    have hD : ∀ e ∈ F, D e = (k - 2) + X e S := by
      intro e he
      have hsub := part_spec e he
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (memF e he).1
      set i := part e with hi
      have haP : a ∈ P i := hsub (by rw [heq]; simp)
      have hbP : b ∈ P i := hsub (by rw [heq]; simp)
      have heG : ({a, b} : Finset (Fin v)) ∈ G := Finset.mem_union_left _ (heq ▸ he)
      have h1 : D e = ((Finset.univ : Finset (Fin v)).filter
          (fun w => w ≠ a ∧ w ≠ b ∧ {a, w} ∈ G ∧ {b, w} ∈ G)).card := by
        simp only [D]
        rw [heq]
        exact PEqualNP.Outside.L_lib_25371.triangles_at G a b hab heG
      have h2 : ((Finset.univ : Finset (Fin v)).filter
          (fun w => w ≠ a ∧ w ≠ b ∧ {a, w} ∈ G ∧ {b, w} ∈ G))
          = (P i \ {a, b}) ∪ (Finset.univ \ P i).filter
              (fun w => ∀ x ∈ e, ({x, w} : Finset (Fin v)) ∈ S) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        rw [heq]
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        by_cases hw : w ∈ P i
        · have inF : ∀ x ∈ P i, x ≠ w → ({x, w} : Finset (Fin v)) ∈ G := by
            intro x hx hxw
            refine Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxw⟩, i, ?_⟩)
            simp [Finset.insert_subset_iff, hx, hw]
          constructor
          · rintro ⟨h1, h2, _, _⟩
            exact Or.inl ⟨hw, h1, h2⟩
          · rintro (⟨_, h1, h2⟩ | ⟨h, _⟩)
            · exact ⟨h1, h2, inF a haP (Ne.symm h1), inF b hbP (Ne.symm h2)⟩
            · exact absurd hw h
        · have toS : ∀ x ∈ P i, (({x, w} : Finset (Fin v)) ∈ G ↔ ({x, w} : Finset (Fin v)) ∈ S) := by
            intro x hx
            have hB := crossB x w i hx hw
            rw [hG, Finset.mem_union]
            exact ⟨fun h => h.resolve_left (Finset.mem_sdiff.mp hB).2, Or.inr⟩
          have hwa : w ≠ a := fun h => hw (h ▸ haP)
          have hwb : w ≠ b := fun h => hw (h ▸ hbP)
          rw [toS a haP, toS b hbP]
          simp [hw, hwa, hwb]
      have h3 : Disjoint (P i \ {a, b}) ((Finset.univ \ P i).filter
              (fun w => ∀ x ∈ e, ({x, w} : Finset (Fin v)) ∈ S)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
      have h4 : (P i \ {a, b}).card = k - 2 := by
        rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, haP, hbP]), hPk,
          Finset.card_pair hab]
      rw [h1, h2, Finset.card_union_of_disjoint h3, h4]
    have count : ∀ N ∈ F.powersetCard 6, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint e f) →
        (T ((F \ N) ∪ S) : ℝ) = (T G : ℝ) - (6 * ((k - 2 : ℕ) : ℝ) + ∑ e ∈ N, (X e S : ℝ)) := by
      intro N hN hNd
      obtain ⟨hNF, hN6⟩ := Finset.mem_powersetCard.mp hN
      have hGN : (F \ N) ∪ S = G \ N := by
        rw [hG, Finset.union_sdiff_distrib]
        congr 1
        symm
        rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
        intro x hxS hxN
        exact (Finset.mem_sdiff.mp (hSB hxS)).2 (hNF hxN)
      have h := PEqualNP.Outside.L_lib_25371.delete_count G N
        (fun e he => (memF e (hNF he)).1) hNd
      have hsum : ∑ e ∈ N, D e = 6 * (k - 2) + ∑ e ∈ N, X e S := by
        rw [Finset.sum_congr rfl (fun e he => hD e (hNF he)), Finset.sum_add_distrib,
          Finset.sum_const, hN6, smul_eq_mul]
      have h' : T (G \ N) + (6 * (k - 2) + ∑ e ∈ N, X e S) = T G := by
        rw [← hsum]
        exact h
      rw [hGN, ← h']
      push_cast
      ring
    have near : ∀ N ∈ F.powersetCard 6, |∑ e ∈ N, (X e S : ℝ) - 6 * μ| ≤ 6 * t := by
      intro N hN
      obtain ⟨hNF, hN6⟩ := Finset.mem_powersetCard.mp hN
      have e1 : ∑ e ∈ N, (X e S : ℝ) - 6 * μ = ∑ e ∈ N, ((X e S : ℝ) - μ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hN6, nsmul_eq_mul]
        norm_num
      rw [e1]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_card_nsmul _ _ t (fun e he => good e (hNF he))) ?_
      rw [hN6, nsmul_eq_mul]
      norm_num
    rw [count M hM hMd, count M' hM' hMd'] at hlarge
    have n1 := abs_le.mp (near M hM)
    have n2 := abs_le.mp (near M' hM')
    have : 12 * K * Real.sqrt ((v:ℝ) * L) = 12 * t := by rw [ht]; ring
    rw [this] at hlarge
    refine absurd hlarge (not_lt.mpr (abs_le.mpr ⟨?_, ?_⟩))
    · linarith [n1.1, n1.2, n2.1, n2.2]
    · linarith [n1.1, n1.2, n2.1, n2.2]
  set b : ℝ := 2 * Real.exp (L - K * L) with hb
  have each : ∀ e ∈ F, ((bad e).card : ℝ) ≤ b * ((B.card : ℝ) + 1) * (B.card.choose s : ℝ) := by
    intro e he
    have hsub := part_spec e he
    obtain ⟨a, c, hac, heq⟩ := Finset.card_eq_two.mp (memF e he).1
    set i := part e with hi
    have haP : a ∈ P i := hsub (by rw [heq]; simp)
    have hcP : c ∈ P i := hsub (by rw [heq]; simp)
    set W := (Finset.univ : Finset (Fin v)) \ P i with hW
    have hWm : ∀ w ∈ W, w ∉ P i := fun w hw => (Finset.mem_sdiff.mp hw).2
    have hWc : W.card = v - k := by
      rw [hW, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hPk]
    have inj : ∀ x ∈ P i, ∀ T' ⊆ W, (T'.image (fun w => ({x, w} : Finset (Fin v)))).card
        = T'.card := by
      intro x hx T' hT'
      apply Finset.card_image_of_injOn
      intro w hw w' _ h
      have h' : ({x, w} : Finset (Fin v)) = {x, w'} := h
      have : w ∈ ({x, w'} : Finset (Fin v)) := h' ▸ (by simp)
      rcases Finset.mem_insert.mp this with h1 | h1
      · exact absurd (h1 ▸ hx) (hWm w (hT' hw))
      · exact Finset.mem_singleton.mp h1
    have hc : ∀ T' ⊆ W, (T'.image (fun w => ({a, w} : Finset (Fin v)))
        ∪ T'.image (fun w => ({c, w} : Finset (Fin v)))).card = 2 * T'.card := by
      intro T' hT'
      rw [Finset.card_union_of_disjoint, inj a haP T' hT', inj c hcP T' hT', two_mul]
      rw [Finset.disjoint_left]
      intro y h1 h2
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w', hw', h⟩ := Finset.mem_image.mp h2
      have : a ∈ ({c, w'} : Finset (Fin v)) := h ▸ (by simp)
      rcases Finset.mem_insert.mp this with h3 | h3
      · exact hac h3
      · rw [Finset.mem_singleton] at h3
        exact hWm w' (hT' hw') (h3 ▸ haP)
    have ch := PEqualNP.Outside.L_lib_25371.chernoff B W
      (fun w => ({a, w} : Finset (Fin v))) (fun w => ({c, w} : Finset (Fin v)))
      (fun w hw => crossB a w i haP (hWm w hw)) (fun w hw => crossB c w i hcP (hWm w hw))
      hc p l t hp0 hp1 hl0 hl1
    have hX : ∀ S, X e S = (W.filter (fun w => ({a, w} : Finset (Fin v)) ∈ S
        ∧ ({c, w} : Finset (Fin v)) ∈ S)).card := by
      intro S
      simp only [X]
      rw [← hi, ← hW]
      congr 1
      apply Finset.filter_congr
      intro w _
      rw [heq]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    have hexp : 2 * Real.exp ((W.card : ℝ) * l ^ 2 - l * t) ≤ b := by
      rw [hb, hlt]
      have : (W.card : ℝ) * l ^ 2 ≤ L := by
        have h1 : (W.card : ℝ) ≤ v := by
          rw [hWc]
          exact_mod_cast Nat.sub_le v k
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg l)
        have h3 : (v:ℝ) * l ^ 2 = L := by
          rw [hl2]
          field_simp
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have := PEqualNP.Outside.L_lib_25371.slice B s hs0 hsB
      (fun S => t < |(X e S : ℝ) - μ|) b (by
        simp only [hX, hμ, ← hWc]
        exact le_trans ch hexp)
    simp only [hbad]
    convert this
  have hEv : E.card ≤ v ^ 2 := by
    simp only [E]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow v 2
  have hFv : (F.card : ℝ) ≤ (v:ℝ) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) hEv
  have hBv : (B.card : ℝ) ≤ (v:ℝ) ^ 2 := by
    exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hEv
  have hb0 : 0 ≤ b := by positivity
  have hbv : b * (v:ℝ) ^ (A + 4) = 2 := by
    have e1 : (v:ℝ) ^ (A + 4) = Real.exp (((A + 4 : ℕ) : ℝ) * L) := by
      rw [Real.exp_nat_mul, hL, Real.exp_log hv0]
    have e2 : L - K * L + ((A + 4 : ℕ) : ℝ) * L = 0 := by
      rw [hK]
      push_cast
      ring
    rw [hb, e1, mul_assoc, ← Real.exp_add, e2, Real.exp_zero, mul_one]
  have total : (bigS.card : ℝ)
      ≤ (v:ℝ) ^ 2 * (b * (2 * (v:ℝ) ^ 2) * (B.card.choose s : ℝ)) := by
    have h1 : bigS.card ≤ ∑ e ∈ F, (bad e).card :=
      le_trans (Finset.card_le_card cover) Finset.card_biUnion_le
    have h2 : (bigS.card : ℝ) ≤ ∑ e ∈ F, ((bad e).card : ℝ) := by exact_mod_cast h1
    refine le_trans h2 (le_trans (Finset.sum_le_card_nsmul _ _ _ each) ?_)
    rw [nsmul_eq_mul]
    have h3 : (B.card : ℝ) + 1 ≤ 2 * (v:ℝ) ^ 2 := by
      have : (1:ℝ) ≤ (v:ℝ) ^ 2 := one_le_pow₀ hv1
      linarith
    exact mul_le_mul hFv (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 hb0) (Nat.cast_nonneg _)) (by positivity) (by positivity)
  refine le_trans total ?_
  have hfin : (v:ℝ) ^ 2 * (b * (2 * (v:ℝ) ^ 2)) = 4 / (v:ℝ) ^ A := by
    rw [eq_div_iff (pow_ne_zero _ hv0.ne')]
    have : (v:ℝ) ^ 2 * (b * (2 * (v:ℝ) ^ 2)) * (v:ℝ) ^ A = 2 * (b * (v:ℝ) ^ (A + 4)) := by ring
    rw [this, hbv]
    norm_num
  have e : (v:ℝ) ^ 2 * (b * (2 * (v:ℝ) ^ 2) * (B.card.choose s : ℝ))
      = 4 / (v:ℝ) ^ A * (B.card.choose s : ℝ) := by
    rw [← hfin]
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (0:ℝ) ≤ A := Nat.cast_nonneg A
  linarith

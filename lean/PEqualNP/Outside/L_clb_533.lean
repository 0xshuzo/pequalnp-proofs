import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_533

theorem cb_pick {X T : Type*} [DecidableEq T] [Fintype T] [Nonempty T]
    (G : X → Finset T) (D : ℕ) (R : Finset X)
    (h : ∀ x ∈ R, Fintype.card T ≤ D * (G x).card) :
    ∃ t : T, R.card ≤ D * (R.filter (fun x => t ∈ G x)).card := by
  by_contra hcon0
  have hcon : ∀ t : T, D * (R.filter (fun x => t ∈ G x)).card < R.card :=
    fun t => Nat.lt_of_not_le (fun hle => hcon0 ⟨t, hle⟩)
  have h1 : ∑ t : T, D * (R.filter (fun x => t ∈ G x)).card < ∑ _t : T, R.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hcon t)
  have h2 : ∑ t : T, (R.filter (fun x => t ∈ G x)).card = ∑ x ∈ R, (G x).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp
  have h3 : ∑ x ∈ R, Fintype.card T ≤ ∑ x ∈ R, D * (G x).card := Finset.sum_le_sum h
  rw [← Finset.mul_sum, h2, Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1 h3
  nlinarith

theorem cb_step (D a b r : ℝ) (hD : 1 ≤ D) (h1 : r ≤ D * a) (h2 : a + b = r) :
    b ≤ r * (1 - 1 / D) := by
  have hDpos : 0 < D := by linarith
  have hb : b = r - a := by linarith
  have h3 : b * D ≤ r * (D - 1) := by
    rw [hb]
    nlinarith
  have h4 : r * (1 - 1 / D) = r * (D - 1) / D := by
    field_simp
  rw [h4, le_div_iff₀ hDpos]
  exact h3

theorem cb_greedy {X T : Type*} [DecidableEq T] [Fintype T] [Nonempty T]
    (G : X → Finset T) (D : ℕ) (hD : 1 ≤ D) (E : Finset X)
    (h : ∀ x ∈ E, Fintype.card T ≤ D * (G x).card) (L : ℕ) :
    ∃ Λ : Finset T, Λ.card ≤ L ∧
      (((E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).card : ℝ) ≤
        (E.card : ℝ) * (1 - 1 / (D : ℝ)) ^ L) := by
  induction L with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    simp
  | succ L ih =>
    obtain ⟨Λ, hΛ, hb⟩ := ih
    obtain ⟨t, ht⟩ := cb_pick G D (E.filter (fun x => ∀ t ∈ Λ, t ∉ G x))
      (fun x hx => h x (Finset.mem_of_mem_filter x hx))
    refine ⟨insert t Λ, (Finset.card_insert_le t Λ).trans (Nat.succ_le_succ hΛ), ?_⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)) (fun x => t ∈ G x)
    have heq : E.filter (fun x => ∀ t' ∈ insert t Λ, t' ∉ G x) =
        (E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).filter (fun x => ¬ t ∈ G x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [heq]
    have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have h1 : (((E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).card : ℕ) : ℝ) ≤
        (D : ℝ) * (((E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).filter (fun x => t ∈ G x)).card : ℝ) := by
      exact_mod_cast ht
    have h2 : ((((E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).filter (fun x => t ∈ G x)).card : ℕ) : ℝ) +
        ((((E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).filter (fun x => ¬ t ∈ G x)).card : ℕ) : ℝ) =
        (((E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).card : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    have h3 := cb_step _ _ _ _ hDr h1 h2
    have h4 : (0 : ℝ) ≤ 1 - 1 / (D : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hDr
    calc ((((E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).filter (fun x => ¬ t ∈ G x)).card : ℕ) : ℝ)
        ≤ (((E.filter (fun x => ∀ t ∈ Λ, t ∉ G x)).card : ℕ) : ℝ) * (1 - 1 / (D : ℝ)) := h3
      _ ≤ ((E.card : ℝ) * (1 - 1 / (D : ℝ)) ^ L) * (1 - 1 / (D : ℝ)) :=
        mul_le_mul_of_nonneg_right hb h4
      _ = (E.card : ℝ) * (1 - 1 / (D : ℝ)) ^ (L + 1) := by ring

theorem cb_greedy2 {X T : Type*} [DecidableEq T] [Fintype T] [Nonempty T]
    (G : X → Finset T) (D : ℕ) (hD : 1 ≤ D) (E : Finset X)
    (h : ∀ x ∈ E, Fintype.card T ≤ D * (G x).card) (L : ℕ) :
    ∃ Λ : Finset T, Λ.card ≤ L ∧ ∃ R : Finset X, R ⊆ E ∧
      (∀ x ∈ E, (∀ t ∈ Λ, t ∉ G x) → x ∈ R) ∧
      ((R.card : ℝ) ≤ (E.card : ℝ) * (1 - 1 / (D : ℝ)) ^ L) := by
  obtain ⟨Λ, hΛ, hb⟩ := cb_greedy G D hD E h L
  refine ⟨Λ, hΛ, E.filter (fun x => ∀ t ∈ Λ, t ∉ G x), Finset.filter_subset _ _, ?_, hb⟩
  intro x hx hall
  exact Finset.mem_filter.mpr ⟨hx, hall⟩

theorem cb_decay (n L : ℕ) (N D : ℝ) (hN : 0 < N) (hD : 1 ≤ D) (hn : (n : ℝ) ≤ N)
    (hL : D * Real.log N ≤ (L : ℝ)) : (n : ℝ) * (1 - 1 / D) ^ L ≤ 1 := by
  have hDpos : 0 < D := by linarith
  have hL2 : Real.log N ≤ (L : ℝ) * (1 / D) := by
    rw [mul_one_div, le_div_iff₀ hDpos]
    linarith
  have h0 : (0 : ℝ) ≤ 1 - 1 / D := by
    rw [sub_nonneg, div_le_one hDpos]
    exact hD
  have h1 : (1 - 1 / D) ^ L ≤ Real.exp (-(1 / D)) ^ L :=
    pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) L
  have h2 : Real.exp (-(1 / D)) ^ L = Real.exp (-((L : ℝ) * (1 / D))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : Real.exp (-((L : ℝ) * (1 / D))) ≤ N⁻¹ := by
    calc Real.exp (-((L : ℝ) * (1 / D))) ≤ Real.exp (-(Real.log N)) :=
          Real.exp_le_exp.mpr (neg_le_neg hL2)
      _ = N⁻¹ := by rw [Real.exp_neg, Real.exp_log hN]
  calc (n : ℝ) * (1 - 1 / D) ^ L ≤ (n : ℝ) * N⁻¹ :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans h3)) (Nat.cast_nonneg n)
    _ ≤ N * N⁻¹ := mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hN.le)
    _ = 1 := mul_inv_cancel₀ hN.ne'

theorem cb_logN (m k w : ℕ) :
    (2 : ℝ) ^ (w + 1) * Real.log ((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ w) =
      (2 : ℝ) ^ (w + 1) * Real.log 2 * ((k : ℝ) + (w : ℝ) * Real.logb 2 ((m : ℝ) + 1)) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  have hmw : (((m : ℝ) + 1) ^ w) ≠ 0 := by positivity
  rw [Real.log_mul h2k hmw, Real.log_pow, Real.log_pow, Real.logb]
  field_simp

theorem cb_count_sets (m w : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ w)).card ≤ (m + 1) ^ w := by
  have hsub : Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ w) ⊆
      (Finset.range (w + 1)).biUnion
        (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin m))) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [Finset.mem_biUnion]
    exact ⟨S.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hS.2),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩⟩
  calc (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ w)).card
      ≤ ((Finset.range (w + 1)).biUnion
        (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin m)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (w + 1),
          (Finset.powersetCard i (Finset.univ : Finset (Fin m))).card := Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range (w + 1), m.choose i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ i ∈ Finset.range (w + 1), m ^ i * 1 ^ (w - i) * w.choose i := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi2 : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 : m.choose i ≤ m ^ i := Nat.choose_le_pow m i
        have h2 : 1 ≤ w.choose i := Nat.choose_pos hi2
        rw [one_pow, mul_one]
        calc m.choose i ≤ m ^ i := h1
          _ = m ^ i * 1 := (mul_one _).symm
          _ ≤ m ^ i * w.choose i := Nat.mul_le_mul_left _ h2
    _ = (m + 1) ^ w := (add_pow m 1 w).symm

def cb_G {m k : ℕ} (C : Fin k → Fin m → ZMod 2) (p : Finset (Fin m) × (Fin k → ZMod 2)) :
    Finset (Fin k → ZMod 2) :=
  Finset.univ.filter (fun v => ∑ j, v j * p.2 j = 1 ∧ ∀ c ∈ p.1, ∑ j, v j * C j c = 0)

theorem cb_G_mem {m k : ℕ} (C : Fin k → Fin m → ZMod 2)
    (p : Finset (Fin m) × (Fin k → ZMod 2)) (v : Fin k → ZMod 2) :
    v ∈ cb_G C p ↔ (∑ j, v j * p.2 j = 1 ∧ ∀ c ∈ p.1, ∑ j, v j * C j c = 0) := by
  unfold cb_G
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem cb_lin (k : ℕ) (v a b x : Fin k → ZMod 2) :
    ∑ j, (v - a + b) j * x j = ∑ j, v j * x j - ∑ j, a j * x j + ∑ j, b j * x j := by
  simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

theorem cb_exists_test {m k : ℕ} (C : Fin k → Fin m → ZMod 2)
    (p : Finset (Fin m) × (Fin k → ZMod 2))
    (hu : p.2 ∉ Submodule.span (ZMod 2)
      (Set.image (fun (c : Fin m) (j : Fin k) => C j c) (p.1 : Set (Fin m)))) :
    ∃ v0 : Fin k → ZMod 2, v0 ∈ cb_G C p := by
  obtain ⟨f, hfu, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  have hrep : ∀ x : Fin k → ZMod 2,
      f x = ∑ j, f (fun i => if j = i then 1 else 0) * x j := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_eq_mul, mul_comm]
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine ⟨fun j => f (fun i => if j = i then 1 else 0), ?_⟩
  rw [cb_G_mem]
  refine ⟨?_, fun c hc => ?_⟩
  · rw [← hrep]
    rcases h01 (f p.2) with h | h
    · exact absurd h hfu
    · exact h
  · rw [← hrep]
    have hmem : f (fun j => C j c) ∈ Submodule.map f (Submodule.span (ZMod 2)
        (Set.image (fun (c : Fin m) (j : Fin k) => C j c) (p.1 : Set (Fin m)))) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨c, hc, rfl⟩)
    rw [hf] at hmem
    exact (Submodule.mem_bot (ZMod 2)).mp hmem

theorem cb_fibre {m k : ℕ} (C : Fin k → Fin m → ZMod 2)
    (p : Finset (Fin m) × (Fin k → ZMod 2))
    (v0 : Fin k → ZMod 2) (h0 : v0 ∈ cb_G C p) :
    2 ^ k ≤ 2 ^ (p.1.card + 1) * (cb_G C p).card := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin k → ZMod 2) → ZMod 2 × ({c // c ∈ p.1} → ZMod 2),
      ∀ v, φ v = (∑ j, v j * p.2 j, fun c => ∑ j, v j * C j c.1) :=
    ⟨fun v => (∑ j, v j * p.2 j, fun c => ∑ j, v j * C j c.1), fun v => rfl⟩
  obtain ⟨h0u, h0S⟩ := (cb_G_mem C p v0).mp h0
  have hcard : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by simp
  have hcardY : Fintype.card (ZMod 2 × ({c // c ∈ p.1} → ZMod 2)) = 2 ^ (p.1.card + 1) := by
    simp [pow_succ, mul_comm]
  have hfib : ∀ y : ZMod 2 × ({c // c ∈ p.1} → ZMod 2),
      (Finset.univ.filter (fun v => φ v = y)).card ≤ (cb_G C p).card := by
    intro y
    rcases (Finset.univ.filter (fun v => φ v = y)).eq_empty_or_nonempty with he | ⟨vy, hvy⟩
    · rw [he, Finset.card_empty]
      exact Nat.zero_le _
    · have hvy2 : φ vy = y := (Finset.mem_filter.mp hvy).2
      refine Finset.card_le_card_of_injOn (fun v => v - vy + v0) ?_ ?_
      · intro v hv
        have hv2 : φ v = y := (Finset.mem_filter.mp hv).2
        have e : φ v = φ vy := hv2.trans hvy2.symm
        rw [hφ, hφ, Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        show v - vy + v0 ∈ cb_G C p
        rw [cb_G_mem]
        refine ⟨?_, fun c hc => ?_⟩
        · rw [cb_lin, e1, sub_self, zero_add, h0u]
        · have e3 : ∑ j, v j * C j c = ∑ j, vy j * C j c := congrFun e2 ⟨c, hc⟩
          rw [cb_lin, e3, sub_self, zero_add, h0S c hc]
      · intro a _ b _ hab
        have hab2 : a - vy + v0 = b - vy + v0 := hab
        exact sub_left_inj.mp (add_right_cancel hab2)
  calc 2 ^ k = (Finset.univ : Finset (Fin k → ZMod 2)).card := by
        rw [Finset.card_univ, hcard]
    _ = ∑ y : ZMod 2 × ({c // c ∈ p.1} → ZMod 2),
          (Finset.univ.filter (fun v => φ v = y)).card :=
        Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ _)
    _ ≤ ∑ _y : ZMod 2 × ({c // c ∈ p.1} → ZMod 2), (cb_G C p).card :=
        Finset.sum_le_sum (fun y _ => hfib y)
    _ = 2 ^ (p.1.card + 1) * (cb_G C p).card := by
        rw [Finset.sum_const, Finset.card_univ, hcardY, smul_eq_mul]

theorem cb_main (m k w : ℕ) (C : Fin k → Fin m → ZMod 2) :
    ∃ Λ : Finset (Fin k → ZMod 2),
      Λ.card ≤ Nat.ceil ((2 : ℝ) ^ (w + 1) * Real.log 2 *
        ((k : ℝ) + (w : ℝ) * Real.logb 2 ((m : ℝ) + 1))) + 1 ∧
      ∀ (S : Finset (Fin m)) (u : Fin k → ZMod 2), S.card ≤ w →
        u ∉ Submodule.span (ZMod 2) (Set.image (fun (c : Fin m) (j : Fin k) => C j c) (S : Set (Fin m))) →
        ∃ v ∈ Λ, (∑ j : Fin k, v j * u j = 1) ∧ ∀ c ∈ S, ∑ j : Fin k, v j * C j c = 0 := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Finset (Finset (Fin m) × (Fin k → ZMod 2)), ∀ p, p ∈ E ↔
      (p.1.card ≤ w ∧ p.2 ∉ Submodule.span (ZMod 2)
        (Set.image (fun (c : Fin m) (j : Fin k) => C j c) (p.1 : Set (Fin m)))) :=
    ⟨Finset.univ.filter (fun p => p.1.card ≤ w ∧ p.2 ∉ Submodule.span (ZMod 2)
        (Set.image (fun (c : Fin m) (j : Fin k) => C j c) (p.1 : Set (Fin m)))),
      fun p => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  have hT : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by simp
  have hEcard : E.card ≤ 2 ^ k * (m + 1) ^ w := by
    have hsub : E ⊆ (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ w)) ×ˢ
        (Finset.univ : Finset (Fin k → ZMod 2)) := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, ((hE p).mp hp).1⟩, Finset.mem_univ _⟩
    calc E.card ≤ ((Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ w)) ×ˢ
          (Finset.univ : Finset (Fin k → ZMod 2))).card := Finset.card_le_card hsub
      _ = (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ w)).card * 2 ^ k := by
          rw [Finset.card_product, Finset.card_univ, hT]
      _ ≤ (m + 1) ^ w * 2 ^ k := Nat.mul_le_mul_right _ (cb_count_sets m w)
      _ = 2 ^ k * (m + 1) ^ w := mul_comm _ _
  have hEG : ∀ p ∈ E, Fintype.card (Fin k → ZMod 2) ≤ 2 ^ (w + 1) * (cb_G C p).card := by
    intro p hp
    obtain ⟨hw, hu⟩ := (hE p).mp hp
    obtain ⟨v0, h0⟩ := cb_exists_test C p hu
    rw [hT]
    calc 2 ^ k ≤ 2 ^ (p.1.card + 1) * (cb_G C p).card := cb_fibre C p v0 h0
      _ ≤ 2 ^ (w + 1) * (cb_G C p).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hw))
  obtain ⟨Λ0, hΛ0, R, hRE, hR, hb⟩ := cb_greedy2 (cb_G C) (2 ^ (w + 1)) Nat.one_le_two_pow E hEG
    (Nat.ceil ((2 : ℝ) ^ (w + 1) * Real.log 2 *
      ((k : ℝ) + (w : ℝ) * Real.logb 2 ((m : ℝ) + 1))))
  have hcast : ((2 ^ (w + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (w + 1) := by push_cast; ring
  rw [hcast] at hb
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ k * ((m : ℝ) + 1) ^ w := by positivity
  have hD1 : (1 : ℝ) ≤ (2 : ℝ) ^ (w + 1) := one_le_pow₀ (by norm_num)
  have hnN : (E.card : ℝ) ≤ (2 : ℝ) ^ k * ((m : ℝ) + 1) ^ w := by exact_mod_cast hEcard
  have hR1 : R.card ≤ 1 := by
    have hreal : (R.card : ℝ) ≤ 1 := hb.trans (cb_decay E.card _ _ _ hNpos hD1 hnN
      (by rw [cb_logN]; exact Nat.le_ceil _))
    exact_mod_cast hreal
  rcases R.eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · refine ⟨Λ0, Nat.le_succ_of_le hΛ0, ?_⟩
    intro S u hS hu
    have hmem : (S, u) ∈ E := (hE (S, u)).mpr ⟨hS, hu⟩
    by_contra hcon
    have hin : (S, u) ∈ R := by
      refine hR (S, u) hmem (fun t ht htG => hcon ⟨t, ht, ?_⟩)
      exact (cb_G_mem C (S, u) t).mp htG
    rw [hemp] at hin
    exact Finset.notMem_empty _ hin
  · have hxE : x ∈ E := hRE hx
    have hpos : 0 < (cb_G C x).card := by
      have h1 := hEG x hxE
      rw [hT] at h1
      rcases Nat.eq_zero_or_pos (cb_G C x).card with h0 | h0
      · rw [h0, mul_zero] at h1
        have h2 : 0 < 2 ^ k := by positivity
        omega
      · exact h0
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    refine ⟨insert t Λ0, (Finset.card_insert_le t Λ0).trans (Nat.succ_le_succ hΛ0), ?_⟩
    intro S u hS hu
    have hmem : (S, u) ∈ E := (hE (S, u)).mpr ⟨hS, hu⟩
    by_cases hhit : ∃ t2 ∈ Λ0, t2 ∈ cb_G C (S, u)
    · obtain ⟨t2, ht2, htG⟩ := hhit
      exact ⟨t2, Finset.mem_insert_of_mem ht2, (cb_G_mem C (S, u) t2).mp htG⟩
    · have hin : (S, u) ∈ R := hR (S, u) hmem (fun t2 ht2 htG => hhit ⟨t2, ht2, htG⟩)
      have hxeq : (S, u) = x := Finset.card_le_one.mp hR1 _ hin _ hx
      rw [← hxeq] at ht
      exact ⟨t, Finset.mem_insert_self t Λ0, (cb_G_mem C (S, u) t).mp ht⟩

def cc_ev (m : ℕ) (c : Fin m) : Fin (2 * m) :=
  ⟨2 * (c : ℕ), by have := c.isLt; omega⟩

def cc_od (m : ℕ) (c : Fin m) : Fin (2 * m) :=
  ⟨2 * (c : ℕ) + 1, by have := c.isLt; omega⟩

theorem cc_getD (n : ℕ) (y : Fin n → Bool) (i : ℕ) (h : i < n) :
    (List.ofFn y).getD i false = y ⟨i, h⟩ := by
  have hl : i < (List.ofFn y).length := by rw [List.length_ofFn]; exact h
  rw [List.getD_eq_getElem _ _ hl, List.getElem_ofFn]

theorem cc_b1 : ∀ (a b s : Bool), (if s = true then b else a) = true →
    ¬ (a = true ∧ b = true) → s = !a := by decide

theorem cc_b2 : ∀ a b : Bool, (a = true ∨ b = true) →
    (if (!a) = true then b else a) = true := by decide

theorem cc_z2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem cc_weight (m : ℕ) (y : Fin (2 * m) → Bool) :
    (Finset.univ.filter (fun c : Fin m => y (cc_ev m c) = true)).card +
      (Finset.univ.filter (fun c : Fin m => y (cc_od m c) = true)).card ≤
    (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card := by
  classical
  have hie : Function.Injective (cc_ev m) := by
    intro a b hab
    have h : 2 * (a : ℕ) = 2 * (b : ℕ) := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hio : Function.Injective (cc_od m) := by
    intro a b hab
    have h : 2 * (a : ℕ) + 1 = 2 * (b : ℕ) + 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hdis : Disjoint
      ((Finset.univ.filter (fun c : Fin m => y (cc_ev m c) = true)).image (cc_ev m))
      ((Finset.univ.filter (fun c : Fin m => y (cc_od m c) = true)).image (cc_od m)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rw [Finset.mem_image] at hp hq
    obtain ⟨a, _, ha⟩ := hp
    obtain ⟨b, _, hb⟩ := hq
    have h : 2 * (a : ℕ) = 2 * (b : ℕ) + 1 := congrArg Fin.val (ha.trans hb.symm)
    omega
  have hsub :
      ((Finset.univ.filter (fun c : Fin m => y (cc_ev m c) = true)).image (cc_ev m)) ∪
      ((Finset.univ.filter (fun c : Fin m => y (cc_od m c) = true)).image (cc_od m)) ⊆
      Finset.univ.filter (fun p : Fin (2 * m) => y p = true) := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact (Finset.mem_filter.mp ha).2
    · exact (Finset.mem_filter.mp ha).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hie,
    Finset.card_image_of_injective _ hio] at hc
  exact hc

theorem cc_cardS (m w : ℕ) (y : Fin (2 * m) → Bool)
    (hhi : (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card ≤ m + w)
    (hnd : ∀ c : Fin m, y (cc_ev m c) = true ∨ y (cc_od m c) = true) :
    (Finset.univ.filter
      (fun c : Fin m => y (cc_ev m c) = true ∧ y (cc_od m c) = true)).card ≤ w := by
  classical
  have h1 := cc_weight m y
  have h2 := Finset.card_union_add_card_inter
    (Finset.univ.filter (fun c : Fin m => y (cc_ev m c) = true))
    (Finset.univ.filter (fun c : Fin m => y (cc_od m c) = true))
  rw [← Finset.filter_or, ← Finset.filter_and] at h2
  have h3 : Finset.univ.filter
      (fun c : Fin m => y (cc_ev m c) = true ∨ y (cc_od m c) = true) = Finset.univ :=
    Finset.filter_true_of_mem (fun c _ => hnd c)
  rw [h3, Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem cc_core (m k w : ℕ) (C : Fin k → Fin m → ZMod 2) (t : Fin k → ZMod 2)
    (Λ : Finset (Fin k → ZMod 2))
    (hΛ : ∀ (S : Finset (Fin m)) (u : Fin k → ZMod 2), S.card ≤ w →
        u ∉ Submodule.span (ZMod 2)
          (Set.image (fun (c : Fin m) (j : Fin k) => C j c) (S : Set (Fin m))) →
        ∃ v ∈ Λ, (∑ j : Fin k, v j * u j = 1) ∧ ∀ c ∈ S, ∑ j : Fin k, v j * C j c = 0)
    (e o : Fin m → Bool)
    (hS : (Finset.univ.filter (fun c : Fin m => e c = true ∧ o c = true)).card ≤ w)
    (hnd : ∀ c : Fin m, e c = true ∨ o c = true)
    (hev : ∀ v ∈ Λ, ∃ s : Fin m → Bool,
        ∑ c : Fin m, (∑ j : Fin k, v j * C j c) * (if s c = true then 1 else 0) =
          ∑ j : Fin k, v j * t j ∧
        ∀ c : Fin m, (if s c = true then o c else e c) = true) :
    ∃ s : Fin m → Bool,
      (∀ j : Fin k, ∑ c : Fin m, C j c * (if s c = true then 1 else 0) = t j) ∧
      ∀ c : Fin m, (if s c = true then o c else e c) = true := by
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Fin m),
      S = Finset.univ.filter (fun c : Fin m => e c = true ∧ o c = true) := ⟨_, rfl⟩
  rw [← hSdef] at hS
  have hmemS : ∀ c, c ∈ S ↔ (e c = true ∧ o c = true) := by
    intro c
    rw [hSdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨s0, hs0def⟩ : ∃ s0 : Fin m → Bool, ∀ c, s0 c = !(e c) :=
    ⟨fun c => !(e c), fun _ => rfl⟩
  have hs0 : ∀ c, (if s0 c = true then o c else e c) = true := by
    intro c
    rw [hs0def c]
    exact cc_b2 _ _ (hnd c)
  have hag : ∀ s : Fin m → Bool, (∀ c, (if s c = true then o c else e c) = true) →
      ∀ c, c ∉ S → s c = s0 c := by
    intro s hs c hc
    rw [hs0def c]
    exact cc_b1 _ _ _ (hs c) (fun h => hc ((hmemS c).mpr h))
  have hs0S : ∀ c, c ∈ S → s0 c = false := by
    intro c hc
    rw [hs0def c, ((hmemS c).mp hc).1]
    rfl
  obtain ⟨u, hudef⟩ : ∃ u : Fin k → ZMod 2,
      ∀ j, u j = t j - ∑ c : Fin m, C j c * (if s0 c = true then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  by_cases hu : u ∈ Submodule.span (ZMod 2)
      (Set.image (fun (c : Fin m) (j : Fin k) => C j c) (S : Set (Fin m)))
  · rw [Finsupp.mem_span_image_iff_linearCombination] at hu
    obtain ⟨l, hl, hlu⟩ := hu
    rw [Finsupp.mem_supported] at hl
    have hl' : l.support ⊆ S := by exact_mod_cast hl
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlu
    have hsum : ∀ j, ∑ c ∈ S, l c * C j c = u j := by
      intro j
      have h0 : (∑ c ∈ l.support, l c • (fun (j : Fin k) => C j c)) j = u j :=
        congrFun hlu j
      rw [Finset.sum_apply] at h0
      rw [← h0]
      symm
      refine (Finset.sum_subset hl' ?_).trans (Finset.sum_congr rfl (fun c _ => rfl))
      intro c _ hc
      rw [Finsupp.notMem_support_iff] at hc
      simp [hc]
    refine ⟨fun c => if c ∈ S ∧ l c = 1 then true else s0 c, ?_, ?_⟩
    · intro j
      have hterm : ∀ c : Fin m,
          C j c * (if (if c ∈ S ∧ l c = 1 then true else s0 c) = true
            then (1 : ZMod 2) else 0) =
          C j c * (if s0 c = true then 1 else 0) +
            (if c ∈ S then l c * C j c else 0) := by
        intro c
        by_cases hc : c ∈ S
        · rcases cc_z2 (l c) with h | h
          · simp [hc, h, hs0S c hc]
          · simp [hc, h, hs0S c hc]
        · simp [hc]
      have hfin : ∑ c : Fin m, (if c ∈ S then l c * C j c else 0) =
          ∑ c ∈ S, l c * C j c := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      calc ∑ c : Fin m, C j c * (if (if c ∈ S ∧ l c = 1 then true else s0 c) = true
              then (1 : ZMod 2) else 0)
          = ∑ c : Fin m, (C j c * (if s0 c = true then 1 else 0) +
              (if c ∈ S then l c * C j c else 0)) :=
            Finset.sum_congr rfl (fun c _ => hterm c)
        _ = t j := by
            rw [Finset.sum_add_distrib, hfin, hsum j, hudef j]
            ring
    · intro c
      show (if (if c ∈ S ∧ l c = 1 then true else s0 c) = true then o c else e c) = true
      by_cases hc : c ∈ S ∧ l c = 1
      · rw [ite_eq_left hc, ite_eq_left rfl]
        exact ((hmemS c).mp hc.1).2
      · rw [ite_eq_right hc]
        exact hs0 c
  · obtain ⟨v, hvΛ, hvu, hvS⟩ := hΛ S u hS hu
    obtain ⟨s, hsum, hon⟩ := hev v hvΛ
    have h1 : ∑ c : Fin m, (∑ j : Fin k, v j * C j c) *
          (if s c = true then (1 : ZMod 2) else 0) =
        ∑ c : Fin m, (∑ j : Fin k, v j * C j c) *
          (if s0 c = true then (1 : ZMod 2) else 0) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : c ∈ S
      · rw [hvS c hc, zero_mul, zero_mul]
      · rw [hag s hon c hc]
    have h2 : ∑ c : Fin m, (∑ j : Fin k, v j * C j c) *
          (if s0 c = true then (1 : ZMod 2) else 0) =
        ∑ j : Fin k, v j *
          ∑ c : Fin m, C j c * (if s0 c = true then (1 : ZMod 2) else 0) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun c _ => ?_))
      ring
    have h3 : ∑ j : Fin k, v j * u j = ∑ j : Fin k, v j * t j -
        ∑ j : Fin k, v j *
          ∑ c : Fin m, C j c * (if s0 c = true then (1 : ZMod 2) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hudef j]
      ring
    rw [h3, ← hsum, h1, h2, sub_self] at hvu
    exact absurd hvu (by decide)

theorem cc_main (m k w : ℕ) (C : Fin k → Fin m → ZMod 2) (t : Fin k → ZMod 2)
    (Λ : Finset (Fin k → ZMod 2))
    (hΛ : ∀ (S : Finset (Fin m)) (u : Fin k → ZMod 2), S.card ≤ w →
        u ∉ Submodule.span (ZMod 2) (Set.image (fun (c : Fin m) (j : Fin k) => C j c) (S : Set (Fin m))) →
        ∃ v ∈ Λ, (∑ j : Fin k, v j * u j = 1) ∧ ∀ c ∈ S, ∑ j : Fin k, v j * C j c = 0)
    (y : Fin (2 * m) → Bool)
    (hlo : m ≤ (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card)
    (hhi : (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card ≤ m + w)
    (hnd : ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ)) false = true ∨
          (List.ofFn y).getD (2 * (c : ℕ) + 1) false = true)
    (hev : ∀ v ∈ Λ, ∃ s : Fin m → Bool,
        ∑ c : Fin m, (∑ j : Fin k, v j * C j c) * (if s c = true then 1 else 0) = ∑ j : Fin k, v j * t j ∧
        ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true) :
    ∃ s : Fin m → Bool,
      (∀ j : Fin k, ∑ c : Fin m, C j c * (if s c = true then 1 else 0) = t j) ∧
      ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true := by
  have hY0 : ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ)) false = y (cc_ev m c) :=
    fun c => cc_getD (2 * m) y (2 * (c : ℕ)) (cc_ev m c).isLt
  have hY1 : ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + 1) false = y (cc_od m c) :=
    fun c => cc_getD (2 * m) y (2 * (c : ℕ) + 1) (cc_od m c).isLt
  have hYs : ∀ (c : Fin m) (b : Bool),
      (List.ofFn y).getD (2 * (c : ℕ) + (if b = true then 1 else 0)) false =
        (if b = true then y (cc_od m c) else y (cc_ev m c)) := by
    intro c b
    cases b
    · exact hY0 c
    · exact hY1 c
  have hnd' : ∀ c : Fin m, y (cc_ev m c) = true ∨ y (cc_od m c) = true := by
    intro c
    rw [← hY0 c, ← hY1 c]
    exact hnd c
  have hev' : ∀ v ∈ Λ, ∃ s : Fin m → Bool,
      ∑ c : Fin m, (∑ j : Fin k, v j * C j c) * (if s c = true then 1 else 0) =
        ∑ j : Fin k, v j * t j ∧
      ∀ c : Fin m, (if s c = true then y (cc_od m c) else y (cc_ev m c)) = true := by
    intro v hv
    obtain ⟨s, h1, h2⟩ := hev v hv
    exact ⟨s, h1, fun c => (hYs c (s c)).symm.trans (h2 c)⟩
  obtain ⟨s, h1, h2⟩ := cc_core m k w C t Λ hΛ (fun c => y (cc_ev m c))
    (fun c => y (cc_od m c)) (cc_cardS m w y hhi hnd') hnd' hev'
  exact ⟨s, h1, fun c => (hYs c (s c)).trans (h2 c)⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ca_step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem ca_step_len (w : List Bool) (g : Gate) : (ca_step w g).length = w.length + 1 := by
  simp [ca_step]

theorem ca_step_keep (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (ca_step w g).getD i false = w.getD i false := by
  simp [ca_step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem ca_step_last (w : List Bool) (g : Gate) :
    (ca_step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [ca_step, List.getD_eq_getElem?_getD]

theorem ca_step_or (w : List Bool) (s l : ℕ) :
    (ca_step w ⟨GateOp.or, [s, l]⟩).getD w.length false = (w.getD s false || w.getD l false) := by
  rw [ca_step_last]; simp [GateOp.eval]

theorem ca_step_and (w : List Bool) (s l : ℕ) :
    (ca_step w ⟨GateOp.and, [s, l]⟩).getD w.length false = (w.getD s false && w.getD l false) := by
  rw [ca_step_last]; simp [GateOp.eval]

theorem ca_gate_spec (w : List Bool) (b : ℕ) (g : Gate) (hw : w.length = b) :
    (ca_step w g).length = b + 1 ∧
    (∀ i, i < b → (ca_step w g).getD i false = w.getD i false) ∧
    (ca_step w g).getD b false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hw
  exact ⟨ca_step_len _ _, fun i hi => ca_step_keep _ _ i hi, ca_step_last _ _⟩

theorem ca_and_spec (w : List Bool) (b s l : ℕ) (hw : w.length = b) :
    (ca_step w ⟨GateOp.and, [s, l]⟩).length = b + 1 ∧
    (∀ i, i < b → (ca_step w ⟨GateOp.and, [s, l]⟩).getD i false = w.getD i false) ∧
    (ca_step w ⟨GateOp.and, [s, l]⟩).getD b false = (w.getD s false && w.getD l false) := by
  subst hw
  exact ⟨ca_step_len _ _, fun i hi => ca_step_keep _ _ i hi, ca_step_and w s l⟩

theorem ca_or_spec (w : List Bool) (b s l : ℕ) (hw : w.length = b) :
    (ca_step w ⟨GateOp.or, [s, l]⟩).length = b + 1 ∧
    (∀ i, i < b → (ca_step w ⟨GateOp.or, [s, l]⟩).getD i false = w.getD i false) ∧
    (ca_step w ⟨GateOp.or, [s, l]⟩).getD b false = (w.getD s false || w.getD l false) := by
  subst hw
  exact ⟨ca_step_len _ _, fun i hi => ca_step_keep _ _ i hi, ca_step_or w s l⟩

def ca_blk (p0 p1 q0 q1 i0 i1 b : ℕ) : List Gate :=
  [⟨GateOp.and, [p0, i0]⟩, ⟨GateOp.and, [q0, i1]⟩, ⟨GateOp.and, [p1, i0]⟩, ⟨GateOp.and, [q1, i1]⟩,
   ⟨GateOp.or, [b, b + 1]⟩, ⟨GateOp.or, [b + 2, b + 3]⟩]

theorem ca_blk_spec (w : List Bool) (b p0 p1 q0 q1 i0 i1 : ℕ) (hw : w.length = b)
    (hp1 : p1 < b) (hq0 : q0 < b) (hq1 : q1 < b) (hi0 : i0 < b) (hi1 : i1 < b) :
    ((ca_blk p0 p1 q0 q1 i0 i1 b).foldl ca_step w).length = b + 6 ∧
    (∀ i, i < b → ((ca_blk p0 p1 q0 q1 i0 i1 b).foldl ca_step w).getD i false = w.getD i false) ∧
    ((ca_blk p0 p1 q0 q1 i0 i1 b).foldl ca_step w).getD (b + 4) false =
      (w.getD p0 false && w.getD i0 false || w.getD q0 false && w.getD i1 false) ∧
    ((ca_blk p0 p1 q0 q1 i0 i1 b).foldl ca_step w).getD (b + 5) false =
      (w.getD p1 false && w.getD i0 false || w.getD q1 false && w.getD i1 false) := by
  simp only [ca_blk, List.foldl_cons, List.foldl_nil]
  obtain ⟨l1, k1, n1⟩ := ca_and_spec w b p0 i0 hw
  generalize ca_step w ⟨GateOp.and, [p0, i0]⟩ = w1 at l1 k1 n1 ⊢
  obtain ⟨l2, k2, n2⟩ := ca_and_spec w1 (b + 1) q0 i1 l1
  generalize ca_step w1 ⟨GateOp.and, [q0, i1]⟩ = w2 at l2 k2 n2 ⊢
  obtain ⟨l3, k3, n3⟩ := ca_and_spec w2 (b + 2) p1 i0 (by omega)
  generalize ca_step w2 ⟨GateOp.and, [p1, i0]⟩ = w3 at l3 k3 n3 ⊢
  obtain ⟨l4, k4, n4⟩ := ca_and_spec w3 (b + 3) q1 i1 (by omega)
  generalize ca_step w3 ⟨GateOp.and, [q1, i1]⟩ = w4 at l4 k4 n4 ⊢
  obtain ⟨l5, k5, n5⟩ := ca_or_spec w4 (b + 4) b (b + 1) (by omega)
  generalize ca_step w4 ⟨GateOp.or, [b, b + 1]⟩ = w5 at l5 k5 n5 ⊢
  obtain ⟨l6, k6, n6⟩ := ca_or_spec w5 (b + 5) (b + 2) (b + 3) (by omega)
  generalize ca_step w5 ⟨GateOp.or, [b + 2, b + 3]⟩ = w6 at l6 k6 n6 ⊢
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i hi
    rw [k6 i (by omega), k5 i (by omega), k4 i (by omega), k3 i (by omega), k2 i (by omega), k1 i hi]
  · rw [k6 (b + 4) (by omega), n5, k4 b (by omega), k3 b (by omega), k2 b (by omega), n1,
      k4 (b + 1) (by omega), k3 (b + 1) (by omega), n2, k1 q0 hq0, k1 i1 hi1]
  · rw [n6, k5 (b + 2) (by omega), k4 (b + 2) (by omega), n3, k5 (b + 3) (by omega), n4,
      k2 p1 (by omega), k1 p1 hp1, k2 i0 (by omega), k1 i0 hi0,
      k3 q1 (by omega), k2 q1 (by omega), k1 q1 hq1, k3 i1 (by omega), k2 i1 (by omega), k1 i1 hi1]

theorem ca_blk_mono (p0 p1 q0 q1 i0 i1 b : ℕ) : ∀ g ∈ ca_blk p0 p1 q0 q1 i0 i1 b,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [ca_blk, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def ca_blk0 (a0 : ZMod 2) : List Gate :=
  if a0 = 0 then [⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, []⟩] else [⟨GateOp.or, [0, 0]⟩, ⟨GateOp.or, [1, 1]⟩]

theorem ca_blk0_mono (a0 : ZMod 2) : ∀ g ∈ ca_blk0 a0,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  unfold ca_blk0 at hg
  split at hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp

def ca_gates (m : ℕ) (a : ℕ → ZMod 2) : ℕ → List Gate
  | 0 => ca_blk0 (a 0)
  | c + 1 => ca_gates m a c ++
      ca_blk (2 * m + 6 * c) (2 * m + 6 * c + 1) (2 * m + 6 * c + (a (c + 1)).val)
        (2 * m + 6 * c + (1 + a (c + 1)).val) (2 * (c + 1)) (2 * (c + 1) + 1) (2 * m + 6 * c + 2)

theorem ca_gates_mono (m : ℕ) (a : ℕ → ZMod 2) : ∀ c, ∀ g ∈ ca_gates m a c,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro c
  induction c with
  | zero =>
    intro g hg
    exact ca_blk0_mono (a 0) g hg
  | succ c ih =>
    intro g hg
    simp only [ca_gates, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ih g hg
    · exact ca_blk_mono _ _ _ _ _ _ _ g hg

theorem ca_gates_length (m : ℕ) (a : ℕ → ZMod 2) : ∀ c, (ca_gates m a c).length = 6 * c + 2 := by
  intro c
  induction c with
  | zero =>
    simp only [ca_gates, ca_blk0]
    split <;> rfl
  | succ c ih =>
    simp only [ca_gates, List.length_append, ih, ca_blk, List.length_cons, List.length_nil]
    omega

def ca_R (L : List Bool) (a : ℕ → ZMod 2) (c : ℕ) (π : ZMod 2) : Prop :=
  ∃ s : ℕ → Bool, (∑ i ∈ Finset.range (c + 1), a i * (if s i = true then 1 else 0)) = π ∧
    ∀ i, i ≤ c → L.getD (2 * i + (if s i = true then 1 else 0)) false = true

theorem ca_R_zero (L : List Bool) (a : ℕ → ZMod 2) (π : ZMod 2) :
    ca_R L a 0 π ↔ (π = 0 ∧ L.getD 0 false = true) ∨ (π = a 0 ∧ L.getD 1 false = true) := by
  unfold ca_R
  constructor
  · rintro ⟨s, hs, hall⟩
    have h0 := hall 0 (le_refl 0)
    rw [Finset.sum_range_one] at hs
    cases hb : s 0
    · rw [hb] at hs h0
      left
      exact ⟨by simpa using hs.symm, by simpa using h0⟩
    · rw [hb] at hs h0
      right
      exact ⟨by simpa using hs.symm, by simpa using h0⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · refine ⟨fun _ => false, by simp, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using h
    · refine ⟨fun _ => true, by simp, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using h

theorem ca_R_ext (L : List Bool) (a : ℕ → ZMod 2) (c : ℕ) (ρ : ZMod 2) (v : Bool)
    (h : ca_R L a c ρ) (hv : L.getD (2 * (c + 1) + (if v = true then 1 else 0)) false = true) :
    ca_R L a (c + 1) (ρ + a (c + 1) * (if v = true then 1 else 0)) := by
  unfold ca_R at h ⊢
  obtain ⟨s, hs, hall⟩ := h
  refine ⟨fun i => if i = c + 1 then v else s i, ?_, ?_⟩
  · have e : ∑ i ∈ Finset.range (c + 1),
        a i * (if (if i = c + 1 then v else s i) = true then 1 else 0) = ρ := by
      rw [← hs]
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ c + 1 := by
        have := Finset.mem_range.1 hi
        omega
      rw [ite_eq_right hne]
    show ∑ i ∈ Finset.range (c + 1 + 1),
        a i * (if (if i = c + 1 then v else s i) = true then 1 else 0) =
      ρ + a (c + 1) * (if v = true then 1 else 0)
    rw [Finset.sum_range_succ, e, ite_eq_left (rfl : c + 1 = c + 1)]
  · intro i hi
    show L.getD (2 * i + (if (if i = c + 1 then v else s i) = true then 1 else 0)) false = true
    by_cases hic : i = c + 1
    · rw [ite_eq_left hic, hic]
      exact hv
    · rw [ite_eq_right hic]
      exact hall i (by omega)

theorem ca_R_succ (L : List Bool) (a : ℕ → ZMod 2) (c : ℕ) (π : ZMod 2) :
    ca_R L a (c + 1) π ↔
      (ca_R L a c π ∧ L.getD (2 * (c + 1)) false = true) ∨
      (ca_R L a c (π + a (c + 1)) ∧ L.getD (2 * (c + 1) + 1) false = true) := by
  constructor
  · intro h
    unfold ca_R at h
    obtain ⟨s, hs, hall⟩ := h
    have h0 := hall (c + 1) (le_refl _)
    rw [Finset.sum_range_succ] at hs
    cases hb : s (c + 1)
    · rw [hb] at hs h0
      left
      have hR : ca_R L a c π := by
        unfold ca_R
        exact ⟨s, by simpa using hs, fun i hi => hall i (by omega)⟩
      exact ⟨hR, by simpa using h0⟩
    · rw [hb] at hs h0
      right
      have hx : ∀ x y z : ZMod 2, x + y = z → x = z + y := by decide
      have hR : ca_R L a c (π + a (c + 1)) := by
        unfold ca_R
        exact ⟨s, hx _ _ _ (by simpa using hs), fun i hi => hall i (by omega)⟩
      exact ⟨hR, by simpa using h0⟩
  · rintro (⟨h, h0⟩ | ⟨h, h1⟩)
    · have h2 := ca_R_ext L a c π false h (by simpa using h0)
      have e : π + a (c + 1) * (if false = true then 1 else 0) = π := by simp
      rw [e] at h2
      exact h2
    · have h2 := ca_R_ext L a c (π + a (c + 1)) true h (by simpa using h1)
      have hx : ∀ x y : ZMod 2, x + y + y = x := by decide
      have e : π + a (c + 1) + a (c + 1) * (if true = true then 1 else 0) = π := by
        rw [ite_eq_left rfl, mul_one]
        exact hx _ _
      rw [e] at h2
      exact h2

theorem ca_sel (w : List Bool) (p : ℕ) (P : ZMod 2 → Prop)
    (h0 : w.getD p false = true ↔ P 0) (h1 : w.getD (p + 1) false = true ↔ P 1) :
    ∀ π : ZMod 2, (w.getD (p + π.val) false = true ↔ P π) := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have v1 : (1 : ZMod 2).val = 1 := by decide
  intro π
  rcases hx π with rfl | rfl
  · rw [ZMod.val_zero]
    exact h0
  · rw [v1]
    exact h1

theorem ca_inv (m : ℕ) (a : ℕ → ZMod 2) (L : List Bool) (hL : L.length = 2 * m) :
    ∀ c, c < m →
      ((ca_gates m a c).foldl ca_step L).length = 2 * m + 6 * c + 2 ∧
      (∀ i, i < 2 * m → ((ca_gates m a c).foldl ca_step L).getD i false = L.getD i false) ∧
      (((ca_gates m a c).foldl ca_step L).getD (2 * m + 6 * c) false = true ↔ ca_R L a c 0) ∧
      (((ca_gates m a c).foldl ca_step L).getD (2 * m + 6 * c + 1) false = true ↔ ca_R L a c 1) := by
  intro c
  induction c with
  | zero =>
    intro hc
    have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases hx (a 0) with ha | ha
    · simp only [ca_gates, ca_blk0, ite_eq_left ha, List.foldl_cons, List.foldl_nil, Nat.mul_zero,
        Nat.add_zero]
      obtain ⟨l1, k1, n1⟩ := ca_or_spec L (2 * m) 0 1 hL
      generalize ca_step L ⟨GateOp.or, [0, 1]⟩ = w1 at l1 k1 n1 ⊢
      obtain ⟨l2, k2, n2⟩ := ca_gate_spec w1 (2 * m + 1) ⟨GateOp.or, []⟩ l1
      generalize ca_step w1 ⟨GateOp.or, []⟩ = w2 at l2 k2 n2 ⊢
      have n2f : w2.getD (2 * m + 1) false = false := by
        rw [n2]
        rfl
      refine ⟨by omega, fun i hi => by rw [k2 i (by omega), k1 i hi], ?_, ?_⟩
      · rw [k2 (2 * m) (by omega), n1, ca_R_zero, ha, Bool.or_eq_true]
        constructor
        · rintro (h | h)
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩
        · rintro (⟨-, h⟩ | ⟨-, h⟩)
          · exact Or.inl h
          · exact Or.inr h
      · rw [n2f, ca_R_zero, ha]
        constructor
        · intro h
          exact absurd h Bool.false_ne_true
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact absurd h h10
          · exact absurd h h10
    · have hne : ¬ a 0 = 0 := by
        rw [ha]
        exact h10
      simp only [ca_gates, ca_blk0, ite_eq_right hne, List.foldl_cons, List.foldl_nil, Nat.mul_zero,
        Nat.add_zero]
      obtain ⟨l1, k1, n1⟩ := ca_or_spec L (2 * m) 0 0 hL
      generalize ca_step L ⟨GateOp.or, [0, 0]⟩ = w1 at l1 k1 n1 ⊢
      obtain ⟨l2, k2, n2⟩ := ca_or_spec w1 (2 * m + 1) 1 1 l1
      generalize ca_step w1 ⟨GateOp.or, [1, 1]⟩ = w2 at l2 k2 n2 ⊢
      refine ⟨by omega, fun i hi => by rw [k2 i (by omega), k1 i hi], ?_, ?_⟩
      · rw [k2 (2 * m) (by omega), n1, ca_R_zero, ha, Bool.or_eq_true]
        constructor
        · rintro (h | h)
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inl ⟨rfl, h⟩
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact Or.inl h
          · exact absurd h h01
      · rw [n2, k1 1 (by omega), ca_R_zero, ha, Bool.or_eq_true]
        constructor
        · rintro (h | h)
          · exact Or.inr ⟨rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h h10
          · exact Or.inl h
  | succ c ih =>
    intro hc
    obtain ⟨lw, kw, r0, r1⟩ := ih (by omega)
    simp only [ca_gates, List.foldl_append]
    generalize List.foldl ca_step L (ca_gates m a c) = w at lw kw r0 r1 ⊢
    have sel := ca_sel w (2 * m + 6 * c) (ca_R L a c) r0 r1
    have hv0 := ZMod.val_lt (a (c + 1))
    have hv1 := ZMod.val_lt (1 + a (c + 1))
    obtain ⟨l', k', n0, n1⟩ := ca_blk_spec w (2 * m + 6 * c + 2) (2 * m + 6 * c) (2 * m + 6 * c + 1)
      (2 * m + 6 * c + (a (c + 1)).val) (2 * m + 6 * c + (1 + a (c + 1)).val) (2 * (c + 1))
      (2 * (c + 1) + 1) lw (by omega) (by omega) (by omega) (by omega) (by omega)
    have e0 : 2 * m + 6 * (c + 1) = 2 * m + 6 * c + 2 + 4 := by omega
    have e1 : 2 * m + 6 * (c + 1) + 1 = 2 * m + 6 * c + 2 + 5 := by omega
    refine ⟨by omega, fun i hi => by rw [k' i (by omega), kw i hi], ?_, ?_⟩
    · rw [e0, n0, ca_R_succ, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, r0, sel,
        kw (2 * (c + 1)) (by omega), kw (2 * (c + 1) + 1) (by omega), zero_add]
    · rw [e1, n1, ca_R_succ, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, r1, sel,
        kw (2 * (c + 1)) (by omega), kw (2 * (c + 1) + 1) (by omega)]

def ca_ext (m : ℕ) (a : Fin m → ZMod 2) (i : ℕ) : ZMod 2 :=
  if h : i < m then a ⟨i, h⟩ else 0

theorem ca_R_fin (k : ℕ) (a : Fin (k + 1) → ZMod 2) (L : List Bool) (β : ZMod 2) :
    ca_R L (ca_ext (k + 1) a) k β ↔
      ∃ s : Fin (k + 1) → Bool,
        ∑ c : Fin (k + 1), a c * (if s c = true then 1 else 0) = β ∧
        ∀ c : Fin (k + 1), L.getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true := by
  have key : ∀ t : ℕ → Bool, ∑ c : Fin (k + 1), a c * (if t c = true then 1 else 0) =
      ∑ i ∈ Finset.range (k + 1), ca_ext (k + 1) a i * (if t i = true then 1 else 0) := by
    intro t
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro c _
    unfold ca_ext
    rw [dite_eq_left c.isLt]
  unfold ca_R
  constructor
  · rintro ⟨s, hs, hall⟩
    exact ⟨fun c => s c, (key s).trans hs, fun c => hall c (by have := c.isLt; omega)⟩
  · rintro ⟨s, hs, hall⟩
    have ht : ∀ c : Fin (k + 1), (if h : (c : ℕ) < k + 1 then s ⟨c, h⟩ else false) = s c :=
      fun c => by rw [dite_eq_left c.isLt]
    refine ⟨fun i => if h : i < k + 1 then s ⟨i, h⟩ else false, ?_, ?_⟩
    · have e1 := key (fun i => if h : i < k + 1 then s ⟨i, h⟩ else false)
      simp only [ht] at e1
      exact e1.symm.trans hs
    · intro i hi
      have h2 := hall ⟨i, by omega⟩
      show L.getD (2 * i + (if (if h : i < k + 1 then s ⟨i, h⟩ else false) = true then 1 else 0))
        false = true
      rw [dite_eq_left (by omega : i < k + 1)]
      exact h2

theorem ca_main (m : ℕ) (hm : 1 ≤ m) (a : Fin m → ZMod 2) (β : ZMod 2) :
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ 4 * m ^ 2 ∧
      ∀ y : Fin (2 * m) → Bool, (M.eval (List.ofFn y) = true ↔
        ∃ s : Fin m → Bool,
          ∑ c : Fin m, a c * (if s c = true then 1 else 0) = β ∧
          ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨⟨ca_gates (k + 1) (ca_ext (k + 1) a) k, 2 * (k + 1) + 6 * k + β.val⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := ca_gates_mono (k + 1) (ca_ext (k + 1) a) k g hg
    exact ⟨by rcases h1 with h | h <;> simp [h], h2⟩
  · have h1 := ca_gates_length (k + 1) (ca_ext (k + 1) a) k
    have h2 : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
    show (ca_gates (k + 1) (ca_ext (k + 1) a) k).length ≤ 4 * (k + 1) ^ 2
    rw [h1, h2]
    omega
  · intro y
    have hL : (List.ofFn y).length = 2 * (k + 1) := List.length_ofFn
    obtain ⟨-, -, r0, r1⟩ := ca_inv (k + 1) (ca_ext (k + 1) a) (List.ofFn y) hL k (by omega)
    have heval : Circuit.eval ⟨ca_gates (k + 1) (ca_ext (k + 1) a) k, 2 * (k + 1) + 6 * k + β.val⟩
        (List.ofFn y) =
        ((ca_gates (k + 1) (ca_ext (k + 1) a) k).foldl ca_step (List.ofFn y)).getD
          (2 * (k + 1) + 6 * k + β.val) false := rfl
    rw [heval, ca_sel _ _ (ca_R (List.ofFn y) (ca_ext (k + 1) a) k) r0 r1 β]
    exact ca_R_fin k a (List.ofFn y) β

end PEqualNP.Outside.L_clb_533

open PEqualNP.Outside.L_clb_533 in
theorem PEqualNP.Outside.L_clb_533 : ∀ (m k w : ℕ) (C : Fin k → Fin m → ZMod 2) (t : Fin k → ZMod 2),
  1 ≤ m → 1 ≤ k →
  ∃ Λ : Finset (Fin k → ZMod 2),
    Λ.card ≤ Nat.ceil ((2 : ℝ) ^ (w + 1) * Real.log 2 *
      ((k : ℝ) + (w : ℝ) * Real.logb 2 ((m : ℝ) + 1))) + 1 ∧
    (∀ y : Fin (2 * m) → Bool,
      (∃ s : Fin m → Bool,
        (∀ j : Fin k, ∑ c : Fin m, C j c * (if s c = true then 1 else 0) = t j) ∧
        ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true) →
      (∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ)) false = true ∨
          (List.ofFn y).getD (2 * (c : ℕ) + 1) false = true) ∧
      ∀ v ∈ Λ, ∃ s : Fin m → Bool,
        ∑ c : Fin m, (∑ j : Fin k, v j * C j c) * (if s c = true then 1 else 0) = ∑ j : Fin k, v j * t j ∧
        ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true) ∧
    (∀ y : Fin (2 * m) → Bool,
      m ≤ (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card →
      (Finset.univ.filter (fun p : Fin (2 * m) => y p = true)).card ≤ m + w →
      (∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ)) false = true ∨
          (List.ofFn y).getD (2 * (c : ℕ) + 1) false = true) →
      (∀ v ∈ Λ, ∃ s : Fin m → Bool,
        ∑ c : Fin m, (∑ j : Fin k, v j * C j c) * (if s c = true then 1 else 0) = ∑ j : Fin k, v j * t j ∧
        ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true) →
      ∃ s : Fin m → Bool,
        (∀ j : Fin k, ∑ c : Fin m, C j c * (if s c = true then 1 else 0) = t j) ∧
        ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true) ∧
    ∀ v : Fin k → ZMod 2, ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ 4 * m ^ 2 ∧
      ∀ y : Fin (2 * m) → Bool, M.eval (List.ofFn y) = true ↔
        ∃ s : Fin m → Bool,
          ∑ c : Fin m, (∑ j : Fin k, v j * C j c) * (if s c = true then 1 else 0) = ∑ j : Fin k, v j * t j ∧
          ∀ c : Fin m, (List.ofFn y).getD (2 * (c : ℕ) + (if s c = true then 1 else 0)) false = true := by
  intro m k w C t hm hk
  obtain ⟨Λ, hcard, hΛ⟩ := cb_main m k w C
  refine ⟨Λ, hcard, ?_, ?_, ?_⟩
  · intro y hF
    obtain ⟨s, hs, hsel⟩ := hF
    refine ⟨fun c => ?_, fun v _ => ⟨s, ?_, hsel⟩⟩
    · have h := hsel c
      cases hsc : s c
      · left
        rw [hsc] at h
        simpa using h
      · right
        rw [hsc] at h
        simpa using h
    · simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, hs j]
  · intro y hlo hhi hnd hev
    exact cc_main m k w C t Λ hΛ y hlo hhi hnd hev
  · intro v
    exact ca_main m hm (fun c => ∑ j : Fin k, v j * C j c) (∑ j : Fin k, v j * t j)

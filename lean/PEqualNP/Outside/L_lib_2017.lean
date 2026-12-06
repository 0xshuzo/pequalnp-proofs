import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2017_aux

open Classical

abbrev Msk (k : Nat) := Finset (Fin k × Bool)

def pinsP {k : Nat} (w : Fin k → Bool) (p : Msk k) : Prop := ∀ f ∈ p, w f.1 = f.2

def cons {k : Nat} (p : Msk k) : Prop := ∃ w, pinsP w p

noncomputable def cnt {k : Nat} (p : Msk k) : ℕ :=
  (Finset.univ.filter (fun π : (Fin k → Bool) × Fin k => (π.2, π.1 π.2) ∈ p ∧ pinsP π.1 p)).card

def dom {k : Nat} (p : Msk k) : Finset (Fin k) := p.image Prod.fst

noncomputable def Lw (k h : Nat) : Finset (Msk k) :=
  Finset.univ.filter (fun q : Msk k => cons q ∧ 1 ≤ q.card ∧ q.card < h)

lemma card_dom {k : Nat} {p : Msk k} (hp : cons p) : (dom p).card = p.card := by
  obtain ⟨w, hw⟩ := hp
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have e1 := hw x hx
  have e2 := hw y hy
  have hxy' : x.1 = y.1 := hxy
  refine Prod.ext hxy' ?_
  rw [← e1, ← e2, hxy']

lemma mem_iff {k : Nat} {p : Msk k} {w : Fin k → Bool} (hw : pinsP w p) {j : Fin k}
    (hj : j ∈ dom p) (b : Bool) : (j, b) ∈ p ↔ b = w j := by
  obtain ⟨⟨j', b'⟩, hm, hj'⟩ := Finset.mem_image.1 hj
  have hj'' : j' = j := hj'
  subst hj''
  have e : w j' = b' := hw _ hm
  constructor
  · intro h
    exact (hw _ h).symm
  · rintro rfl
    rw [e]
    exact hm

lemma cnt_le {k : Nat} (p : Msk k) (hp : cons p) : cnt p ≤ 2 ^ (k - p.card) * p.card := by
  have hd : (dom p).card = p.card := card_dom hp
  have hc : (((dom p)ᶜ).powerset ×ˢ dom p).card = 2 ^ (k - p.card) * p.card := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_compl, Fintype.card_fin, hd]
  rw [← hc]
  unfold cnt
  apply Finset.card_le_card_of_injOn
    (fun π : (Fin k → Bool) × Fin k => (((dom p)ᶜ).filter (fun j => π.1 j = true), π.2))
  · intro π hπ
    have hπ' := (Finset.mem_filter.1 hπ).2
    exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      Finset.mem_image.2 ⟨_, hπ'.1, rfl⟩⟩
  · intro π hπ π' hπ' heq
    have h1 := (Finset.mem_filter.1 hπ).2
    have h2 := (Finset.mem_filter.1 hπ').2
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hf, hi⟩ := heq
    refine Prod.ext ?_ hi
    funext j
    by_cases hj : j ∈ dom p
    · obtain ⟨x, hm, hx⟩ := Finset.mem_image.1 hj
      subst hx
      exact (h1.2 _ hm).trans (h2.2 _ hm).symm
    · have h3 : j ∈ ((dom p)ᶜ).filter (fun j => π.1 j = true) ↔
          j ∈ ((dom p)ᶜ).filter (fun j => π'.1 j = true) := by rw [hf]
      simp only [Finset.mem_filter, Finset.mem_compl, hj, not_false_eq_true, true_and] at h3
      exact Bool.eq_iff_iff.2 h3

lemma dbl {k : Nat} (P : Finset (Msk k)) :
    ∑ π : (Fin k → Bool) × Fin k, (P.filter (fun p => (π.2, π.1 π.2) ∈ p ∧ pinsP π.1 p)).card
      = ∑ p ∈ P, cnt p := by
  unfold cnt
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma fib_card {k : Nat} (U : Finset (Fin k)) :
    (Finset.univ.filter (fun q : Msk k => cons q ∧ dom q = U)).card ≤ 2 ^ U.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun q : Msk k => U.filter (fun j => (j, true) ∈ q))
  · intro q _
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro q hq q' hq' heq
    obtain ⟨⟨w, hw⟩, hU⟩ := (Finset.mem_filter.1 hq).2
    obtain ⟨⟨w', hw'⟩, hU'⟩ := (Finset.mem_filter.1 hq').2
    have heq' : U.filter (fun j => (j, true) ∈ q) = U.filter (fun j => (j, true) ∈ q') := heq
    ext ⟨j, b⟩
    by_cases hj : j ∈ U
    · have hjq : j ∈ dom q := by rw [hU]; exact hj
      have hjq' : j ∈ dom q' := by rw [hU']; exact hj
      have h0 : j ∈ U.filter (fun j => (j, true) ∈ q) ↔
          j ∈ U.filter (fun j => (j, true) ∈ q') := by rw [heq']
      simp only [Finset.mem_filter, hj, true_and] at h0
      rw [mem_iff hw hjq, mem_iff hw' hjq'] at h0
      rw [mem_iff hw hjq, mem_iff hw' hjq']
      cases h1 : w j <;> cases h2 : w' j <;> simp_all
    · have n1 : (j, b) ∉ q := fun h => hj (by rw [← hU]; exact Finset.mem_image.2 ⟨_, h, rfl⟩)
      have n2 : (j, b) ∉ q' := fun h => hj (by rw [← hU']; exact Finset.mem_image.2 ⟨_, h, rfl⟩)
      simp [n1, n2]

lemma sum_low (k h : Nat) (hh : h ≤ k + 1) (g : ℕ → ℕ) :
    ∑ U : Finset (Fin k), (if 1 ≤ U.card ∧ U.card < h then g U.card else 0)
      = ∑ a ∈ Finset.range h, if a = 0 then 0 else k.choose a * g a := by
  have h1 := Finset.sum_powerset_apply_card (α := ℕ)
    (fun a => if 1 ≤ a ∧ a < h then g a else 0) (x := (Finset.univ : Finset (Fin k)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ?_
  refine (Finset.sum_subset (Finset.range_mono hh) ?_).symm.trans ?_
  · intro a _ ha
    have : ¬ a < h := fun h' => ha (Finset.mem_range.2 h')
    rw [if_neg (fun h' => this h'.2), smul_zero]
  · apply Finset.sum_congr rfl
    intro a ha
    have := Finset.mem_range.1 ha
    by_cases h0 : a = 0
    · rw [if_pos h0, if_neg (by omega), smul_zero]
    · rw [if_neg h0, if_pos ⟨by omega, this⟩, smul_eq_mul]

lemma cap_ge {k h a : Nat} (ha : 1 ≤ a) (hah : a ≤ h) (hhk : h ≤ k) :
    2 ^ (k - h) * h ≤ 2 ^ (k - a) * a := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hah
  have h1 : k - a = (k - (a + e)) + e := by omega
  rw [h1, pow_add]
  have h2 : e < 2 ^ e := Nat.lt_two_pow_self
  have h3 : a + e ≤ 2 ^ e * a := by nlinarith
  calc 2 ^ (k - (a + e)) * (a + e) ≤ 2 ^ (k - (a + e)) * (2 ^ e * a) := Nat.mul_le_mul_left _ h3
    _ = 2 ^ (k - (a + e)) * 2 ^ e * a := by ring

lemma cap_le {k h a : Nat} (hh : 1 ≤ h) (hha : h ≤ a) (hak : a ≤ k) :
    2 ^ (k - a) * a ≤ 2 ^ (k - h) * h := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hha
  have h1 : k - h = (k - (h + e)) + e := by omega
  rw [h1, pow_add]
  have h2 : e < 2 ^ e := Nat.lt_two_pow_self
  have h3 : h + e ≤ 2 ^ e * h := by nlinarith
  calc 2 ^ (k - (h + e)) * (h + e) ≤ 2 ^ (k - (h + e)) * (2 ^ e * h) := Nat.mul_le_mul_left _ h3
    _ = 2 ^ (k - (h + e)) * 2 ^ e * h := by ring

lemma gt_lt {k h a : Nat} (ha : 1 ≤ a) (hah : a < h) (h3 : 3 ≤ h) (hhk : h ≤ k) :
    2 ^ (k - h) * h < 2 ^ (k - a) * a := by
  obtain ⟨e, rfl⟩ : ∃ e, h = a + e + 1 := ⟨h - a - 1, by omega⟩
  have h1 : k - a = (k - (a + e + 1)) + (e + 1) := by omega
  rw [h1, pow_add]
  have h2 : a + e + 1 < 2 ^ (e + 1) * a := by
    have he : e < 2 ^ e := Nat.lt_two_pow_self
    rw [pow_succ]
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · have : a = 1 := by omega
      subst this
      have : 1 ≤ e := by omega
      linarith
    · have hm : (e + 1) * a ≤ 2 ^ e * a := Nat.mul_le_mul_right a he
      nlinarith
  have hpos : 0 < 2 ^ (k - (a + e + 1)) := by positivity
  calc 2 ^ (k - (a + e + 1)) * (a + e + 1) < 2 ^ (k - (a + e + 1)) * (2 ^ (e + 1) * a) :=
        Nat.mul_lt_mul_of_pos_left h2 hpos
    _ = 2 ^ (k - (a + e + 1)) * 2 ^ (e + 1) * a := by ring

lemma lt_gt {k h a : Nat} (hh : 2 ≤ h) (hha : h < a) (hak : a ≤ k) :
    2 ^ (k - a) * a < 2 ^ (k - h) * h := by
  obtain ⟨e, rfl⟩ : ∃ e, a = h + e + 1 := ⟨a - h - 1, by omega⟩
  have h1 : k - h = (k - (h + e + 1)) + (e + 1) := by omega
  rw [h1, pow_add]
  have h2 : h + e + 1 < 2 ^ (e + 1) * h := by
    have he : e < 2 ^ e := Nat.lt_two_pow_self
    rw [pow_succ]
    have hm : (e + 1) * h ≤ 2 ^ e * h := Nat.mul_le_mul_right h he
    nlinarith
  have hpos : 0 < 2 ^ (k - (h + e + 1)) := by positivity
  calc 2 ^ (k - (h + e + 1)) * (h + e + 1) < 2 ^ (k - (h + e + 1)) * (2 ^ (e + 1) * h) :=
        Nat.mul_lt_mul_of_pos_left h2 hpos
    _ = 2 ^ (k - (h + e + 1)) * 2 ^ (e + 1) * h := by ring

lemma lowsum {k h : Nat} (hhk : h ≤ k) :
    ∑ q ∈ Lw k h, (2 ^ (k - q.card) * q.card - 2 ^ (k - h) * h)
      ≤ ∑ a ∈ Finset.range h, (if a = 0 then 0 else
        k.choose a * (2 ^ a * (2 ^ (k - a) * a - 2 ^ (k - h) * h))) := by
  refine le_trans ?_ (le_of_eq (sum_low k h (by omega)
    (fun a => 2 ^ a * (2 ^ (k - a) * a - 2 ^ (k - h) * h))))
  rw [← Finset.sum_fiberwise (Lw k h) (fun q => dom q)]
  apply Finset.sum_le_sum
  intro U _
  by_cases hU : 1 ≤ U.card ∧ U.card < h
  · rw [if_pos hU]

    have e : ∑ q ∈ (Lw k h).filter (fun q => dom q = U),
        (2 ^ (k - q.card) * q.card - 2 ^ (k - h) * h)
        = ∑ _q ∈ (Lw k h).filter (fun q => dom q = U),
          (2 ^ (k - U.card) * U.card - 2 ^ (k - h) * h) := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      rw [← hq2, card_dom (Finset.mem_filter.1 hq1).2.1]
    rw [e, Finset.sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    refine le_trans (Finset.card_le_card ?_) (fib_card U)
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq1).2.1, hq2⟩
  · rw [if_neg hU]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    exfalso
    apply hU
    rw [← hq2, card_dom (Finset.mem_filter.1 hq1).2.1]
    exact (Finset.mem_filter.1 hq1).2.2

lemma ident {k h : Nat} (hk : 1 ≤ k) (hh2 : 2 ≤ h) (hhk : h ≤ k) :
    (∑ a ∈ Finset.range h, (if a = 0 then 0 else
        k.choose a * (2 ^ a * (2 ^ (k - a) * a - 2 ^ (k - h) * h))))
      + (∑ a ∈ Finset.range h, (if a = 0 then 0 else 2 ^ a * Nat.choose k a)) * (2 ^ (k-h) * h)
      = 2 ^ k * k * ∑ a ∈ Finset.range (h - 1), (k - 1).choose a := by
  have hid1 : (∑ a ∈ Finset.range h, (if a = 0 then 0 else
        k.choose a * (2 ^ a * (2 ^ (k - a) * a - 2 ^ (k - h) * h))))
      + (∑ a ∈ Finset.range h, (if a = 0 then 0 else 2 ^ a * Nat.choose k a)) * (2 ^ (k-h) * h)
      = ∑ a ∈ Finset.range h, (if a = 0 then 0 else k.choose a * a * 2 ^ k) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have hah := Finset.mem_range.1 ha
    by_cases h0 : a = 0
    · rw [if_pos h0, if_pos h0, if_pos h0, zero_mul, add_zero]
    · rw [if_neg h0, if_neg h0, if_neg h0]
      have hge := cap_ge (k := k) (h := h) (a := a) (by omega) hah.le hhk
      have hpow : 2 ^ a * 2 ^ (k - a) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
      rw [hr, Nat.add_sub_cancel_left]
      calc k.choose a * (2 ^ a * r) + 2 ^ a * k.choose a * (2 ^ (k - h) * h)
          = k.choose a * (2 ^ a * (2 ^ (k - h) * h + r)) := by ring
        _ = k.choose a * (2 ^ a * (2 ^ (k - a) * a)) := by rw [hr]
        _ = k.choose a * a * (2 ^ a * 2 ^ (k - a)) := by ring
        _ = k.choose a * a * 2 ^ k := by rw [hpow]
  have hid2 : ∑ a ∈ Finset.range h, (if a = 0 then 0 else k.choose a * a * 2 ^ k)
      = 2 ^ k * k * ∑ a ∈ Finset.range (h - 1), (k - 1).choose a := by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', if_pos rfl, add_zero, Nat.add_sub_cancel, Nat.add_sub_cancel,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [if_neg (Nat.succ_ne_zero a)]
    have := Nat.add_one_mul_choose_eq k' a
    calc (k' + 1).choose (a + 1) * (a + 1) * 2 ^ (k' + 1)
        = ((k' + 1) * k'.choose a) * 2 ^ (k' + 1) := by rw [this]
      _ = 2 ^ (k' + 1) * (k' + 1) * k'.choose a := by ring
  rw [hid1, hid2]

theorem core (k : Nat) (hk : 0 < k) (P : Finset (Msk k)) (hP : ∀ p ∈ P, cons p)
    (pay : (Fin k → Bool) → Fin k → ℕ)
    (hpay : ∀ w i, pay w i = (P.filter (fun p => (i, w i) ∈ p ∧ pinsP w p)).card)
    (h z t : ℕ) (hh2 : 2 ≤ h) (hhk : h ≤ k)
    (ht : t = (Finset.range (h-1)).sum (fun a => Nat.choose (k-1) a) + z)
    (htp : ∀ w i, t ≤ pay w i) (n : ℕ)
    (hn : n = (Finset.range h).sum (fun a => if a = 0 then 0 else 2^a * Nat.choose k a)) :
    h*n + 2^h*k*z ≤ h*P.card ∧
    (3 ≤ h → h*P.card = h*n + 2^h*k*z →
      (∀ p : Msk k, 0 < p.card → p.card < h → cons p → p ∈ P) ∧
      (∀ p ∈ P, 0 < p.card ∧ p.card ≤ h) ∧ (∀ w i, pay w i = t)) := by
  have s1 : ∑ π : (Fin k → Bool) × Fin k, pay π.1 π.2
      = 2^k*k*t + ∑ π : (Fin k → Bool) × Fin k, (pay π.1 π.2 - t) := by
    have e : ∀ π : (Fin k → Bool) × Fin k, pay π.1 π.2 = t + (pay π.1 π.2 - t) := fun π => by
      have := htp π.1 π.2
      omega
    rw [Finset.sum_congr rfl (fun π _ => e π), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul]
  have s2 : ∑ π : (Fin k → Bool) × Fin k, pay π.1 π.2 = ∑ p ∈ P, cnt p := by
    rw [← dbl]
    exact Finset.sum_congr rfl (fun π _ => hpay π.1 π.2)
  have s3 : ∑ p ∈ P, cnt p ≤ ∑ p ∈ P, 2 ^ (k - p.card) * p.card :=
    Finset.sum_le_sum (fun p hp => cnt_le p (hP p hp))
  have s4 : ∑ p ∈ P, 2 ^ (k - p.card) * p.card
      + ∑ p ∈ P, (if p ∈ Lw k h then 0 else 2 ^ (k - h) * h - 2 ^ (k - p.card) * p.card)
      = 2 ^ (k - h) * h * P.card
      + ∑ p ∈ P, (if p ∈ Lw k h then 2 ^ (k - p.card) * p.card - 2 ^ (k - h) * h else 0) := by
    have e2 : ∑ p ∈ P, (2 ^ (k - h) * h +
        (if p ∈ Lw k h then 2 ^ (k - p.card) * p.card - 2 ^ (k - h) * h else 0))
        = 2 ^ (k - h) * h * P.card
          + ∑ p ∈ P, (if p ∈ Lw k h then 2 ^ (k - p.card) * p.card - 2 ^ (k - h) * h else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm P.card]
    rw [← e2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hL : p ∈ Lw k h
    · rw [if_pos hL, if_pos hL]
      obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.1 hL).2
      have := cap_ge (k := k) (h := h) (a := p.card) h1 h2.le hhk
      omega
    · rw [if_neg hL, if_neg hL]
      have hle : 2 ^ (k - p.card) * p.card ≤ 2 ^ (k - h) * h := by
        have hcard : p.card ≤ k := by
          rw [← card_dom (hP p hp)]
          simpa using Finset.card_le_univ (dom p)
        by_cases h0 : p.card = 0
        · rw [h0]
          simp
        · have : h ≤ p.card := by
            by_contra hlt
            exact hL (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP p hp, by omega, by omega⟩)
          exact cap_le (by omega) this hcard
      omega
  have s5 : ∑ p ∈ P, (if p ∈ Lw k h then 2 ^ (k - p.card) * p.card - 2 ^ (k - h) * h else 0)
      + ∑ q ∈ Lw k h, (if q ∈ P then 0 else 2 ^ (k - q.card) * q.card - 2 ^ (k - h) * h)
      = ∑ q ∈ Lw k h, (2 ^ (k - q.card) * q.card - 2 ^ (k - h) * h) := by
    have e1 : ∑ p ∈ P, (if p ∈ Lw k h then 2 ^ (k - p.card) * p.card - 2 ^ (k - h) * h else 0)
        = ∑ q ∈ Lw k h, (if q ∈ P then 2 ^ (k - q.card) * q.card - 2 ^ (k - h) * h else 0) := by
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.filter_mem_eq_inter, Finset.inter_comm]
    rw [e1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> simp
  have s6 := lowsum (k := k) (h := h) hhk
  have s7 := ident (k := k) (h := h) hk hh2 hhk
  rw [← hn] at s7
  have hpow : 2 ^ k = 2 ^ (k - h) * 2 ^ h := by
    rw [← pow_add]
    congr 1
    omega
  have eL : 2 ^ (k - h) * (h * n + 2 ^ h * k * z) = n * (2 ^ (k - h) * h) + 2 ^ k * k * z := by
    rw [hpow]; ring
  have eR : 2 ^ (k - h) * (h * P.card) = 2 ^ (k - h) * h * P.card := by ring
  have eT : 2 ^ k * k * t
      = 2 ^ k * k * ∑ a ∈ Finset.range (h - 1), (k - 1).choose a + 2 ^ k * k * z := by
    rw [ht]; ring
  have key : 2 ^ (k - h) * (h * n + 2 ^ h * k * z)
      + ∑ π : (Fin k → Bool) × Fin k, (pay π.1 π.2 - t)
      + ∑ p ∈ P, (if p ∈ Lw k h then 0 else 2 ^ (k - h) * h - 2 ^ (k - p.card) * p.card)
      + ∑ q ∈ Lw k h, (if q ∈ P then 0 else 2 ^ (k - q.card) * q.card - 2 ^ (k - h) * h)
      ≤ 2 ^ (k - h) * (h * P.card) := by
    rw [eL, eR]
    omega
  have hQ : 0 < 2 ^ (k - h) := by positivity
  refine ⟨?_, ?_⟩
  · have : 2 ^ (k - h) * (h * n + 2 ^ h * k * z) ≤ 2 ^ (k - h) * (h * P.card) := by omega
    exact Nat.le_of_mul_le_mul_left this hQ
  · intro h3 heq
    rw [heq] at key
    have hA : ∑ π : (Fin k → Bool) × Fin k, (pay π.1 π.2 - t) = 0 := by omega
    have hB : ∑ p ∈ P, (if p ∈ Lw k h then 0 else 2 ^ (k - h) * h - 2 ^ (k - p.card) * p.card)
        = 0 := by omega
    have hC : ∑ q ∈ Lw k h, (if q ∈ P then 0 else 2 ^ (k - q.card) * q.card - 2 ^ (k - h) * h)
        = 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro p hp0 hph hcons
      by_contra hnP
      have hL : p ∈ Lw k h := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcons, hp0, hph⟩
      have h0 := Finset.sum_eq_zero_iff.1 hC p hL
      rw [if_neg hnP] at h0
      have := gt_lt (k := k) hp0 hph h3 hhk
      omega
    · intro p hp
      have hb := Finset.sum_eq_zero_iff.1 hB p hp
      by_cases hL : p ∈ Lw k h
      · obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.1 hL).2
        omega
      · rw [if_neg hL] at hb
        have hcard : p.card ≤ k := by
          rw [← card_dom (hP p hp)]
          simpa using Finset.card_le_univ (dom p)
        have hpos : 0 < 2 ^ (k - h) * h := by positivity
        by_cases h0 : p.card = 0
        · rw [h0, Nat.mul_zero, Nat.sub_zero] at hb
          omega
        · have hge : h ≤ p.card := by
            by_contra hlt
            exact hL (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP p hp, by omega, by omega⟩)
          refine ⟨by omega, ?_⟩
          by_contra hgt
          have := lt_gt (k := k) hh2 (by omega) hcard
          omega
    · intro w i
      have h0 := Finset.sum_eq_zero_iff.1 hA (w, i) (Finset.mem_univ _)
      have := htp w i
      simp only at h0
      omega

end PEqualNP.Outside.L_lib_2017_aux

theorem PEqualNP.Outside.L_lib_2017 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 0 < k →
  let W := Fin k → Bool
  let Mask := Finset (Fin k × Bool)
  let pins := fun (w : W) (p : Mask) => ∀ f ∈ p, w f.1 = f.2
  ∀ P : Finset Mask, (∀ p ∈ P, ∃ w : W, pins w p) →
    let pay := fun (w : W) (i : Fin k) =>
      (P.filter (fun p => (i,w i) ∈ p ∧ pins w p)).card
    ∀ h z : Nat, 2 ≤ h → h ≤ k →
      let n := (Finset.range h).sum (fun a =>
        if a = 0 then 0 else 2^a * Nat.choose k a)
      let t := (Finset.range (h-1)).sum (fun a => Nat.choose (k-1) a) + z
      (∀ w i, t ≤ pay w i) →
        h*n + 2^h*k*z ≤ h*P.card ∧
        (3 ≤ h → h*P.card = h*n + 2^h*k*z →
          (∀ p : Mask, 0 < p.card → p.card < h → (∃ w : W, pins w p) → p ∈ P) ∧
          (∀ p ∈ P, 0 < p.card ∧ p.card ≤ h) ∧
          (∀ w i, pay w i = t)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro k hk W Mask pins P hP pay h z hh2 hhk n t htp
  exact PEqualNP.Outside.L_lib_2017_aux.core k hk P hP pay
    (fun w i => by show (P.filter _).card = _; congr 1; ext p; simp only [Finset.mem_filter]; exact Iff.rfl) h z t hh2 hhk rfl htp n
    (by show (Finset.range h).sum _ = _; exact Finset.sum_congr rfl (fun a _ => by congr))


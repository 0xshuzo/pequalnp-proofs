import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171495_aux

open Finset

def tr (j : ℕ) : ℕ := j * (j - 1) / 2

theorem tr_eq (j : ℕ) : tr j = j.choose 2 := (Nat.choose_two_right j).symm

theorem tr_succ (j : ℕ) : tr (j + 1) = tr j + j := by
  rw [tr_eq, tr_eq, Nat.choose_succ_succ', Nat.choose_one_right]; ring

theorem tr_mono {a b : ℕ} (h : a ≤ b) : tr a ≤ tr b := by
  rw [tr_eq, tr_eq]; exact Nat.choose_le_choose 2 h

theorem enc_lt {i j b : ℕ} (h : i < j) (hj : j < b) : tr j + i < tr b := by
  have := tr_mono (show j + 1 ≤ b by omega)
  rw [tr_succ] at this; omega

theorem enc_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (e : tr j + i = tr j' + i') : i = i' ∧ j = j' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · have := enc_lt h hj; omega
  · subst hj; omega
  · have := enc_lt h' hj; omega

theorem tr_two_mul (j : ℕ) : tr j * 2 = j * (j - 1) := by
  rw [tr_eq, Nat.choose_two_right]
  exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self j))

theorem getD_ofFn {m : ℕ} (f : Fin m → Bool) (i : ℕ) (h : i < m) :
    (List.ofFn f).getD i false = f ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

def col (v x : ℕ) : ℕ := (x - 2 * (v / 16)) % (v / 16 - 1)

def P (v : ℕ) : Finset (ℕ × ℕ) :=
  (range v ×ˢ range v).filter
    (fun q => 2 * (v / 16) ≤ q.1 ∧ q.1 < q.2 ∧ ¬ col v q.1 = col v q.2)

def eN (v : ℕ) : Finset ℕ := (P v).image (fun q => tr q.2 + q.1)

theorem eN_lt {v a : ℕ} (h : a ∈ eN v) : a < v.choose 2 := by
  simp only [eN, P, mem_image, mem_filter, mem_product, mem_range] at h
  obtain ⟨q, ⟨⟨_, hj⟩, _, hij, _⟩, rfl⟩ := h
  rw [← tr_eq]; exact enc_lt hij hj

def e (v : ℕ) : Finset (Fin (v.choose 2)) := univ.filter (fun p => (p : ℕ) ∈ eN v)

theorem mem_e {v : ℕ} {p : Fin (v.choose 2)} : p ∈ e v ↔ (p : ℕ) ∈ eN v := by
  unfold e; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem e_ge {v : ℕ} {p : Fin (v.choose 2)} (h : p ∈ e v) : (2 * (v / 16)).choose 2 ≤ p := by
  rw [mem_e] at h
  simp only [eN, P, mem_filter, mem_image, mem_product, mem_range] at h
  obtain ⟨q, ⟨_, hn, hij, _⟩, hp⟩ := h
  rw [← hp, ← tr_eq]
  have := tr_mono (show 2 * (v / 16) ≤ q.2 by omega)
  omega

theorem mem_e_iff {v i j : ℕ} (hij : i < j) (hj : j < v) (hb : tr j + i < v.choose 2) :
    (⟨tr j + i, hb⟩ : Fin (v.choose 2)) ∈ e v ↔ 2 * (v / 16) ≤ i ∧ ¬ col v i = col v j := by
  rw [mem_e]
  simp only [eN, P, mem_filter, mem_image, mem_product, mem_range]
  constructor
  · rintro ⟨q, ⟨_, hn, hq, hc⟩, hp⟩
    obtain ⟨h1, h2⟩ := enc_inj hq hij hp
    rw [← h1, ← h2]; exact ⟨hn, hc⟩
  · rintro ⟨hn, hc⟩
    exact ⟨(i, j), ⟨⟨show i < v by omega, hj⟩, hn, hij, hc⟩, rfl⟩

noncomputable def ord (v : ℕ) : Fin (e v).card ≃o { x // x ∈ e v } := (e v).orderIsoOfFin rfl

noncomputable def pr (v : ℕ) : Fin (v.choose 2) → Bool ⊕ (Fin ((2 * (v / 16)).choose 2) × Bool) :=
  fun p =>
    if h : (p : ℕ) < (2 * (v / 16)).choose 2 then Sum.inr (⟨p, h⟩, true)
    else if he : p ∈ e v then
      if hr : (((ord v).symm ⟨p, he⟩ : Fin (e v).card) : ℕ) < (2 * (v / 16)).choose 2 then
        Sum.inr (⟨_, hr⟩, false)
      else Sum.inl (decide ((((ord v).symm ⟨p, he⟩ : Fin (e v).card) : ℕ) < v.choose 2 / 2))
    else Sum.inl false

noncomputable def g (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (p : Fin (v.choose 2)) : Bool :=
  Sum.elim (fun b : Bool => b) (fun es : Fin ((2 * (v / 16)).choose 2) × Bool => y es.1 == es.2) (pr v p)

noncomputable def inner (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (r : Fin (e v).card) : Bool :=
  if hr : (r : ℕ) < (2 * (v / 16)).choose 2 then (y ⟨r, hr⟩ == false)
  else decide ((r : ℕ) < v.choose 2 / 2)

theorem g_copy (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (p : Fin (v.choose 2))
    (h : (p : ℕ) < (2 * (v / 16)).choose 2) : g v y p = y ⟨p, h⟩ := by
  simp [g, pr, h]

theorem g_out (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (p : Fin (v.choose 2))
    (h : ¬ (p : ℕ) < (2 * (v / 16)).choose 2) (he : p ∉ e v) : g v y p = false := by
  simp [g, pr, h, he]

theorem g_in (v : ℕ) (y : Fin ((2 * (v / 16)).choose 2) → Bool) (p : Fin (v.choose 2))
    (h : ¬ (p : ℕ) < (2 * (v / 16)).choose 2) (he : p ∈ e v) :
    g v y p = inner v y ((ord v).symm ⟨p, he⟩) := by
  simp only [g, pr, dif_neg h, dif_pos he, inner]
  split_ifs <;> rfl

theorem N_le (v : ℕ) : (2 * (v / 16)).choose 2 ≤ v.choose 2 / 2 := by
  rw [← tr_eq, ← tr_eq]
  have h1 := tr_two_mul (2 * (v / 16))
  have h2 := tr_two_mul v
  have h3 : (2 * (2 * (v / 16))) * (2 * (v / 16) - 1) ≤ v * (v - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : tr (2 * (v / 16)) * 4 ≤ tr v * 2 := by nlinarith
  omega

theorem card_e (v : ℕ) : (e v).card = (P v).card := by
  have h1 : (e v).card = (eN v).card := by
    symm
    apply card_bij (fun a ha => (⟨a, eN_lt ha⟩ : Fin (v.choose 2)))
    · intro a ha; exact mem_e.2 ha
    · intro a ha b hb h; simpa using h
    · intro p hp; exact ⟨p, mem_e.1 hp, rfl⟩
  rw [h1, eN, card_image_of_injOn]
  intro a ha b hb hab
  simp only [P, coe_filter, mem_coe, mem_filter, mem_product, mem_range, Set.mem_setOf_eq] at ha hb
  obtain ⟨h1, h2⟩ := enc_inj ha.2.2.1 hb.2.2.1 hab
  exact Prod.ext h1 h2

theorem card_P_sum (v : ℕ) : (P v).card = ∑ j ∈ range v,
    ((range v).filter (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j)).card := by
  rw [P, card_filter, sum_product_right]
  apply sum_congr rfl
  intro j _
  rw [card_filter]

theorem row_ge (v j : ℕ) (hv : 64 ≤ v) (hj : j < v) :
    (j - 2 * (v / 16)) - (j - 2 * (v / 16)) / (v / 16 - 1) ≤
      ((range v).filter (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j)).card := by
  have hc : 0 < v / 16 - 1 := by omega
  · have hrow : (range v).filter (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j) =
        (Ico (2 * (v / 16)) j).filter (fun i => ¬ col v i = col v j) := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]
      constructor <;> intro h <;> omega
    rw [hrow]
    have hsplit := card_filter_add_card_filter_not
      (s := Ico (2 * (v / 16)) j) (fun i => col v i = col v j)
    rw [Nat.card_Ico] at hsplit
    have hsame : ((Ico (2 * (v / 16)) j).filter (fun i => col v i = col v j)).card ≤
        (j - 2 * (v / 16)) / (v / 16 - 1) := by
      have := card_le_card_of_injOn (fun i => (i - 2 * (v / 16)) / (v / 16 - 1))
        (s := (Ico (2 * (v / 16)) j).filter (fun i => col v i = col v j))
        (t := range ((j - 2 * (v / 16)) / (v / 16 - 1))) ?_ ?_
      · simpa using this
      · intro i hi
        simp only [coe_filter, mem_coe, mem_filter, mem_Ico, Set.mem_setOf_eq, coe_range,
          Set.mem_Iio, mem_range] at hi ⊢
        obtain ⟨⟨h1, h2⟩, h3⟩ := hi
        simp only [col] at h3
        by_contra hlt
        push_neg at hlt
        have a1 := Nat.div_add_mod (i - 2 * (v / 16)) (v / 16 - 1)
        have a2 := Nat.div_add_mod (j - 2 * (v / 16)) (v / 16 - 1)
        have a3 := Nat.mul_le_mul_left (v / 16 - 1) hlt
        omega
      · intro a ha b hb hab
        simp only [coe_filter, mem_coe, mem_filter, mem_Ico, Set.mem_setOf_eq] at ha hb
        simp only [col] at ha hb
        have a1 := Nat.div_add_mod (a - 2 * (v / 16)) (v / 16 - 1)
        have a2 := Nat.div_add_mod (b - 2 * (v / 16)) (v / 16 - 1)
        have a3 : (v / 16 - 1) * ((a - 2 * (v / 16)) / (v / 16 - 1)) =
            (v / 16 - 1) * ((b - 2 * (v / 16)) / (v / 16 - 1)) := congrArg ((v / 16 - 1) * ·) hab
        omega
    omega

theorem term_le (c t : ℕ) (hc : 0 < c) : (c - 1) * t ≤ c * (t - t / c) := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hq := Nat.div_mul_le_self t (c' + 1)
  have hq2 := Nat.div_le_self t (c' + 1)
  generalize t / (c' + 1) = q at *
  obtain ⟨d, rfl⟩ : ∃ d, t = q + d := ⟨t - q, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  nlinarith [hq]

theorem sum_sub_two (n : ℕ) : ∀ v : ℕ, (∑ j ∈ range v, (j - n)) * 2 = (v - n) * (v - n - 1)
  | 0 => by simp
  | v + 1 => by
    rw [sum_range_succ, add_mul, sum_sub_two n v]
    rcases Nat.lt_or_ge v n with h | h
    · have e1 : v - n = 0 := by omega
      have e2 : v + 1 - n = 0 := by omega
      simp [e1, e2]
    · obtain ⟨a, rfl⟩ : ∃ a, v = n + a := ⟨v - n, by omega⟩
      rw [show n + a - n = a by omega, show n + a + 1 - n = a + 1 by omega]
      cases a with
      | zero => simp
      | succ a => simp only [Nat.add_sub_cancel]; ring

theorem E_ge {v : ℕ} (hv : 64 ≤ v) : v.choose 2 / 2 ≤ (e v).card := by
  rw [card_e, card_P_sum]
  have hc : 0 < v / 16 - 1 := by omega
  have h1 : ∑ j ∈ range v, ((j - 2 * (v / 16)) - (j - 2 * (v / 16)) / (v / 16 - 1)) ≤
      ∑ j ∈ range v, ((range v).filter
        (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j)).card :=
    sum_le_sum (fun j hj => row_ge v j hv (mem_range.1 hj))
  have h2 : (v / 16 - 1 - 1) * ∑ j ∈ range v, (j - 2 * (v / 16)) ≤
      (v / 16 - 1) * ∑ j ∈ range v, ((j - 2 * (v / 16)) - (j - 2 * (v / 16)) / (v / 16 - 1)) := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum (fun j _ => term_le (v / 16 - 1) (j - 2 * (v / 16)) hc)
  have h3 := sum_sub_two (2 * (v / 16)) v
  generalize ∑ j ∈ range v, ((range v).filter
        (fun i => 2 * (v / 16) ≤ i ∧ i < j ∧ ¬ col v i = col v j)).card = R at *
  generalize ∑ j ∈ range v, ((j - 2 * (v / 16)) - (j - 2 * (v / 16)) / (v / 16 - 1)) = S at *
  generalize ∑ j ∈ range v, (j - 2 * (v / 16)) = T at *
  obtain ⟨K, hK⟩ : ∃ K, v / 16 = K + 4 := ⟨v / 16 - 4, by omega⟩
  obtain ⟨r, ev⟩ : ∃ r, v = 16 * K + 64 + r := ⟨v - (16 * K + 64), by omega⟩
  have h4 : v.choose 2 * 2 = (16 * K + 64 + r) * (16 * K + 63 + r) := by
    rw [← tr_eq, tr_two_mul, show v - 1 = 16 * K + 63 + r by omega, ← ev]
  rw [hK, show K + 4 - 1 - 1 = K + 2 by omega, show K + 4 - 1 = K + 3 by omega] at h2
  rw [hK, show v - 2 * (K + 4) = 14 * K + 56 + r by omega,
    show 14 * K + 56 + r - 1 = 14 * K + 55 + r by omega] at h3
  generalize v.choose 2 = M at *
  have poly : (K + 3) * ((16 * K + 64 + r) * (16 * K + 63 + r)) +
      (136 * K ^ 3 + 24 * K ^ 2 * r + K * r ^ 2 + 1092 * K ^ 2 + 111 * K * r + 2248 * K + r ^ 2 +
        63 * r + 224) = 2 * (K + 2) * ((14 * K + 56 + r) * (14 * K + 55 + r)) := by ring
  have h5 : (K + 3) * (M * 2) ≤ (K + 3) * (4 * S) := by
    calc (K + 3) * (M * 2) = (K + 3) * ((16 * K + 64 + r) * (16 * K + 63 + r)) := by rw [h4]
      _ ≤ 2 * (K + 2) * ((14 * K + 56 + r) * (14 * K + 55 + r)) := Nat.le.intro poly
      _ = 4 * ((K + 2) * T) := by rw [← h3]; ring
      _ ≤ 4 * ((K + 3) * S) := Nat.mul_le_mul_left 4 h2
      _ = (K + 3) * (4 * S) := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
  omega

theorem count_eq (v : ℕ) (hv : 64 ≤ v) (y : Fin ((2 * (v / 16)).choose 2) → Bool) :
    (univ.filter (fun p => g v y p = true)).card = v.choose 2 / 2 := by
  have hNM := N_le v
  have hE := E_ge hv
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter (fun p => g v y p = true))
    (fun p : Fin (v.choose 2) => (p : ℕ) < (2 * (v / 16)).choose 2)
  rw [filter_filter, filter_filter] at hsplit
  have hA : (univ.filter (fun p : Fin (v.choose 2) =>
      g v y p = true ∧ (p : ℕ) < (2 * (v / 16)).choose 2)).card =
      (univ.filter (fun b : Fin ((2 * (v / 16)).choose 2) => y b = true)).card := by
    refine card_bij (s := univ.filter (fun p : Fin (v.choose 2) => g v y p = true ∧ (p : ℕ) < (2 * (v / 16)).choose 2))
      (t := univ.filter (fun b : Fin ((2 * (v / 16)).choose 2) => y b = true))
      (fun p hp => (⟨p, (mem_filter.1 hp).2.2⟩ : Fin ((2 * (v / 16)).choose 2))) ?_ ?_ ?_
    · intro p hp
      have hp' := (mem_filter.1 hp).2
      simp only [mem_filter, mem_univ, true_and]
      rw [← g_copy v y p hp'.2]; exact hp'.1
    · intro a ha b hb hab
      exact Fin.ext (by simpa using hab)
    · intro b hb
      have hb' : y b = true := (mem_filter.1 hb).2
      have hlt : (b : ℕ) < v.choose 2 := lt_of_lt_of_le b.2 (le_trans hNM (Nat.div_le_self _ _))
      refine ⟨⟨b, hlt⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨by rw [g_copy v y _ b.2]; exact hb', b.2⟩
  have in_e : ∀ p : Fin (v.choose 2), g v y p = true → ¬ (p : ℕ) < (2 * (v / 16)).choose 2 →
      p ∈ e v := by
    intro p hg hn
    by_contra he
    rw [g_out v y p hn he] at hg
    exact Bool.false_ne_true hg
  have hB : (univ.filter (fun p : Fin (v.choose 2) =>
      g v y p = true ∧ ¬ (p : ℕ) < (2 * (v / 16)).choose 2)).card =
      (univ.filter (fun r : Fin (e v).card => inner v y r = true)).card := by
    apply card_bij (fun p hp => (ord v).symm ⟨p, in_e p (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2⟩)
    · intro p hp
      have hp' := (mem_filter.1 hp).2
      simp only [mem_filter, mem_univ, true_and]
      rw [← g_in v y p hp'.2]; exact hp'.1
    · intro a ha b hb hab
      have := congrArg Subtype.val ((ord v).symm.injective hab)
      exact this
    · intro r hr
      have hr' : inner v y r = true := (mem_filter.1 hr).2
      have he : ((ord v r) : Fin (v.choose 2)) ∈ e v := (ord v r).2
      have hn : ¬ (((ord v r) : Fin (v.choose 2)) : ℕ) < (2 * (v / 16)).choose 2 :=
        not_lt.2 (e_ge he)
      refine ⟨(ord v r : Fin (v.choose 2)), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        refine ⟨?_, hn⟩
        rw [g_in v y _ hn he]
        simpa using hr'
      · simp
  have hsplit2 := card_filter_add_card_filter_not
    (s := univ.filter (fun r : Fin (e v).card => inner v y r = true))
    (fun r : Fin (e v).card => (r : ℕ) < (2 * (v / 16)).choose 2)
  rw [filter_filter, filter_filter] at hsplit2
  have hC1 : (univ.filter (fun r : Fin (e v).card =>
      inner v y r = true ∧ (r : ℕ) < (2 * (v / 16)).choose 2)).card =
      (univ.filter (fun b : Fin ((2 * (v / 16)).choose 2) => y b = false)).card := by
    refine card_bij (s := univ.filter (fun r : Fin (e v).card => inner v y r = true ∧ (r : ℕ) < (2 * (v / 16)).choose 2))
      (t := univ.filter (fun b : Fin ((2 * (v / 16)).choose 2) => y b = false))
      (fun r hr => (⟨r, (mem_filter.1 hr).2.2⟩ : Fin ((2 * (v / 16)).choose 2))) ?_ ?_ ?_
    · intro r hr
      have hr' := (mem_filter.1 hr).2
      simp only [mem_filter, mem_univ, true_and]
      have := hr'.1
      simp only [inner, dif_pos hr'.2] at this
      simpa using this
    · intro a ha b hb hab
      exact Fin.ext (by simpa using hab)
    · intro b hb
      have hb' : y b = false := (mem_filter.1 hb).2
      have hlt : (b : ℕ) < (e v).card := lt_of_lt_of_le b.2 (le_trans hNM hE)
      refine ⟨⟨b, hlt⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, b.2⟩
      simp only [inner, dif_pos b.2]
      simpa using hb'
  have hC2 : (univ.filter (fun r : Fin (e v).card =>
      inner v y r = true ∧ ¬ (r : ℕ) < (2 * (v / 16)).choose 2)).card =
      v.choose 2 / 2 - (2 * (v / 16)).choose 2 := by
    rw [← Nat.card_Ico]
    refine card_bij (s := univ.filter (fun r : Fin (e v).card => inner v y r = true ∧ ¬ (r : ℕ) < (2 * (v / 16)).choose 2))
      (t := Ico ((2 * (v / 16)).choose 2) (v.choose 2 / 2)) (fun r _ => (r : ℕ)) ?_ ?_ ?_
    · intro r hr
      have hr' := (mem_filter.1 hr).2
      have := hr'.1
      simp only [inner, dif_neg hr'.2, decide_eq_true_eq] at this
      simp only [mem_Ico]
      omega
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro t ht
      simp only [mem_Ico] at ht
      refine ⟨⟨t, by omega⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      have hn : ¬ t < (2 * (v / 16)).choose 2 := by omega
      refine ⟨?_, hn⟩
      simp only [inner, dif_neg hn, decide_eq_true_eq]
      exact ht.2
  have hY := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin ((2 * (v / 16)).choose 2)))) (fun b => y b = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at hY
  omega

theorem clique_iff (v : ℕ) (hv : 64 ≤ v) (y : Fin ((2 * (v / 16)).choose 2) → Bool) :
    (∃ S : Finset (Fin v), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn (g v y)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      ∃ S : Finset (Fin (2 * (v / 16))), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  have hnv : 2 * (v / 16) ≤ v := by omega
  have big : ∀ i j : ℕ, (hij : i < j) → (hj : j < v) →
      (List.ofFn (g v y)).getD (j * (j - 1) / 2 + i) false =
        g v y ⟨tr j + i, by rw [← tr_eq]; exact enc_lt hij hj⟩ :=
    fun i j hij hj => getD_ofFn _ _ _
  have small : ∀ i j : ℕ, (hij : i < j) → (hj : j < 2 * (v / 16)) →
      (List.ofFn y).getD (j * (j - 1) / 2 + i) false =
        y ⟨tr j + i, by rw [← tr_eq]; exact enc_lt hij hj⟩ :=
    fun i j hij hj => getD_ofFn _ _ _
  have vcopy : ∀ i j : ℕ, (hij : i < j) → (hj : j < 2 * (v / 16)) → ∀ hb : tr j + i < v.choose 2,
      g v y ⟨tr j + i, hb⟩ = y ⟨tr j + i, by rw [← tr_eq]; exact enc_lt hij hj⟩ :=
    fun i j hij hj hb => g_copy v y _ _
  have vfalse : ∀ i j : ℕ, i < j → j < v → 2 * (v / 16) ≤ j →
      ¬ (2 * (v / 16) ≤ i ∧ ¬ col v i = col v j) → ∀ hb : tr j + i < v.choose 2,
      g v y ⟨tr j + i, hb⟩ = false := by
    intro i j hij hj hn hne hb
    apply g_out
    · show ¬ (tr j + i < (2 * (v / 16)).choose 2)
      rw [← tr_eq]; have := tr_mono hn; omega
    · rw [mem_e_iff hij hj hb]; exact hne
  constructor
  · rintro ⟨S, hS, hcl⟩
    have hall : ∀ s ∈ S, (s : ℕ) < 2 * (v / 16) := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨s0, hs0, hs0n⟩ := hcon
      have hge : ∀ t ∈ S, 2 * (v / 16) ≤ (t : ℕ) := by
        intro t ht
        by_contra htn
        push_neg at htn
        have h1 := hcl t ht s0 hs0 (by omega)
        rw [big _ _ (by omega) s0.2, vfalse _ _ (by omega) s0.2 hs0n (by omega)] at h1
        exact Bool.false_ne_true h1
      have hc : 0 < v / 16 - 1 := by omega
      obtain ⟨a, ha, b, hb, hab, hcol⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (s := S) (t := range (v / 16 - 1)) (f := fun x : Fin v => col v x)
        (by rw [card_range, hS]; omega)
        (fun x _ => by simp only [coe_range, Set.mem_Iio, col]; exact Nat.mod_lt _ hc)
      have hcol' : col v a = col v b := hcol
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
      · have h1 := hcl a ha b hb h
        rw [big _ _ h b.2, vfalse _ _ h b.2 (hge b hb) (fun h' => h'.2 hcol')] at h1
        exact Bool.false_ne_true h1
      · have h1 := hcl b hb a ha h
        rw [big _ _ h a.2, vfalse _ _ h a.2 (hge a ha) (fun h' => h'.2 hcol'.symm)] at h1
        exact Bool.false_ne_true h1
    refine ⟨univ.filter (fun a : Fin (2 * (v / 16)) => Fin.castLE hnv a ∈ S), ?_, ?_⟩
    · refine Eq.trans ?_ hS
      apply card_bij (fun a _ => Fin.castLE hnv a)
      · intro a ha; exact (mem_filter.1 ha).2
      · intro a _ b _ h; exact Fin.castLE_injective hnv h
      · intro s hs
        refine ⟨⟨s, hall s hs⟩, ?_, Fin.ext rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        exact hs
    · intro a ha b hb hab
      have ha' := (mem_filter.1 ha).2
      have hb' := (mem_filter.1 hb).2
      have h1 := hcl _ ha' _ hb' hab
      simp only [Fin.coe_castLE] at h1
      rw [big _ _ hab (lt_of_lt_of_le b.2 hnv), vcopy _ _ hab b.2] at h1
      rw [small _ _ hab b.2]; exact h1
  · rintro ⟨S, hS, hcl⟩
    refine ⟨S.map (Fin.castLEEmb hnv), by rw [card_map, hS], ?_⟩
    intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hi
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hj
    simp only [Fin.castLEEmb_apply, Fin.coe_castLE] at hij ⊢
    rw [big _ _ hij (lt_of_lt_of_le b.2 hnv), vcopy _ _ hij b.2]
    have := hcl a ha b hb hij
    rw [small _ _ hij b.2] at this; exact this

end PEqualNP.Outside.L_meta_171495_aux

open PEqualNP.Outside.L_meta_171495_aux in
theorem PEqualNP.Outside.L_meta_171495 : (∀ v : ℕ, 64 ≤ v →
  ∃ pr : Fin (v.choose 2) → Bool ⊕ (Fin ((2 * (v / 16)).choose 2) × Bool),
    ∀ y : Fin ((2 * (v / 16)).choose 2) → Bool,
      (List.ofFn (fun p : Fin (v.choose 2) => Sum.elim (fun b : Bool => b) (fun es : Fin ((2 * (v / 16)).choose 2) × Bool => y es.1 == es.2) (pr p))).count true = v.choose 2 / 2 ∧
      ((∃ S : Finset (Fin (v)), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn (fun p : Fin (v.choose 2) => Sum.elim (fun b : Bool => b) (fun es : Fin ((2 * (v / 16)).choose 2) × Bool => y es.1 == es.2) (pr p))).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        ∃ S : Finset (Fin (2 * (v / 16))), S.card = v / 16 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) := by
  intro v hv
  refine ⟨pr v, fun y => ⟨?_, ?_⟩⟩
  · show (List.ofFn (g v y)).count true = v.choose 2 / 2
    rw [List.count_ofFn]
    exact count_eq v hv y
  · exact clique_iff v hv y

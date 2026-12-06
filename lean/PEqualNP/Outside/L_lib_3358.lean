import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3358

open Classical

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

lemma fin2_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  fin_cases t <;> simp

lemma fin3_lt_iff (a b : Fin 3) :
    a < b ↔ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> decide

lemma fin3_01 : (0 : Fin 3) ≠ 1 := by decide
lemma fin3_02 : (0 : Fin 3) ≠ 2 := by decide
lemma fin3_12 : (1 : Fin 3) ≠ 2 := by decide

lemma col_inj (c : Fin 3) (t : Fin 2) :
    Function.Injective (fun i : Fin 3 =>
      if i = 0 then c
      else if i = 1 then c + (if t = 0 then 1 else 2)
      else c + (if t = 0 then 2 else 1)) := by
  fin_cases c <;> fin_cases t <;> intro i j hij <;> fin_cases i <;> fin_cases j <;>
    revert hij <;> decide

lemma col_ne_zero (c : Fin 3) (t : Fin 2) (i : Fin 3) (hi : i ≠ 0) :
    c ≠ (if i = 0 then c
      else if i = 1 then c + (if t = 0 then 1 else 2)
      else c + (if t = 0 then 2 else 1)) := by
  fin_cases c <;> fin_cases t <;> fin_cases i <;> simp_all

lemma fin3_triple_cases (a b c : Fin 3) (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b) :
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

lemma fin3_add_ne (a : Fin 3) : a + 1 ≠ a + 2 := by
  fin_cases a <;> decide

def sliceU (m : Nat) (i : Fin 3) : Finset (Fin 3 × Fin m) :=
  Finset.univ.filter (fun v => v.1 = i)

lemma card_sliceU (m : Nat) (i : Fin 3) : (sliceU m i).card = m := by
  have h : (sliceU m i).card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun v _ => v.2) ?_ ?_ ?_
    · intro v _; exact Finset.mem_univ _
    · intro v1 hv1 v2 hv2 hEq
      simp only [sliceU, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact Prod.ext (hv1.trans hv2.symm) hEq
    · intro j _
      exact ⟨(i, j), by simp [sliceU], rfl⟩
  simpa using h

lemma sum_parts_card {m : Nat} (S : Finset (Fin 3 × Fin m)) :
    S.card =
      (S.filter (fun v => v.1 = 0)).card +
      (S.filter (fun v => v.1 = 1)).card +
      (S.filter (fun v => v.1 = 2)).card := by
  have h01 : Disjoint (S.filter (fun v => v.1 = 0)) (S.filter (fun v => v.1 = 1)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact fin3_01 (h1.2.symm.trans h2.2)
  have h012 : Disjoint (S.filter (fun v => v.1 = 0) ∪ S.filter (fun v => v.1 = 1))
      (S.filter (fun v => v.1 = 2)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact fin3_02 (h1.symm.trans h2.2)
    · exact fin3_12 (h1.symm.trans h2.2)
  have hunion : S = S.filter (fun v => v.1 = 0) ∪ S.filter (fun v => v.1 = 1) ∪
      S.filter (fun v => v.1 = 2) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      rcases fin3_cases v.1 with h | h | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
    · intro hv
      rcases hv with (⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩ <;> exact hv
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01]

lemma nonS_slice_card {m : Nat} (S : Finset (Fin 3 × Fin m)) (i : Fin 3) :
    (Finset.univ.filter (fun v : Fin 3 × Fin m => v.1 = i ∧ v ∉ S)).card +
      (S.filter (fun v => v.1 = i)).card = m := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun v : Fin 3 × Fin m => v.1 = i ∧ v ∉ S))
      (S.filter (fun v => v.1 = i)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2.2 h2.1
  have hunion : Finset.univ.filter (fun v : Fin 3 × Fin m => v.1 = i ∧ v ∉ S) ∪
      S.filter (fun v => v.1 = i) = sliceU m i := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sliceU]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hv : v ∈ S
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl ⟨h, hv⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_sliceU]

lemma cross_S_card_formula {m : Nat} (S : Finset (Fin 3 × Fin m)) :
    ((((Finset.univ ×ˢ Finset.univ : Finset ((Fin 3 × Fin m) × (Fin 3 × Fin m))).filter
        (fun e => e.1.1 < e.2.1)).filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card : Int) =
      2 * (m : Int) * (S.card : Int) -
        ((S.filter (fun v => v.1 = 0)).card : Int) * (S.filter (fun v => v.1 = 1)).card -
        ((S.filter (fun v => v.1 = 0)).card : Int) * (S.filter (fun v => v.1 = 2)).card -
        ((S.filter (fun v => v.1 = 1)).card : Int) * (S.filter (fun v => v.1 = 2)).card := by
  let U : Finset (Fin 3 × Fin m) := Finset.univ
  let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
  let crossS := cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)
  let crossNS := cross.filter (fun e => ¬ (e.1 ∈ S ∨ e.2 ∈ S))
  have hsum_c : crossS.card + crossNS.card = cross.card := by
    have hd : Disjoint crossS crossNS := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [crossS, crossNS, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hu : crossS ∪ crossNS = cross := by
      ext e
      simp only [crossS, crossNS, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  let R := fun i : Fin 3 => U.filter (fun v => v.1 = i ∧ v ∉ S)
  have hcross_eq : cross =
      (sliceU m 0 ×ˢ sliceU m 1) ∪ (sliceU m 0 ×ˢ sliceU m 2) ∪ (sliceU m 1 ×ˢ sliceU m 2) := by
    ext e
    simp only [cross, U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_union, sliceU]
    rw [fin3_lt_iff]
    tauto
  have hcross_card : cross.card = 3 * m * m := by
    have hd1 : Disjoint (sliceU m 0 ×ˢ sliceU m 1) (sliceU m 0 ×ˢ sliceU m 2) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_product, sliceU, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact fin3_12 (h1.2.symm.trans h2.2)
    have hd2 : Disjoint ((sliceU m 0 ×ˢ sliceU m 1) ∪ (sliceU m 0 ×ˢ sliceU m 2))
        (sliceU m 1 ×ˢ sliceU m 2) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_union, Finset.mem_product, sliceU, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact fin3_01 (h1.symm.trans h2.1)
      · exact fin3_01 (h1.symm.trans h2.1)
    rw [hcross_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_product, Finset.card_product, Finset.card_product,
      card_sliceU, card_sliceU, card_sliceU]
    ring
  have hcrossNS_eq : crossNS =
      (R 0 ×ˢ R 1) ∪ (R 0 ×ˢ R 2) ∪ (R 1 ×ˢ R 2) := by
    ext e
    simp only [crossNS, cross, U, R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_union, not_or]
    rw [fin3_lt_iff]
    tauto
  have hcrossNS_card : crossNS.card =
      (R 0).card * (R 1).card + (R 0).card * (R 2).card + (R 1).card * (R 2).card := by
    have hd1 : Disjoint (R 0 ×ˢ R 1) (R 0 ×ˢ R 2) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_product, R, Finset.mem_filter] at h1 h2
      exact fin3_12 (h1.2.2.1.symm.trans h2.2.2.1)
    have hd2 : Disjoint ((R 0 ×ˢ R 1) ∪ (R 0 ×ˢ R 2)) (R 1 ×ˢ R 2) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_union, Finset.mem_product, R, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact fin3_01 (h1.2.1.symm.trans h2.1.2.1)
      · exact fin3_01 (h1.2.1.symm.trans h2.1.2.1)
    rw [hcrossNS_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_product, Finset.card_product, Finset.card_product]
  have hr0 := nonS_slice_card S 0
  have hr1 := nonS_slice_card S 1
  have hr2 := nonS_slice_card S 2
  have hs := sum_parts_card S
  zify at hsum_c hcross_card hcrossNS_card hr0 hr1 hr2 hs
  have hr0' : ((R 0).card : Int) = (m : Int) - (S.filter (fun v => v.1 = 0)).card := by
    have : ((R 0).card : Int) + ((S.filter (fun v => v.1 = 0)).card : Int) = m := hr0
    linarith
  have hr1' : ((R 1).card : Int) = (m : Int) - (S.filter (fun v => v.1 = 1)).card := by
    have : ((R 1).card : Int) + ((S.filter (fun v => v.1 = 1)).card : Int) = m := hr1
    linarith
  have hr2' : ((R 2).card : Int) = (m : Int) - (S.filter (fun v => v.1 = 2)).card := by
    have : ((R 2).card : Int) + ((S.filter (fun v => v.1 = 2)).card : Int) = m := hr2
    linarith
  rw [hr0', hr1', hr2'] at hcrossNS_card
  have hring :
      3 * (m : Int) * m -
        (((m : Int) - (S.filter (fun v => v.1 = 0)).card) *
          ((m : Int) - (S.filter (fun v => v.1 = 1)).card) +
        ((m : Int) - (S.filter (fun v => v.1 = 0)).card) *
          ((m : Int) - (S.filter (fun v => v.1 = 2)).card) +
        ((m : Int) - (S.filter (fun v => v.1 = 1)).card) *
          ((m : Int) - (S.filter (fun v => v.1 = 2)).card)) =
        2 * (m : Int) * ((S.filter (fun v => v.1 = 0)).card +
          (S.filter (fun v => v.1 = 1)).card + (S.filter (fun v => v.1 = 2)).card) -
        ((S.filter (fun v => v.1 = 0)).card : Int) * (S.filter (fun v => v.1 = 1)).card -
        ((S.filter (fun v => v.1 = 0)).card : Int) * (S.filter (fun v => v.1 = 2)).card -
        ((S.filter (fun v => v.1 = 1)).card : Int) * (S.filter (fun v => v.1 = 2)).card := by
    ring
  change (crossS.card : Int) = _
  rw [hs]
  linarith

lemma mod3_balance_identity (k : Nat) :
    let s0 := (k + 2) / 3
    let s1 := (k + 1) / 3
    let s2 := k / 3
    s0 + s1 + s2 = k ∧
    (s0 : Int) * s1 + s0 * s2 + s1 * s2 + s0 = (((k + 2) ^ 2 / 3 : Nat) : Int) - k - 1 := by
  have hdiv := Nat.div_add_mod k 3
  have hmod := Nat.mod_lt k (by omega : 0 < 3)
  set q := k / 3
  set r := k % 3
  have hk : k = 3 * q + r := by omega
  interval_cases r
  · have h0 : (k + 2) / 3 = q := by omega
    have h1 : (k + 1) / 3 = q := by omega
    have hsq : (k + 2) ^ 2 / 3 = 3 * q ^ 2 + 4 * q + 1 := by
      rw [hk]
      have : (3 * q + 0 + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by ring
      omega
    refine ⟨by omega, ?_⟩
    rw [h0, h1, hsq]
    push_cast [hk]
    ring
  · have h0 : (k + 2) / 3 = q + 1 := by omega
    have h1 : (k + 1) / 3 = q := by omega
    have hsq : (k + 2) ^ 2 / 3 = 3 * q ^ 2 + 6 * q + 3 := by
      rw [hk]
      have : (3 * q + 1 + 2) ^ 2 = 3 * (3 * q ^ 2 + 6 * q + 3) := by ring
      omega
    refine ⟨by omega, ?_⟩
    rw [h0, h1, hsq]
    push_cast [hk]
    ring
  · have h0 : (k + 2) / 3 = q + 1 := by omega
    have h1 : (k + 1) / 3 = q + 1 := by omega
    have hsq : (k + 2) ^ 2 / 3 = 3 * q ^ 2 + 8 * q + 5 := by
      rw [hk]
      have : (3 * q + 2 + 2) ^ 2 = 3 * (3 * q ^ 2 + 8 * q + 5) + 1 := by ring
      omega
    refine ⟨by omega, ?_⟩
    rw [h0, h1, hsq]
    push_cast [hk]
    ring

lemma balance_upper_bound (a b c : Nat) :
    3 * (a * b + a * c + b * c + a + (a + b + c) + 1) ≤ (a + b + c + 2) ^ 2 := by
  zify
  have h : 2 * (((a : Int) + b + c + 2) ^ 2 -
      3 * (a * b + a * c + b * c + a + (a + b + c) + 1)) =
      ((a : Int) - 1 - b) ^ 2 + ((a : Int) - 1 - c) ^ 2 + ((b : Int) - c) ^ 2 := by ring
  nlinarith [sq_nonneg ((a : Int) - 1 - b), sq_nonneg ((a : Int) - 1 - c), sq_nonneg ((b : Int) - c)]

lemma card_univ_filter_eq {α : Type*} (F1 F2 : Fintype α) (p q : α → Prop)
    (d1 : DecidablePred p) (d2 : DecidablePred q) (hpq : ∀ x, p x ↔ q x) :
    (@Finset.filter α p d1 (@Finset.univ α F1)).card =
    (@Finset.filter α q d2 (@Finset.univ α F2)).card := by
  refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨@Finset.mem_univ α F2 x, (hpq x).mp hx.2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨x, Finset.mem_filter.mpr ⟨@Finset.mem_univ α F1 x, (hpq x).mpr hx.2⟩, rfl⟩

lemma mul_card_eq_of_bij {α : Type*} {a b : Nat}
    {F1 F2 F3 F4 : Fintype α}
    {p1 p2 q1 q2 : α → Prop}
    {dp1 : DecidablePred p1} {dp2 : DecidablePred p2}
    {dq1 : DecidablePred q1} {dq2 : DecidablePred q2}
    (h1 : a * (@Finset.filter α p1 dp1 (@Finset.univ α F1)).card =
          b * (@Finset.filter α q1 dq1 (@Finset.univ α F2)).card)
    (hp : ∀ x, p1 x ↔ p2 x) (hq : ∀ x, q1 x ↔ q2 x) :
    a * (@Finset.filter α p2 dp2 (@Finset.univ α F3)).card =
    b * (@Finset.filter α q2 dq2 (@Finset.univ α F4)).card := by
  rw [card_univ_filter_eq F3 F1 p2 p1 dp2 dp1 (fun x => (hp x).symm),
      card_univ_filter_eq F4 F2 q2 q1 dq2 dq1 (fun x => (hq x).symm)]
  exact h1

lemma card_cross_filter_eq {α : Type*} (s1 s2 : Finset α)
    (p1 p2 q1 q2 : α → Prop)
    (dp1 : DecidablePred p1) (dp2 : DecidablePred p2)
    (dq1 : DecidablePred q1) (dq2 : DecidablePred q2)
    (hs : ∀ x, x ∈ s1 ↔ x ∈ s2)
    (hp : ∀ x, p1 x ↔ p2 x) (hq : ∀ x, q1 x ↔ q2 x) :
    (@Finset.filter α q1 dq1 (@Finset.filter α p1 dp1 s1)).card =
    (@Finset.filter α q2 dq2 (@Finset.filter α p2 dp2 s2)).card := by
  refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx ⊢
    exact ⟨⟨(hs x).mp hx.1.1, (hp x).mp hx.1.2⟩, (hq x).mp hx.2⟩
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(hs x).mpr hx.1.1, (hp x).mpr hx.1.2⟩, (hq x).mpr hx.2⟩, rfl⟩

lemma budget_to_build_std (m k T : Nat) (hk5 : 5 ≤ k) (hm : k + 6 ≤ 3 * m)
    (hbudget : 2 * m * k + 2 * k + 1 ≤ T + 2 * m + (k + 2) ^ 2 / 3) :
    let C := Fin 3
    let V := C × Fin m
    let U := (Finset.univ : Finset V)
    let W := (Finset.univ : Finset (V → C))
    let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
    ∃ S : Finset V, ∃ K : Finset (V × V),
      S.card = k ∧ (∀ i : C, ∃ v ∈ U, v ∉ S ∧ v.1 = i) ∧
      (∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1) ∧
      (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card ∧
      ∀ G : SimpleGraph V,
        let fits := fun f : V → C => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
        let input := (W.filter (fun f => fits f ∧ ∀ u ∈ U, u ∉ S → f u = 0)).card
        let output := (W.filter (fun g => fits g ∧
          (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
          (∀ e ∈ K, g e.1 ≠ g e.2))).card
        1 * output = 2 * input := by
  intro C V U W cross
  set s0 := (k + 2) / 3
  set s1 := (k + 1) / 3
  set s2 := k / 3
  have hs_id := mod3_balance_identity k
  have hs_sum : s0 + s1 + s2 = k := hs_id.1
  have hs_bal : (s0 : Int) * s1 + s0 * s2 + s1 * s2 + s0 = (((k + 2) ^ 2 / 3 : Nat) : Int) - k - 1 :=
    hs_id.2
  have hs0_ge : 2 ≤ s0 := by omega
  have hs0_lt : s0 < m := by omega
  have hs1_lt : s1 < m := by omega
  have hs2_lt : s2 < m := by omega
  let sFun : C → Nat := fun i => if i = 0 then s0 else if i = 1 then s1 else s2
  have hsFun_lt : ∀ i : C, sFun i < m := by
    intro i
    rcases fin3_cases i with h0 | h1 | h2
    · rw [h0]; simp only [sFun, ↓reduceIte]; exact hs0_lt
    · rw [h1]; simp only [sFun, fin3_01.symm, ↓reduceIte]; exact hs1_lt
    · rw [h2]; simp only [sFun, fin3_02.symm, fin3_12.symm, ↓reduceIte]; exact hs2_lt
  let S : Finset V := U.filter (fun v => v.2.val < sFun v.1)
  have hs_part : ∀ i : C, (S.filter (fun v => v.1 = i)).card = sFun i := by
    intro i
    have hbij : (S.filter (fun v => v.1 = i)).card = (Finset.range (sFun i)).card := by
      refine Finset.card_bij (fun v _ => v.2.val) ?_ ?_ ?_
      · intro v hv
        simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [Finset.mem_range, ← hv.2]
        exact hv.1
      · intro v1 hv1 v2 hv2 hEq
        simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        exact Prod.ext (hv1.2.trans hv2.2.symm) (Fin.ext hEq)
      · intro j hj
        rw [Finset.mem_range] at hj
        have hjm : j < m := lt_trans hj (hsFun_lt i)
        refine ⟨(i, ⟨j, hjm⟩), ?_, rfl⟩
        simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj, trivial⟩
    rw [hbij, Finset.card_range]
  have hScard : S.card = k := by
    rw [sum_parts_card S, hs_part 0, hs_part 1, hs_part 2]
    exact hs_sum
  have hm_pos : 0 < m := by omega
  let rOf : C → V := fun i => (i, ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩)
  have hrOf_nS : ∀ i : C, rOf i ∉ S := by
    intro i hmem
    simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and, rOf] at hmem
    have := hsFun_lt i
    omega
  have hnonS : ∀ i : C, ∃ v ∈ U, v ∉ S ∧ v.1 = i := by
    intro i
    exact ⟨rOf i, Finset.mem_univ _, hrOf_nS i, rfl⟩
  let u0 : V := (0, ⟨0, hm_pos⟩)
  have hu0_S : u0 ∈ S := by
    simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and, u0, sFun, ↓reduceIte]
    omega
  let K : Finset (V × V) := ({u0} : Finset V) ×ˢ (U.filter (fun v => v ∉ S ∧ v.1 ≠ 0))
  have hK_mem : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1 := by
    intro e he
    dsimp only [K, U] at he
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter] at he
    rcases he with ⟨he1, _, he2, hne⟩
    rw [he1]
    exact ⟨hu0_S, he2, hne.symm⟩
  have hK_card : K.card = (Finset.univ.filter (fun v : V => v.1 = 1 ∧ v ∉ S)).card +
      (Finset.univ.filter (fun v : V => v.1 = 2 ∧ v ∉ S)).card := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun v : V => v.1 = 1 ∧ v ∉ S))
        (Finset.univ.filter (fun v : V => v.1 = 2 ∧ v ∉ S)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact fin3_12 (h1.2.1.symm.trans h2.2.1)
    have hunion : U.filter (fun v => v ∉ S ∧ v.1 ≠ 0) =
        Finset.univ.filter (fun v : V => v.1 = 1 ∧ v ∉ S) ∪
        Finset.univ.filter (fun v : V => v.1 = 2 ∧ v ∉ S) := by
      ext v
      simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin3_cases v.1 with h | h | h
      · rw [h]; constructor
        · intro hcon; exact False.elim (hcon.2 rfl)
        · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact False.elim (fin3_01 h1)
          · exact False.elim (fin3_02 h2)
      · rw [h]; constructor
        · intro hv; exact Or.inl ⟨rfl, hv.1⟩
        · rintro (⟨_, hv⟩ | ⟨h12, _⟩)
          · exact ⟨hv, fin3_01.symm⟩
          · exact False.elim (fin3_12 h12)
      · rw [h]; constructor
        · intro hv; exact Or.inr ⟨rfl, hv.1⟩
        · rintro (⟨h21, _⟩ | ⟨_, hv⟩)
          · exact False.elim (fin3_12 h21.symm)
          · exact ⟨hv, fin3_02.symm⟩
    have hKeq : K.card = (U.filter (fun v => v ∉ S ∧ v.1 ≠ 0)).card := by
      simp [K]
    rw [hKeq, hunion, Finset.card_union_of_disjoint hdisj]
  have hcross_le : (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card := by
    have hcf := cross_S_card_formula S
    have hr1 := nonS_slice_card S 1
    have hr2 := nonS_slice_card S 2
    have hsp0 := hs_part 0
    have hsp1 := hs_part 1
    have hsp2 := hs_part 2
    have hsF0 : sFun 0 = s0 := rfl
    have hsF1 : sFun 1 = s1 := rfl
    have hsF2 : sFun 2 = s2 := rfl
    have hbud : 2 * (m : Int) * k + 2 * k + 1 ≤
        T + 2 * m + (((k + 2) ^ 2 / 3 : Nat) : Int) := by
      exact_mod_cast hbudget
    zify
    zify at hcf hr1 hr2 hK_card hs_sum
    rw [hcf, hScard, hsp0, hsp1, hsp2, hsF0, hsF1, hsF2, hK_card]
    have hr1' : ((Finset.univ.filter (fun v : V => v.1 = 1 ∧ v ∉ S)).card : Int) = m - s1 := by
      have : ((Finset.univ.filter (fun v : V => v.1 = 1 ∧ v ∉ S)).card : Int) +
          ((S.filter (fun v => v.1 = 1)).card : Int) = m := hr1
      rw [hsp1, hsF1] at this; linarith
    have hr2' : ((Finset.univ.filter (fun v : V => v.1 = 2 ∧ v ∉ S)).card : Int) = m - s2 := by
      have : ((Finset.univ.filter (fun v : V => v.1 = 2 ∧ v ∉ S)).card : Int) +
          ((S.filter (fun v => v.1 = 2)).card : Int) = m := hr2
      rw [hsp2, hsF2] at this; linarith
    rw [hr1', hr2']
    linarith
  refine ⟨S, K, hScard, hnonS, hK_mem, hcross_le, ?_⟩
  intro G
  dsimp only
  rw [one_mul]
  let inSet := W.filter (fun f =>
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) ∧ ∀ u ∈ U, u ∉ S → f u = 0)
  let outSet := W.filter (fun g =>
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → g u ≠ g v) ∧
    (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
    (∀ e ∈ K, g e.1 ≠ g e.2))
  have hbij : outSet.card = (inSet ×ˢ (Finset.univ : Finset (Fin 2))).card := by
    refine (Finset.card_bij
      (fun (p : (V → C) × Fin 2) _ =>
        fun v =>
          if v ∈ S then p.1 v
          else if v.1 = 0 then p.1 u0
          else if v.1 = 1 then p.1 u0 + (if p.2 = 0 then 1 else 2)
          else p.1 u0 + (if p.2 = 0 then 2 else 1))
      ?_ ?_ ?_).symm
    · intro ⟨f, t⟩ hp
      rw [Finset.mem_product] at hp
      have hfp := (Finset.mem_filter.mp hp.1).2
      rcases hfp with ⟨hfits, hf0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro u hu v hv hadj
        simp only [hu, hv, ↓reduceIte]
        exact hfits u hu v hv hadj
      · intro u _ hu v _ hv huv
        simp only [hu, hv, ↓reduceIte]
        exact (col_inj (f u0) t).ne huv
      · intro e he
        dsimp only [K, U] at he
        rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter] at he
        rcases he with ⟨he1, _, he2, hne0⟩
        rw [he1]
        simp only [hu0_S, he2, ↓reduceIte]
        exact col_ne_zero (f u0) t e.2.1 hne0
    · intro ⟨f1, t1⟩ h1 ⟨f2, t2⟩ h2 hEq
      rw [Finset.mem_product] at h1 h2
      have hf1_0 := (Finset.mem_filter.mp h1.1).2.2
      have hf2_0 := (Finset.mem_filter.mp h2.1).2.2
      dsimp only at hf1_0 hf2_0 hEq
      have hfEq : f1 = f2 := by
        funext v
        by_cases hv : v ∈ S
        · have hfun := congr_fun hEq v
          simpa [hv] using hfun
        · rw [hf1_0 v (Finset.mem_univ _) hv, hf2_0 v (Finset.mem_univ _) hv]
      have htEq : t1 = t2 := by
        have hv := congr_fun hEq (rOf 1)
        have hr1 : rOf 1 ∉ S := hrOf_nS 1
        simp only [hr1, ↓reduceIte, rOf, fin3_01.symm] at hv
        rw [hfEq] at hv
        by_contra hne
        have hadd := fin3_add_ne (f2 u0)
        rcases fin2_cases t1 with ht1 | ht1 <;> rcases fin2_cases t2 with ht2 | ht2
        · exact hne (ht1.trans ht2.symm)
        · rw [ht1, ht2] at hv; exact hadd hv
        · rw [ht1, ht2] at hv; exact hadd.symm hv
        · exact hne (ht1.trans ht2.symm)
      exact Prod.ext hfEq htEq
    · intro g hg
      have hgp := (Finset.mem_filter.mp hg).2
      rcases hgp with ⟨hfits, hdiff, hK⟩
      let f : V → C := fun v => if v ∈ S then g v else 0
      have hf_in : f ∈ inSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro u hu v hv hadj
          simp only [f, hu, hv, ↓reduceIte]
          exact hfits u hu v hv hadj
        · intro u _ hu; simp [f, hu]
      have hc01 : g (rOf 0) ≠ g (rOf 1) :=
        hdiff (rOf 0) (Finset.mem_univ _) (hrOf_nS 0) (rOf 1) (Finset.mem_univ _) (hrOf_nS 1) fin3_01
      have hc02 : g (rOf 0) ≠ g (rOf 2) :=
        hdiff (rOf 0) (Finset.mem_univ _) (hrOf_nS 0) (rOf 2) (Finset.mem_univ _) (hrOf_nS 2) fin3_02
      have hc12 : g (rOf 1) ≠ g (rOf 2) :=
        hdiff (rOf 1) (Finset.mem_univ _) (hrOf_nS 1) (rOf 2) (Finset.mem_univ _) (hrOf_nS 2) fin3_12
      have hgu0_1 : g u0 ≠ g (rOf 1) := by
        apply hK (u0, rOf 1)
        dsimp only [K, U]
        rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter]
        exact ⟨rfl, Finset.mem_univ _, hrOf_nS 1, fin3_01.symm⟩
      have hgu0_2 : g u0 ≠ g (rOf 2) := by
        apply hK (u0, rOf 2)
        dsimp only [K, U]
        rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter]
        exact ⟨rfl, Finset.mem_univ _, hrOf_nS 2, fin3_02.symm⟩
      have hgu0 : g u0 = g (rOf 0) := by
        have h0v : (g (rOf 0)).val < 3 := (g (rOf 0)).isLt
        have h1v : (g (rOf 1)).val < 3 := (g (rOf 1)).isLt
        have h2v : (g (rOf 2)).val < 3 := (g (rOf 2)).isLt
        have huv : (g u0).val < 3 := (g u0).isLt
        apply Fin.ext
        have : (g (rOf 0)).val ≠ (g (rOf 1)).val := fun h => hc01 (Fin.ext h)
        have : (g (rOf 0)).val ≠ (g (rOf 2)).val := fun h => hc02 (Fin.ext h)
        have : (g (rOf 1)).val ≠ (g (rOf 2)).val := fun h => hc12 (Fin.ext h)
        have : (g u0).val ≠ (g (rOf 1)).val := fun h => hgu0_1 (Fin.ext h)
        have : (g u0).val ≠ (g (rOf 2)).val := fun h => hgu0_2 (Fin.ext h)
        omega
      let t : Fin 2 := if g (rOf 1) = g u0 + 1 then 0 else 1
      have hfu0 : f u0 = g u0 := by simp [f, hu0_S]
      have htrip := fin3_triple_cases (g u0) (g (rOf 1)) (g (rOf 2))
        hgu0_1.symm hgu0_2.symm hc12.symm
      have hgr1 : g (rOf 1) = f u0 + (if t = 0 then 1 else 2) := by
        rw [hfu0]
        rcases htrip with ⟨h1, _⟩ | ⟨h1, _⟩
        · simp [t, h1]
        · simp [t, h1]
      have hgr2 : g (rOf 2) = f u0 + (if t = 0 then 2 else 1) := by
        rw [hfu0]
        rcases htrip with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [t, h1, h2]
        · have hne : g (rOf 1) ≠ g u0 + 1 := by rw [h1]; exact (fin3_add_ne (g u0)).symm
          simp [t, hne, h2]
      refine ⟨(f, t), Finset.mem_product.mpr ⟨hf_in, Finset.mem_univ _⟩, ?_⟩
      funext v
      by_cases hv : v ∈ S
      · simp [f, hv]
      · simp only [hv, ↓reduceIte]
        rcases fin3_cases v.1 with hv0 | hv1 | hv2
        · simp only [hv0, ↓reduceIte, hfu0, hgu0]
          have h1 : g v ≠ g (rOf 1) :=
            hdiff v (Finset.mem_univ _) hv (rOf 1) (Finset.mem_univ _) (hrOf_nS 1) (hv0 ▸ fin3_01)
          have h2 : g v ≠ g (rOf 2) :=
            hdiff v (Finset.mem_univ _) hv (rOf 2) (Finset.mem_univ _) (hrOf_nS 2) (hv0 ▸ fin3_02)
          have h0v : (g (rOf 0)).val < 3 := (g (rOf 0)).isLt
          have h1v : (g (rOf 1)).val < 3 := (g (rOf 1)).isLt
          have h2v : (g (rOf 2)).val < 3 := (g (rOf 2)).isLt
          have hvv : (g v).val < 3 := (g v).isLt
          apply Fin.ext
          have : (g (rOf 0)).val ≠ (g (rOf 1)).val := fun h => hc01 (Fin.ext h)
          have : (g (rOf 0)).val ≠ (g (rOf 2)).val := fun h => hc02 (Fin.ext h)
          have : (g (rOf 1)).val ≠ (g (rOf 2)).val := fun h => hc12 (Fin.ext h)
          have : (g v).val ≠ (g (rOf 1)).val := fun h => h1 (Fin.ext h)
          have : (g v).val ≠ (g (rOf 2)).val := fun h => h2 (Fin.ext h)
          omega
        · simp only [hv1, fin3_01.symm, ↓reduceIte, ← hgr1]
          have h0 : g v ≠ g (rOf 0) :=
            hdiff v (Finset.mem_univ _) hv (rOf 0) (Finset.mem_univ _) (hrOf_nS 0) (hv1 ▸ fin3_01.symm)
          have h2 : g v ≠ g (rOf 2) :=
            hdiff v (Finset.mem_univ _) hv (rOf 2) (Finset.mem_univ _) (hrOf_nS 2) (hv1 ▸ fin3_12)
          have h0v : (g (rOf 0)).val < 3 := (g (rOf 0)).isLt
          have h1v : (g (rOf 1)).val < 3 := (g (rOf 1)).isLt
          have h2v : (g (rOf 2)).val < 3 := (g (rOf 2)).isLt
          have hvv : (g v).val < 3 := (g v).isLt
          apply Fin.ext
          have : (g (rOf 0)).val ≠ (g (rOf 1)).val := fun h => hc01 (Fin.ext h)
          have : (g (rOf 0)).val ≠ (g (rOf 2)).val := fun h => hc02 (Fin.ext h)
          have : (g (rOf 1)).val ≠ (g (rOf 2)).val := fun h => hc12 (Fin.ext h)
          have : (g v).val ≠ (g (rOf 0)).val := fun h => h0 (Fin.ext h)
          have : (g v).val ≠ (g (rOf 2)).val := fun h => h2 (Fin.ext h)
          omega
        · simp only [hv2, fin3_02.symm, fin3_12.symm, ↓reduceIte, ← hgr2]
          have h0 : g v ≠ g (rOf 0) :=
            hdiff v (Finset.mem_univ _) hv (rOf 0) (Finset.mem_univ _) (hrOf_nS 0) (hv2 ▸ fin3_02.symm)
          have h1 : g v ≠ g (rOf 1) :=
            hdiff v (Finset.mem_univ _) hv (rOf 1) (Finset.mem_univ _) (hrOf_nS 1) (hv2 ▸ fin3_12.symm)
          have h0v : (g (rOf 0)).val < 3 := (g (rOf 0)).isLt
          have h1v : (g (rOf 1)).val < 3 := (g (rOf 1)).isLt
          have h2v : (g (rOf 2)).val < 3 := (g (rOf 2)).isLt
          have hvv : (g v).val < 3 := (g v).isLt
          apply Fin.ext
          have : (g (rOf 0)).val ≠ (g (rOf 1)).val := fun h => hc01 (Fin.ext h)
          have : (g (rOf 0)).val ≠ (g (rOf 2)).val := fun h => hc02 (Fin.ext h)
          have : (g (rOf 1)).val ≠ (g (rOf 2)).val := fun h => hc12 (Fin.ext h)
          have : (g v).val ≠ (g (rOf 0)).val := fun h => h0 (Fin.ext h)
          have : (g v).val ≠ (g (rOf 1)).val := fun h => h1 (Fin.ext h)
          omega
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  ring

lemma output_eq_six_mul_M {m : Nat} (S : Finset (Fin 3 × Fin m))
    (K : Finset ((Fin 3 × Fin m) × (Fin 3 × Fin m)))
    (r : Fin 3 → Fin 3 × Fin m)
    (hr_nS : ∀ i : Fin 3, r i ∉ S)
    (hr_1 : ∀ i : Fin 3, (r i).1 = i)
    (hK_mem : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1)
    (G : SimpleGraph (Fin 3 × Fin m)) :
    let C := Fin 3
    let V := C × Fin m
    let U := (Finset.univ : Finset V)
    let W := (Finset.univ : Finset (V → C))
    let A := fun u : V => Finset.univ.filter (fun j : C => j ≠ u.1 ∧ ∃ v : V, v ∉ S ∧ v.1 = j ∧ (u, v) ∈ K)
    let B := fun u : V => Finset.univ \ A u
    let Mset := W.filter (fun f =>
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) ∧
      (∀ u ∈ U, u ∉ S → f u = 0) ∧
      (∀ u ∈ S, f u ∈ B u))
    let outSet := W.filter (fun g =>
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → g u ≠ g v) ∧
      (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
      (∀ e ∈ K, g e.1 ≠ g e.2))
    outSet.card = 6 * Mset.card := by
  intro C V U W A B Mset outSet
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm C)).card = 6 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [← hcard_perm, ← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : Equiv.Perm C × (V → C)) _ =>
      fun v => if v ∈ S then p.1 (p.2 v) else p.1 v.1)
    ?_ ?_ ?_).symm
  · intro ⟨π, f⟩ hp
    rw [Finset.mem_product] at hp
    have hfp := (Finset.mem_filter.mp hp.2).2
    rcases hfp with ⟨hfits, hf0, hfB⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro u hu v hv hadj
      simp only [hu, hv, ↓reduceIte]
      exact π.injective.ne (hfits u hu v hv hadj)
    · intro u _ hu v _ hv huv
      simp only [hu, hv, ↓reduceIte]
      exact π.injective.ne huv
    · intro e he
      have ⟨he1, he2, hne⟩ := hK_mem e he
      simp only [he1, he2, ↓reduceIte]
      have hfu : f e.1 ∈ B e.1 := hfB e.1 he1
      simp only [B, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        not_and] at hfu
      have hfne : f e.1 ≠ e.2.1 := by
        intro heq
        exact hfu (by rw [heq]; exact hne.symm) ⟨e.2, he2, heq.symm, he⟩
      exact π.injective.ne hfne
  · intro ⟨π1, f1⟩ h1 ⟨π2, f2⟩ h2 hEq
    rw [Finset.mem_product] at h1 h2
    have hf1_0 := (Finset.mem_filter.mp h1.2).2.2.1
    have hf2_0 := (Finset.mem_filter.mp h2.2).2.2.1
    dsimp only at hf1_0 hf2_0
    have hπ : π1 = π2 := by
      ext i
      have hv := congr_fun hEq (r i)
      simp only [hr_nS i, ↓reduceIte, hr_1 i] at hv
      exact congr_arg Fin.val hv
    subst hπ
    have hf : f1 = f2 := by
      funext v
      by_cases hv : v ∈ S
      · have hfun := congr_fun hEq v
        simp only [hv, ↓reduceIte] at hfun
        exact π1.injective hfun
      · rw [hf1_0 v (Finset.mem_univ _) hv, hf2_0 v (Finset.mem_univ _) hv]
    exact Prod.ext rfl hf
  · intro g hg
    have hgp := (Finset.mem_filter.mp hg).2
    rcases hgp with ⟨hfits, hdiff, hK⟩
    have hinj : Function.Injective (fun i : C => g (r i)) := by
      intro i j hij
      by_contra hne
      exact hdiff (r i) (Finset.mem_univ _) (hr_nS i) (r j) (Finset.mem_univ _) (hr_nS j)
        (by rw [hr_1 i, hr_1 j]; exact hne) hij
    let π : Equiv.Perm C := Equiv.ofBijective (fun i : C => g (r i))
      (Finite.injective_iff_bijective.mp hinj)
    have hπ_apply : ∀ i : C, π i = g (r i) := fun _ => rfl
    have hg_nonS : ∀ v : V, v ∉ S → g v = π v.1 := by
      intro v hv
      obtain ⟨i, hi⟩ := π.surjective (g v)
      have hiv : i = v.1 := by
        by_contra hne
        have hgv := hdiff v (Finset.mem_univ _) hv (r i) (Finset.mem_univ _) (hr_nS i)
          (by rw [hr_1 i]; exact Ne.symm hne)
        rw [← hi, hπ_apply i] at hgv
        exact hgv rfl
      rw [← hi, hiv]
    let f : V → C := fun v => if v ∈ S then π.symm (g v) else 0
    have hf_M : f ∈ Mset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro u hu v hv hadj
        simp only [f, hu, hv, ↓reduceIte]
        exact π.symm.injective.ne (hfits u hu v hv hadj)
      · intro u _ hu; simp [f, hu]
      · intro u hu
        simp only [B, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          not_and]
        intro _ ⟨v, hv_nS, hv1, huvK⟩
        have hguv := hK (u, v) huvK
        have hgv : g v = π v.1 := hg_nonS v hv_nS
        have hfu : f u = π.symm (g u) := by simp [f, hu]
        rw [hv1, hfu, Equiv.apply_symm_apply] at hgv
        exact hguv hgv.symm
    refine ⟨(π, f), Finset.mem_product.mpr ⟨Finset.mem_univ _, hf_M⟩, ?_⟩
    funext v
    by_cases hv : v ∈ S
    · simp [f, hv]
    · simp [hv, hg_nonS v hv]

lemma card_split_two {m : Nat} (u w : Fin 3 × Fin m) (huw : u ≠ w)
    (R : ((Fin 3 × Fin m) → Fin 3) → Prop)
    (hR : ∀ f g, (∀ x, x ≠ u → x ≠ w → f x = g x) → (R f ↔ R g))
    (Q : Finset (Fin 3 × Fin 3))
    (d1 : DecidablePred (fun f => R f ∧ (f u, f w) ∈ Q))
    (d2 : DecidablePred (fun f => R f ∧ f u = 0 ∧ f w = 0)) :
    (@Finset.filter ((Fin 3 × Fin m) → Fin 3) (fun f => R f ∧ (f u, f w) ∈ Q) d1 Finset.univ).card =
    Q.card * (@Finset.filter ((Fin 3 × Fin m) → Fin 3) (fun f => R f ∧ f u = 0 ∧ f w = 0) d2 Finset.univ).card := by
  rw [mul_comm, ← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : ((Fin 3 × Fin m) → Fin 3) × (Fin 3 × Fin 3)) _ =>
      fun x => if x = u then p.2.1 else if x = w then p.2.2 else p.1 x)
    ?_ ?_ ?_).symm
  · intro ⟨f, (c1, c2)⟩ hp
    rw [Finset.mem_product] at hp
    have hfp := (Finset.mem_filter.mp hp.1).2
    have hRf : R (fun x => if x = u then c1 else if x = w then c2 else f x) :=
      (hR _ f (fun x hxu hxw => by simp [hxu, hxw])).mpr hfp.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRf, ?_⟩
    simpa [huw.symm] using hp.2
  · intro ⟨f1, (a1, b1)⟩ h1 ⟨f2, (a2, b2)⟩ h2 hEq
    rw [Finset.mem_product] at h1 h2
    have hf1 := (Finset.mem_filter.mp h1.1).2.2
    have hf2 := (Finset.mem_filter.mp h2.1).2.2
    dsimp only at hf1 hf2 hEq
    have ha_eq : a1 = a2 := by simpa using congr_fun hEq u
    have hb_eq : b1 = b2 := by simpa [huw.symm] using congr_fun hEq w
    have hf_eq : f1 = f2 := by
      funext x
      by_cases hxu : x = u
      · rw [hxu, hf1.1, hf2.1]
      · by_cases hxw : x = w
        · rw [hxw, hf1.2, hf2.2]
        · have hfun := congr_fun hEq x
          simpa [hxu, hxw] using hfun
    exact Prod.ext hf_eq (Prod.ext ha_eq hb_eq)
  · intro f hf
    have hfp := (Finset.mem_filter.mp hf).2
    let f' : (Fin 3 × Fin m) → Fin 3 := fun x => if x = u ∨ x = w then 0 else f x
    have hRf' : R f' :=
      (hR f' f (fun x hxu hxw => by simp [f', hxu, hxw])).mpr hfp.1
    have hf' : f' ∈ @Finset.filter ((Fin 3 × Fin m) → Fin 3) (fun g => R g ∧ g u = 0 ∧ g w = 0) d2 Finset.univ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRf', by simp [f'], by simp [f']⟩
    refine ⟨(f', (f u, f w)), Finset.mem_product.mpr ⟨hf', hfp.2⟩, ?_⟩
    funext x
    by_cases hxu : x = u
    · simp [hxu]
    · by_cases hxw : x = w
      · simp [hxw, huw.symm]
      · simp [f', hxu, hxw]

set_option maxHeartbeats 400000 in
lemma pair_B_card_eq {m : Nat} (S : Finset (Fin 3 × Fin m))
    (K : Finset ((Fin 3 × Fin m) × (Fin 3 × Fin m)))
    (r : Fin 3 → Fin 3 × Fin m)
    (hr_nS : ∀ i : Fin 3, r i ∉ S)
    (hr_1 : ∀ i : Fin 3, (r i).1 = i)
    (hK_mem : ∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1)
    (a b : Nat) (ha : 0 < a)
    (hbuild : ∀ G : SimpleGraph (Fin 3 × Fin m),
      let C := Fin 3
      let V := C × Fin m
      let U := (Finset.univ : Finset V)
      let W := (Finset.univ : Finset (V → C))
      let fits := fun f : V → C => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
      let input := (W.filter (fun f => fits f ∧ ∀ u ∈ U, u ∉ S → f u = 0)).card
      let output := (W.filter (fun g => fits g ∧
        (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
        (∀ e ∈ K, g e.1 ≠ g e.2))).card
      a * output = b * input)
    (u w : Fin 3 × Fin m) (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w) :
    let A := fun x : Fin 3 × Fin m =>
      Finset.univ.filter (fun j : Fin 3 => j ≠ x.1 ∧ ∃ v, v ∉ S ∧ v.1 = j ∧ (x, v) ∈ K)
    let B := fun x : Fin 3 × Fin m => Finset.univ \ A x
    3 * (B u ∩ B w).card = (B u).card * (B w).card := by
  intro A B
  let C := Fin 3
  let V := C × Fin m
  let U := (Finset.univ : Finset V)
  let W := (Finset.univ : Finset (V → C))
  let G0 : SimpleGraph V := ⊥
  let G1 : SimpleGraph V := SimpleGraph.fromRel (fun x y => (x = u ∧ y = w) ∨ (x = w ∧ y = u))
  have hG1_adj : ∀ x y : V, G1.Adj x y ↔ (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
    intro x y
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, (h | h)⟩
      · exact h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨huw, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨huw.symm, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  let RQ : (V → C) → Prop := fun f => ∀ x ∈ U, x ∉ S → f x = 0
  have hRQ : ∀ f g, (∀ x, x ≠ u → x ≠ w → f x = g x) → (RQ f ↔ RQ g) := by
    intro f g hfg
    constructor <;> intro h x hx hxnS
    · have hxu : x ≠ u := fun he => hxnS (he ▸ hu)
      have hxw : x ≠ w := fun he => hxnS (he ▸ hw)
      rw [← hfg x hxu hxw]; exact h x hx hxnS
    · have hxu : x ≠ u := fun he => hxnS (he ▸ hu)
      have hxw : x ≠ w := fun he => hxnS (he ▸ hw)
      rw [hfg x hxu hxw]; exact h x hx hxnS
  let RP : (V → C) → Prop := fun f =>
    (∀ x ∈ U, x ∉ S → f x = 0) ∧ (∀ x ∈ S, x ≠ u → x ≠ w → f x ∈ B x)
  have hRP : ∀ f g, (∀ x, x ≠ u → x ≠ w → f x = g x) → (RP f ↔ RP g) := by
    intro f g hfg
    constructor <;> intro ⟨h1, h2⟩
    · refine ⟨(hRQ f g hfg).mp h1, ?_⟩
      intro x hx hxu hxw; rw [← hfg x hxu hxw]; exact h2 x hx hxu hxw
    · refine ⟨(hRQ f g hfg).mpr h1, ?_⟩
      intro x hx hxu hxw; rw [hfg x hxu hxw]; exact h2 x hx hxu hxw
  let Qset := W.filter (fun f => RQ f ∧ f u = 0 ∧ f w = 0)
  let Pset := W.filter (fun f => RP f ∧ f u = 0 ∧ f w = 0)
  have hBx_mem : ∀ x : V, x.1 ∈ B x := by intro x; simp [B, A]
  have hP_pos : 0 < Pset.card := by
    refine Finset.card_pos.mpr ⟨fun x => if x ∈ S ∧ x ≠ u ∧ x ≠ w then x.1 else 0, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x _ hx; simp [hx]
    · intro x hx hxu hxw
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h ⟨hx, hxu, hxw⟩))]
      exact hBx_mem x
    · simp
    · simp
  let pairsAll := (Finset.univ : Finset C) ×ˢ (Finset.univ : Finset C)
  let pairsNe := pairsAll.filter (fun p => p.1 ≠ p.2)
  have h9 : pairsAll.card = 9 := by decide
  have h6 : pairsNe.card = 6 := by decide
  have hin0 : (W.filter (fun f =>
      (∀ x ∈ S, ∀ y ∈ S, G0.Adj x y → f x ≠ f y) ∧ ∀ x ∈ U, x ∉ S → f x = 0)).card =
      9 * Qset.card := by
    have hEq : W.filter (fun f =>
        (∀ x ∈ S, ∀ y ∈ S, G0.Adj x y → f x ≠ f y) ∧ ∀ x ∈ U, x ∉ S → f x = 0) =
        (Finset.univ : Finset (V → C)).filter (fun f => RQ f ∧ (f u, f w) ∈ pairsAll) := by
      ext f
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hf0⟩
        exact ⟨Finset.mem_univ _, hf0, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      · rintro ⟨_, hf0, _⟩
        exact ⟨Finset.mem_univ _, fun _ _ _ _ hadj => False.elim hadj, hf0⟩
    dsimp only [Qset, W]
    rw [hEq, card_split_two u w huw RQ hRQ pairsAll _ _, h9]
  have hin1 : (W.filter (fun f =>
      (∀ x ∈ S, ∀ y ∈ S, G1.Adj x y → f x ≠ f y) ∧ ∀ x ∈ U, x ∉ S → f x = 0)).card =
      6 * Qset.card := by
    have hEq : W.filter (fun f =>
        (∀ x ∈ S, ∀ y ∈ S, G1.Adj x y → f x ≠ f y) ∧ ∀ x ∈ U, x ∉ S → f x = 0) =
        (Finset.univ : Finset (V → C)).filter (fun f => RQ f ∧ (f u, f w) ∈ pairsNe) := by
      ext f
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨_, hf, hf0⟩
        exact ⟨Finset.mem_univ _, hf0, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hf u hu w hw ((hG1_adj u w).mpr (Or.inl ⟨rfl, rfl⟩))⟩⟩
      · rintro ⟨_, hf0, hne⟩
        rw [Finset.mem_filter] at hne
        refine ⟨Finset.mem_univ _, ?_, hf0⟩
        intro x _ y _ hadj
        rw [hG1_adj] at hadj
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne.2
        · exact hne.2.symm
    dsimp only [Qset, W]
    rw [hEq, card_split_two u w huw RQ hRQ pairsNe _ _, h6]
  let Mset0 := W.filter (fun f =>
    (∀ x ∈ S, ∀ y ∈ S, G0.Adj x y → f x ≠ f y) ∧
    (∀ x ∈ U, x ∉ S → f x = 0) ∧
    (∀ x ∈ S, f x ∈ B x))
  let Mset1 := W.filter (fun f =>
    (∀ x ∈ S, ∀ y ∈ S, G1.Adj x y → f x ≠ f y) ∧
    (∀ x ∈ U, x ∉ S → f x = 0) ∧
    (∀ x ∈ S, f x ∈ B x))
  have hM0 : Mset0.card = (B u).card * (B w).card * Pset.card := by
    have hEq : Mset0 = (Finset.univ : Finset (V → C)).filter
        (fun f => RP f ∧ (f u, f w) ∈ B u ×ˢ B w) := by
      ext f
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hf0, hfB⟩
        exact ⟨Finset.mem_univ _, ⟨hf0, fun x hx _ _ => hfB x hx⟩,
          Finset.mem_product.mpr ⟨hfB u hu, hfB w hw⟩⟩
      · rintro ⟨_, ⟨hf0, hfB⟩, hp⟩
        rw [Finset.mem_product] at hp
        refine ⟨Finset.mem_univ _, fun _ _ _ _ hadj => False.elim hadj, hf0, ?_⟩
        intro x hx
        by_cases hxu : x = u
        · exact hxu ▸ hp.1
        · by_cases hxw : x = w
          · exact hxw ▸ hp.2
          · exact hfB x hx hxu hxw
    dsimp only [Pset, W]
    rw [hEq, card_split_two u w huw RP hRP (B u ×ˢ B w) _ _, Finset.card_product]
  let BpairsNe := (B u ×ˢ B w).filter (fun p => p.1 ≠ p.2)
  have hM1 : Mset1.card = BpairsNe.card * Pset.card := by
    have hEq : Mset1 = (Finset.univ : Finset (V → C)).filter
        (fun f => RP f ∧ (f u, f w) ∈ BpairsNe) := by
      ext f
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨_, hf, hf0, hfB⟩
        exact ⟨Finset.mem_univ _, ⟨hf0, fun x hx _ _ => hfB x hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfB u hu, hfB w hw⟩,
            hf u hu w hw ((hG1_adj u w).mpr (Or.inl ⟨rfl, rfl⟩))⟩⟩
      · rintro ⟨_, ⟨hf0, hfB⟩, hp⟩
        rw [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨Finset.mem_univ _, ?_, hf0, ?_⟩
        · intro x _ y _ hadj
          rw [hG1_adj] at hadj
          rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hp.2
          · exact hp.2.symm
        · intro x hx
          by_cases hxu : x = u
          · exact hxu ▸ hp.1.1
          · by_cases hxw : x = w
            · exact hxw ▸ hp.1.2
            · exact hfB x hx hxu hxw
    dsimp only [Pset, W]
    rw [hEq, card_split_two u w huw RP hRP BpairsNe _ _]
  have hBsum : BpairsNe.card + (B u ∩ B w).card = (B u).card * (B w).card := by
    let BpairsEq := (B u ×ˢ B w).filter (fun p => ¬ (p.1 ≠ p.2))
    have hd : Disjoint BpairsNe BpairsEq := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [BpairsNe, BpairsEq, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hu_eq : BpairsNe ∪ BpairsEq = B u ×ˢ B w := by
      ext p; simp only [BpairsNe, BpairsEq, Finset.mem_union, Finset.mem_filter]; tauto
    have hEq_card : BpairsEq.card = (B u ∩ B w).card := by
      refine (Finset.card_bij (fun c _ => (c, c)) ?_ ?_ ?_).symm
      · intro c hc
        rw [Finset.mem_inter] at hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hc, not_not.mpr rfl⟩
      · intro c1 _ c2 _ h; exact (Prod.ext_iff.mp h).1
      · intro ⟨c1, c2⟩ hc
        rw [Finset.mem_filter, Finset.mem_product, not_not] at hc
        dsimp only at hc
        refine ⟨c1, Finset.mem_inter.mpr ⟨hc.1.1, hc.2 ▸ hc.1.2⟩, Prod.ext rfl hc.2⟩
    rw [← hEq_card, ← Finset.card_union_of_disjoint hd, hu_eq, Finset.card_product]
  have hb0 := hbuild G0
  have hb1 := hbuild G1
  dsimp only at hb0 hb1
  have hout0 := output_eq_six_mul_M S K r hr_nS hr_1 hK_mem G0
  have hout1 := output_eq_six_mul_M S K r hr_nS hr_1 hK_mem G1
  dsimp only at hout0 hout1
  set m0 := Mset0.card
  set m1 := Mset1.card
  set q := Qset.card
  set p := Pset.card
  set bp := BpairsNe.card
  set bu := (B u).card
  set bw := (B w).card
  set bi := (B u ∩ B w).card
  have hout0' : (W.filter (fun g =>
      (∀ x ∈ S, ∀ y ∈ S, G0.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ U, x ∉ S → ∀ y ∈ U, y ∉ S → x.1 ≠ y.1 → g x ≠ g y) ∧
      (∀ e ∈ K, g e.1 ≠ g e.2))).card = 6 * m0 := by
    rw [← hout0]
    exact card_univ_filter_eq _ _ _ _ _ _ (fun _ => Iff.rfl)
  have hout1' : (W.filter (fun g =>
      (∀ x ∈ S, ∀ y ∈ S, G1.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ U, x ∉ S → ∀ y ∈ U, y ∉ S → x.1 ≠ y.1 → g x ≠ g y) ∧
      (∀ e ∈ K, g e.1 ≠ g e.2))).card = 6 * m1 := by
    calc (W.filter (fun g =>
        (∀ x ∈ S, ∀ y ∈ S, G1.Adj x y → g x ≠ g y) ∧
        (∀ x ∈ U, x ∉ S → ∀ y ∈ U, y ∉ S → x.1 ≠ y.1 → g x ≠ g y) ∧
        (∀ e ∈ K, g e.1 ≠ g e.2))).card
        = _ := card_univ_filter_eq _ _ _ _ _ _ (fun _ => Iff.rfl)
      _ = 6 * _ := hout1
      _ = 6 * m1 := congr_arg (6 * ·) (card_univ_filter_eq _ _ _ _ _ _ (fun _ => Iff.rfl))
  have hb0_bridge : a * (W.filter (fun g =>
      (∀ x ∈ S, ∀ y ∈ S, G0.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ U, x ∉ S → ∀ y ∈ U, y ∉ S → x.1 ≠ y.1 → g x ≠ g y) ∧
      (∀ e ∈ K, g e.1 ≠ g e.2))).card =
      b * (W.filter (fun f =>
        (∀ x ∈ S, ∀ y ∈ S, G0.Adj x y → f x ≠ f y) ∧
        ∀ x ∈ U, x ∉ S → f x = 0)).card :=
    mul_card_eq_of_bij hb0 (fun _ => by dsimp only [U]; exact Iff.rfl)
      (fun _ => by dsimp only [U]; exact Iff.rfl)
  have hb1_bridge : a * (W.filter (fun g =>
      (∀ x ∈ S, ∀ y ∈ S, G1.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ U, x ∉ S → ∀ y ∈ U, y ∉ S → x.1 ≠ y.1 → g x ≠ g y) ∧
      (∀ e ∈ K, g e.1 ≠ g e.2))).card =
      b * (W.filter (fun f =>
        (∀ x ∈ S, ∀ y ∈ S, G1.Adj x y → f x ≠ f y) ∧
        ∀ x ∈ U, x ∉ S → f x = 0)).card :=
    mul_card_eq_of_bij hb1 (fun _ => by dsimp only [U]; exact Iff.rfl)
      (fun _ => by dsimp only [U]; exact Iff.rfl)
  have hb0' : a * (6 * m0) = b * (9 * q) := by
    rw [← hout0', ← hin0]
    exact hb0_bridge
  have hb1' : a * (6 * m1) = b * (6 * q) := by
    rw [← hout1', ← hin1]
    exact hb1_bridge
  have hrel : (6 * a) * (2 * m0) = (6 * a) * (3 * m1) := by
    calc (6 * a) * (2 * m0)
        = 2 * (a * (6 * m0)) := by ring
      _ = 2 * (b * (9 * q)) := by rw [hb0']
      _ = 3 * (b * (6 * q)) := by ring
      _ = 3 * (a * (6 * m1)) := by rw [← hb1']
      _ = (6 * a) * (3 * m1) := by ring
  have hM_rel : 2 * m0 = 3 * m1 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6 * a) hrel
  rw [hM0, hM1] at hM_rel
  have hM_rel' : (2 * (bu * bw)) * p = (3 * bp) * p := by
    calc (2 * (bu * bw)) * p = 2 * (bu * bw * p) := by ring
      _ = 3 * (bp * p) := hM_rel
      _ = (3 * bp) * p := by ring
  have hB_rel : 2 * (bu * bw) = 3 * bp :=
    Nat.eq_of_mul_eq_mul_right hP_pos hM_rel'
  change bp + bi = bu * bw at hBsum
  omega

lemma build_to_budget_std (m k T : Nat) (hk5 : 5 ≤ k) (a b : Nat) (ha : 0 < a) :
    let C := Fin 3
    let V := C × Fin m
    let U := (Finset.univ : Finset V)
    let W := (Finset.univ : Finset (V → C))
    let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
    (∃ S : Finset V, ∃ K : Finset (V × V),
      S.card = k ∧ (∀ i : C, ∃ v ∈ U, v ∉ S ∧ v.1 = i) ∧
      (∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1) ∧
      (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card ∧
      ∀ G : SimpleGraph V,
        let fits := fun f : V → C => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
        let input := (W.filter (fun f => fits f ∧ ∀ u ∈ U, u ∉ S → f u = 0)).card
        let output := (W.filter (fun g => fits g ∧
          (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
          (∀ e ∈ K, g e.1 ≠ g e.2))).card
        a * output = b * input) →
    2 * m * k + 2 * k + 1 ≤ T + 2 * m + (k + 2) ^ 2 / 3 := by
  intro C V U W cross ⟨S, K, hScard, hnonS, hK_mem, hcross_le, hbuild⟩
  choose r hr_mem using hnonS
  have hr_nS : ∀ i : C, r i ∉ S := fun i => (hr_mem i).2.1
  have hr_1 : ∀ i : C, (r i).1 = i := fun i => (hr_mem i).2.2
  let A : V → Finset C := fun x =>
    Finset.univ.filter (fun j : C => j ≠ x.1 ∧ ∃ v, v ∉ S ∧ v.1 = j ∧ (x, v) ∈ K)
  let B : V → Finset C := fun x => Finset.univ \ A x
  have hB_le : ∀ x : V, (B x).card ≤ 3 := fun x =>
    calc (B x).card ≤ (Finset.univ : Finset C).card := Finset.card_le_card (Finset.sdiff_subset)
      _ = 3 := by simp [C]
  have hB_pos : ∀ x : V, 1 ≤ (B x).card := by
    intro x
    exact Finset.card_pos.mpr ⟨x.1, by simp [B, A]⟩
  have hno_two : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ¬ ((B u).card < 3 ∧ (B w).card < 3) := by
    intro u hu w hw huw ⟨hbu, hbw⟩
    have hpair := pair_B_card_eq S K r hr_nS hr_1 hK_mem a b ha hbuild u w hu hw huw
    dsimp only at hpair
    have hbu_pos := hB_pos u
    have hbw_pos := hB_pos w
    interval_cases h1 : (B u).card <;> interval_cases h2 : (B w).card <;> omega
  have hex_u0 : ∃ u0 ∈ S, ∀ u ∈ S, u ≠ u0 → (B u).card = 3 := by
    by_cases h_all : ∀ u ∈ S, (B u).card = 3
    · obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨u0, hu0, fun u hu _ => h_all u hu⟩
    · push Not at h_all
      obtain ⟨u0, hu0, hlt⟩ := h_all
      have hlt' : (B u0).card < 3 := lt_of_le_of_ne (hB_le u0) hlt
      refine ⟨u0, hu0, ?_⟩
      intro u hu hne
      by_contra hne3
      have hult : (B u).card < 3 := lt_of_le_of_ne (hB_le u) hne3
      exact hno_two u hu u0 hu0 hne ⟨hult, hlt'⟩
  obtain ⟨u0, hu0_S, hu0_uniq⟩ := hex_u0
  have hA_empty : ∀ u ∈ S, u ≠ u0 → A u = ∅ := by
    intro u hu hne
    have hB3 := hu0_uniq u hu hne
    have hsdiff : (Finset.univ \ A u).card + (A u).card = (Finset.univ : Finset C).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A u))
    have hc3 : (Finset.univ : Finset C).card = 3 := by simp [C]
    rw [hc3] at hsdiff
    change (B u).card + (A u).card = 3 at hsdiff
    rw [hB3] at hsdiff
    exact Finset.card_eq_zero.mp (by omega)
  have hK_sub : K ⊆ ({u0} : Finset V) ×ˢ (U.filter (fun v => v ∉ S ∧ v.1 ≠ u0.1)) := by
    intro ⟨u, v⟩ huv
    have ⟨huS, hvS, huv1⟩ := hK_mem (u, v) huv
    have hu_eq : u = u0 := by
      by_contra hne
      have hAe := hA_empty u huS hne
      have hmem : v.1 ∈ A u := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huv1.symm, v, hvS, rfl, huv⟩
      rw [hAe] at hmem
      simp at hmem
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter]
    exact ⟨hu_eq, Finset.mem_univ _, hvS, hu_eq ▸ huv1.symm⟩
  have hK_le : K.card ≤ (U.filter (fun v => v ∉ S ∧ v.1 ≠ u0.1)).card := by
    calc K.card ≤ (({u0} : Finset V) ×ˢ (U.filter (fun v => v ∉ S ∧ v.1 ≠ u0.1))).card :=
          Finset.card_le_card hK_sub
      _ = (U.filter (fun v => v ∉ S ∧ v.1 ≠ u0.1)).card := by simp
  let s := fun i : C => (S.filter (fun v => v.1 = i)).card
  have hs_sum : s 0 + s 1 + s 2 = k := by
    rw [← sum_parts_card S, hScard]
  have hnonS_card : ∀ j : C,
      (U.filter (fun v => v.1 = j ∧ v ∉ S)).card + s j = m := fun j =>
    nonS_slice_card S j
  have hU_split : ∀ i0 i1 i2 : C, i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 →
      (∀ x : C, x = i0 ∨ x = i1 ∨ x = i2) →
      (U.filter (fun v => v ∉ S ∧ v.1 ≠ i0)).card =
        (U.filter (fun v => v.1 = i1 ∧ v ∉ S)).card +
        (U.filter (fun v => v.1 = i2 ∧ v ∉ S)).card := by
    intro i0 i1 i2 h01 h02 h12 hall
    have hd : Disjoint (U.filter (fun v => v.1 = i1 ∧ v ∉ S))
        (U.filter (fun v => v.1 = i2 ∧ v ∉ S)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h12 (h1.2.1.symm.trans h2.2.1)
    have hu : U.filter (fun v => v ∉ S ∧ v.1 ≠ i0) =
        U.filter (fun v => v.1 = i1 ∧ v ∉ S) ∪ U.filter (fun v => v.1 = i2 ∧ v ∉ S) := by
      ext v
      simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hall v.1 with h | h | h
      · rw [h]; constructor
        · intro hc; exact False.elim (hc.2 rfl)
        · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact False.elim (h01 h1)
          · exact False.elim (h02 h2)
      · rw [h]; constructor
        · intro hv; exact Or.inl ⟨rfl, hv.1⟩
        · rintro (⟨_, hv⟩ | ⟨h12', _⟩)
          · exact ⟨hv, h01.symm⟩
          · exact False.elim (h12 h12')
      · rw [h]; constructor
        · intro hv; exact Or.inr ⟨rfl, hv.1⟩
        · rintro (⟨h21', _⟩ | ⟨_, hv⟩)
          · exact False.elim (h12 h21'.symm)
          · exact ⟨hv, h02.symm⟩
    rw [hu, Finset.card_union_of_disjoint hd]
  have hcf := cross_S_card_formula S
  rw [hScard] at hcf
  have hK_bound : (K.card : Int) ≤ 2 * (m : Int) - k + s u0.1 := by
    have hr0 := hnonS_card 0
    have hr1 := hnonS_card 1
    have hr2 := hnonS_card 2
    zify at hK_le hr0 hr1 hr2 hs_sum
    rcases fin3_cases u0.1 with h0 | h1 | h2
    · rw [h0] at hK_le ⊢
      have hsp := hU_split 0 1 2 fin3_01 fin3_02 fin3_12 fin3_cases
      zify at hsp
      linarith
    · rw [h1] at hK_le ⊢
      have hsp := hU_split 1 0 2 fin3_01.symm fin3_12 fin3_02 (fun x => by
        rcases fin3_cases x with h | h | h <;> tauto)
      zify at hsp
      linarith
    · rw [h2] at hK_le ⊢
      have hsp := hU_split 2 0 1 fin3_02.symm fin3_12.symm fin3_01 (fun x => by
        rcases fin3_cases x with h | h | h <;> tauto)
      zify at hsp
      linarith
  have hbal : 3 * (s 0 * s 1 + s 0 * s 2 + s 1 * s 2 + s u0.1 + k + 1) ≤ (k + 2) ^ 2 := by
    rcases fin3_cases u0.1 with h0 | h1 | h2
    · rw [h0, ← hs_sum]
      exact balance_upper_bound (s 0) (s 1) (s 2)
    · rw [h1, ← hs_sum]
      have hb := balance_upper_bound (s 1) (s 0) (s 2)
      zify at hb ⊢
      linarith [hb, show ((s 0 : Int) + s 1 + s 2 + 2) ^ 2 = (s 1 + s 0 + s 2 + 2) ^ 2 by ring,
        show (s 0 : Int) * s 1 + s 0 * s 2 + s 1 * s 2 + s 1 + (s 0 + s 1 + s 2) + 1 =
          s 1 * s 0 + s 1 * s 2 + s 0 * s 2 + s 1 + (s 1 + s 0 + s 2) + 1 by ring]
    · rw [h2, ← hs_sum]
      have hb := balance_upper_bound (s 2) (s 0) (s 1)
      zify at hb ⊢
      linarith [hb, show ((s 0 : Int) + s 1 + s 2 + 2) ^ 2 = (s 2 + s 0 + s 1 + 2) ^ 2 by ring,
        show (s 0 : Int) * s 1 + s 0 * s 2 + s 1 * s 2 + s 2 + (s 0 + s 1 + s 2) + 1 =
          s 2 * s 0 + s 2 * s 1 + s 0 * s 1 + s 2 + (s 2 + s 0 + s 1) + 1 by ring]
  have hbal_div : s 0 * s 1 + s 0 * s 2 + s 1 * s 2 + s u0.1 + k + 1 ≤ (k + 2) ^ 2 / 3 := by
    omega
  zify at hcross_le hbal_div
  linarith

end PEqualNP.Outside.L_lib_3358

theorem PEqualNP.Outside.L_lib_3358 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ m k T : Nat, 5 ≤ k → k+6 ≤ 3*m →
    let C := Fin 3
    let V := C × Fin m
    let U := (Finset.univ : Finset V)
    let W := (Finset.univ : Finset (V → C))
    let cross := (U ×ˢ U).filter (fun e => e.1.1 < e.2.1)
    let build := fun (a b : Nat) =>
      ∃ S : Finset V, ∃ K : Finset (V × V),
        S.card = k ∧ (∀ i : C, ∃ v ∈ U, v ∉ S ∧ v.1 = i) ∧
        (∀ e ∈ K, e.1 ∈ S ∧ e.2 ∉ S ∧ e.1.1 ≠ e.2.1) ∧
        (cross.filter (fun e => e.1 ∈ S ∨ e.2 ∈ S)).card ≤ T + K.card ∧
        ∀ G : SimpleGraph V,
          let fits := fun f : V → C => ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v
          let input := (W.filter (fun f => fits f ∧ ∀ u ∈ U, u ∉ S → f u = 0)).card
          let output := (W.filter (fun g => fits g ∧
            (∀ u ∈ U, u ∉ S → ∀ v ∈ U, v ∉ S → u.1 ≠ v.1 → g u ≠ g v) ∧
            (∀ e ∈ K, g e.1 ≠ g e.2))).card
          a*output = b*input
    let budget := 2*m*k+2*k+1 ≤ T+2*m+(k+2)^2/3
    ((∃ a > 0, ∃ b > 0, build a b) ↔ budget) ∧ (build 1 2 ↔ budget)
  ) := by
  classical
  intro m k T hk5 hm C V U W cross build budget
  have h1 : budget → build 1 2 := by
    intro hbudget
    obtain ⟨S, K, h1, h2, h3, h4, h5⟩ :=
      PEqualNP.Outside.L_lib_3358.budget_to_build_std m k T hk5 hm hbudget
    refine ⟨S, K, h1, h2, h3, ?_, ?_⟩
    · exact le_trans (le_of_eq
        (PEqualNP.Outside.L_lib_3358.card_cross_filter_eq _ _ _ _ _ _ _ _ _ _
          (fun e => by dsimp only [U]; exact Iff.rfl)
          (fun _ => Iff.rfl) (fun _ => Iff.rfl))) h4
    · intro G
      have hG := h5 G
      dsimp only at hG ⊢
      exact PEqualNP.Outside.L_lib_3358.mul_card_eq_of_bij hG
        (fun _ => by dsimp only [U]; exact Iff.rfl)
        (fun _ => by dsimp only [U]; exact Iff.rfl)
  have h2 : (∃ a > 0, ∃ b > 0, build a b) → budget := by
    rintro ⟨a, ha, b, _, S, K, h1, h2, h3, h4, h5⟩
    apply PEqualNP.Outside.L_lib_3358.build_to_budget_std m k T hk5 a b ha
    refine ⟨S, K, h1, h2, h3, ?_, ?_⟩
    · exact le_trans (le_of_eq
        (PEqualNP.Outside.L_lib_3358.card_cross_filter_eq _ _ _ _ _ _ _ _ _ _
          (fun e => by dsimp only [U]; exact Iff.rfl)
          (fun _ => Iff.rfl) (fun _ => Iff.rfl))) h4
    · intro G
      have hG := h5 G
      dsimp only at hG ⊢
      exact PEqualNP.Outside.L_lib_3358.mul_card_eq_of_bij hG
        (fun _ => by dsimp only [U]; exact Iff.rfl)
        (fun _ => by dsimp only [U]; exact Iff.rfl)
  refine ⟨⟨h2, fun hb => ⟨1, Nat.zero_lt_one, 2, by omega, h1 hb⟩⟩,
    ⟨fun hb => h2 ⟨1, Nat.zero_lt_one, 2, by omega, hb⟩, h1⟩⟩

import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_171460_aux

open scoped BigOperators

theorem averaging {α : Type} [Fintype α] [DecidableEq α]
    (w : α → ℕ) (s : Finset α) (T : ℕ)
    (hpos : 0 < Fintype.card α)
    (hc : 5 * Fintype.card α ≤ 8 * s.card)
    (hb : ∀ a, w a ≤ T)
    (hs : T * Fintype.card α ≤ 2 * ∑ a, w a) :
    ∃ a ∈ s, T ≤ 5 * w a := by
  classical
  by_contra! h
  have hg : 0 < s.card := by omega
  have hpoint : ∀ a ∈ s, 5 * w a + 1 ≤ T := by
    intro a ha
    exact h a ha
  have hgood := Finset.sum_le_sum hpoint
  have hbad : ∑ a ∈ sᶜ, w a ≤ sᶜ.card * T := by
    calc
      ∑ a ∈ sᶜ, w a ≤ ∑ _a ∈ sᶜ, T := Finset.sum_le_sum (fun a _ => hb a)
      _ = sᶜ.card * T := by simp
  have hsplit : (∑ a ∈ s, w a) + (∑ a ∈ sᶜ, w a) = ∑ a, w a := by
    exact Finset.sum_add_sum_compl s w
  have hcards : s.card + sᶜ.card = Fintype.card α := by
    simp
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, mul_one] at hgood
  rw [← Finset.mul_sum] at hgood
  nlinarith

theorem tri_mono {a b : ℕ} (h : a ≤ b) :
    a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  exact Nat.choose_le_choose 2 h

theorem idx_bound {N i j : ℕ} (hij : i < j) (hj : j < N) :
    j * (j - 1) / 2 + i < N * (N - 1) / 2 := by
  have hm := tri_mono (by omega : j + 1 ≤ N)
  rw [Nat.triangle_succ] at hm
  omega

theorem idx_inj {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : j * (j - 1) / 2 + i = l * (l - 1) / 2 + k) : i = k ∧ j = l := by
  have hjl : j = l := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := tri_mono (by omega : j + 1 ≤ l)
      rw [Nat.triangle_succ] at hm
      omega
    · have hm := tri_mono (by omega : l + 1 ≤ j)
      rw [Nat.triangle_succ] at hm
      omega
  subst l
  exact ⟨by omega, rfl⟩

theorem same_color_count (q c : ℕ) (a b : Fin q) (hab : a ≠ b) :
    ((Finset.univ : Finset (Fin q → Fin c)).filter (fun χ => χ a = χ b)).card =
      c ^ (q - 1) := by
  classical
  let E : {χ : Fin q → Fin c // χ a = χ b} ≃ ({j : Fin q // j ≠ b} → Fin c) :=
    { toFun := fun χ j => χ.val j
      invFun := fun ψ => ⟨fun i => if h : i = b then ψ ⟨a, hab⟩ else ψ ⟨i, h⟩, by simp [hab]⟩
      left_inv := by
        intro χ
        apply Subtype.ext
        funext i
        by_cases hi : i = b
        · subst i
          simp [χ.property]
        · simp [hi]
      right_inv := by
        intro ψ
        funext j
        simp [j.property] }
  have hcard : Fintype.card {j : Fin q // j ≠ b} = q - 1 := by
    simp [Fintype.card_subtype_compl]
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr E, Fintype.card_fun, Fintype.card_fin, hcard]

abbrev Pairs (q : ℕ) := (j : Fin q) × Fin j.val

def lo {q : ℕ} (p : Pairs q) : Fin q := ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩

def hi {q : ℕ} (p : Pairs q) : Fin q := p.1

theorem lo_lt_hi {q : ℕ} (p : Pairs q) : lo p < hi p := p.2.isLt

theorem pairs_card (q : ℕ) : Fintype.card (Pairs q) = q * (q - 1) / 2 := by
  simp only [Pairs, Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_range_id]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => i) q

def pidx {N : ℕ} (i j : Fin N) : ℕ :=
  max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val

theorem pidx_symm {N : ℕ} (i j : Fin N) : pidx i j = pidx j i := by
  simp [pidx, max_comm, min_comm]

theorem pidx_lt {N : ℕ} (i j : Fin N) (hne : i ≠ j) :
    pidx i j < N * (N - 1) / 2 := by
  have hv : i.val ≠ j.val := by exact fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h | h
  · simpa [pidx, max_eq_right (le_of_lt h), min_eq_left (le_of_lt h)] using idx_bound h j.isLt
  · simpa [pidx, max_eq_left (le_of_lt h), min_eq_right (le_of_lt h)] using idx_bound h i.isLt

theorem pidx_eq {N : ℕ} (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l)
    (h : pidx i j = pidx k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have h₁ : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have h₂ : k.val ≠ l.val := fun h => hkl (Fin.ext h)
  rcases lt_or_gt_of_ne h₁ with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne h₂ with h₂ | h₂
  · simp only [pidx, max_eq_right (le_of_lt h₁), min_eq_left (le_of_lt h₁),
      max_eq_right (le_of_lt h₂), min_eq_left (le_of_lt h₂)] at h
    obtain ⟨ha, hb⟩ := idx_inj h₁ h₂ h
    exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
  · simp only [pidx, max_eq_right (le_of_lt h₁), min_eq_left (le_of_lt h₁),
      max_eq_left (le_of_lt h₂), min_eq_right (le_of_lt h₂)] at h
    obtain ⟨ha, hb⟩ := idx_inj h₁ h₂ h
    exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
  · simp only [pidx, max_eq_left (le_of_lt h₁), min_eq_right (le_of_lt h₁),
      max_eq_right (le_of_lt h₂), min_eq_left (le_of_lt h₂)] at h
    obtain ⟨ha, hb⟩ := idx_inj h₁ h₂ h
    exact Or.inr ⟨Fin.ext hb, Fin.ext ha⟩
  · simp only [pidx, max_eq_left (le_of_lt h₁), min_eq_right (le_of_lt h₁),
      max_eq_left (le_of_lt h₂), min_eq_right (le_of_lt h₂)] at h
    obtain ⟨ha, hb⟩ := idx_inj h₁ h₂ h
    exact Or.inl ⟨Fin.ext hb, Fin.ext ha⟩

theorem lo_ne_hi {q : ℕ} (p : Pairs q) : lo p ≠ hi p :=
  ne_of_lt (lo_lt_hi p)

def edge {N q : ℕ} (emb : Fin q → Fin N) (he : Function.Injective emb)
    (p : Pairs q) : Fin (N * (N - 1) / 2) :=
  ⟨pidx (emb (lo p)) (emb (hi p)),
    pidx_lt _ _ (fun h => lo_ne_hi p (he h))⟩

theorem edge_inj {N q : ℕ} (emb : Fin q → Fin N) (he : Function.Injective emb) :
    Function.Injective (edge emb he) := by
  intro p t h
  have hp := lo_ne_hi p
  have ht := lo_ne_hi t
  have heq := pidx_eq (emb (lo p)) (emb (hi p)) (emb (lo t)) (emb (hi t))
    (fun h => hp (he h)) (fun h => ht (he h)) (congrArg Fin.val h)
  rcases heq with h | h
  · have hh : p.1 = t.1 := he h.2
    cases p with | mk j i =>
      cases t with | mk k l =>
        dsimp [hi] at hh
        subst k
        have hl := congrArg Fin.val (he h.1)
        have hil : i = l := Fin.ext hl
        subst l
        rfl
  · have h₁ := congrArg Fin.val (he h.1)
    have h₂ := congrArg Fin.val (he h.2)
    have hlp := lo_lt_hi p
    have hlt := lo_lt_hi t
    change (lo p).val < (hi p).val at hlp
    change (lo t).val < (hi t).val at hlt
    omega

theorem pair_rep {q : ℕ} (a b : Fin q) (hab : a ≠ b) :
    ∃ p : Pairs q, (lo p = a ∧ hi p = b) ∨ (lo p = b ∧ hi p = a) := by
  have hv : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h | h
  · exact ⟨⟨b, ⟨a.val, h⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨a, ⟨b.val, h⟩⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem edge_exists {N q c : ℕ} (emb : Fin q → Fin N) (he : Function.Injective emb)
    (χ : Fin q → Fin c) (e : Fin (N * (N - 1) / 2)) :
    (∃ a b, χ a ≠ χ b ∧ pidx (emb a) (emb b) = e.val) ↔
      ∃ p : Pairs q, χ (lo p) ≠ χ (hi p) ∧ edge emb he p = e := by
  constructor
  · rintro ⟨a, b, hc, ha⟩
    have hab : a ≠ b := fun h => hc (congrArg χ h)
    obtain ⟨p, hp | hp⟩ := pair_rep a b hab
    · refine ⟨p, ?_, ?_⟩
      · simpa [hp.1, hp.2] using hc
      · apply Fin.ext
        simpa [edge, hp.1, hp.2] using ha
    · refine ⟨p, ?_, ?_⟩
      · simpa [hp.1, hp.2] using Ne.symm hc
      · apply Fin.ext
        simpa [edge, hp.1, hp.2, pidx_symm (emb b) (emb a)] using ha
  · rintro ⟨p, hc, hp⟩
    exact ⟨lo p, hi p, hc, congrArg Fin.val hp⟩

theorem weight_count {N q c : ℕ} (emb : Fin q → Fin N) (he : Function.Injective emb)
    (Q : Fin (N * (N - 1) / 2) → Bool)
    (hQ : ∀ a b e, a ≠ b → pidx (emb a) (emb b) = e.val → Q e = false)
    (χ : Fin q → Fin c) :
    ((Finset.univ : Finset (Fin (N * (N - 1) / 2))).filter
      (fun e => Q e || decide (∃ a b, χ a ≠ χ b ∧ pidx (emb a) (emb b) = e.val))).card -
      ((Finset.univ : Finset (Fin (N * (N - 1) / 2))).filter (fun e => Q e = true)).card =
    ((Finset.univ : Finset (Pairs q)).filter (fun p => χ (lo p) ≠ χ (hi p))).card := by
  classical
  let B := (Finset.univ : Finset (Fin (N * (N - 1) / 2))).filter (fun e => Q e = true)
  let C := (Finset.univ : Finset (Pairs q)).filter (fun p => χ (lo p) ≠ χ (hi p))
  have hd : Disjoint B (C.image (edge emb he)) := by
    apply Finset.disjoint_left.mpr
    intro e hb hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    have hfalse := hQ (lo p) (hi p) (edge emb he p) (lo_ne_hi p) rfl
    have htrue : Q (edge emb he p) = true := (Finset.mem_filter.mp hb).2
    simp [hfalse] at htrue
  have hset : ((Finset.univ : Finset (Fin (N * (N - 1) / 2))).filter
      (fun e => Q e || decide (∃ a b, χ a ≠ χ b ∧ pidx (emb a) (emb b) = e.val))) =
      B ∪ C.image (edge emb he) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.coe_iff_coe,
      Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union, Finset.mem_image, B, C]
    rw [edge_exists emb he χ e]
  rw [hset, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (edge_inj emb he)]
  exact Nat.add_sub_cancel_left B.card C.card

theorem diff_color_count (q c : ℕ) (a b : Fin q) (hab : a ≠ b) :
    ((Finset.univ : Finset (Fin q → Fin c)).filter (fun χ => χ a ≠ χ b)).card =
      c ^ q - c ^ (q - 1) := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin q → Fin c))) (p := fun χ => χ a = χ b)
  rw [same_color_count q c a b hab] at h
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  have h' : c ^ (q - 1) +
      ((Finset.univ : Finset (Fin q → Fin c)).filter (fun χ => χ a ≠ χ b)).card = c ^ q := by
    convert h using 1 <;> congr 1 <;> ext χ <;> simp
  omega

theorem cut_sum (q c : ℕ) :
    (∑ χ : Fin q → Fin c, ((Finset.univ : Finset (Pairs q)).filter
      (fun p => χ (lo p) ≠ χ (hi p))).card) =
      q * (q - 1) / 2 * (c ^ q - c ^ (q - 1)) := by
  classical
  calc
    _ = ∑ χ : Fin q → Fin c, ∑ p : Pairs q, if χ (lo p) ≠ χ (hi p) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ p : Pairs q, ∑ χ : Fin q → Fin c, if χ (lo p) ≠ χ (hi p) then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ p : Pairs q, ((Finset.univ : Finset (Fin q → Fin c)).filter
        (fun χ => χ (lo p) ≠ χ (hi p))).card := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = _ := by
      simp only [diff_color_count q c _ _ (lo_ne_hi _), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [pairs_card]
      norm_cast

end PEqualNP.Outside.L_meta_171460_aux

theorem PEqualNP.Outside.L_meta_171460 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (N q c : ℕ) (emb : Fin q → Fin N) (r : (Fin (N * (N - 1) / 2) → Bool) → ℕ)
      (Q : Fin (N * (N - 1) / 2) → Bool),
    let pidx : Fin N → Fin N → ℕ := fun i j =>
      max (i : ℕ) (j : ℕ) * (max (i : ℕ) (j : ℕ) - 1) / 2 + min (i : ℕ) (j : ℕ)
    let top : (Fin q → Fin c) → Fin (N * (N - 1) / 2) → Bool := fun χ e =>
      Q e || decide (∃ a b : Fin q, χ a ≠ χ b ∧ pidx (emb a) (emb b) = (e : ℕ))
    let wt : (Fin (N * (N - 1) / 2) → Bool) → ℕ := fun x =>
      (Finset.univ.filter (fun e : Fin (N * (N - 1) / 2) => x e = true)).card
    2 ≤ c → Function.Injective emb →
    (∀ x y : Fin (N * (N - 1) / 2) → Bool, (∀ e, x e = true → y e = true) → r x ≤ r y) →
    (∀ (a b : Fin q) (e : Fin (N * (N - 1) / 2)), a ≠ b → pidx (emb a) (emb b) = (e : ℕ) → Q e = false) →
    5 * c ^ q ≤ 8 * ((Finset.univ : Finset (Fin q → Fin c)).filter (fun χ => r (top χ) = r Q)).card →
    ∃ y : Fin (N * (N - 1) / 2) → Bool, (∀ e, Q e = true → y e = true) ∧ r y = r Q ∧
      q * (q - 1) / 2 ≤ 5 * (wt y - wt Q)
  ) := by
  classical
  intro N q c emb r Q pidx top wt hc he hr hQ hmany
  by_cases hq : q ≤ 1
  · refine ⟨Q, ?_, rfl, ?_⟩
    · intro e h; exact h
    · have hz : q * (q - 1) / 2 = 0 := by
        have hsub : q - 1 = 0 := by omega
        simp [hsub]
      simp [hz]
  · let S := (Finset.univ : Finset (Fin q → Fin c)).filter (fun χ => r (top χ) = r Q)
    let T := q * (q - 1) / 2
    let w := fun χ => wt (top χ) - wt Q
    have hw : ∀ χ, w χ = ((Finset.univ : Finset (PEqualNP.Outside.L_meta_171460_aux.Pairs q)).filter
        (fun p => χ (PEqualNP.Outside.L_meta_171460_aux.lo p) ≠
          χ (PEqualNP.Outside.L_meta_171460_aux.hi p))).card := by
      intro χ
      dsimp [w, wt, top]
      convert PEqualNP.Outside.L_meta_171460_aux.weight_count emb he Q hQ χ using 1 <;>
        congr 2 <;> ext e <;> simp [pidx, PEqualNP.Outside.L_meta_171460_aux.pidx]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (decide_eq_true h)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (of_decide_eq_true h)
    have hwbound : ∀ χ, w χ ≤ T := by
      intro χ
      rw [hw]
      exact le_trans (Finset.card_filter_le _ _)
        (by
          rw [Finset.card_univ, PEqualNP.Outside.L_meta_171460_aux.pairs_card])
    have hwsum : T * Fintype.card (Fin q → Fin c) ≤ 2 * ∑ χ, w χ := by
      have hsum : (∑ χ, w χ) = T * (c ^ q - c ^ (q - 1)) := by
        simp_rw [hw]
        exact PEqualNP.Outside.L_meta_171460_aux.cut_sum q c
      have hp : c ^ q = c ^ (q - 1) * c := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        rw [pow_succ]
      have hm : c ^ (q - 1) ≤ c ^ q := by
        rw [hp]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hd := Nat.sub_add_cancel hm
      have hh := Nat.mul_le_mul_left (c ^ (q - 1)) hc
      have hi : c ^ q ≤ 2 * (c ^ q - c ^ (q - 1)) := by nlinarith
      rw [hsum]
      simp only [Fintype.card_fun, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul_left T hi]
    obtain ⟨χ, hχ, hweight⟩ := PEqualNP.Outside.L_meta_171460_aux.averaging w S T
      (by simpa using (Nat.pow_pos (by omega : 0 < c) : 0 < c ^ q))
      (by
        convert hmany using 1 <;> simp [S] <;> congr 1 <;> ext χ <;> simp [S]) hwbound hwsum
    refine ⟨top χ, ?_, ?_, hweight⟩
    · intro e he
      simp [top, he]
    · exact (Finset.mem_filter.mp hχ).2

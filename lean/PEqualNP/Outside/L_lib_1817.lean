import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1817

open Classical

noncomputable section

abbrev bit (q j : ℕ) : Prop := q / 2 ^ j % 2 = 1

def HV (q L : ℕ) (σ : Bool × Fin L → Bool) : Prop :=
  (∀ j : Fin L, ¬ bit q j.val → σ (true, j) = true) ∧
  (∀ i k : Fin L, bit q i.val → i.val ≤ k.val → σ (false, k) = true → σ (true, i) = true) ∧
  (∀ i k : Fin L, bit q i.val → bit q k.val → i.val < k.val → σ (true, k) = true →
    σ (true, i) = true)

noncomputable def Sj (q L j : ℕ) : Finset (Bool × Fin L → Bool) :=
  Finset.univ.filter (fun σ => HV q L σ ∧
    ∀ i : Fin L, i.val < j → σ (false, i) = false ∧ σ (true, i) = true)

lemma mem_Sj {q L j : ℕ} {σ : Bool × Fin L → Bool} :
    σ ∈ Sj q L j ↔ HV q L σ ∧ ∀ i : Fin L, i.val < j → σ (false, i) = false ∧ σ (true, i) = true := by
  simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and]

lemma Sj_top (q L : ℕ) : (Sj q L L).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun y => y.1, ?_⟩
  ext σ
  rw [Finset.mem_singleton, mem_Sj]
  constructor
  · rintro ⟨_, h⟩
    funext y
    obtain ⟨b, i⟩ := y
    cases b
    · exact (h i i.isLt).1
    · exact (h i i.isLt).2
  · rintro rfl
    exact ⟨⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

lemma step_true (q L j : ℕ) (hj : j < L) :
    ((Sj q L j).filter (fun σ => σ (true, ⟨j, hj⟩) = true)).card = 2 * (Sj q L (j+1)).card := by
  set jj : Fin L := ⟨j, hj⟩ with hjj
  rw [← Finset.card_filter_add_card_filter_not (s := (Sj q L j).filter (fun σ => σ (true, jj) = true))
    (fun σ => σ (false, jj) = false)]
  have hA : ((Sj q L j).filter (fun σ => σ (true, jj) = true)).filter
      (fun σ => σ (false, jj) = false) = Sj q L (j+1) := by
    ext σ
    simp only [Finset.mem_filter, mem_Sj]
    constructor
    · rintro ⟨⟨⟨hv, hlt⟩, ht⟩, hx⟩
      refine ⟨hv, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact hlt i h
      · have : i = jj := Fin.ext h
        subst this
        exact ⟨hx, ht⟩
    · rintro ⟨hv, hlt⟩
      exact ⟨⟨⟨hv, fun i hi => hlt i (Nat.lt_succ_of_lt hi)⟩, (hlt jj (Nat.lt_succ_self j)).2⟩,
        (hlt jj (Nat.lt_succ_self j)).1⟩
  have hne : ∀ k : Fin L, ((true, k) : Bool × Fin L) ≠ (false, jj) := by
    intro k h; simp at h
  have hB : (((Sj q L j).filter (fun σ => σ (true, jj) = true)).filter
      (fun σ => ¬ σ (false, jj) = false)).card = (Sj q L (j+1)).card := by
    apply Finset.card_nbij' (fun σ => Function.update σ (false, jj) false)
      (fun σ => Function.update σ (false, jj) true)
    · intro σ hσ
      rw [Finset.mem_coe] at hσ ⊢
      simp only [Finset.mem_filter, mem_Sj] at hσ ⊢
      obtain ⟨⟨⟨⟨ha, hb, hc⟩, hlt⟩, ht⟩, hx⟩ := hσ
      refine ⟨⟨fun k hk => ?_, fun i k hi hik hxk => ?_, fun i k hi hk hik htk => ?_⟩, fun i hi => ?_⟩
      · rw [Function.update_of_ne (hne k)]; exact ha k hk
      · rw [Function.update_of_ne (hne i)]
        by_cases hkj : k = jj
        · subst hkj; simp at hxk
        · rw [Function.update_of_ne (by simp [hkj])] at hxk
          exact hb i k hi hik hxk
      · rw [Function.update_of_ne (hne i)]
        rw [Function.update_of_ne (hne k)] at htk
        exact hc i k hi hk hik htk
      · rw [Function.update_of_ne (hne i)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · have hij : i ≠ jj := by intro e; rw [e] at h; simp [hjj] at h
          rw [Function.update_of_ne (by simp [hij])]
          exact hlt i h
        · have : i = jj := Fin.ext h
          subst this
          exact ⟨by simp, ht⟩
    · intro σ hσ
      rw [Finset.mem_coe] at hσ ⊢
      simp only [Finset.mem_filter, mem_Sj] at hσ ⊢
      obtain ⟨⟨ha, hb, hc⟩, hlt⟩ := hσ
      refine ⟨⟨⟨⟨fun k hk => ?_, fun i k hi hik hxk => ?_, fun i k hi hk hik htk => ?_⟩, fun i hi => ?_⟩,
        ?_⟩, ?_⟩
      · rw [Function.update_of_ne (hne k)]; exact ha k hk
      · rw [Function.update_of_ne (hne i)]
        by_cases hkj : k = jj
        · subst hkj
          exact (hlt i (by simp [hjj] at hik ⊢; omega)).2
        · rw [Function.update_of_ne (by simp [hkj])] at hxk
          exact hb i k hi hik hxk
      · rw [Function.update_of_ne (hne i)]
        rw [Function.update_of_ne (hne k)] at htk
        exact hc i k hi hk hik htk
      · have hij : i ≠ jj := by intro e; rw [e] at hi; simp [hjj] at hi
        rw [Function.update_of_ne (hne i), Function.update_of_ne (by simp [hij])]
        exact hlt i (Nat.lt_succ_of_lt hi)
      · rw [Function.update_of_ne (hne jj)]
        exact (hlt jj (Nat.lt_succ_self j)).2
      · simp
    · intro σ hσ
      rw [Finset.mem_coe] at hσ
      simp only [Finset.mem_filter] at hσ
      have hx : σ (false, jj) = true := by simpa using hσ.2
      simp only [Function.update_idem]
      rw [Function.update_eq_self_iff]; exact hx.symm
    · intro σ hσ
      rw [Finset.mem_coe] at hσ
      simp only [Finset.mem_filter, mem_Sj] at hσ
      have hx : σ (false, jj) = false := (hσ.2 jj (Nat.lt_succ_self j)).1
      simp only [Function.update_idem]
      rw [Function.update_eq_self_iff]; exact hx.symm
  rw [hA, hB]
  ring

lemma step_false (q L j : ℕ) (hj : j < L) :
    ((Sj q L j).filter (fun σ => ¬ σ (true, ⟨j, hj⟩) = true)).card = if bit q j then 1 else 0 := by
  set jj : Fin L := ⟨j, hj⟩ with hjj
  split_ifs with hbj
  · rw [Finset.card_eq_one]
    refine ⟨fun y => if y.1 then decide (y.2.val < j ∨ ¬ bit q y.2.val) else false, ?_⟩
    ext σ
    simp only [Finset.mem_filter, mem_Sj, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hv1, hv2, hv3⟩, hlt⟩, ht⟩
      have ht' : σ (true, jj) = false := by simpa using ht
      funext y
      obtain ⟨b, k⟩ := y
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        by_contra hx
        have hx' : σ (false, k) = true := by simpa using hx
        by_cases hk : k.val < j
        · rw [(hlt k hk).1] at hx'; exact absurd hx' (by simp)
        · have := hv2 jj k hbj (by simp [hjj]; omega) hx'
          rw [ht'] at this; exact absurd this (by simp)
      · simp only [ite_true]
        by_cases hk : k.val < j
        · simp [hk, (hlt k hk).2]
        · by_cases hbk : bit q k.val
          · have hσk : σ (true, k) = false := by
              rcases Nat.lt_or_ge j k.val with hjk | hjk
              · by_contra hne
                have hne' : σ (true, k) = true := by simpa using hne
                have := hv3 jj k hbj hbk (by simp [hjj]; omega) hne'
                rw [ht'] at this; exact absurd this (by simp)
              · have : k = jj := Fin.ext (by simp [hjj]; omega)
                subst this
                exact ht'
            simp [hk, hbk, hσk]
          · simp [hk, hbk, hv1 k hbk]
    · rintro rfl
      refine ⟨⟨⟨fun k hk => by simp [hk], fun i k hi hik hxk => by simp at hxk,
        fun i k hi hk hik htk => ?_⟩, fun i hi => by simp [hi]⟩, by simp [hjj, hbj]⟩
      have : k.val < j := by
        simp only [ite_true, decide_eq_true_eq] at htk
        rcases htk with h | h
        · exact h
        · exact absurd hk h
      simp only [ite_true, decide_eq_true_eq]
      left; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ hσ
    rw [mem_Sj] at hσ
    simp [hσ.1.1 jj hbj]

lemma Sj_card_succ (q L j : ℕ) (hj : j < L) :
    (Sj q L j).card = 2 * (Sj q L (j+1)).card + (if bit q j then 1 else 0) := by
  rw [← Finset.card_filter_add_card_filter_not (s := Sj q L j) (fun σ => σ (true, ⟨j, hj⟩) = true),
    step_true q L j hj, step_false q L j hj]

lemma div_step (q j : ℕ) : q / 2 ^ j = 2 * (q / 2 ^ (j+1)) + (if bit q j then 1 else 0) := by
  have h1 : q / 2 ^ (j+1) = q / 2 ^ j / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h1]
  have h2 := Nat.div_add_mod (q / 2 ^ j) 2
  have h3 := Nat.mod_lt (q / 2 ^ j) (show 0 < 2 by norm_num)
  split_ifs with hb
  · unfold bit at hb; omega
  · unfold bit at hb; omega

lemma Sj_card (q L : ℕ) (htop : q / 2 ^ L = 1) :
    ∀ d, d ≤ L → (Sj q L (L - d)).card = q / 2 ^ (L - d) := by
  intro d
  induction d with
  | zero => intro _; simp [Sj_top, htop]
  | succ d ih =>
    intro hd
    have hj : L - (d+1) < L := by omega
    have e1 : L - (d+1) + 1 = L - d := by omega
    rw [Sj_card_succ q L (L - (d+1)) hj, e1, ih (by omega)]
    have key := div_step q (L - (d+1))
    rw [e1] at key
    exact key.symm

lemma HV_card (q L : ℕ) (htop : q / 2 ^ L = 1) : (Finset.univ.filter (HV q L)).card = q := by
  have h := Sj_card q L htop L le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one] at h
  have e : Finset.univ.filter (HV q L) = Sj q L 0 := by
    ext σ
    simp [mem_Sj]
  rw [e, h]

lemma HV_t0_card (q L : ℕ) (hL : 0 < L) (htop : q / 2 ^ L = 1) :
    (Finset.univ.filter (fun σ => HV q L σ ∧ σ (true, ⟨0, hL⟩) = true)).card = 2 * (q / 2) := by
  have h := step_true q L 0 hL
  have h1 := Sj_card q L htop (L - 1) (by omega)
  rw [show L - (L - 1) = 1 by omega, pow_one] at h1
  rw [h1] at h
  have e : Finset.univ.filter (fun σ => HV q L σ ∧ σ (true, ⟨0, hL⟩) = true) =
      (Sj q L 0).filter (fun σ => σ (true, ⟨0, hL⟩) = true) := by
    ext σ
    simp [mem_Sj]
  rw [e, h]

abbrev Gp (L : ℕ) := Bool ⊕ (Bool × Fin L)

abbrev LI (L : ℕ) := Bool ⊕ Gp L

def R1 (q L : ℕ) (y : Bool × Fin L) : Prop := 1 ≤ y.2.val ∧ (y.1 = false ∨ bit q y.2.val)

def lrel (q L : ℕ) (Q P : LI L) : Prop :=
  (Q = Sum.inr (Sum.inl false) ∧ ∃ b, P = Sum.inl b) ∨
  (P = Sum.inr (Sum.inl true) ∧ ∃ b, Q = Sum.inl b) ∨
  (Q = Sum.inr (Sum.inl false) ∧ ∃ y, P = Sum.inr (Sum.inr y) ∧ R1 q L y) ∨
  (P = Sum.inr (Sum.inl true) ∧ ∃ y, Q = Sum.inr (Sum.inr y) ∧ R1 q L y) ∨
  (∃ i k : Fin L, Q = Sum.inr (Sum.inr (false, k)) ∧ P = Sum.inr (Sum.inr (true, i)) ∧
    bit q i.val ∧ i.val ≤ k.val) ∨
  (∃ i k : Fin L, Q = Sum.inr (Sum.inr (true, k)) ∧ P = Sum.inr (Sum.inr (true, i)) ∧
    bit q i.val ∧ bit q k.val ∧ i.val < k.val)

def wtG (q L : ℕ) (inF : Bool) : Gp L → Bool → ℕ
  | Sum.inl false, true => if inF then 1 else 2
  | Sum.inl false, false => 1
  | Sum.inl true, true => 1
  | Sum.inl true, false => if inF then 1 else 2
  | Sum.inr (false, _), _ => 1
  | Sum.inr (true, _), true => 1
  | Sum.inr (true, j), false => if j.val = 0 then (if inF then 2 else 1) else (if bit q j.val then 1 else 2)

def ext {L : ℕ} (sa sb : Bool) (g : Gp L → Bool) : LI L → Bool :=
  Sum.elim (fun b => if b then sb else sa) g

def LV (q L : ℕ) (inF sa sb : Bool) (g : Gp L → Bool) : Prop :=
  (∀ y, wtG q L inF y (g y) = 1) ∧
  ∀ Q P, lrel q L Q P → ext sa sb g P = true ∨ ext sa sb g Q = false

lemma rel_horner {q L : ℕ} {sa sb : Bool} {g : Gp L → Bool}
    (hr : ∀ Q P, lrel q L Q P → ext sa sb g P = true ∨ ext sa sb g Q = false) :
    (∀ i k : Fin L, bit q i.val → i.val ≤ k.val → g (Sum.inr (false, k)) = true →
      g (Sum.inr (true, i)) = true) ∧
    (∀ i k : Fin L, bit q i.val → bit q k.val → i.val < k.val → g (Sum.inr (true, k)) = true →
      g (Sum.inr (true, i)) = true) := by
  constructor
  · intro i k hi hik hx
    have := hr (Sum.inr (Sum.inr (false, k))) (Sum.inr (Sum.inr (true, i)))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, k, rfl, rfl, hi, hik⟩)))))
    simp only [ext, Sum.elim_inr] at this
    rcases this with h | h
    · exact h
    · rw [hx] at h; exact absurd h (by simp)
  · intro i k hi hk hik ht
    have := hr (Sum.inr (Sum.inr (true, k))) (Sum.inr (Sum.inr (true, i)))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, k, rfl, rfl, hi, hk, hik⟩)))))
    simp only [ext, Sum.elim_inr] at this
    rcases this with h | h
    · exact h
    · rw [ht] at h; exact absurd h (by simp)

lemma LV_false_iff {q L : ℕ} (hq : bit q 0) (sa sb : Bool) (g : Gp L → Bool) :
    LV q L false sa sb g ↔ g (Sum.inl false) = false ∧ g (Sum.inl true) = true ∧
      HV q L (fun y => g (Sum.inr y)) := by
  constructor
  · rintro ⟨hw, hr⟩
    have h1 : g (Sum.inl false) = false := by
      have h := hw (Sum.inl false)
      cases hg : g (Sum.inl false)
      · rfl
      · rw [hg] at h; simp [wtG] at h
    have h2 : g (Sum.inl true) = true := by
      have h := hw (Sum.inl true)
      cases hg : g (Sum.inl true)
      · rw [hg] at h; simp [wtG] at h
      · rfl
    obtain ⟨hb, hc⟩ := rel_horner hr
    refine ⟨h1, h2, fun j hj => ?_, hb, hc⟩
    show g (Sum.inr (true, j)) = true
    have h := hw (Sum.inr (true, j))
    cases hg : g (Sum.inr (true, j))
    · rw [hg] at h
      have hj0 : j.val ≠ 0 := by
        intro e; rw [e] at hj; exact hj hq
      simp [wtG, hj0, hj] at h
    · rfl
  · rintro ⟨h1, h2, ha, hb, hc⟩
    refine ⟨fun y => ?_, fun Q P hQP => ?_⟩
    · rcases y with b | ⟨b, j⟩
      · cases b
        · simp [wtG, h1]
        · simp [wtG, h2]
      · cases b
        · simp [wtG]
        · cases hg : g (Sum.inr (true, j))
          · by_cases hj0 : j.val = 0
            · simp [wtG, hj0]
            · by_cases hbj : bit q j.val
              · simp [wtG, hj0, hbj]
              · have := ha j hbj
                simp only [hg] at this
                exact absurd this (by simp)
          · simp [wtG]
    · rcases hQP with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩ | ⟨rfl, y, rfl, _⟩ | ⟨rfl, y, rfl, _⟩ |
        ⟨i, k, rfl, rfl, hi, hik⟩ | ⟨i, k, rfl, rfl, hi, hk, hik⟩
      · right; simp [ext, h1]
      · left; simp [ext, h2]
      · right; simp [ext, h1]
      · left; simp [ext, h2]
      · simp only [ext, Sum.elim_inr]
        cases hx : g (Sum.inr (false, k))
        · right; rfl
        · left; exact hb i k hi hik hx
      · simp only [ext, Sum.elim_inr]
        cases ht : g (Sum.inr (true, k))
        · right; rfl
        · left; exact hc i k hi hk hik ht

lemma LV_true_iff {q L : ℕ} (hL : 0 < L) (sa sb : Bool) (g : Gp L → Bool) :
    LV q L true sa sb g ↔ g (Sum.inr (true, ⟨0, hL⟩)) = true ∧ HV q L (fun y => g (Sum.inr y)) ∧
      (g (Sum.inl false) = true → sa = true ∧ sb = true ∧ ∀ y, R1 q L y → g (Sum.inr y) = true) ∧
      (g (Sum.inl true) = false → sa = false ∧ sb = false ∧ ∀ y, R1 q L y → g (Sum.inr y) = false) := by
  constructor
  · rintro ⟨hw, hr⟩
    obtain ⟨hb, hc⟩ := rel_horner hr
    refine ⟨?_, ⟨fun j hj => ?_, hb, hc⟩, fun hω => ⟨?_, ?_, fun y hy => ?_⟩,
      fun hδ => ⟨?_, ?_, fun y hy => ?_⟩⟩
    · have h := hw (Sum.inr (true, ⟨0, hL⟩))
      cases hg : g (Sum.inr (true, ⟨0, hL⟩))
      · rw [hg] at h; simp [wtG] at h
      · rfl
    · show g (Sum.inr (true, j)) = true
      have h := hw (Sum.inr (true, j))
      cases hg : g (Sum.inr (true, j))
      · rw [hg] at h
        by_cases hj0 : j.val = 0
        · simp [wtG, hj0] at h
        · simp [wtG, hj0, hj] at h
      · rfl
    · have := hr (Sum.inr (Sum.inl false)) (Sum.inl false) (Or.inl ⟨rfl, false, rfl⟩)
      simpa [ext, hω] using this
    · have := hr (Sum.inr (Sum.inl false)) (Sum.inl true) (Or.inl ⟨rfl, true, rfl⟩)
      simpa [ext, hω] using this
    · have := hr (Sum.inr (Sum.inl false)) (Sum.inr (Sum.inr y))
        (Or.inr (Or.inr (Or.inl ⟨rfl, y, rfl, hy⟩)))
      simpa [ext, hω] using this
    · have := hr (Sum.inl false) (Sum.inr (Sum.inl true)) (Or.inr (Or.inl ⟨rfl, false, rfl⟩))
      simpa [ext, hδ] using this
    · have := hr (Sum.inl true) (Sum.inr (Sum.inl true)) (Or.inr (Or.inl ⟨rfl, true, rfl⟩))
      simpa [ext, hδ] using this
    · have := hr (Sum.inr (Sum.inr y)) (Sum.inr (Sum.inl true))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, y, rfl, hy⟩))))
      simpa [ext, hδ] using this
  · rintro ⟨h0, ⟨ha, hb, hc⟩, hω, hδ⟩
    refine ⟨fun y => ?_, fun Q P hQP => ?_⟩
    · rcases y with b | ⟨b, j⟩
      · cases b
        · cases hg : g (Sum.inl false) <;> simp [wtG]
        · cases hg : g (Sum.inl true) <;> simp [wtG]
      · cases b
        · simp [wtG]
        · cases hg : g (Sum.inr (true, j))
          · by_cases hj0 : j.val = 0
            · have : j = ⟨0, hL⟩ := Fin.ext hj0
              subst this
              rw [hg] at h0; exact absurd h0 (by simp)
            · by_cases hbj : bit q j.val
              · simp [wtG, hj0, hbj]
              · have := ha j hbj
                simp only [hg] at this
                exact absurd this (by simp)
          · simp [wtG]
    · rcases hQP with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩ | ⟨rfl, y, rfl, hy⟩ | ⟨rfl, y, rfl, hy⟩ |
        ⟨i, k, rfl, rfl, hi, hik⟩ | ⟨i, k, rfl, rfl, hi, hk, hik⟩
      · cases hg : g (Sum.inl false)
        · right; simp [ext, hg]
        · obtain ⟨hsa, hsb, _⟩ := hω hg
          left; cases b <;> simp [ext, hsa, hsb]
      · cases hg : g (Sum.inl true)
        · obtain ⟨hsa, hsb, _⟩ := hδ hg
          right; cases b <;> simp [ext, hsa, hsb]
        · left; simp [ext, hg]
      · cases hg : g (Sum.inl false)
        · right; simp [ext, hg]
        · left; simp [ext, (hω hg).2.2 y hy]
      · cases hg : g (Sum.inl true)
        · right; simp [ext, (hδ hg).2.2 y hy]
        · left; simp [ext, hg]
      · simp only [ext, Sum.elim_inr]
        cases hx : g (Sum.inr (false, k))
        · right; rfl
        · left; exact hb i k hi hik hx
      · simp only [ext, Sum.elim_inr]
        cases ht : g (Sum.inr (true, k))
        · right; rfl
        · left; exact hc i k hi hk hik ht

lemma card_split {L : ℕ} (Pr : (Gp L → Bool) → Prop) (ov dv : Bool) :
    (Finset.univ.filter (fun g : Gp L → Bool =>
      Pr g ∧ g (Sum.inl false) = ov ∧ g (Sum.inl true) = dv)).card =
    (Finset.univ.filter (fun σ : Bool × Fin L → Bool =>
      Pr (Sum.elim (fun b => if b then dv else ov) σ))).card := by
  apply Finset.card_nbij' (fun g y => g (Sum.inr y))
    (fun σ => Sum.elim (fun b => if b then dv else ov) σ)
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨_, hP, h1, h2⟩ := hg
    convert hP using 1
    funext z
    rcases z with b | y
    · cases b <;> simp [h1, h2]
    · rfl
  · intro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, hσ.2, by simp, by simp⟩
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_filter] at hg
    funext z
    rcases z with b | y
    · cases b <;> simp [hg.2.2.1, hg.2.2.2]
    · rfl
  · intro σ _
    rfl

lemma card_four {L : ℕ} (Pr : (Gp L → Bool) → Prop) :
    (Finset.univ.filter Pr).card =
      (Finset.univ.filter (fun g : Gp L → Bool =>
        Pr g ∧ g (Sum.inl false) = false ∧ g (Sum.inl true) = false)).card +
      (Finset.univ.filter (fun g : Gp L → Bool =>
        Pr g ∧ g (Sum.inl false) = false ∧ g (Sum.inl true) = true)).card +
      (Finset.univ.filter (fun g : Gp L → Bool =>
        Pr g ∧ g (Sum.inl false) = true ∧ g (Sum.inl true) = false)).card +
      (Finset.univ.filter (fun g : Gp L → Bool =>
        Pr g ∧ g (Sum.inl false) = true ∧ g (Sum.inl true) = true)).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun g : Gp L → Bool => (g (Sum.inl false), g (Sum.inl true))) (t := Finset.univ)
    (by intro x _; simp)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.filter_filter, Prod.mk.injEq]
  ring

lemma LV_elim_iff {q L : ℕ} (hL : 0 < L) (sa sb ov dv : Bool) (σ : Bool × Fin L → Bool) :
    LV q L true sa sb (Sum.elim (fun b => if b then dv else ov) σ) ↔
      σ (true, ⟨0, hL⟩) = true ∧ HV q L σ ∧
      (ov = true → sa = true ∧ sb = true ∧ ∀ y, R1 q L y → σ y = true) ∧
      (dv = false → sa = false ∧ sb = false ∧ ∀ y, R1 q L y → σ y = false) := by
  rw [LV_true_iff hL]
  simp only [Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, ite_false, ite_true]

lemma TT_card (q : ℕ) {L : ℕ} (hL : 0 < L) :
    (Finset.univ.filter (fun σ : Bool × Fin L → Bool => σ (true, ⟨0, hL⟩) = true ∧ HV q L σ ∧
      ∀ y, R1 q L y → σ y = true)).card = 2 := by
  rw [Finset.card_eq_two]
  refine ⟨fun y => if y = (false, ⟨0, hL⟩) then false else true, fun _ => true, ?_, ?_⟩
  · intro h
    have := congrFun h (false, ⟨0, hL⟩)
    simp at this
  · ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h0, ⟨ha, _, _⟩, hR⟩
      have hall : ∀ y, y ≠ (false, ⟨0, hL⟩) → σ y = true := by
        rintro ⟨b, k⟩ hy
        cases b
        · have hk : k.val ≠ 0 := fun h => hy (by rw [show k = ⟨0, hL⟩ from Fin.ext h])
          exact hR _ ⟨by simp; omega, Or.inl rfl⟩
        · by_cases hk0 : k.val = 0
          · have : k = ⟨0, hL⟩ := Fin.ext hk0
            subst this; exact h0
          · by_cases hbk : bit q k.val
            · exact hR _ ⟨by simp; omega, Or.inr hbk⟩
            · exact ha k hbk
      cases hx : σ (false, ⟨0, hL⟩)
      · left
        funext y
        by_cases hy : y = (false, ⟨0, hL⟩)
        · subst hy; simp [hx]
        · simp [hy, hall y hy]
      · right
        funext y
        by_cases hy : y = (false, ⟨0, hL⟩)
        · subst hy; simp [hx]
        · simp [hall y hy]
    · rintro (rfl | rfl)
      · refine ⟨by simp, ⟨fun j _ => by simp, fun i k _ _ _ => by simp,
          fun i k _ _ _ _ => by simp⟩, fun y hy => ?_⟩
        have : y ≠ (false, ⟨0, hL⟩) := by
          rintro rfl; simp [R1] at hy
        simp [this]
      · exact ⟨rfl, ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, fun _ _ => rfl⟩

lemma TF_card (q : ℕ) {L : ℕ} (hL : 0 < L) :
    (Finset.univ.filter (fun σ : Bool × Fin L → Bool => σ (true, ⟨0, hL⟩) = true ∧ HV q L σ ∧
      ∀ y, R1 q L y → σ y = false)).card = 2 := by
  let base : Bool × Fin L → Bool := fun y => y.1 && decide (y.2.val = 0 ∨ ¬ bit q y.2.val)
  let sg : Bool → Bool × Fin L → Bool := fun b y => if y = (false, ⟨0, hL⟩) then b else base y
  have hsg : ∀ b, sg b ∈ Finset.univ.filter (fun σ : Bool × Fin L → Bool =>
      σ (true, ⟨0, hL⟩) = true ∧ HV q L σ ∧ ∀ y, R1 q L y → σ y = false) := by
    intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp [sg, base], ⟨fun j hj => ?_, fun i k hi hik hxk => ?_,
      fun i k hi hk hik htk => ?_⟩, fun y hy => ?_⟩
    · have hj' : q / 2 ^ j.val % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (q / 2 ^ j.val) with h | h
        · exact h
        · exact absurd h hj
      simp [sg, base, hj']
    · have hk0 : k.val = 0 := by
        by_contra hk0
        have : (false, k) ≠ ((false, ⟨0, hL⟩) : Bool × Fin L) := by
          intro e; apply hk0; simp at e; rw [e]
        simp [sg, base, this] at hxk
      have hi0 : i.val = 0 := by omega
      simp [sg, base, hi0]
    · have hk1 : k.val ≠ 0 := by omega
      simp [sg, base, hk1, hk] at htk
    · obtain ⟨b', k⟩ := y
      obtain ⟨hk, hb⟩ := hy
      have hne : (b', k) ≠ ((false, ⟨0, hL⟩) : Bool × Fin L) := by
        intro e; simp at e; rw [e.2] at hk; simp at hk
      simp only [sg, base, hne, ite_false]
      cases b'
      · rfl
      · simp only at hb
        rcases hb with hb | hb
        · exact absurd hb (by simp)
        · simp only [Bool.true_and, decide_eq_false_iff_not, not_or, not_not]
          exact ⟨by simp at hk; omega, hb⟩
  rw [Finset.card_eq_two]
  refine ⟨sg false, sg true, ?_, ?_⟩
  · intro h
    have := congrFun h (false, ⟨0, hL⟩)
    simp [sg] at this
  · ext σ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hσ
      have hσ' := hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
      obtain ⟨h0, ⟨ha, _, _⟩, hR⟩ := hσ'
      have hall : ∀ y, y ≠ (false, ⟨0, hL⟩) → σ y = base y := by
        rintro ⟨b, k⟩ hy
        cases b
        · have hk : k.val ≠ 0 := fun h => hy (by rw [show k = ⟨0, hL⟩ from Fin.ext h])
          rw [hR _ ⟨by simp; omega, Or.inl rfl⟩]
          simp [base]
        · by_cases hk0 : k.val = 0
          · have : k = ⟨0, hL⟩ := Fin.ext hk0
            subst this; rw [h0]; simp [base]
          · by_cases hbk : bit q k.val
            · rw [hR _ ⟨by simp; omega, Or.inr hbk⟩]
              simp [base, hk0, hbk]
            · rw [ha k hbk]
              have hbk' : q / 2 ^ k.val % 2 = 0 := by
                rcases Nat.mod_two_eq_zero_or_one (q / 2 ^ k.val) with h | h
                · exact h
                · exact absurd h hbk
              simp [base, hbk']
      cases hx : σ (false, ⟨0, hL⟩)
      · left
        funext y
        by_cases hy : y = (false, ⟨0, hL⟩)
        · subst hy; simp [sg, hx]
        · simp [sg, hy, hall y hy]
      · right
        funext y
        by_cases hy : y = (false, ⟨0, hL⟩)
        · subst hy; simp [sg, hx]
        · simp [sg, hy, hall y hy]
    · rintro (rfl | rfl)
      · exact hsg false
      · exact hsg true

lemma LV_card {q L : ℕ} (hq : bit q 0) (hL : 0 < L) (htop : q / 2 ^ L = 1) (inF sa sb : Bool) :
    (Finset.univ.filter (LV q L inF sa sb)).card =
      if inF then (if sa = sb then q + 1 else q - 1) else q := by
  cases inF
  · simp only [Bool.false_eq_true, ite_false]
    have e : Finset.univ.filter (LV q L false sa sb) = Finset.univ.filter (fun g : Gp L → Bool =>
        HV q L (fun y => g (Sum.inr y)) ∧ g (Sum.inl false) = false ∧ g (Sum.inl true) = true) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LV_false_iff hq]
      tauto
    rw [e, card_split]
    refine Eq.trans ?_ (HV_card q L htop)
    congr 1
  · simp only [ite_true]
    have hq1 : q % 2 = 1 := by simpa [bit] using hq
    have key : ∀ ov dv : Bool, (Finset.univ.filter (fun σ : Bool × Fin L → Bool =>
        LV q L true sa sb (Sum.elim (fun b => if b then dv else ov) σ))).card =
        (Finset.univ.filter (fun σ : Bool × Fin L → Bool => σ (true, ⟨0, hL⟩) = true ∧ HV q L σ ∧
          (ov = true → sa = true ∧ sb = true ∧ ∀ y, R1 q L y → σ y = true) ∧
          (dv = false → sa = false ∧ sb = false ∧ ∀ y, R1 q L y → σ y = false))).card := by
      intro ov dv
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact LV_elim_iff hL sa sb ov dv σ
    rw [card_four, card_split, card_split, card_split, card_split, key, key, key, key]
    have c00 : (Finset.univ.filter (fun σ : Bool × Fin L → Bool => σ (true, ⟨0, hL⟩) = true ∧
        HV q L σ ∧ (false = true → sa = true ∧ sb = true ∧ ∀ y, R1 q L y → σ y = true) ∧
        (false = false → sa = false ∧ sb = false ∧ ∀ y, R1 q L y → σ y = false))).card =
        if sa = false ∧ sb = false then 2 else 0 := by
      split_ifs with h
      · refine Eq.trans ?_ (TF_card q hL)
        congr 1
        ext σ
        simp [h.1, h.2]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro σ - ⟨_, _, _, h4⟩
        exact h ⟨(h4 rfl).1, (h4 rfl).2.1⟩
    have c01 : (Finset.univ.filter (fun σ : Bool × Fin L → Bool => σ (true, ⟨0, hL⟩) = true ∧
        HV q L σ ∧ (false = true → sa = true ∧ sb = true ∧ ∀ y, R1 q L y → σ y = true) ∧
        (true = false → sa = false ∧ sb = false ∧ ∀ y, R1 q L y → σ y = false))).card =
        2 * (q / 2) := by
      refine Eq.trans ?_ (HV_t0_card q L hL htop)
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
        Bool.true_eq_false, false_implies, and_true]
      tauto
    have c10 : (Finset.univ.filter (fun σ : Bool × Fin L → Bool => σ (true, ⟨0, hL⟩) = true ∧
        HV q L σ ∧ (true = true → sa = true ∧ sb = true ∧ ∀ y, R1 q L y → σ y = true) ∧
        (false = false → sa = false ∧ sb = false ∧ ∀ y, R1 q L y → σ y = false))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro σ - ⟨_, _, h3, h4⟩
      have := (h3 rfl).1
      rw [(h4 rfl).1] at this
      exact absurd this (by simp)
    have c11 : (Finset.univ.filter (fun σ : Bool × Fin L → Bool => σ (true, ⟨0, hL⟩) = true ∧
        HV q L σ ∧ (true = true → sa = true ∧ sb = true ∧ ∀ y, R1 q L y → σ y = true) ∧
        (true = false → sa = false ∧ sb = false ∧ ∀ y, R1 q L y → σ y = false))).card =
        if sa = true ∧ sb = true then 2 else 0 := by
      split_ifs with h
      · refine Eq.trans ?_ (TT_card q hL)
        congr 1
        ext σ
        simp [h.1, h.2]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro σ - ⟨_, _, h3, _⟩
        exact h ⟨(h3 rfl).1, (h3 rfl).2.1⟩
    rw [c00, c01, c10, c11]
    have hq2 : q = 2 * (q / 2) + 1 := by omega
    cases sa <;> cases sb <;> simp <;> omega

section Pair

variable {I : Type*} [Fintype I] [DecidableEq I]

def cst (wt : I → Bool → ℕ) (C : Finset (I × Bool)) : ℕ := C.sum (fun x => wt x.1 x.2)

def PC (R : I → I → Prop) (C : Finset (I × Bool)) : Prop :=
  (∀ P, (P, true) ∈ C ∨ (P, false) ∈ C) ∧ (∀ Q P, R Q P → (P, true) ∈ C ∨ (Q, false) ∈ C)

def pcost (wt : I → Bool → ℕ) (C : Finset (I × Bool)) (P : I) : ℕ :=
  (if (P, true) ∈ C then wt P true else 0) + (if (P, false) ∈ C then wt P false else 0)

def mn (wt : I → Bool → ℕ) (P : I) : ℕ := min (wt P true) (wt P false)

lemma cst_eq (wt : I → Bool → ℕ) (C : Finset (I × Bool)) : cst wt C = ∑ P, pcost wt C P := by
  have h1 : cst wt C = ∑ x : I × Bool, if x ∈ C then wt x.1 x.2 else 0 := by
    unfold cst
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Fintype.sum_bool]
  rfl

lemma pcost_ge {wt : I → Bool → ℕ} {C : Finset (I × Bool)} {P : I}
    (hC : (P, true) ∈ C ∨ (P, false) ∈ C) : mn wt P ≤ pcost wt C P := by
  unfold mn pcost
  rcases hC with h | h
  · rw [if_pos h]; exact le_trans (min_le_left _ _) (Nat.le_add_right _ _)
  · rw [if_pos h]; exact le_trans (min_le_right _ _) (Nat.le_add_left _ _)

lemma pcost_eq {wt : I → Bool → ℕ} (hpos : ∀ P b, 0 < wt P b) {C : Finset (I × Bool)} {P : I}
    (hC : (P, true) ∈ C ∨ (P, false) ∈ C) (he : pcost wt C P = mn wt P) :
    ((P, false) ∈ C ↔ (P, true) ∉ C) ∧ wt P (decide ((P, true) ∈ C)) = mn wt P := by
  have h1 := hpos P true
  have h2 := hpos P false
  have hm1 : mn wt P ≤ wt P true := min_le_left _ _
  have hm2 : mn wt P ≤ wt P false := min_le_right _ _
  unfold pcost at he
  by_cases ht : (P, true) ∈ C
  · by_cases hf : (P, false) ∈ C
    · rw [if_pos ht, if_pos hf] at he; omega
    · rw [if_pos ht, if_neg hf] at he
      refine ⟨⟨fun h => absurd h hf, fun h => absurd ht h⟩, ?_⟩
      rw [decide_eq_true ht]; omega
  · rcases hC with h | hf
    · exact absurd h ht
    · rw [if_neg ht, if_pos hf] at he
      refine ⟨⟨fun _ => ht, fun _ => hf⟩, ?_⟩
      rw [decide_eq_false ht]; omega

lemma cost_lb {wt : I → Bool → ℕ} {C : Finset (I × Bool)}
    (hC : ∀ P, (P, true) ∈ C ∨ (P, false) ∈ C) : ∑ P, mn wt P ≤ cst wt C := by
  rw [cst_eq]
  exact Finset.sum_le_sum (fun P _ => pcost_ge (hC P))

def Valid (wt : I → Bool → ℕ) (R : I → I → Prop) (s : I → Bool) : Prop :=
  (∀ P, wt P (s P) = mn wt P) ∧ (∀ Q P, R Q P → s P = true ∨ s Q = false)

def Cof (s : I → Bool) : Finset (I × Bool) := Finset.univ.filter (fun x => x.2 = s x.1)

lemma mem_Cof {s : I → Bool} {x : I × Bool} : x ∈ Cof s ↔ x.2 = s x.1 := by
  simp [Cof]

lemma decide_Cof (s : I → Bool) (P : I) : decide ((P, true) ∈ Cof s) = s P := by
  cases h : s P <;> simp [mem_Cof, h]

lemma pcost_Cof (wt : I → Bool → ℕ) (s : I → Bool) (P : I) : pcost wt (Cof s) P = wt P (s P) := by
  unfold pcost
  simp only [mem_Cof]
  cases h : s P <;> simp

lemma card_min (wt : I → Bool → ℕ) (hpos : ∀ P b, 0 < wt P b) (R : I → I → Prop)
    (Ψ : (I → Bool) → Prop) :
    (Finset.univ.filter (fun C : Finset (I × Bool) => PC R C ∧ cst wt C = ∑ P, mn wt P ∧
      Ψ (fun P => decide ((P, true) ∈ C)))).card =
    (Finset.univ.filter (fun s : I → Bool => Valid wt R s ∧ Ψ s)).card := by
  have key : ∀ C : Finset (I × Bool), PC R C → cst wt C = ∑ P, mn wt P →
      ∀ P, ((P, false) ∈ C ↔ (P, true) ∉ C) ∧ wt P (decide ((P, true) ∈ C)) = mn wt P := by
    intro C hC hK P
    rw [cst_eq] at hK
    have hle : ∀ P ∈ (Finset.univ : Finset I), mn wt P ≤ pcost wt C P :=
      fun P _ => pcost_ge (hC.1 P)
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hK.symm P (Finset.mem_univ P)
    exact pcost_eq hpos (hC.1 P) heq.symm
  apply Finset.card_nbij' (fun C P => decide ((P, true) ∈ C)) Cof
  · intro C hC
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    obtain ⟨hPC, hK, hΨ⟩ := hC
    refine ⟨⟨fun P => (key C hPC hK P).2, fun Q P hQP => ?_⟩, hΨ⟩
    rcases hPC.2 Q P hQP with h | h
    · left; exact decide_eq_true h
    · right; exact decide_eq_false ((key C hPC hK Q).1.1 h)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    obtain ⟨⟨hw, hr⟩, hΨ⟩ := hs
    have hsC : (fun P => decide ((P, true) ∈ Cof s)) = s := by
      funext P
      exact decide_Cof s P
    refine ⟨⟨fun P => ?_, fun Q P hQP => ?_⟩, ?_, ?_⟩
    · cases h : s P
      · right; rw [mem_Cof]; exact h.symm
      · left; rw [mem_Cof]; exact h.symm
    · rcases hr Q P hQP with h | h
      · left; rw [mem_Cof]; exact h.symm
      · right; rw [mem_Cof]; exact h.symm
    · rw [cst_eq]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [pcost_Cof]; exact hw P
    · rw [hsC]; exact hΨ
  · intro C hC
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    obtain ⟨hPC, hK, -⟩ := hC
    ext ⟨P, b⟩
    rw [mem_Cof]
    cases b
    · rw [(key C hPC hK P).1]
      simp
    · simp
  · intro s _
    funext P
    exact decide_Cof s P

end Pair

lemma card_transport {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (Φ : Finset α → Prop) [DecidablePred Φ] :
    (Finset.univ.filter (fun C : Finset β => Φ (C.map e.symm.toEmbedding))).card =
      (Finset.univ.filter Φ).card := by
  apply Finset.card_nbij' (fun C => C.map e.symm.toEmbedding) (fun D => D.map e.toEmbedding)
  · intro C hC
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact hC
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
    have h : (D.map e.toEmbedding).map e.symm.toEmbedding = D := by
      ext x
      simp [Finset.mem_map_equiv]
    rw [h]
    exact hD
  · intro C _
    ext x
    simp [Finset.mem_map_equiv]
  · intro D _
    ext x
    simp [Finset.mem_map_equiv]

lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (Φ : α → Prop)
    [DecidablePred Φ] :
    (Finset.univ.filter (fun v : β => Φ (e.symm v))).card = (Finset.univ.filter Φ).card := by
  apply Finset.card_nbij' (fun v => e.symm v) (fun x => e x)
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simpa using hx
  · intro v _
    simp
  · intro x _
    simp

lemma card_filter_iff {α : Type*} [Fintype α] {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x) : (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h x

lemma wtG_pos (q L : ℕ) (inF : Bool) (g : Gp L) (b : Bool) : 0 < wtG q L inF g b := by
  rcases g with (_ | _) | ⟨(_ | _), j⟩ <;> cases b <;> cases inF <;> simp only [wtG] <;>
    (try split_ifs) <;> omega

lemma wtG_one (q L : ℕ) (inF : Bool) (g : Gp L) :
    wtG q L inF g true = 1 ∨ wtG q L inF g false = 1 := by
  rcases g with (_ | _) | ⟨(_ | _), j⟩ <;> simp [wtG]

lemma min_wtG (q L : ℕ) (inF : Bool) (g : Gp L) :
    min (wtG q L inF g true) (wtG q L inF g false) = 1 := by
  have h1 := wtG_pos q L inF g true
  have h2 := wtG_pos q L inF g false
  rcases wtG_one q L inF g with h | h
  · rw [h]; exact Nat.min_eq_left (by omega)
  · rw [h]; exact Nat.min_eq_right (by omega)

lemma wtG_toggle (q L : ℕ) (g : Gp L) (b : Bool) (h : wtG q L true g b ≠ wtG q L false g b) :
    (wtG q L true g b = 1 ∧ wtG q L false g b = 2) ∨
      (wtG q L true g b = 2 ∧ wtG q L false g b = 1) := by
  rcases g with (_ | _) | ⟨(_ | _), j⟩ <;> cases b <;> (try by_cases hj : j.val = 0) <;>
    simp_all [wtG]

lemma tau_diff (q L : ℕ) (j : Fin L) (a a' : Bool) :
    (if wtG q L a (Sum.inr (true, j)) false ≠ wtG q L a' (Sum.inr (true, j)) false then 1 else 0) =
      if j.val = 0 then (if a = a' then 0 else 1) else 0 := by
  by_cases hj : j.val = 0 <;> cases a <;> cases a' <;> simp [wtG, hj]

lemma D3 (q : ℕ) {L : ℕ} (hL : 0 < L) (a a' : Bool) :
    ∑ g : Gp L, ∑ b : Bool, (if wtG q L a g b ≠ wtG q L a' g b then 1 else 0) =
      if a = a' then 0 else 3 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_succ, tau_diff]
  cases a <;> cases a' <;> simp [wtG]

abbrev Idx (p : ℕ) (M : Finset (Fin p × Fin p)) (L : ℕ) := Fin p ⊕ ({e // e ∈ M} × Gp L)

abbrev Nd (p : ℕ) (M : Finset (Fin p × Fin p)) (L : ℕ) := Idx p M L × Bool

section Build

variable {p : ℕ} {M : Finset (Fin p × Fin p)} {L : ℕ}

def emb (e : {e // e ∈ M}) : LI L → Idx p M L
  | Sum.inl false => Sum.inl e.1.1
  | Sum.inl true => Sum.inl e.1.2
  | Sum.inr g => Sum.inr (e, g)

def grel (q : ℕ) (Q P : Idx p M L) : Prop :=
  ∃ e Q' P', lrel q L Q' P' ∧ emb e Q' = Q ∧ emb e P' = P

def gwt (q : ℕ) (price : Fin p → ℕ) (F : Finset (Fin p × Fin p)) : Idx p M L → Bool → ℕ
  | Sum.inl i, _ => price i
  | Sum.inr (e, g), b => wtG q L (decide (e.1 ∈ F)) g b

def Aed (q : ℕ) (x y : Nd p M L) : Prop :=
  x.2 = true ∧ y.2 = false ∧ (x.1 = y.1 ∨ grel q y.1 x.1)

def patt (X : Finset (Fin p)) (s : Idx p M L → Bool) : Prop :=
  Finset.univ.filter (fun i => s (Sum.inl i) = false) = X

lemma gwt_pos (q : ℕ) (price : Fin p → ℕ) (hpr : ∀ i, 0 < price i) (F : Finset (Fin p × Fin p)) :
    ∀ (P : Idx p M L) (b : Bool), 0 < gwt q price F P b := by
  rintro (i | ⟨e, g⟩) b
  · exact hpr i
  · exact wtG_pos q L _ g b

lemma ext_emb (s : Idx p M L → Bool) (e : {e // e ∈ M}) :
    ext (s (Sum.inl e.1.1)) (s (Sum.inl e.1.2)) (fun g => s (Sum.inr (e, g))) = s ∘ emb e := by
  funext X
  rcases X with (_ | _) | g <;> rfl

lemma valid_iff (q : ℕ) (price : Fin p → ℕ) (F : Finset (Fin p × Fin p)) (s : Idx p M L → Bool) :
    Valid (gwt q price F) (grel q) s ↔
      ∀ e : {e // e ∈ M}, LV q L (decide (e.1 ∈ F)) (s (Sum.inl e.1.1)) (s (Sum.inl e.1.2))
        (fun g => s (Sum.inr (e, g))) := by
  constructor
  · rintro ⟨hw, hr⟩ e
    refine ⟨fun y => ?_, fun Q P hQP => ?_⟩
    · have h := hw (Sum.inr (e, y))
      simp only [mn, gwt] at h
      show wtG q L (decide (e.1 ∈ F)) y (s (Sum.inr (e, y))) = 1
      rw [h, min_wtG]
    · rw [ext_emb]
      exact hr (emb e Q) (emb e P) ⟨e, Q, P, hQP, rfl, rfl⟩
  · intro h
    refine ⟨fun P => ?_, fun Q P hQP => ?_⟩
    · rcases P with i | ⟨e, y⟩
      · simp [mn, gwt]
      · simp only [mn, gwt]
        rw [min_wtG]
        exact (h e).1 y
    · obtain ⟨e, Q', P', hl, rfl, rfl⟩ := hQP
      have h2 := (h e).2 Q' P' hl
      rw [ext_emb] at h2
      exact h2

lemma patt_iff (X : Finset (Fin p)) (s : Idx p M L → Bool) :
    patt X s ↔ ∀ i, s (Sum.inl i) = decide (i ∉ X) := by
  unfold patt
  constructor
  · rintro rfl i
    cases h : s (Sum.inl i) <;> simp [h]
  · intro h
    ext i
    simp [h i]

lemma card_states (q : ℕ) (price : Fin p → ℕ) (F : Finset (Fin p × Fin p)) (X : Finset (Fin p)) :
    (Finset.univ.filter (fun s : Idx p M L → Bool => Valid (gwt q price F) (grel q) s ∧ patt X s)).card =
    ∏ e : {e // e ∈ M}, (Finset.univ.filter (LV q L (decide (e.1 ∈ F)) (decide (e.1.1 ∉ X))
      (decide (e.1.2 ∉ X)))).card := by
  rw [← Fintype.card_piFinset]
  apply Finset.card_nbij' (fun s e g => s (Sum.inr (e, g)))
    (fun h => Sum.elim (fun i => decide (i ∉ X)) (fun eg => h eg.1 eg.2))
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset] at hs ⊢
    intro e
    obtain ⟨hv, hpat⟩ := hs
    have hp := (patt_iff X s).1 hpat
    have h1 := (valid_iff q price F s).1 hv e
    simp only [hp] at h1
    exact h1
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset] at hh ⊢
    exact ⟨(valid_iff q price F _).2 (fun e => hh e), (patt_iff X _).2 (fun i => rfl)⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hp := (patt_iff X s).1 hs.2
    funext P
    rcases P with i | ⟨e, g⟩
    · exact (hp i).symm
    · rfl
  · intro h _
    rfl

def fE (q : ℕ) (F : Finset (Fin p × Fin p)) (X : Finset (Fin p)) (e : Fin p × Fin p) : ℕ :=
  if e ∈ F then (if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) else q

lemma prod_eval {q : ℕ} (hq : bit q 0) (hL : 0 < L) (htop : q / 2 ^ L = 1)
    (F : Finset (Fin p × Fin p)) (hF : F ⊆ M) (X : Finset (Fin p)) :
    ∏ e : {e // e ∈ M}, (Finset.univ.filter (LV q L (decide (e.1 ∈ F)) (decide (e.1.1 ∉ X))
      (decide (e.1.2 ∉ X)))).card =
    q ^ (M.card - F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1) := by
  have h1 : ∀ e : {e // e ∈ M}, (Finset.univ.filter (LV q L (decide (e.1 ∈ F))
      (decide (e.1.1 ∉ X)) (decide (e.1.2 ∉ X)))).card = fE q F X e.1 := by
    intro e
    rw [LV_card hq hL htop]
    unfold fE
    by_cases c1 : e.1 ∈ F <;> by_cases c2 : e.1.1 ∈ X <;> by_cases c3 : e.1.2 ∈ X <;>
      simp [c1, c2, c3]
  rw [Finset.prod_congr rfl (fun e _ => h1 e), Finset.prod_coe_sort M (fE q F X),
    ← Finset.prod_sdiff hF]
  have h2 : ∀ e ∈ M \ F, fE q F X e = q := by
    intro e he
    rw [Finset.mem_sdiff] at he
    simp [fE, he.2]
  have h3 : ∀ e ∈ F, fE q F X e = if (e.1 ∈ X ↔ e.2 ∈ X) then q + 1 else q - 1 := by
    intro e he
    simp [fE, he]
  rw [Finset.prod_congr rfl h2, Finset.prod_congr rfl h3, Finset.prod_const,
    Finset.card_sdiff_of_subset hF]

def gD (F F' : Finset (Fin p × Fin p)) (e : Fin p × Fin p) : ℕ := if (e ∈ F ↔ e ∈ F') then 0 else 3

lemma symm_count (F F' : Finset (Fin p × Fin p)) (hF : F ⊆ M) (hF' : F' ⊆ M) :
    ∑ e ∈ M, gD F F' e = 3 * ((F \ F').card + (F' \ F).card) := by
  have h1 : ∀ e ∈ M, gD F F' e = (if e ∈ F \ F' then 3 else 0) + (if e ∈ F' \ F then 3 else 0) := by
    intro e _
    unfold gD
    by_cases a : e ∈ F <;> by_cases b : e ∈ F' <;> simp [a, b]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (Finset.sdiff_subset.trans hF),
    Finset.inter_eq_right.2 (Finset.sdiff_subset.trans hF'),
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  ring

lemma diff_count (q : ℕ) (hL : 0 < L) (price : Fin p → ℕ) (F F' : Finset (Fin p × Fin p))
    (hF : F ⊆ M) (hF' : F' ⊆ M) :
    (Finset.univ.filter (fun x : Nd p M L => gwt q price F x.1 x.2 ≠ gwt q price F' x.1 x.2)).card =
      3 * ((F \ F').card + (F' \ F).card) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin p, ∑ b : Bool, (if gwt q price F (Sum.inl i : Idx p M L) b ≠
      gwt q price F' (Sum.inl i : Idx p M L) b then 1 else 0) = 0 := by
    intro i
    simp [gwt]
  have h2 : ∀ e : {e // e ∈ M}, ∑ g : Gp L, ∑ b : Bool, (if gwt q price F (Sum.inr (e, g) : Idx p M L) b ≠
      gwt q price F' (Sum.inr (e, g) : Idx p M L) b then 1 else 0) = gD F F' e.1 := by
    intro e
    have e1 : (∑ g : Gp L, ∑ b : Bool, (if gwt q price F (Sum.inr (e, g) : Idx p M L) b ≠
        gwt q price F' (Sum.inr (e, g) : Idx p M L) b then 1 else 0)) =
        ∑ g : Gp L, ∑ b : Bool, (if wtG q L (decide (e.1 ∈ F)) g b ≠
          wtG q L (decide (e.1 ∈ F')) g b then 1 else 0) := rfl
    rw [e1, D3 q hL]
    unfold gD
    by_cases a : e.1 ∈ F <;> by_cases b : e.1 ∈ F' <;> simp [a, b]
  simp only [h1, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_congr rfl (fun e _ => h2 e), Finset.sum_coe_sort M (gD F F')]
  exact symm_count F F' hF hF'

end Build

section Glob

variable (p : ℕ) (M : Finset (Fin p × Fin p)) (L : ℕ)

def eqv : Nd p M L ≃ Fin (Fintype.card (Nd p M L)) := Fintype.equivFin _

def GG (q : ℕ) : Finset (Fin (Fintype.card (Nd p M L)) × Fin (Fintype.card (Nd p M L))) :=
  Finset.univ.filter (fun xy => xy.1 < xy.2 ∧
    (Aed q ((eqv p M L).symm xy.1) ((eqv p M L).symm xy.2) ∨
      Aed q ((eqv p M L).symm xy.2) ((eqv p M L).symm xy.1)))

def LL : Finset (Fin (Fintype.card (Nd p M L))) :=
  Finset.univ.filter (fun v => ((eqv p M L).symm v).2 = true)

def port (i : Fin p) : Fin (Fintype.card (Nd p M L)) := eqv p M L (Sum.inl i, true)

def wN (q : ℕ) (price : Fin p → ℕ) (F : Finset (Fin p × Fin p))
    (v : Fin (Fintype.card (Nd p M L))) : ℕ :=
  gwt q price F ((eqv p M L).symm v).1 ((eqv p M L).symm v).2

def KK (price : Fin p → ℕ) : ℕ := ∑ P : Idx p M L, Sum.elim price (fun _ => 1) P

lemma mem_map_eqv (C : Finset (Fin (Fintype.card (Nd p M L)))) (x : Nd p M L) :
    x ∈ C.map (eqv p M L).symm.toEmbedding ↔ eqv p M L x ∈ C := by
  simp [Finset.mem_map_equiv]

lemma cover_iff (q : ℕ) (C : Finset (Fin (Fintype.card (Nd p M L)))) :
    (∀ e ∈ GG p M L q, e.1 ∈ C ∨ e.2 ∈ C) ↔ PC (grel q) (C.map (eqv p M L).symm.toEmbedding) := by
  have key : (∀ e ∈ GG p M L q, e.1 ∈ C ∨ e.2 ∈ C) ↔
      ∀ x y : Nd p M L, Aed q x y → eqv p M L x ∈ C ∨ eqv p M L y ∈ C := by
    constructor
    · intro h x y hxy
      have hne : eqv p M L x ≠ eqv p M L y := by
        intro h'
        rw [(eqv p M L).apply_eq_iff_eq] at h'
        subst h'
        obtain ⟨h1, h2, _⟩ := hxy
        rw [h1] at h2
        exact absurd h2 (by simp)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact h (eqv p M L x, eqv p M L y) (by simp [GG, hlt, hxy])
      · exact (h (eqv p M L y, eqv p M L x) (by simp [GG, hlt, hxy])).symm
    · intro h e he
      simp only [GG, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he.2 with hA | hA
      · simpa using h _ _ hA
      · simpa [or_comm] using h _ _ hA
  rw [key]
  simp only [PC, mem_map_eqv]
  constructor
  · intro h
    exact ⟨fun P => h (P, true) (P, false) ⟨rfl, rfl, Or.inl rfl⟩,
      fun Q P hQP => h (P, true) (Q, false) ⟨rfl, rfl, Or.inr hQP⟩⟩
  · rintro ⟨h1, h2⟩ ⟨P, b⟩ ⟨Q, c⟩ ⟨hb, hc, hl⟩
    have hb' : b = true := hb
    have hc' : c = false := hc
    have hl' : P = Q ∨ grel q Q P := hl
    subst hb' hc'
    rcases hl' with rfl | hl'
    · exact h1 _
    · exact h2 Q P hl'

lemma cost_eq (q : ℕ) (price : Fin p → ℕ) (F : Finset (Fin p × Fin p))
    (C : Finset (Fin (Fintype.card (Nd p M L)))) :
    C.sum (wN p M L q price F) = cst (gwt q price F) (C.map (eqv p M L).symm.toEmbedding) := by
  unfold cst wN
  rw [Finset.sum_map]
  rfl

lemma sum_mn (q : ℕ) (price : Fin p → ℕ) (F : Finset (Fin p × Fin p)) :
    ∑ P : Idx p M L, mn (gwt q price F) P = KK p M L price := by
  unfold KK
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rcases P with i | ⟨e, g⟩
  · simp [mn, gwt]
  · simp only [mn, gwt, Sum.elim_inr]
    exact min_wtG q L _ g

lemma port_patt (X : Finset (Fin p)) (C : Finset (Fin (Fintype.card (Nd p M L)))) :
    Finset.univ.filter (fun i => port p M L i ∉ C) = X ↔
      patt X (fun P => decide ((P, true) ∈ C.map (eqv p M L).symm.toEmbedding)) := by
  unfold patt
  have h : Finset.univ.filter (fun i => port p M L i ∉ C) =
      Finset.univ.filter (fun i => decide ((Sum.inl i, true) ∈
        C.map (eqv p M L).symm.toEmbedding) = false) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [port, mem_map_eqv]
  rw [h]

end Glob


def S5 : List (LI 1 × LI 1) :=
  [(Sum.inr (Sum.inl false), Sum.inl false), (Sum.inr (Sum.inl false), Sum.inl true),
      (Sum.inl false, Sum.inr (Sum.inl true)), (Sum.inl true, Sum.inr (Sum.inl true)),
      (Sum.inr (Sum.inr (false, 0)), Sum.inr (Sum.inr (true, 0)))]

lemma lrel_sub (Q P : LI 1) (h : lrel 3 1 Q P) : (Q, P) ∈ S5.toFinset := by
  rcases h with ⟨rfl, b, rfl⟩ | ⟨rfl, b, rfl⟩ | ⟨rfl, y, rfl, hy⟩ | ⟨rfl, y, rfl, hy⟩ |
    ⟨i, k, rfl, rfl, _, _⟩ | ⟨i, k, rfl, rfl, _, _, hik⟩
  · cases b <;> simp [S5]
  · cases b <;> simp [S5]
  · exact absurd hy.1 (by have := y.2.isLt; omega)
  · exact absurd hy.1 (by have := y.2.isLt; omega)
  · have hi : i = 0 := Subsingleton.elim _ _
    have hk : k = 0 := Subsingleton.elim _ _
    subst hi hk
    simp [S5]
  · exact absurd hik (by have := i.isLt; have := k.isLt; omega)

lemma T_card : (Finset.univ.filter (fun x : LI 1 × LI 1 => lrel 3 1 x.1 x.2)).card ≤ 5 := by
  refine (Finset.card_le_card (t := S5.toFinset) ?_).trans ((List.toFinset_card_le S5).trans (le_of_eq rfl))
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact lrel_sub x.1 x.2 hx

section Cnt

variable (p : ℕ) (M : Finset (Fin p × Fin p))

lemma B_card : (Finset.univ.filter
    (fun x : Idx p M 1 × Idx p M 1 => grel 3 x.1 x.2)).card ≤ 5 * M.card := by
  have hsub : (Finset.univ.filter (fun x : Idx p M 1 × Idx p M 1 => grel 3 x.1 x.2)) ⊆
      (M.attach ×ˢ (Finset.univ.filter (fun x : LI 1 × LI 1 => lrel 3 1 x.1 x.2))).image
        (fun z => (emb z.1 z.2.1, emb z.1 z.2.2)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨e, Q', P', hl, h1, h2⟩ := hx
    rw [Finset.mem_image]
    refine ⟨(e, (Q', P')), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_attach, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact hl
    · simp only [h1, h2]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = M.card * _ := by rw [Finset.card_product, Finset.card_attach]
    _ ≤ M.card * 5 := Nat.mul_le_mul_left _ T_card
    _ = 5 * M.card := by ring

lemma A_card : (Finset.univ.filter
    (fun x : Nd p M 1 × Nd p M 1 => Aed 3 x.1 x.2)).card ≤ p + 9 * M.card := by
  have hsub : (Finset.univ.filter (fun x : Nd p M 1 × Nd p M 1 => Aed 3 x.1 x.2)) ⊆
      (Finset.univ : Finset (Idx p M 1)).image (fun P => ((P, true), (P, false))) ∪
      (Finset.univ.filter (fun x : Idx p M 1 × Idx p M 1 => grel 3 x.1 x.2)).image
        (fun QP => ((QP.2, true), (QP.1, false))) := by
    rintro ⟨⟨P, b⟩, ⟨Q, c⟩⟩ hx
    obtain ⟨hb, hc, h⟩ := (Finset.mem_filter.1 hx).2
    simp only at hb hc h
    subst hb hc
    rw [Finset.mem_union]
    rcases h with rfl | h
    · left
      exact Finset.mem_image.2 ⟨P, Finset.mem_univ _, rfl⟩
    · right
      refine Finset.mem_image.2 ⟨(Q, P), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
  have hI : (Finset.univ : Finset (Idx p M 1)).card = p + M.card * 4 := by
    simp [Finset.card_univ, Fintype.card_sum, Fintype.card_prod]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Idx p M 1)).card + 5 * M.card :=
        Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans (B_card p M))
    _ = p + 9 * M.card := by rw [hI]; ring

lemma GG_card : (GG p M 1 3).card ≤ p + 9 * M.card := by
  have hsub : GG p M 1 3 ⊆ (Finset.univ.filter
      (fun x : Nd p M 1 × Nd p M 1 => Aed 3 x.1 x.2)).image
      (fun xy => if eqv p M 1 xy.1 < eqv p M 1 xy.2 then (eqv p M 1 xy.1, eqv p M 1 xy.2)
        else (eqv p M 1 xy.2, eqv p M 1 xy.1)) := by
    rintro ⟨a, b⟩ h
    simp only [GG, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨hab, hA | hA⟩ := h
    · refine Finset.mem_image.2 ⟨((eqv p M 1).symm a, (eqv p M 1).symm b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hA
      · simp [hab]
    · refine Finset.mem_image.2 ⟨((eqv p M 1).symm b, (eqv p M 1).symm a), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hA
      · simp [not_lt.2 hab.le]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (A_card p M))

lemma card_Nd : Fintype.card (Nd p M 1) = 2 * p + 8 * M.card := by
  simp only [Nd, Idx, Gp, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_coe]
  ring

end Cnt

theorem core17 (p : ℕ) (price : Fin p → ℕ) (hpr : ∀ i, 0 < price i)
    (M : Finset (Fin p × Fin p)) (n : ℕ) (hn : n = Fintype.card (Nd p M 1)) :
    ∃ (G : Finset (Fin n × Fin n)) (Ls : Finset (Fin n)) (port : Fin p → Fin n)
      (w : Finset (Fin p × Fin p) → Fin n → Nat) (K : Nat),
      Function.Injective port ∧ G.card ≤ p + 9*M.card ∧
      (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ Ls ↔ e.2 ∉ Ls)) ∧ (∀ i, port i ∈ Ls) ∧
      (∀ F ⊆ M, (∀ i, w F (port i) = price i) ∧ (∀ v, 0 < w F v) ∧
        (∀ v, w F v ≠ w ∅ v → (∀ i, v ≠ port i) ∧
          ((w F v = 1 ∧ w ∅ v = 2) ∨ (w F v = 2 ∧ w ∅ v = 1))) ∧
        (∀ C : Finset (Fin n), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) → K ≤ C.sum (w F)) ∧
        ∀ X : Finset (Fin p),
        (Finset.univ.filter (fun C : Finset (Fin n) =>
          (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ C.sum (w F) = K ∧
            Finset.univ.filter (fun i => port i ∉ C) = X)).card =
        3^(M.card-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)) ∧
      (∀ F ⊆ M, ∀ F' ⊆ M, (Finset.univ.filter (fun v => w F v ≠ w F' v)).card =
        3*((F \ F').card + (F' \ F).card)) := by
  subst hn
  have hq : bit 3 0 := by show 3 / 2^0 % 2 = 1; norm_num
  have hL : (0:ℕ) < 1 := by norm_num
  have htop : 3 / 2 ^ 1 = 1 := by norm_num
  refine ⟨GG p M 1 3, LL p M 1, port p M 1, wN p M 1 3 price, KK p M 1 price,
    ?_, GG_card p M, ?_, ?_, ?_, ?_⟩
  · intro i j h
    simpa [port] using h
  · intro e he
    simp only [GG, Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨he.1, ?_⟩
    simp only [LL, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he.2 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [h1, h2]; simp
    · rw [h1, h2]; simp
  · intro i
    simp [LL, port]
  · intro F hF
    refine ⟨fun i => ?_, fun v => ?_, fun v hv => ?_, fun C hC => ?_, fun X => ?_⟩
    · simp [wN, port, gwt]
    · exact gwt_pos 3 price hpr F _ _
    · obtain ⟨x, rfl⟩ := (eqv p M 1).surjective v
      rcases x with ⟨i | ⟨e, g⟩, b⟩
      · exfalso
        apply hv
        simp [wN, gwt]
      · simp only [wN, Equiv.symm_apply_apply, gwt] at hv ⊢
        refine ⟨fun i h => ?_, ?_⟩
        · simp [port] at h
        · have h0 : decide (e.1 ∈ (∅ : Finset (Fin p × Fin p))) = false := by simp
          simp only [h0] at hv ⊢
          by_cases he : e.1 ∈ F
          · simp only [decide_eq_true he] at hv ⊢
            exact wtG_toggle 3 1 g b hv
          · simp only [decide_eq_false he] at hv
            exact absurd rfl hv
    · rw [cost_eq, ← sum_mn p M 1 3 price F]
      exact cost_lb ((cover_iff p M 1 3 C).1 hC).1
    · show _ = 3 ^ (M.card - F.card) *
        F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 3 + 1 else 3 - 1)
      rw [← prod_eval hq hL htop F hF X, ← card_states 3 price F X,
        ← card_min (gwt (M := M) (L := 1) 3 price F) (gwt_pos 3 price hpr F) (grel 3) (patt X),
        ← card_transport (eqv p M 1)]
      apply card_filter_iff
      intro C
      rw [cover_iff, cost_eq, sum_mn, port_patt]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      exact Iff.of_eq (congrArg (patt X) (funext fun P => decide_eq_decide.2 Iff.rfl))
  · intro F hF F' hF'
    exact (card_filter_equiv (eqv p M 1) _).trans (diff_count 3 hL price F F' hF hF')

end

end PEqualNP.Outside.L_lib_1817

theorem PEqualNP.Outside.L_lib_1817 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (price : Fin p → Nat), (∀ i, 0 < price i) →
let V := Fin p
let Mask := Finset V
let E := (Finset.univ : Finset (V × V)).filter (fun e => e.1 < e.2)
∀ M : Finset (V × V), M ⊆ E →
let n := 2*p + 8*M.card
∃ (G : Finset (Fin n × Fin n)) (L : Finset (Fin n)) (port : V → Fin n)
  (w : Finset (V × V) → Fin n → Nat) (K : Nat),
  Function.Injective port ∧ G.card ≤ p+9*M.card ∧
  (∀ e ∈ G, e.1 < e.2 ∧ (e.1 ∈ L ↔ e.2 ∉ L)) ∧
  (∀ i, port i ∈ L) ∧
  (∀ F ⊆ M, (∀ i, w F (port i) = price i) ∧
    (∀ v, 0 < w F v) ∧
    (∀ v, w F v ≠ w ∅ v → (∀ i, v ≠ port i) ∧
      ((w F v = 1 ∧ w ∅ v = 2) ∨ (w F v = 2 ∧ w ∅ v = 1))) ∧
    let cost := fun (C : Finset (Fin n)) => C.sum (w F)
    let cover := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    (∀ C, cover C → K ≤ cost C) ∧
    ∀ X : Mask,
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        cover C ∧ cost C = K ∧ Finset.univ.filter (fun i => port i ∉ C) = X)).card =
      3^(M.card-F.card) * F.prod (fun e => if (e.1 ∈ X ↔ e.2 ∈ X) then 4 else 2)) ∧
  (∀ F ⊆ M, ∀ F' ⊆ M, (Finset.univ.filter (fun v => w F v ≠ w F' v)).card =
    3*((F \ F').card + (F' \ F).card)) := by
  intro p price hpr
  dsimp only
  intro M _
  obtain ⟨G, Ls, port, w, K, h1, h2, h3, h4, h5, h6⟩ :=
    PEqualNP.Outside.L_lib_1817.core17 p price hpr M (2*p + 8*M.card)
      (PEqualNP.Outside.L_lib_1817.card_Nd p M).symm
  refine ⟨G, Ls, port, w, K, h1, h2, h3, h4, fun F hF => ?_,
    fun F hF F' hF' => by convert h6 F hF F' hF'⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h5 F hF
  exact ⟨a1, a2, a3, a4, fun X => by convert a5 X⟩

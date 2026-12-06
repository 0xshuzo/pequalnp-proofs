import Mathlib
import PEqualNP.Defs

open Finset

namespace PEqualNP.Outside.L_lib_1897

def toSet (r : ℕ) (a c : Bool) (τ : Fin r → Bool) : Finset (Bool ⊕ Fin r) :=
  univ.filter (fun y => Sum.elim (fun z => bif z then c else a) τ y = true)

@[simp] theorem mem_u (r a c τ) : (Sum.inl false : Bool ⊕ Fin r) ∈ toSet r a c τ ↔ a = true := by
  simp [toSet]
@[simp] theorem mem_v (r a c τ) : (Sum.inl true : Bool ⊕ Fin r) ∈ toSet r a c τ ↔ c = true := by
  simp [toSet]
@[simp] theorem mem_w (r a c τ) (i : Fin r) : (Sum.inr i : Bool ⊕ Fin r) ∈ toSet r a c τ ↔ τ i = true := by
  simp [toSet]

def E (r : ℕ) : Bool × Bool × (Fin r → Bool) ≃ Finset (Bool ⊕ Fin r) where
  toFun p := toSet r p.1 p.2.1 p.2.2
  invFun X := (decide (Sum.inl false ∈ X), decide (Sum.inl true ∈ X), fun i => decide (Sum.inr i ∈ X))
  left_inv p := by obtain ⟨a, c, τ⟩ := p; ext <;> simp
  right_inv X := by
    ext y; rcases y with z | i
    · cases z <;> simp
    · simp

theorem sum_decomp {M : Type*} [AddCommMonoid M] (r : ℕ) [Fintype (Finset (Bool ⊕ Fin r))]
    (F : Finset (Bool ⊕ Fin r) → M) :
    ∑ X, F X = ∑ a : Bool, ∑ c : Bool, ∑ τ : Fin r → Bool, F (toSet r a c τ) := by
  rw [Fintype.sum_equiv (E r).symm F (fun p => F (E r p)) (fun X => by simp)]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rfl

def pr (a t : Bool) : ℕ := if a = t then 2 else 1

def ok {V : Type*} [DecidableEq V] (q : Finset V × Finset V) (y : V) (t : Bool) : Prop :=
  (y ∈ q.1 → t = true) ∧ (y ∈ q.2 → t = false)

noncomputable def al {V : Type*} [DecidableEq V] (q : Finset V × Finset V) (y : V) (t : Bool) : ℕ :=
  by classical exact if ok q y t then 1 else 0

noncomputable def hh {r : ℕ} [DecidableEq (Bool ⊕ Fin r)] (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r))
    (i : Fin r) (a c : Bool) : ℕ :=
  ∑ t : Bool, al q (Sum.inr i) t * pr a t * pr c t

theorem iff_pr {d : Decidable ((a = true) ↔ (t = true))} :
    @ite ℕ ((a = true) ↔ (t = true)) d 2 1 = pr a t := by
  cases a <;> cases t <;> simp [pr]

theorem wt_toSet (r : ℕ) [DecidableEq (Bool ⊕ Fin r)] (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r))
    (a c : Bool) (τ : Fin r → Bool) {d : Decidable (q.1 ⊆ toSet r a c τ ∧ Disjoint q.2 (toSet r a c τ))} :
    @ite ℕ (q.1 ⊆ toSet r a c τ ∧ Disjoint q.2 (toSet r a c τ)) d
      (∏ i, pr a (τ i) * pr c (τ i)) 0
    = al q (Sum.inl false) a * al q (Sum.inl true) c * ∏ i, (al q (Sum.inr i) (τ i) * pr a (τ i) * pr c (τ i)) := by
  classical
  have key : (q.1 ⊆ toSet r a c τ ∧ Disjoint q.2 (toSet r a c τ)) ↔
      ok q (Sum.inl false) a ∧ ok q (Sum.inl true) c ∧ ∀ i, ok q (Sum.inr i) (τ i) := by
    constructor
    · rintro ⟨h1, h2⟩
      have g : ∀ y, ok q y (decide (y ∈ toSet r a c τ)) := by
        intro y; constructor
        · intro hy; simpa using h1 hy
        · intro hy; simpa using Finset.disjoint_left.mp h2 hy
      refine ⟨by simpa using g (Sum.inl false), by simpa using g (Sum.inl true), fun i => by simpa using g (Sum.inr i)⟩
    · rintro ⟨hu, hv, hw⟩
      have g : ∀ y, ok q y (decide (y ∈ toSet r a c τ)) := by
        intro y; rcases y with z | i
        · cases z <;> simpa
        · simpa using hw i
      constructor
      · intro y hy; simpa using (g y).1 hy
      · rw [Finset.disjoint_left]; intro y hy; simpa using (g y).2 hy
  by_cases h : q.1 ⊆ toSet r a c τ ∧ Disjoint q.2 (toSet r a c τ)
  · rw [if_pos h]
    obtain ⟨hu, hv, hw⟩ := key.mp h
    simp [al, hu, hv, hw]
  · rw [if_neg h]
    rw [key] at h
    by_cases hu : ok q (Sum.inl false) a
    · by_cases hv : ok q (Sum.inl true) c
      · have : ¬ ∀ i, ok q (Sum.inr i) (τ i) := fun hw => h ⟨hu, hv, hw⟩
        push_neg at this; obtain ⟨i, hi⟩ := this
        rw [Finset.prod_eq_zero (mem_univ i) (by simp [al, hi])]; simp
      · simp [al, hv]
    · simp [al, hu]

noncomputable def wt0 (r : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (X : Finset (Bool ⊕ Fin r)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if q.1 ⊆ X ∧ Disjoint q.2 X then
    ∏ i : Fin r, (if (Sum.inl false ∈ X ↔ Sum.inr i ∈ X) then 2 else 1) *
      (if (Sum.inl true ∈ X ↔ Sum.inr i ∈ X) then 2 else 1) else 0

theorem wt0_toSet (r : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (a c : Bool) (τ : Fin r → Bool) :
    wt0 r q (toSet r a c τ) = al q (Sum.inl false) a * al q (Sum.inl true) c *
      ∏ i, (al q (Sum.inr i) (τ i) * pr a (τ i) * pr c (τ i)) := by
  classical
  rw [← wt_toSet (d := Classical.propDecidable _)]
  unfold wt0
  congr 1
  apply prod_congr rfl; intro i _
  simp only [mem_u, mem_v, mem_w]
  rw [iff_pr, iff_pr]

noncomputable def Wa (r : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ X, if (Sum.inl false ∈ X ↔ Sum.inl true ∈ X) then wt0 r q X else 0

noncomputable def Wd (r : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ X, if ¬ (Sum.inl false ∈ X ↔ Sum.inl true ∈ X) then wt0 r q X else 0

theorem inner_sum (r : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (a c : Bool) :
    ∑ τ : Fin r → Bool, wt0 r q (toSet r a c τ) =
      al q (Sum.inl false) a * al q (Sum.inl true) c * ∏ i, hh q i a c := by
  classical
  simp_rw [wt0_toSet, ← mul_sum]
  congr 1
  unfold hh
  rw [Fintype.prod_sum]

noncomputable def hd {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (i : Fin r) : ℕ :=
  2 * (al q (Sum.inr i) true + al q (Sum.inr i) false)

theorem hh_ne (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (i : Fin r) (a : Bool) :
    hh q i a (!a) = hd q i := by
  cases a <;> simp [hh, hd, pr] <;> ring

theorem Wa_eq (r : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) :
    Wa r q = al q (Sum.inl false) true * al q (Sum.inl true) true * ∏ i, hh q i true true
      + al q (Sum.inl false) false * al q (Sum.inl true) false * ∏ i, hh q i false false := by
  classical
  unfold Wa
  rw [sum_decomp]
  simp only [mem_u, mem_v, Fintype.sum_bool]
  simp only [iff_self, if_true, Bool.true_eq_false, Bool.false_eq_true, iff_false, iff_true,
    not_true_eq_false, not_false_eq_true, if_false, sum_const_zero, add_zero, zero_add, ite_true, ite_false]
  rw [inner_sum, inner_sum]

theorem Wd_eq (r : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) :
    Wd r q = (al q (Sum.inl false) true * al q (Sum.inl true) false
      + al q (Sum.inl false) false * al q (Sum.inl true) true) * ∏ i, hd q i := by
  classical
  unfold Wd
  rw [sum_decomp]
  simp only [mem_u, mem_v, Fintype.sum_bool]
  simp only [iff_self, if_true, Bool.true_eq_false, Bool.false_eq_true, iff_false, iff_true,
    not_true_eq_false, not_false_eq_true, if_false, sum_const_zero, add_zero, zero_add, ite_true, ite_false,
    not_not]
  rw [inner_sum, inner_sum]
  have h1 := fun i => hh_ne q i true
  have h2 := fun i => hh_ne q i false
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  simp_rw [h1, h2]; ring

def pinned {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (y : Bool ⊕ Fin r) : Prop :=
  y ∈ q.1 ∨ y ∈ q.2

instance pinned_dec {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (y : Bool ⊕ Fin r) :
    Decidable (pinned q y) := by unfold pinned; infer_instance

theorem al_free {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (y) (h : ¬ pinned q y) (t) :
    al q y t = 1 := by
  unfold pinned at h; push_neg at h; simp [al, ok, h.1, h.2]

theorem al_pin {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (y) (h : pinned q y) :
    al q y true + al q y false ≤ 1 := by
  rcases h with h | h <;> simp [al, ok, h] <;> split_ifs <;> simp

theorem al_le {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (y t) : al q y t ≤ 1 := by
  unfold al; split_ifs <;> simp

theorem hh_tt {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (i) :
    hh q i true true = 4 * al q (Sum.inr i) true + al q (Sum.inr i) false := by
  simp [hh, pr]; ring
theorem hh_ff {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (i) :
    hh q i false false = al q (Sum.inr i) true + 4 * al q (Sum.inr i) false := by
  simp [hh, pr]; ring

theorem hh_ge {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (i : Fin r) (a : Bool)
    [Decidable (pinned q (Sum.inr i))] :
    (if pinned q (Sum.inr i) then (1/2 : ℚ) else 5/4) * (hd q i : ℚ) ≤ hh q i a a := by
  have e1 : (hd q i : ℚ) = 2 * ((al q (Sum.inr i) true : ℚ) + al q (Sum.inr i) false) := by
    simp [hd]
  have n1 : (0:ℚ) ≤ al q (Sum.inr i) true := by positivity
  have n2 : (0:ℚ) ≤ al q (Sum.inr i) false := by positivity
  split_ifs with h
  · cases a
    · rw [hh_ff, e1]; push_cast; linarith
    · rw [hh_tt, e1]; push_cast; linarith
  · have f1 := al_free q _ h true
    have f2 := al_free q _ h false
    cases a
    · rw [hh_ff, e1, f1, f2]; norm_num
    · rw [hh_tt, e1, f1, f2]; norm_num

def jc {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (S : Finset (Fin r)) : ℕ :=
  #(S.filter (fun i => pinned q (Sum.inr i)))

theorem prod_hh_ge {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (a : Bool) (S : Finset (Fin r)) :
    ((5/4 : ℚ)^(#S - jc q S) / 2^(jc q S)) * ∏ i ∈ S, (hd q i : ℚ) ≤ ∏ i ∈ S, (hh q i a a : ℚ) := by
  classical
  have hc := card_filter_add_card_filter_not (s := S) (fun i => pinned q (Sum.inr i))
  have hj : jc q S = #(S.filter (fun i => pinned q (Sum.inr i))) := by unfold jc; congr
  calc ((5/4 : ℚ)^(#S - jc q S) / 2^(jc q S)) * ∏ i ∈ S, (hd q i : ℚ)
        = ∏ i ∈ S, ((if pinned q (Sum.inr i) then (1/2 : ℚ) else 5/4) * (hd q i : ℚ)) := by
          rw [prod_mul_distrib, prod_ite, prod_const, prod_const, hj]
          congr 1
          rw [← hc, Nat.add_sub_cancel_left, div_eq_mul_inv, ← inv_pow, mul_comm]; norm_num
    _ ≤ _ := by
          apply prod_le_prod₀
          · intro i _; split_ifs <;> positivity
          · intro i _; exact hh_ge q i a

def X (r j : ℕ) : ℚ := (5/4 : ℚ)^(r - j) / 2^j

theorem X_pos (r j : ℕ) : 0 < X r j := by unfold X; positivity

theorem X_anti {r j k : ℕ} (hjk : j ≤ k) : X r k ≤ X r j := by
  unfold X
  apply div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hjk)

theorem X_step {r j : ℕ} (h : j < r) : X r j = 5/2 * X r (j+1) := by
  unfold X
  have : r - j = (r - (j+1)) + 1 := by omega
  rw [this, pow_succ, pow_succ]; field_simp; ring

theorem arith1 (Ut Uf Vt Vf Htt Hff D y z : ℚ)
    (hU : (Ut = 0 ∨ Ut = 1) ∧ (Uf = 0 ∨ Uf = 1)) (hV : (Vt = 0 ∨ Vt = 1) ∧ (Vf = 0 ∨ Vf = 1))
    (hpin : Ut + Uf ≤ 1 ∨ Vt + Vf ≤ 1) (h1 : y * D ≤ Htt) (h2 : y * D ≤ Hff) (hD : 0 ≤ D)
    (hz : 0 ≤ z) (hzy : z ≤ y) :
    Ut * Vt * Htt + Uf * Vf * Hff = 0 ∨ z * ((Ut * Vf + Uf * Vt) * D) ≤ Ut * Vt * Htt + Uf * Vf * Hff := by
  have hzD : z * D ≤ y * D := mul_le_mul_of_nonneg_right hzy hD
  have hyD : 0 ≤ y * D := mul_nonneg (hz.trans hzy) hD
  rcases hU with ⟨h1' | h1', h2' | h2'⟩ <;> rcases hV with ⟨h3 | h3, h4 | h4⟩ <;> subst_vars <;>
    first | (left; ring1) | (right; nlinarith [hyD, hzD]) | (exfalso; norm_num at hpin)

theorem card_J {r : ℕ} (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) :
    jc q univ = #((univ.filter (fun i => pinned q (Sum.inr i))).map (⟨Sum.inr, Sum.inr_injective⟩ : Fin r ↪ Bool ⊕ Fin r)) := by
  classical
  rw [card_map]; rfl

theorem probe_bound (r b : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r))
    (hcard : letI : ∀ P : Prop, Decidable P := Classical.propDecidable; (q.1 ∪ q.2).card ≤ b) :
    (Wa r q : ℚ) = 0 ∨ X r (min r (b-1)) * (Wd r q : ℚ) ≤ Wa r q := by
  classical
  have hc : #(q.1 ∪ q.2) ≤ b := by convert hcard
  set k := min r (b-1) with hk
  set j := jc q univ with hj
  have hjr : j ≤ r := by
    rw [hj]; unfold jc; exact (card_filter_le _ _).trans (by simp)
  have hsub : ((univ.filter (fun i => pinned q (Sum.inr i))).map (⟨Sum.inr, Sum.inr_injective⟩ : Fin r ↪ Bool ⊕ Fin r)) ⊆ q.1 ∪ q.2 := by
    intro y hy
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rcases hi with hi | hi <;> simp [hi]
  have hjb : j ≤ #(q.1 ∪ q.2) := by rw [hj, card_J]; exact card_le_card hsub
  have hpin1 : ∀ z : Bool, pinned q (Sum.inl z) → j + 1 ≤ #(q.1 ∪ q.2) := by
    intro z hz
    have : insert (Sum.inl z) ((univ.filter (fun i => pinned q (Sum.inr i))).map (⟨Sum.inr, Sum.inr_injective⟩ : Fin r ↪ Bool ⊕ Fin r))
        ⊆ q.1 ∪ q.2 := by
      rw [insert_subset_iff]; refine ⟨?_, hsub⟩
      rcases hz with h | h <;> simp [h]
    have h2 := card_le_card this
    rw [card_insert_of_notMem (by simp), ← card_J] at h2
    exact h2
  rw [Wa_eq, Wd_eq]
  push_cast
  set D := ∏ i, (hd q i : ℚ) with hD
  set Htt := ∏ i, (hh q i true true : ℚ)
  set Hff := ∏ i, (hh q i false false : ℚ)
  have hD0 : 0 ≤ D := by positivity
  have G : ∀ a : Bool, X r j * D ≤ ∏ i, (hh q i a a : ℚ) := by
    intro a
    have := prod_hh_ge q a univ
    simpa [X] using this
  have Gt := G true
  have Gf := G false
  have b01 : ∀ y t, ((al q y t : ℚ) = 0 ∨ (al q y t : ℚ) = 1) := by
    intro y t
    have := al_le q y t
    interval_cases h : al q y t <;> simp
  have hXk : 0 ≤ X r k := (X_pos _ _).le
  by_cases hu : pinned q (Sum.inl false)
  · have := hpin1 false hu
    apply arith1 _ _ _ _ _ _ _ (X r j) _ ⟨b01 _ _, b01 _ _⟩ ⟨b01 _ _, b01 _ _⟩
      (Or.inl (by exact_mod_cast al_pin q _ hu)) Gt Gf hD0 hXk (X_anti (by omega))
  by_cases hv : pinned q (Sum.inl true)
  · have := hpin1 true hv
    apply arith1 _ _ _ _ _ _ _ (X r j) _ ⟨b01 _ _, b01 _ _⟩ ⟨b01 _ _, b01 _ _⟩
      (Or.inr (by exact_mod_cast al_pin q _ hv)) Gt Gf hD0 hXk (X_anti (by omega))
  right
  simp only [al_free q _ hu, al_free q _ hv]
  push_cast
  by_cases hj0 : j = 0
  · have := X_anti (r := r) (Nat.zero_le k)
    rw [hj0] at Gt Gf
    nlinarith
  · obtain ⟨i0, hi0⟩ : ∃ i0, pinned q (Sum.inr i0) := by
      by_contra hne
      push_neg at hne
      apply hj0; rw [hj]; unfold jc
      rw [card_eq_zero, filter_eq_empty_iff]; intro i _; exact hne i
    set S := univ.erase i0
    have hS : #S = r - 1 := by simp [S]
    have hjS : jc q S = j - 1 := by
      rw [hj]; unfold jc
      rw [filter_erase, card_erase_of_mem (by simpa using hi0)]
    have At := prod_hh_ge q true S
    have Af := prod_hh_ge q false S
    rw [hS, hjS] at At Af
    have et : Htt = (hh q i0 true true : ℚ) * ∏ i ∈ S, (hh q i true true : ℚ) :=
      (mul_prod_erase univ (fun i => (hh q i true true : ℚ)) (mem_univ i0)).symm
    have ef : Hff = (hh q i0 false false : ℚ) * ∏ i ∈ S, (hh q i false false : ℚ) :=
      (mul_prod_erase univ (fun i => (hh q i false false : ℚ)) (mem_univ i0)).symm
    have ed : D = (hd q i0 : ℚ) * ∏ i ∈ S, (hd q i : ℚ) :=
      (mul_prod_erase univ (fun i => (hd q i : ℚ)) (mem_univ i0)).symm
    have hsum : (hh q i0 true true : ℚ) + hh q i0 false false = 5/2 * hd q i0 := by
      rw [hh_tt, hh_ff]; simp [hd]; ring
    have hX' : (5/4 : ℚ) * ((5/4 : ℚ)^(r - 1 - (j - 1)) / 2^(j - 1)) = X r (j - 1) := by
      unfold X
      have : r - (j - 1) = (r - 1 - (j - 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    have hXk' : X r k ≤ X r (j - 1) := X_anti (by omega)
    set Y := (5/4 : ℚ)^(r - 1 - (j - 1)) / 2^(j - 1)
    set D' := ∏ i ∈ S, (hd q i : ℚ)
    have hY : 0 ≤ Y := by positivity
    have hD' : 0 ≤ D' := by positivity
    have h0t : (0:ℚ) ≤ hh q i0 true true := by positivity
    have h0f : (0:ℚ) ≤ hh q i0 false false := by positivity
    have hd0 : (0:ℚ) ≤ hd q i0 := by positivity
    rw [et, ef, ed]
    have k1 := mul_le_mul_of_nonneg_left At h0t
    have k2 := mul_le_mul_of_nonneg_left Af h0f
    have k3 : X r k * (hd q i0 * D') ≤ X r (j-1) * (hd q i0 * D') :=
      mul_le_mul_of_nonneg_right hXk' (mul_nonneg hd0 hD')
    rw [← hX'] at k3
    have hsum' : ((hh q i0 true true : ℚ) + hh q i0 false false) * (Y * D') = 5/2 * hd q i0 * (Y * D') := by
      rw [hsum]
    linarith [k1, k2, k3, hsum']

theorem sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ) [Fintype (Fin (n+1) → α)]
    (F : (Fin (n+1) → α) → M) :
    ∑ s, F s = ∑ x : α, ∑ s : Fin n → α, F (Fin.cons x s) := by
  classical
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => α)).symm _ _ (fun s => by
    simp [Fin.consEquiv])).trans rfl

theorem law_one {α β : Type*} [Fintype α] [Nonempty α] (legal : β → Prop) (P : β → α → ℚ)
    (hP : ∀ q, legal q → ∑ x, P q x = 1) :
    ∀ (n : ℕ) [Fintype (Fin n → α)] (f : Fin n → (Fin n → α) → β),
    (∀ (i : Fin n) (s t : Fin n → α), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) →
    (∀ i s, legal (f i s)) → ∑ s, ∏ i, P (f i s) (s i) = 1 := by
  intro n
  induction n with
  | zero => intro _ f _ _; simp
  | succ n ih =>
    intro _ f hc hl
    classical
    rw [sum_cons]
    have key : ∀ x : α, ∑ s : Fin n → α, ∏ i, P (f i (Fin.cons x s)) ((Fin.cons x s : Fin (n+1) → α) i)
        = P (f 0 (fun _ => x)) x := by
      intro x
      have h0 : ∀ s : Fin n → α, f 0 (Fin.cons x s) = f 0 (fun _ => x) :=
        fun s => hc 0 _ _ (fun j hj => absurd hj (Fin.not_lt_zero j))
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, h0, ← mul_sum]
      rw [ih (fun i s => f i.succ (Fin.cons x s)) ?_ (fun i s => hl _ _), mul_one]
      intro i s t hst
      apply hc
      intro j hj
      refine Fin.cases ?_ (fun j hj => ?_) j hj
      · intro _; rfl
      · simp only [Fin.cons_succ]; exact hst j (by simpa [Fin.succ_lt_succ_iff] using hj)
    simp_rw [key]
    obtain ⟨x0⟩ := ‹Nonempty α›
    · have hq : ∀ x : α, f 0 (fun _ => x) = f 0 (fun _ => x0) :=
        fun x => hc 0 _ _ (fun j hj => absurd hj (Fin.not_lt_zero j))
      simp_rw [hq]
      exact hP _ (hl 0 _)

theorem tv_law {α β : Type*} [Fintype α] [Nonempty α] (legal : β → Prop) (P0 P1 : β → α → ℚ) (δ : ℚ)
    (h0 : ∀ q, legal q → ∑ x, P0 q x = 1) (h1 : ∀ q, legal q → ∑ x, P1 q x = 1)
    (hn0 : ∀ q x, legal q → 0 ≤ P0 q x) (hn1 : ∀ q x, legal q → 0 ≤ P1 q x)
    (hd : ∀ q, legal q → ∑ x, |P0 q x - P1 q x| ≤ δ) :
    ∀ (n : ℕ) [Fintype (Fin n → α)] (f : Fin n → (Fin n → α) → β),
    (∀ (i : Fin n) (s t : Fin n → α), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) →
    (∀ i s, legal (f i s)) →
    ∑ s, |∏ i, P0 (f i s) (s i) - ∏ i, P1 (f i s) (s i)| ≤ n * δ := by
  intro n
  induction n with
  | zero => intro _ f _ _; simp
  | succ n ih =>
    intro _ f hc hl
    classical
    rw [sum_cons]
    obtain ⟨x0⟩ := ‹Nonempty α›
    have hq : ∀ x : α, ∀ s : Fin n → α, f 0 (Fin.cons x s) = f 0 (fun _ => x0) :=
        fun x s => hc 0 _ _ (fun j hj => absurd hj (Fin.not_lt_zero j))
    set q0 := f 0 (fun _ => x0)
    have hcx : ∀ x : α, ∀ (i : Fin n) (s t : Fin n → α), (∀ j : Fin n, j < i → s j = t j) →
        f i.succ (Fin.cons x s) = f i.succ (Fin.cons x t) := by
      intro x i s t hst
      apply hc
      intro j hj
      refine Fin.cases ?_ (fun j hj => ?_) j hj
      · intro _; rfl
      · simp only [Fin.cons_succ]; exact hst j (by simpa [Fin.succ_lt_succ_iff] using hj)
    have step : ∀ x : α, ∑ s : Fin n → α, |∏ i, P0 (f i (Fin.cons x s)) ((Fin.cons x s : Fin (n+1) → α) i)
        - ∏ i, P1 (f i (Fin.cons x s)) ((Fin.cons x s : Fin (n+1) → α) i)|
        ≤ |P0 q0 x - P1 q0 x| + P1 q0 x * (n * δ) := by
      intro x
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hq]
      have e1 := law_one legal P0 h0 n (fun i s => f i.succ (Fin.cons x s)) (hcx x) (fun i s => hl _ _)
      have e2 := ih (fun i s => f i.succ (Fin.cons x s)) (hcx x) (fun i s => hl _ _)
      calc _ ≤ ∑ s : Fin n → α, (|P0 q0 x - P1 q0 x| * ∏ i : Fin n, P0 (f i.succ (Fin.cons x s)) (s i)
              + P1 q0 x * |∏ i : Fin n, P0 (f i.succ (Fin.cons x s)) (s i)
                  - ∏ i : Fin n, P1 (f i.succ (Fin.cons x s)) (s i)|) := by
            apply sum_le_sum; intro s _
            have hp : 0 ≤ ∏ i : Fin n, P0 (f i.succ (Fin.cons x s)) (s i) := by
              exact prod_nonneg (fun i _ => hn0 _ _ (hl _ _))
            have hb := hn1 q0 x (hl 0 (fun _ => x0))
            set A := ∏ i : Fin n, P0 (f i.succ (Fin.cons x s)) (s i)
            set B := ∏ i : Fin n, P1 (f i.succ (Fin.cons x s)) (s i)
            calc |P0 q0 x * A - P1 q0 x * B| = |(P0 q0 x - P1 q0 x) * A + P1 q0 x * (A - B)| := by ring_nf
              _ ≤ |(P0 q0 x - P1 q0 x) * A| + |P1 q0 x * (A - B)| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hb]
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, e1, mul_one]
        _ ≤ _ := by gcongr; exact hn1 q0 x (hl 0 _)
    calc _ ≤ ∑ x : α, (|P0 q0 x - P1 q0 x| + P1 q0 x * (n * δ)) := sum_le_sum (fun x _ => step x)
      _ = _ := by rw [sum_add_distrib, ← sum_mul, h1 q0 (hl 0 _), one_mul]
      _ ≤ _ := by have := hd q0 (hl 0 _); push_cast; linarith

theorem moments {α : Type*} [Fintype α] (w g : α → ℚ) (hw1 : ∑ x, w x = 1)
    (hg : ∑ x, w x * g x = 0) :
    ∀ (n : ℕ) [Fintype (Fin n → α)],
    ∑ s : Fin n → α, ∏ i, w (s i) = 1 ∧
    ∑ s : Fin n → α, (∏ i, w (s i)) * (∑ i, g (s i)) = 0 ∧
    ∑ s : Fin n → α, (∏ i, w (s i)) * (∑ i, g (s i))^2 = n * ∑ x, w x * g x ^ 2 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro _
    classical
    obtain ⟨m0, m1, m2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_cons]; simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_sum, m0, mul_one, hw1]
    · rw [sum_cons]
      simp_rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add, sum_add_distrib]
      have : ∀ x : α, ∑ s : Fin n → α, w x * (∏ i, w (s i)) * g x = w x * g x := by
        intro x; rw [← sum_mul, ← mul_sum, m0]; ring
      simp_rw [this, hg, mul_assoc, ← mul_sum, m1]; simp
    · rw [sum_cons]
      simp_rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : ∀ x : α, ∑ s : Fin n → α, w x * (∏ i, w (s i)) * (g x + ∑ i, g (s i)) ^ 2
          = w x * g x ^ 2 + 2 * (w x * g x) * 0 + w x * (n * ∑ x, w x * g x ^ 2) := by
        intro x
        calc ∑ s : Fin n → α, w x * (∏ i, w (s i)) * (g x + ∑ i, g (s i)) ^ 2
            = ∑ s : Fin n → α, (w x * g x ^ 2 * (∏ i, w (s i)) + 2 * (w x * g x) * ((∏ i, w (s i)) * ∑ i, g (s i))
                + w x * ((∏ i, w (s i)) * (∑ i, g (s i)) ^ 2)) := sum_congr rfl (fun s _ => by ring)
          _ = w x * g x ^ 2 * (∑ s : Fin n → α, ∏ i, w (s i))
                + 2 * (w x * g x) * (∑ s : Fin n → α, (∏ i, w (s i)) * ∑ i, g (s i))
                + w x * (∑ s : Fin n → α, (∏ i, w (s i)) * (∑ i, g (s i)) ^ 2) := by
              rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
          _ = _ := by rw [m0, m1, m2]; ring
      simp_rw [this, sum_add_distrib, ← sum_mul]; rw [hw1]; push_cast; ring

theorem cheb {α : Type*} [Fintype α] (w : α → ℚ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (D : α → Prop) {dD : DecidablePred D} (n : ℕ) [Fintype (Fin n → α)] (t : ℚ) (ht : 0 < t)
    (S : Finset (Fin n → α))
    (hS : ∀ s ∈ S, t ≤ |(#(univ.filter (fun i => D (s i))) : ℚ) - n * ∑ x, (if D x then w x else 0)|) :
    ∑ s ∈ S, ∏ i, w (s i) ≤ n * ((∑ x, (if D x then w x else 0)) * (1 - ∑ x, (if D x then w x else 0))) / t^2 := by
  set p := ∑ x, (if D x then w x else 0)
  set g : α → ℚ := fun x => (if D x then 1 else 0) - p
  have hg : ∑ x, w x * g x = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hw1]; simp [p]
  have hg2 : ∑ x, w x * g x ^ 2 = p * (1 - p) := by
    have : ∀ x, w x * g x ^ 2 = (if D x then w x else 0) * (1 - 2 * p) + p^2 * w x := by
      intro x; simp only [g]; split_ifs <;> ring
    simp_rw [this, sum_add_distrib, ← sum_mul, ← mul_sum, hw1]; ring
  obtain ⟨-, -, m2⟩ := moments w g hw1 hg n
  have hG : ∀ s : Fin n → α, (#(univ.filter (fun i => D (s i))) : ℚ) - n * p = ∑ i, g (s i) := by
    intro s; simp only [g, sum_sub_distrib, card_filter]; push_cast; simp
  have hL : ∀ s : Fin n → α, 0 ≤ ∏ i, w (s i) := fun s => prod_nonneg (fun i _ => hw0 _)
  rw [le_div_iff₀ (by positivity), ← hg2, ← m2, sum_mul]
  calc ∑ s ∈ S, (∏ i, w (s i)) * t^2 ≤ ∑ s ∈ S, (∏ i, w (s i)) * (∑ i, g (s i))^2 := by
        apply sum_le_sum; intro s hs
        apply mul_le_mul_of_nonneg_left _ (hL s)
        have := hS s hs; rw [hG] at this
        rw [← sq_abs (∑ i, g (s i))]; exact pow_le_pow_left₀ ht.le this 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => mul_nonneg (hL s) (sq_nonneg _))

theorem wt0_pos (r : ℕ) (q : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r)) (X : Finset (Bool ⊕ Fin r))
    (h1 : q.1 ⊆ X) (h2 : Disjoint q.2 X) : 0 < wt0 r q X := by
  unfold wt0
  rw [if_pos ⟨h1, h2⟩]
  exact prod_pos (fun i _ => by split_ifs <;> norm_num)

theorem tv_formula {α : Type*} [Fintype α] (M g : α → ℚ)
    (hM : ∀ x, 0 ≤ M x) (hg : ∀ x, g x = 1 ∨ g x = 2) (Wa Wd : ℚ) (ha : Wa = ∑ x, (g x - 1) * M x)
    (hd : Wd = ∑ x, (2 - g x) * M x) (hpos : 0 < Wa + Wd) :
    ∑ x, |M x / (Wa + Wd) - g x * M x / (2 * Wa + Wd)|
      = 2 * Wa * Wd / ((Wa + Wd) * (2 * Wa + Wd)) := by
  have hWa : 0 ≤ Wa := by
    rw [ha]; exact sum_nonneg (fun x _ => by rcases hg x with h | h <;> rw [h] <;> linarith [hM x])
  have hWd : 0 ≤ Wd := by
    rw [hd]; exact sum_nonneg (fun x _ => by rcases hg x with h | h <;> rw [h] <;> linarith [hM x])
  have h2 : 0 < 2 * Wa + Wd := by linarith
  have hne1 : Wa + Wd ≠ 0 := hpos.ne'
  have hne2 : 2 * Wa + Wd ≠ 0 := h2.ne'
  have term : ∀ x, |M x / (Wa + Wd) - g x * M x / (2 * Wa + Wd)|
      = ((g x - 1) * M x * Wd + (2 - g x) * M x * Wa) / ((Wa + Wd) * (2 * Wa + Wd)) := by
    intro x
    rcases hg x with h | h <;> rw [h]
    · rw [div_sub_div _ _ hne1 hne2, show M x * (2 * Wa + Wd) - (Wa + Wd) * (1 * M x) = M x * Wa by ring]
      rw [abs_of_nonneg (by have := hM x; positivity)]
      congr 1; ring
    · rw [div_sub_div _ _ hne1 hne2, show M x * (2 * Wa + Wd) - (Wa + Wd) * (2 * M x) = -(M x * Wd) by ring,
        neg_div, abs_neg, abs_of_nonneg (by have := hM x; positivity)]
      congr 1; ring
  simp_rw [term]
  rw [← sum_div, sum_add_distrib, ← sum_mul, ← sum_mul, ← ha, ← hd]
  congr 1; ring

theorem arith_B (R n : ℚ) (hR : 1 ≤ R) (hn : 144 * R ≤ n) :
    1/(2*R+1) < 1/(R+1) ∧
    16 * (1/(R+1) * (1 - 1/(R+1))) ≤ n * (1/(R+1) - 1/(2*R+1))^2 ∧
    16 * (1/(2*R+1) * (1 - 1/(2*R+1))) ≤ n * (1/(R+1) - 1/(2*R+1))^2 := by
  have hR0 : 0 < R := by linarith
  have h1 : 1/(R+1) - 1/(2*R+1) = R/((R+1)*(2*R+1)) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · apply one_div_lt_one_div_of_lt (by positivity); linarith
  · rw [h1, show 16 * (1/(R+1) * (1 - 1/(R+1))) = 16 * R * (2*R+1)^2 / ((R+1)^2 * (2*R+1)^2) by
      field_simp; ring]
    rw [div_pow, mul_div_assoc', mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℚ) ≤ R^2)]
  · rw [h1, show 16 * (1/(2*R+1) * (1 - 1/(2*R+1))) = 32 * R * (R+1)^2 / ((R+1)^2 * (2*R+1)^2) by
      field_simp; ring]
    rw [div_pow, mul_div_assoc', mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℚ) ≤ R^2)]

theorem test_exists {α : Type*} [Fintype α] (w0 w1 ind : α → ℚ) (h00 : ∀ x, 0 ≤ w0 x) (h01 : ∑ x, w0 x = 1)
    (h10 : ∀ x, 0 ≤ w1 x) (h11 : ∑ x, w1 x = 1) (hind : ∀ x, ind x = 0 ∨ ind x = 1)
    (n : ℕ) {fT : Fintype (Fin n → α)} (cnt : (Fin n → α) → ℕ) (hcnt : ∀ s, (cnt s : ℚ) = ∑ i, ind (s i))
    (p0 p1 : ℚ) (hp0 : p0 = ∑ x, ind x * w0 x) (hp1 : p1 = ∑ x, ind x * w1 x)
    (hlt : p1 < p0) (hn : 0 < n)
    (hv0 : 16 * (p0 * (1 - p0)) ≤ n * (p0 - p1)^2) (hv1 : 16 * (p1 * (1 - p1)) ≤ n * (p0 - p1)^2)
    {d1 : ∀ c : ℕ, DecidablePred (fun s : Fin n → α => c ≤ cnt s)}
    {d2 : ∀ c : ℕ, DecidablePred (fun s : Fin n → α => ¬ (c ≤ cnt s))} :
    ∃ c : ℕ, 3/4 ≤ (@Finset.filter _ (fun s => c ≤ cnt s) (d1 c) Finset.univ).sum
          (fun s => ∏ i, w0 (s i)) ∧
      3/4 ≤ (@Finset.filter _ (fun s => ¬ (c ≤ cnt s)) (d2 c) Finset.univ).sum
          (fun s => ∏ i, w1 (s i)) := by
  classical
  set D : α → Prop := fun x => ind x = 1
  have hcnt' : ∀ s : Fin n → α, (cnt s : ℚ) = #(univ.filter (fun i => D (s i))) := by
    intro s; rw [hcnt, card_filter]; push_cast
    apply sum_congr rfl; intro i _
    rcases hind (s i) with h | h <;> simp [D, h]
  have hpD : ∀ w : α → ℚ, ∑ x, ind x * w x = ∑ x, (if D x then w x else 0) := by
    intro w; apply sum_congr rfl; intro x _
    rcases hind x with h | h <;> simp [D, h]
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hd0 : 0 < p0 - p1 := by linarith
  have ht : (0:ℚ) < n * (p0 - p1) / 2 := by positivity
  have hmul := mul_lt_mul_of_pos_left hlt hn'
  set c := ⌈(n:ℚ) * (p0 + p1) / 2⌉₊ with hc
  refine ⟨c, ?_, ?_⟩
  · have m0 := (moments w0 (fun _ => 0) h01 (by simp) n).1
    have hsplit := @sum_filter_add_sum_filter_not _ _ _ (univ : Finset (Fin n → α))
      (fun s => c ≤ cnt s) (d1 c) (d2 c) (fun s => ∏ i, w0 (s i))
    rw [m0] at hsplit
    have hb := cheb w0 h00 h01 D n (n * (p0 - p1) / 2) ht
      (@Finset.filter _ (fun s => ¬ (c ≤ cnt s)) (d2 c) Finset.univ) (by
        intro s hs
        rw [mem_filter] at hs
        have h1 := hs.2
        push_neg at h1
        rw [hc, Nat.lt_ceil] at h1
        rw [← hpD, ← hp0, ← hcnt']
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith)
    rw [← hpD, ← hp0] at hb
    have : (n:ℚ) * (p0 * (1 - p0)) / (n * (p0 - p1) / 2) ^ 2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have m0 := (moments w1 (fun _ => 0) h11 (by simp) n).1
    have hsplit := @sum_filter_add_sum_filter_not _ _ _ (univ : Finset (Fin n → α))
      (fun s => c ≤ cnt s) (d1 c) (d2 c) (fun s => ∏ i, w1 (s i))
    rw [m0] at hsplit
    have hb := cheb w1 h10 h11 D n (n * (p0 - p1) / 2) ht
      (@Finset.filter _ (fun s => c ≤ cnt s) (d1 c) Finset.univ) (by
        intro s hs
        rw [mem_filter] at hs
        have h1 : (n:ℚ) * (p0 + p1) / 2 ≤ c := Nat.le_ceil _
        have h2 : (c:ℚ) ≤ (cnt s : ℚ) := by exact_mod_cast hs.2
        rw [← hpD, ← hp1, ← hcnt']
        rw [abs_of_nonneg (by linarith)]
        linarith)
    rw [← hpD, ← hp1] at hb
    have : (n:ℚ) * (p1 * (1 - p1)) / (n * (p0 - p1) / 2) ^ 2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem prod_ite_J {r : ℕ} (J : Finset (Fin r)) (a b : ℚ) :
    ∏ i, (if i ∈ J then a else b) = a^(#J) * b^(r - #J) := by
  rw [prod_ite, prod_const, prod_const]
  have h1 : univ.filter (fun i => i ∈ J) = J := by ext; simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun i => i ∈ J)
  rw [h1] at h2 ⊢
  simp only [card_univ, Fintype.card_fin] at h2
  congr 2; omega

def qJ (r : ℕ) (J : Finset (Fin r)) : Finset (Bool ⊕ Fin r) × Finset (Bool ⊕ Fin r) :=
  ({Sum.inl false}, J.map (⟨Sum.inr, Sum.inr_injective⟩ : Fin r ↪ Bool ⊕ Fin r))

theorem legal_aux (r b : ℕ) (q1 q2 : Finset (Bool ⊕ Fin r)) (h : #q1 + #q2 ≤ b) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable; #(q1 ∪ q2) ≤ b := by
  convert (card_union_le q1 q2).trans h

theorem qJ_legal (r b : ℕ) (J : Finset (Fin r)) (h : 1 + #J ≤ b) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Disjoint (qJ r J).1 (qJ r J).2 ∧ #((qJ r J).1 ∪ (qJ r J).2) ≤ b := by
  refine ⟨?_, legal_aux r b _ _ (by simpa [qJ] using h)⟩
  rw [Finset.disjoint_left]; intro y hy; simp [qJ] at hy; subst hy; simp [qJ]

theorem q0_legal (r b : ℕ) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Disjoint (∅ : Finset (Bool ⊕ Fin r)) ∅ ∧ #((∅ : Finset (Bool ⊕ Fin r)) ∪ ∅) ≤ b :=
  ⟨disjoint_empty_left _, legal_aux r b _ _ (by simp)⟩

theorem qJ_W (r : ℕ) (J : Finset (Fin r)) :
    (Wa r (qJ r J) : ℚ) = X r #J * Wd r (qJ r J) ∧ 0 < (Wd r (qJ r J) : ℚ) := by
  have hut : al (qJ r J) (Sum.inl false) true = 1 := by simp [qJ, al, ok]
  have huf : al (qJ r J) (Sum.inl false) false = 0 := by simp [qJ, al, ok]
  have hvt : ∀ t, al (qJ r J) (Sum.inl true) t = 1 := by intro t; simp [qJ, al, ok]
  have hhw : ∀ i, (hh (qJ r J) i true true : ℚ) = if i ∈ J then 1 else 5 := by
    intro i; by_cases hi : i ∈ J <;> simp [hh_tt, qJ, al, ok, hi]
  have hdw : ∀ i, (hd (qJ r J) i : ℚ) = if i ∈ J then 2 else 4 := by
    intro i; by_cases hi : i ∈ J <;> simp [hd, qJ, al, ok, hi] <;> norm_num
  constructor
  · rw [Wa_eq, Wd_eq]
    push_cast
    rw [hut, huf, hvt, hvt]
    simp_rw [hhw, hdw]
    rw [prod_ite_J, prod_ite_J]
    unfold X
    rw [div_pow]
    field_simp
    push_cast; ring
  · rw [Wd_eq]; push_cast
    rw [hut, huf, hvt, hvt]
    simp_rw [hdw]
    rw [prod_ite_J]; positivity

theorem q0_W (r : ℕ) :
    (Wa r ((∅ : Finset (Bool ⊕ Fin r)), (∅ : Finset (Bool ⊕ Fin r))) : ℚ)
      = X r 0 * Wd r ((∅ : Finset (Bool ⊕ Fin r)), (∅ : Finset (Bool ⊕ Fin r))) ∧
      0 < (Wd r ((∅ : Finset (Bool ⊕ Fin r)), (∅ : Finset (Bool ⊕ Fin r))) : ℚ) := by
  have hal : ∀ y t, al ((∅ : Finset (Bool ⊕ Fin r)), (∅ : Finset (Bool ⊕ Fin r))) y t = 1 := by
    intro y t; simp [al, ok]
  constructor
  · rw [Wa_eq, Wd_eq]
    simp only [hh_tt, hh_ff, hd, hal]
    push_cast
    simp only [prod_const, card_univ, Fintype.card_fin, X, Nat.sub_zero, pow_zero, div_one]
    rw [div_pow]
    field_simp
    ring
  · rw [Wd_eq]; simp only [hd, hal]; push_cast
    positivity

theorem mainT : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r b : Nat),
let V := Sum Bool (Fin r)
let Mask := Finset V
let Probe := Mask × Mask
let u : V := Sum.inl false
let v : V := Sum.inl true
let pair : V → V → Mask → Nat := fun a c X => if (a ∈ X ↔ c ∈ X) then 2 else 1
let mass : Bool → Mask → Nat := fun on X =>
  (if on = true then pair u v X else 1) * (Finset.univ : Finset (Fin r)).prod
    (fun i => pair u (Sum.inr i) X * pair v (Sum.inr i) X)
let wt : Bool → Probe → Mask → Nat := fun on q X =>
  if q.1 ⊆ X ∧ Disjoint q.2 X then mass on X else 0
let P : Bool → Probe → Mask → ℚ := fun on q X =>
  (wt on q X : ℚ) / ((Finset.univ.sum (wt on q) : Nat) : ℚ)
let legal := fun q : Probe => Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ b
let k := min r (b-1)
let x := fun j : Nat => ((5 : ℚ)/4)^(r-j) / 2^j
let scale := max 1 (x k)
∀ n : Nat,
let Trace := Fin n → Mask
let Policy := Fin n → Trace → Probe
let causal := fun f : Policy => ∀ (i : Fin n) (s t : Trace),
  (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
let law : Bool → Policy → Trace → ℚ := fun on f s =>
  (Finset.univ : Finset (Fin n)).prod (fun i => P on (f i s) (s i))
(∀ f : Policy, causal f → (∀ i s, legal (f i s)) →
  let tv := ((Finset.univ : Finset Trace).sum (fun s => abs (law false f s - law true f s))) / 2
  2 * scale * tv ≤ (n : ℚ)) ∧
(648 * scale ≤ (n : ℚ) → ∃ q : Probe, legal q ∧ ∃ c : Nat,
  let saysAbsent := fun s : Trace =>
    c ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => ¬(u ∈ s i ↔ v ∈ s i))).card
  3/4 ≤ ((Finset.univ : Finset Trace).filter saysAbsent).sum (law false (fun _ _ => q)) ∧
  3/4 ≤ ((Finset.univ : Finset Trace).filter (fun s => ¬saysAbsent s)).sum
    (law true (fun _ _ => q))) := by
  intro r b V Mask Probe u v pair mass wt P legal k x scale n
  have hpair : ∀ X : Mask, ((u ∈ X ↔ v ∈ X) → pair u v X = 2) ∧ (¬(u ∈ X ↔ v ∈ X) → pair u v X = 1) := by
    intro X; constructor <;> intro h <;> simp only [pair] <;> simp [h]
  have hg : ∀ X : Mask, (pair u v X : ℚ) = 1 ∨ (pair u v X : ℚ) = 2 := by
    intro X; by_cases h : (u ∈ X ↔ v ∈ X)
    · right; rw [(hpair X).1 h]; norm_num
    · left; rw [(hpair X).2 h]; norm_num
  have hwt0 : ∀ q X, wt false q X = wt0 r q X := by
    intro q X
    simp only [wt, mass, pair, wt0, u, v]
    by_cases hC : q.1 ⊆ X ∧ Disjoint q.2 X <;> simp [hC]
  have hwt1 : ∀ q X, wt true q X = pair u v X * wt0 r q X := by
    intro q X
    simp only [wt, mass, wt0]
    by_cases hC : q.1 ⊆ X ∧ Disjoint q.2 X
    · simp only [hC, and_self, if_true]
      simp [pair, u, v]
    · simp [hC]
  have hWa : ∀ q : Probe, (Wa r q : ℚ) = ∑ X, ((pair u v X : ℚ) - 1) * wt0 r q X := by
    intro q
    unfold Wa
    push_cast
    apply sum_congr rfl; intro X _
    by_cases h : (u ∈ X ↔ v ∈ X)
    · have h' : (Sum.inl false ∈ X ↔ Sum.inl true ∈ X) := h
      rw [(hpair X).1 h, if_pos h']; norm_num
    · have h' : ¬ (Sum.inl false ∈ X ↔ Sum.inl true ∈ X) := h
      rw [(hpair X).2 h, if_neg h']; norm_num
  have hWd : ∀ q : Probe, (Wd r q : ℚ) = ∑ X, (2 - (pair u v X : ℚ)) * wt0 r q X := by
    intro q
    unfold Wd
    push_cast
    apply sum_congr rfl; intro X _
    by_cases h : (u ∈ X ↔ v ∈ X)
    · have h' : (Sum.inl false ∈ X ↔ Sum.inl true ∈ X) := h
      rw [(hpair X).1 h, if_neg (not_not_intro h')]; norm_num
    · have h' : ¬ (Sum.inl false ∈ X ↔ Sum.inl true ∈ X) := h
      rw [(hpair X).2 h, if_pos h']; norm_num
  have hA : ∀ q : Probe, (∑ X, (wt0 r q X : ℚ)) = Wa r q + Wd r q := by
    intro q; rw [hWa, hWd, ← sum_add_distrib]; apply sum_congr rfl; intro X _; ring
  have hB : ∀ q : Probe, (∑ X, (pair u v X : ℚ) * wt0 r q X) = 2 * Wa r q + Wd r q := by
    intro q; rw [hWa, hWd, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro X _; ring
  have hpos : ∀ q, legal q → 0 < (Wa r q : ℚ) + Wd r q := by
    intro q hq
    rw [← hA]
    have h1 := wt0_pos r q q.1 subset_rfl hq.1.symm
    have h2 : (wt0 r q q.1 : ℚ) ≤ ∑ X, (wt0 r q X : ℚ) :=
      single_le_sum (f := fun X => (wt0 r q X : ℚ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ q.1)
    have h3 : (0:ℚ) < wt0 r q q.1 := by exact_mod_cast h1
    linarith
  have hP0 : ∀ q X, P false q X = (wt0 r q X : ℚ) / (Wa r q + Wd r q) := by
    intro q X
    have hsum : (∑ Y, wt false q Y) = ∑ Y, wt0 r q Y := sum_congr rfl (fun Y _ => hwt0 q Y)
    show (wt false q X : ℚ) / ((∑ Y, wt false q Y : ℕ) : ℚ) = _
    rw [hsum, hwt0, Nat.cast_sum, hA]
  have hP1 : ∀ q X, P true q X = (pair u v X : ℚ) * (wt0 r q X : ℚ) / (2 * Wa r q + Wd r q) := by
    intro q X
    have hsum : (∑ Y, wt true q Y) = ∑ Y, pair u v Y * wt0 r q Y := sum_congr rfl (fun Y _ => hwt1 q Y)
    show (wt true q X : ℚ) / ((∑ Y, wt true q Y : ℕ) : ℚ) = _
    rw [hsum, hwt1, Nat.cast_sum]; push_cast; rw [hB]
  have hWa0 : ∀ q, (0:ℚ) ≤ Wa r q := fun q => Nat.cast_nonneg _
  have hWd0 : ∀ q, (0:ℚ) ≤ Wd r q := fun q => Nat.cast_nonneg _
  have h0 : ∀ q, legal q → ∑ X, P false q X = 1 := by
    intro q hq; simp_rw [hP0]; rw [← sum_div, hA, div_self (hpos q hq).ne']
  have h1 : ∀ q, legal q → ∑ X, P true q X = 1 := by
    intro q hq; simp_rw [hP1]; rw [← sum_div, hB, div_self (by linarith [hpos q hq, hWa0 q])]
  have hn0 : ∀ q X, legal q → 0 ≤ P false q X := by
    intro q X hq; rw [hP0]; positivity
  have hn1 : ∀ q X, legal q → 0 ≤ P true q X := by
    intro q X hq; rw [hP1]
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    linarith [hWa0 q, hWd0 q]
  have hsc1 : 1 ≤ scale := le_max_left _ _
  have hxs : x k ≤ scale := le_max_right _ _
  have hxk : x k = X r (min r (b-1)) := rfl
  refine ⟨?_, ?_⟩
  · intro f hc hl
    have hd : ∀ q, legal q → ∑ X, |P false q X - P true q X| ≤ 1/scale := by
      intro q hq
      simp_rw [hP0, hP1]
      rw [tv_formula (fun X => (wt0 r q X : ℚ)) (fun X => (pair u v X : ℚ)) (fun X => Nat.cast_nonneg _)
        hg (Wa r q) (Wd r q) (hWa q) (hWd q) (hpos q hq)]
      have hp := hpos q hq
      have hs0 : 0 < scale := by linarith
      rw [div_le_div_iff₀ (mul_pos hp (by linarith [hWa0 q])) hs0]
      have hpb := probe_bound r b q hq.2
      rw [← hxk] at hpb
      have hA0 := hWa0 q
      have hB0 := hWd0 q
      set A := (Wa r q : ℚ)
      set B := (Wd r q : ℚ)
      rcases le_total (x k) 1 with h | h
      · rw [show scale = 1 from max_eq_left h]; nlinarith [mul_nonneg hA0 hB0]
      · rw [show scale = x k from max_eq_right h]
        rcases hpb with h0 | h0
        · rw [h0]; simp; positivity
        · nlinarith [mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℚ) ≤ 2 * A), mul_nonneg hA0 hB0]
    have key := tv_law legal (P false) (P true) (1/scale) h0 h1 hn0 hn1 hd n f hc hl
    intro tv
    have hs0 : 0 < scale := by linarith
    have key' : tv ≤ n * (1/scale) / 2 := by
      simp only [tv]
      convert div_le_div_of_nonneg_right key (by norm_num : (0:ℚ) ≤ 2)
    calc 2 * scale * tv ≤ 2 * scale * (n * (1/scale) / 2) := mul_le_mul_of_nonneg_left key' (by positivity)
      _ = n := by field_simp
  · intro h648
    have hX0 : 1 ≤ X r 0 := by unfold X; simp; exact one_le_pow₀ (by norm_num)
    set j := Nat.findGreatest (fun j => 1 ≤ X r j) k with hjdef
    have hj1 : 1 ≤ X r j := Nat.findGreatest_spec (P := fun j => 1 ≤ X r j) (Nat.zero_le k) hX0
    have hjk : j ≤ k := Nat.findGreatest_le k
    have hkr : k ≤ r := min_le_left _ _
    have h144 : 144 * X r j ≤ n := by
      by_cases hjk' : j = k
      · rw [hjk']; have : X r k = x k := rfl; linarith
      · have hlt : j < k := lt_of_le_of_ne hjk hjk'
        have hnot := Nat.findGreatest_is_greatest (P := fun j => 1 ≤ X r j) (Nat.lt_succ_self j)
          (by omega : j+1 ≤ k)
        simp only [not_le] at hnot
        have hst := X_step (r := r) (j := j) (by omega)
        linarith
    have hn : 0 < n := by
      have : (0:ℚ) < n := by linarith
      exact_mod_cast this
    obtain ⟨q, hq, hWaq, hWdpos⟩ : ∃ q : Probe, legal q ∧ (Wa r q : ℚ) = X r j * Wd r q ∧ 0 < (Wd r q : ℚ) := by
      by_cases hb : b = 0
      · have hj0 : j = 0 := by
          have : k = 0 := by simp [k, hb]
          omega
        rw [hj0]
        exact ⟨((∅ : Finset (Bool ⊕ Fin r)), (∅ : Finset (Bool ⊕ Fin r))), q0_legal r b, q0_W r⟩
      · have hjr : j ≤ r := le_trans hjk hkr
        have hjb : j ≤ b - 1 := le_trans hjk (min_le_right _ _)
        obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin r))) (n := j) (by simp; omega)
        refine ⟨qJ r J, qJ_legal r b J (by omega), ?_⟩
        rw [← hJ]; exact qJ_W r J

    have hp := hpos q hq
    set R := X r j
    have hAB := arith_B R n hj1 h144
    have hWdq := hWdpos
    have e0 : (Wd r q : ℚ) / (Wa r q + Wd r q) = 1/(R+1) := by
      rw [hWaq]; field_simp
    have e1 : (Wd r q : ℚ) / (2 * Wa r q + Wd r q) = 1/(2*R+1) := by
      rw [hWaq]; field_simp
    refine ⟨q, hq, ?_⟩
    refine test_exists (P false q) (P true q) (fun X => 2 - (pair u v X : ℚ))
      (fun X => hn0 q X hq) (h0 q hq) (fun X => hn1 q X hq) (h1 q hq) ?_ n _ ?_
      (1/(R+1)) (1/(2*R+1)) ?_ ?_ hAB.1 hn hAB.2.1 hAB.2.2
    · intro X; rcases hg X with h | h <;> rw [h] <;> norm_num
    · intro s
      rw [card_filter]; push_cast
      apply sum_congr rfl; intro i _
      by_cases h : (u ∈ s i ↔ v ∈ s i)
      · rw [if_neg (not_not_intro h), (hpair (s i)).1 h]; norm_num
      · rw [if_pos h, (hpair (s i)).2 h]; norm_num
    · rw [← e0]; simp_rw [hP0]
      simp_rw [mul_div_assoc']
      rw [← sum_div, ← hWd q]
    · rw [← e1]; simp_rw [hP1]
      rw [show (Wd r q : ℚ) / (2 * Wa r q + Wd r q)
          = (∑ X, (2 - (pair u v X : ℚ)) * wt0 r q X) / (2 * Wa r q + Wd r q) by rw [← hWd q], sum_div]
      apply sum_congr rfl; intro X _
      rcases hg X with h | h <;> rw [h] <;> ring

end PEqualNP.Outside.L_lib_1897

theorem PEqualNP.Outside.L_lib_1897 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r b : Nat),
let V := Sum Bool (Fin r)
let Mask := Finset V
let Probe := Mask × Mask
let u : V := Sum.inl false
let v : V := Sum.inl true
let pair : V → V → Mask → Nat := fun a c X => if (a ∈ X ↔ c ∈ X) then 2 else 1
let mass : Bool → Mask → Nat := fun on X =>
  (if on = true then pair u v X else 1) * (Finset.univ : Finset (Fin r)).prod
    (fun i => pair u (Sum.inr i) X * pair v (Sum.inr i) X)
let wt : Bool → Probe → Mask → Nat := fun on q X =>
  if q.1 ⊆ X ∧ Disjoint q.2 X then mass on X else 0
let P : Bool → Probe → Mask → ℚ := fun on q X =>
  (wt on q X : ℚ) / ((Finset.univ.sum (wt on q) : Nat) : ℚ)
let legal := fun q : Probe => Disjoint q.1 q.2 ∧ (q.1 ∪ q.2).card ≤ b
let k := min r (b-1)
let x := fun j : Nat => ((5 : ℚ)/4)^(r-j) / 2^j
let scale := max 1 (x k)
∀ n : Nat,
let Trace := Fin n → Mask
let Policy := Fin n → Trace → Probe
let causal := fun f : Policy => ∀ (i : Fin n) (s t : Trace),
  (∀ j : Fin n, j < i → s j = t j) → f i s = f i t
let law : Bool → Policy → Trace → ℚ := fun on f s =>
  (Finset.univ : Finset (Fin n)).prod (fun i => P on (f i s) (s i))
(∀ f : Policy, causal f → (∀ i s, legal (f i s)) →
  let tv := ((Finset.univ : Finset Trace).sum (fun s => abs (law false f s - law true f s))) / 2
  2 * scale * tv ≤ (n : ℚ)) ∧
(648 * scale ≤ (n : ℚ) → ∃ q : Probe, legal q ∧ ∃ c : Nat,
  let saysAbsent := fun s : Trace =>
    c ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => ¬(u ∈ s i ↔ v ∈ s i))).card
  3/4 ≤ ((Finset.univ : Finset Trace).filter saysAbsent).sum (law false (fun _ _ => q)) ∧
  3/4 ≤ ((Finset.univ : Finset Trace).filter (fun s => ¬saysAbsent s)).sum
    (law true (fun _ _ => q))) :=
  PEqualNP.Outside.L_lib_1897.mainT

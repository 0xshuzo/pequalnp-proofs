import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26700

private def N : List (List ℕ) := [[1, 4, 7], [3, 5], [0, 4], [2, 7], [5, 6], [6, 7], [0, 3], [2, 3, 4, 5, 6]]

private def bit (m j : ℕ) : Bool := (m / 2 ^ j) % 2 == 1

private def toMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => toMask f k + if f k then 2 ^ k else 0

private lemma toMask_lt (f : ℕ → Bool) (k : ℕ) : toMask f k < 2 ^ k := by
  induction k with
  | zero => simp [toMask]
  | succ k ih =>
      simp only [toMask, Nat.pow_succ]
      split_ifs <;> omega

private lemma bit_toMask (f : ℕ → Bool) (k j : ℕ) (hj : j < k) :
    bit (toMask f k) j = f j := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [toMask, bit]
      by_cases hjk : j < k
      · have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
        have heven : 2 ∣ 2 ^ (k - j) := by
          have hd : k - j = (k - j - 1) + 1 := by omega
          rw [hd, Nat.pow_succ]; exact dvd_mul_left 2 _
        split_ifs with hfk
        · rw [hpow, Nat.add_mul_div_left _ _ hpos]
          rcases heven with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left]
          exact ih hjk
        · rw [Nat.add_zero]; exact ih hjk
      · have hjeq : j = k := by omega
        subst hjeq
        have hlt := toMask_lt f j
        have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
        split_ifs with hfk
        · rw [hfk, show toMask f j + 2 ^ j = toMask f j + 2 ^ j * 1 by omega,
              Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt]
          rfl
        · rw [Nat.add_zero, Nat.div_eq_of_lt hlt]
          cases hfv : f j
          · rfl
          · exact absurd hfv hfk

private def isClosed (m : ℕ) : Bool :=
  (List.range N.length).all fun v =>
    !(bit m v) || (N.getD v []).any (fun u => bit m u)

private def pruneStep (m : ℕ) : ℕ :=
  toMask (fun v => bit m v && (N.getD v []).any (fun u => bit m u)) N.length

private def iterPrune : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => iterPrune k (pruneStep m)

private def compMask (m : ℕ) : ℕ :=
  toMask (fun v => !(bit m v)) N.length

private def checkOne (p0 q0 m : ℕ) : Bool :=
  if bit m p0 && !(bit m q0) && isClosed m then
    !(bit (iterPrune N.length (compMask m)) q0)
  else true

private def checkRange (p0 q0 : ℕ) : ℕ → ℕ → Bool
  | 0, m => checkOne p0 q0 m
  | d + 1, lo => checkRange p0 q0 d lo && checkRange p0 q0 d (lo + 2 ^ d)

private lemma checkRange_sound (p0 q0 : ℕ) : ∀ (d lo m : ℕ),
    checkRange p0 q0 d lo = true → lo ≤ m → m < lo + 2 ^ d →
    checkOne p0 q0 m = true := by
  intro d
  induction d with
  | zero =>
      intro lo m h h1 h2
      have : m = lo := by omega
      subst this; exact h
  | succ d ih =>
      intro lo m h h1 h2
      simp only [checkRange, Bool.and_eq_true] at h
      simp only [Nat.pow_succ] at h2
      by_cases hlt : m < lo + 2 ^ d
      · exact ih lo m h.1 h1 hlt
      · exact ih (lo + 2 ^ d) m h.2 (by omega) (by omega)

private lemma N_bounds : ∀ v ∈ List.range N.length, ∀ u ∈ N.getD v [], u < N.length := by
  decide

private lemma check_ok : checkRange 2 6 N.length 0 = true := by
  decide

private lemma walk_lt {w : ℕ → ℕ} (hw0 : w 0 < N.length)
    (hstep : ∀ i, w (i + 1) ∈ N.getD (w i) []) : ∀ i, w i < N.length := by
  intro i
  induction i with
  | zero => exact hw0
  | succ i ih => exact N_bounds (w i) (List.mem_range.mpr ih) (w (i + 1)) (hstep i)

private lemma iterPrune_preserves (f : ℕ → Bool)
    (hclosed : ∀ v < N.length, f v = true → ∃ u ∈ N.getD v [], u < N.length ∧ f u = true) :
    ∀ (k m : ℕ), (∀ v < N.length, f v = true → bit m v = true) →
      ∀ v < N.length, f v = true → bit (iterPrune k m) v = true := by
  intro k
  induction k with
  | zero => intro m hm v hv hf; exact hm v hv hf
  | succ k ih =>
      intro m hm
      apply ih (pruneStep m)
      intro v hv hf
      rw [pruneStep, bit_toMask _ N.length v hv, Bool.and_eq_true]
      refine ⟨hm v hv hf, ?_⟩
      rcases hclosed v hv hf with ⟨u, hu_mem, hu_lt, hu_f⟩
      exact List.any_eq_true.mpr ⟨u, hu_mem, hm u hu_lt hu_f⟩

end PEqualNP.Outside.L_lib_26700

theorem PEqualNP.Outside.L_lib_26700 : (
  let N : List (List ℕ) := [[1, 4, 7], [3, 5], [0, 4], [2, 7], [5, 6], [6, 7], [0, 3], [2, 3, 4, 5, 6]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  classical
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp0_lt : 2 < PEqualNP.Outside.L_lib_26700.N.length := by decide
  have hq0_lt : 6 < PEqualNP.Outside.L_lib_26700.N.length := by decide
  have hp_lt : ∀ i, p i < PEqualNP.Outside.L_lib_26700.N.length :=
    PEqualNP.Outside.L_lib_26700.walk_lt (hp0 ▸ hp0_lt) (fun i => (hstep i).1)
  have hq_lt : ∀ j, q j < PEqualNP.Outside.L_lib_26700.N.length :=
    PEqualNP.Outside.L_lib_26700.walk_lt (hq0 ▸ hq0_lt) (fun j => (hstep j).2)
  let fp : ℕ → Bool := fun v => decide (∃ i, p i = v)
  let fq : ℕ → Bool := fun v => decide (∃ j, q j = v)
  let ms : ℕ := PEqualNP.Outside.L_lib_26700.toMask fp PEqualNP.Outside.L_lib_26700.N.length
  have hms_lt : ms < 2 ^ PEqualNP.Outside.L_lib_26700.N.length := PEqualNP.Outside.L_lib_26700.toMask_lt fp PEqualNP.Outside.L_lib_26700.N.length
  have hbit_p0 : PEqualNP.Outside.L_lib_26700.bit ms 2 = true := by
    rw [PEqualNP.Outside.L_lib_26700.bit_toMask fp PEqualNP.Outside.L_lib_26700.N.length 2 hp0_lt]
    exact decide_eq_true ⟨0, hp0⟩
  have hbit_q0 : PEqualNP.Outside.L_lib_26700.bit ms 6 = false := by
    rw [PEqualNP.Outside.L_lib_26700.bit_toMask fp PEqualNP.Outside.L_lib_26700.N.length 6 hq0_lt]
    rw [decide_eq_false_iff_not]
    rintro ⟨i, hi⟩
    exact hdisj i 0 (hi.trans hq0.symm)
  have hclosed_ms : PEqualNP.Outside.L_lib_26700.isClosed ms = true := by
    rw [PEqualNP.Outside.L_lib_26700.isClosed, List.all_eq_true]
    intro v hv
    have hv_lt : v < PEqualNP.Outside.L_lib_26700.N.length := List.mem_range.mp hv
    rw [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hb : PEqualNP.Outside.L_lib_26700.bit ms v = true
    · right
      rw [PEqualNP.Outside.L_lib_26700.bit_toMask fp PEqualNP.Outside.L_lib_26700.N.length v hv_lt, decide_eq_true_eq] at hb
      rcases hb with ⟨i, hi⟩
      refine List.any_eq_true.mpr ⟨p (i + 1), hi ▸ (hstep i).1, ?_⟩
      rw [PEqualNP.Outside.L_lib_26700.bit_toMask fp PEqualNP.Outside.L_lib_26700.N.length (p (i + 1)) (hp_lt (i + 1))]
      exact decide_eq_true ⟨i + 1, rfl⟩
    · left
      cases hbv : PEqualNP.Outside.L_lib_26700.bit ms v
      · rfl
      · exact absurd hbv hb
  have hfq_closed : ∀ v < PEqualNP.Outside.L_lib_26700.N.length, fq v = true →
      ∃ u ∈ PEqualNP.Outside.L_lib_26700.N.getD v [], u < PEqualNP.Outside.L_lib_26700.N.length ∧ fq u = true := by
    intro v _ hfv
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨j, hj⟩
    exact ⟨q (j + 1), hj ▸ (hstep j).2, hq_lt (j + 1), decide_eq_true ⟨j + 1, rfl⟩⟩
  have hfq_comp : ∀ v < PEqualNP.Outside.L_lib_26700.N.length, fq v = true → PEqualNP.Outside.L_lib_26700.bit (PEqualNP.Outside.L_lib_26700.compMask ms) v = true := by
    intro v hv hfv
    rw [PEqualNP.Outside.L_lib_26700.compMask, PEqualNP.Outside.L_lib_26700.bit_toMask _ PEqualNP.Outside.L_lib_26700.N.length v hv, Bool.not_eq_true',
        PEqualNP.Outside.L_lib_26700.bit_toMask fp PEqualNP.Outside.L_lib_26700.N.length v hv, decide_eq_false_iff_not]
    rw [decide_eq_true_eq] at hfv
    rcases hfv with ⟨j, rfl⟩
    rintro ⟨i, hi⟩
    exact hdisj i j hi
  have hlive_q0 : PEqualNP.Outside.L_lib_26700.bit (PEqualNP.Outside.L_lib_26700.iterPrune PEqualNP.Outside.L_lib_26700.N.length (PEqualNP.Outside.L_lib_26700.compMask ms)) 6 = true :=
    PEqualNP.Outside.L_lib_26700.iterPrune_preserves fq hfq_closed PEqualNP.Outside.L_lib_26700.N.length (PEqualNP.Outside.L_lib_26700.compMask ms) hfq_comp 6 hq0_lt
      (decide_eq_true ⟨0, hq0⟩)
  have hall := PEqualNP.Outside.L_lib_26700.checkRange_sound 2 6 PEqualNP.Outside.L_lib_26700.N.length 0 ms PEqualNP.Outside.L_lib_26700.check_ok (Nat.zero_le _) (by simpa using hms_lt)
  simp only [PEqualNP.Outside.L_lib_26700.checkOne, hbit_p0, hbit_q0, hclosed_ms, Bool.not_false, Bool.and_self, ↓reduceIte,
    hlive_q0, Bool.not_true] at hall
  cases hall

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25082

open PEqualNP.UniformTemplate

def T : List Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.eq 4 1, PEqualNP.UniformTemplate.Rule.eq 4 2, PEqualNP.UniformTemplate.Rule.eq 4 3, PEqualNP.UniformTemplate.Rule.E 4 1, PEqualNP.UniformTemplate.Rule.E 4 2, PEqualNP.UniformTemplate.Rule.E 4 3, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 6 10, PEqualNP.UniformTemplate.Rule.or 7 11, PEqualNP.UniformTemplate.Rule.or 8 12, PEqualNP.UniformTemplate.Rule.or 9 13, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.ex 4 15, PEqualNP.UniformTemplate.Rule.not 16, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.and 3 18, PEqualNP.UniformTemplate.Rule.and 17 19, PEqualNP.UniformTemplate.Rule.ex 3 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.or 8 11, PEqualNP.UniformTemplate.Rule.or 7 25, PEqualNP.UniformTemplate.Rule.or 9 26, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.ex 4 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 3 24, PEqualNP.UniformTemplate.Rule.and 2 31, PEqualNP.UniformTemplate.Rule.and 30 32, PEqualNP.UniformTemplate.Rule.ex 3 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 23 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 22 38]

def enc (n a b c e : ℕ) : ℕ := a + n * (b + n * (c + n * e))

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have h : maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h]
    by_cases hp : p N
    · simp only [hp, ite_true, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : N ≠ t := by omega
        simp [h1, this, show t < N + 1 by omega]
      · by_cases h2 : t = N
        · subst h2; simp [hp]
        · have : N ≠ t := fun h => h2 h.symm
          simp [h1, this, show ¬ t < N + 1 by omega]
    · simp only [hp, Bool.false_eq_true, ite_false, ih]
      by_cases h2 : t = N
      · subst h2; simp [hp]
      · by_cases h1 : t < N
        · simp [h1, show t < N + 1 by omega]
        · simp [h1, show ¬ t < N + 1 by omega]

theorem testBit_not (N w t : ℕ) (h : t < N) :
    ((2 ^ N - 1) ^^^ w).testBit t = !w.testBit t := by
  simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, h]

theorem step_lt {n x y K : ℕ} (hx : x < n) (hy : y < K) : x + n * y < n * K := by
  nlinarith

theorem lt_enc {n a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    enc n a b c e < n ^ 4 := by
  have h := step_lt ha (step_lt hb (step_lt hc he))
  simpa [enc, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

theorem dig_enc1 {n a b c e : ℕ} (ha : a < n) : dig n (enc n a b c e) 1 = a := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem dig_enc2 {n a b c e : ℕ} (ha : a < n) (hb : b < n) : dig n (enc n a b c e) 2 = b := by
  have hn : 0 < n := by omega
  simp only [dig, enc, show 2 - 1 = 1 from rfl, pow_one]
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb]

theorem dig_enc3 {n a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    dig n (enc n a b c e) 3 = c := by
  have hn : 0 < n := by omega
  simp only [dig, enc, show 3 - 1 = 2 from rfl, pow_two, ← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, zero_add,
    Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc]

theorem dig_enc4 {n a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    dig n (enc n a b c e) 4 = e := by
  have hn : 0 < n := by omega
  simp only [dig, enc, show 4 - 1 = 3 from rfl, pow_succ, pow_zero, one_mul,
    ← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, zero_add,
    Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, zero_add,
    Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hc, zero_add, Nat.mod_eq_of_lt he]

theorem setDig_enc1 {n a b c e : ℕ} (ha : a < n) (v : ℕ) :
    setDig n (enc n a b c e) 1 v = enc n v b c e := by
  rw [setDig, dig_enc1 ha]
  simp only [enc, show 1 - 1 = 0 from rfl, pow_zero, mul_one]
  omega

theorem setDig_enc2 {n a b c e : ℕ} (ha : a < n) (hb : b < n) (v : ℕ) :
    setDig n (enc n a b c e) 2 v = enc n a v c e := by
  rw [setDig, dig_enc2 ha hb]
  have h1 : enc n a b c e = enc n a 0 c e + b * n ^ (2 - 1) := by simp only [enc]; ring_nf
  have h2 : enc n a v c e = enc n a 0 c e + v * n ^ (2 - 1) := by simp only [enc]; ring_nf
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (v : ℕ) :
    setDig n (enc n a b c e) 3 v = enc n a b v e := by
  rw [setDig, dig_enc3 ha hb hc]
  have h1 : enc n a b c e = enc n a b 0 e + c * n ^ (3 - 1) := by simp only [enc]; ring_nf
  have h2 : enc n a b v e = enc n a b 0 e + v * n ^ (3 - 1) := by simp only [enc]; ring_nf
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc4 {n a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n)
    (v : ℕ) : setDig n (enc n a b c e) 4 v = enc n a b c v := by
  rw [setDig, dig_enc4 ha hb hc he]
  have h1 : enc n a b c e = enc n a b c 0 + e * n ^ (4 - 1) := by simp only [enc]; ring_nf
  have h2 : enc n a b c v = enc n a b c 0 + v * n ^ (4 - 1) := by simp only [enc]; ring_nf
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_dig {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 4) :
    enc n (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4) = t := by
  have h4 : t / n / n / n < n := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 4 := ht
      _ = n * (n * (n * n)) := by ring
  simp only [dig, enc, show 4 - 1 = 3 from rfl, show 3 - 1 = 2 from rfl,
    show 2 - 1 = 1 from rfl, show 1 - 1 = 0 from rfl, pow_zero, Nat.div_one,
    pow_succ, one_mul, ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt h4]
  rw [Nat.mod_add_div (t / n / n), Nat.mod_add_div (t / n), Nat.mod_add_div t]


def L (n m : ℕ) : List ℕ := UniformTemplate.round n 4 m T []

theorem foldl_prefix (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (acc : List ℕ),
    ∃ t, rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc = acc ++ t ∧
      t.length = rules.length
  | [], acc => ⟨[], by simp, rfl⟩
  | rl :: rest, acc => by
    obtain ⟨t, ht, hl⟩ := foldl_prefix n r m prv rest (acc ++ [evalRule n r m prv acc rl])
    exact ⟨evalRule n r m prv acc rl :: t, by simp [ht], by simp [hl]⟩

theorem foldl_get (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (acc : List ℕ) (i : ℕ),
    i < rules.length →
    (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc).getD (acc.length + i) 0 =
      evalRule n r m prv
        ((rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc).take (acc.length + i))
        (rules.getD i (.not 0))
  | [], acc, i, h => absurd h (by simp)
  | rl :: rest, acc, 0, _ => by
    obtain ⟨t, ht, _⟩ := foldl_prefix n r m prv rest (acc ++ [evalRule n r m prv acc rl])
    rw [List.foldl_cons, ht]
    simp [List.getD_eq_getElem?_getD]
  | rl :: rest, acc, i + 1, h => by
    rw [List.foldl_cons]
    have := foldl_get n r m prv rest (acc ++ [evalRule n r m prv acc rl]) i
      (by simp at h; omega)
    simp only [List.length_append, List.length_singleton] at this
    rw [show acc.length + (i + 1) = acc.length + 1 + i by omega, this]
    simp

theorem getRel_round (n r m : ℕ) (rules : List Rule) (prv : List ℕ) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ rules.length) :
    getRel (UniformTemplate.round n r m rules prv) i =
      evalRule n r m prv ((UniformTemplate.round n r m rules prv).take (i - 1)) (rules.getD (i - 1) (.not 0)) := by
  have := foldl_get n r m prv rules [] (i - 1) (by omega)
  simpa [UniformTemplate.round, getRel] using this

theorem getRel_take (l : List ℕ) (j k : ℕ) (h : j - 1 < k) : getRel (l.take k) j = getRel l j := by
  simp [getRel, List.getD_eq_getElem?_getD, h]

def noPrev : Rule → Bool
  | .prev _ => false
  | _ => true

theorem evalRule_noPrev (n r m : ℕ) (rl : Rule) (h : noPrev rl = true) (prv prv' cur : List ℕ) :
    evalRule n r m prv cur rl = evalRule n r m prv' cur rl := by
  cases rl <;> simp_all [noPrev, evalRule]

theorem foldl_noPrev (n r m : ℕ) (prv prv' : List ℕ) : ∀ (rules : List Rule) (acc : List ℕ),
    (∀ rl ∈ rules, noPrev rl = true) →
    rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc =
      rules.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) acc
  | [], _, _ => rfl
  | rl :: rest, acc, h => by
    simp only [List.foldl_cons]
    rw [evalRule_noPrev n r m rl (h rl (by simp)) prv prv' acc]
    exact foldl_noPrev n r m prv prv' rest _ (fun x hx => h x (by simp [hx]))

theorem round_indep (n m : ℕ) (prv : List ℕ) : UniformTemplate.round n 4 m T prv = L n m := by
  unfold L UniformTemplate.round
  exact foldl_noPrev n 4 m prv [] T [] (by decide)

theorem iter_eq (n m : ℕ) : ∀ (k : ℕ) (s : List ℕ), iter n 4 m T (k + 1) s = L n m
  | 0, s => by simp [iter, round_indep]
  | k + 1, s => by rw [iter]; exact iter_eq n m k _

theorem hT : T.length = 39 := rfl

theorem rel_E (n m i a b : ℕ) (h : T.getD (i - 1) (.not 0) = .E a b) (h1 : 1 ≤ i) (h2 : i ≤ 39) :
    getRel (L n m) i = maskOf (n ^ 4) fun t => adj m (dig n t a) (dig n t b) := by
  rw [L, getRel_round _ _ _ _ _ i h1 (by rw [hT]; exact h2), h]; rfl

theorem rel_eq (n m i a b : ℕ) (h : T.getD (i - 1) (.not 0) = .eq a b) (h1 : 1 ≤ i) (h2 : i ≤ 39) :
    getRel (L n m) i = maskOf (n ^ 4) fun t => dig n t a == dig n t b := by
  rw [L, getRel_round _ _ _ _ _ i h1 (by rw [hT]; exact h2), h]; rfl

theorem rel_lt (n m i a b : ℕ) (h : T.getD (i - 1) (.not 0) = .lt a b) (h1 : 1 ≤ i) (h2 : i ≤ 39) :
    getRel (L n m) i = maskOf (n ^ 4) fun t => decide (dig n t a < dig n t b) := by
  rw [L, getRel_round _ _ _ _ _ i h1 (by rw [hT]; exact h2), h]; rfl

theorem rel_and (n m i a b : ℕ) (h : T.getD (i - 1) (.not 0) = .and a b) (h1 : 1 ≤ i) (h2 : i ≤ 39)
    (ha : a - 1 < i - 1) (hb : b - 1 < i - 1) :
    getRel (L n m) i = getRel (L n m) a &&& getRel (L n m) b := by
  rw [L, getRel_round _ _ _ _ _ i h1 (by rw [hT]; exact h2), h]
  simp only [evalRule]; rw [getRel_take _ _ _ ha, getRel_take _ _ _ hb]

theorem rel_or (n m i a b : ℕ) (h : T.getD (i - 1) (.not 0) = .or a b) (h1 : 1 ≤ i) (h2 : i ≤ 39)
    (ha : a - 1 < i - 1) (hb : b - 1 < i - 1) :
    getRel (L n m) i = getRel (L n m) a ||| getRel (L n m) b := by
  rw [L, getRel_round _ _ _ _ _ i h1 (by rw [hT]; exact h2), h]
  simp only [evalRule]; rw [getRel_take _ _ _ ha, getRel_take _ _ _ hb]

theorem rel_not (n m i a : ℕ) (h : T.getD (i - 1) (.not 0) = .not a) (h1 : 1 ≤ i) (h2 : i ≤ 39)
    (ha : a - 1 < i - 1) :
    getRel (L n m) i = (2 ^ (n ^ 4) - 1) ^^^ getRel (L n m) a := by
  rw [L, getRel_round _ _ _ _ _ i h1 (by rw [hT]; exact h2), h]
  simp only [evalRule]; rw [getRel_take _ _ _ ha]

theorem rel_ex (n m i a j : ℕ) (h : T.getD (i - 1) (.not 0) = .ex a j) (h1 : 1 ≤ i) (h2 : i ≤ 39)
    (hj : j - 1 < i - 1) :
    getRel (L n m) i = maskOf (n ^ 4) fun t =>
      (List.range n).any fun v => (getRel (L n m) j).testBit (setDig n t a v) := by
  rw [L, getRel_round _ _ _ _ _ i h1 (by rw [hT]; exact h2), h]
  simp only [evalRule]; rw [getRel_take _ _ _ hj]

theorem e1 (n m : ℕ) : getRel (L n m) 1 =
    maskOf (n ^ 4) fun t => adj m (dig n t 1) (dig n t 2) :=
  rel_E n m 1 1 2 rfl (by norm_num) (by norm_num)

theorem e2 (n m : ℕ) : getRel (L n m) 2 =
    maskOf (n ^ 4) fun t => adj m (dig n t 1) (dig n t 3) :=
  rel_E n m 2 1 3 rfl (by norm_num) (by norm_num)

theorem e3 (n m : ℕ) : getRel (L n m) 3 =
    maskOf (n ^ 4) fun t => adj m (dig n t 2) (dig n t 3) :=
  rel_E n m 3 2 3 rfl (by norm_num) (by norm_num)

theorem e4 (n m : ℕ) : getRel (L n m) 4 =
    maskOf (n ^ 4) fun t => dig n t 4 == dig n t 1 :=
  rel_eq n m 4 4 1 rfl (by norm_num) (by norm_num)

theorem e5 (n m : ℕ) : getRel (L n m) 5 =
    maskOf (n ^ 4) fun t => dig n t 4 == dig n t 2 :=
  rel_eq n m 5 4 2 rfl (by norm_num) (by norm_num)

theorem e6 (n m : ℕ) : getRel (L n m) 6 =
    maskOf (n ^ 4) fun t => dig n t 4 == dig n t 3 :=
  rel_eq n m 6 4 3 rfl (by norm_num) (by norm_num)

theorem e7 (n m : ℕ) : getRel (L n m) 7 =
    maskOf (n ^ 4) fun t => adj m (dig n t 4) (dig n t 1) :=
  rel_E n m 7 4 1 rfl (by norm_num) (by norm_num)

theorem e8 (n m : ℕ) : getRel (L n m) 8 =
    maskOf (n ^ 4) fun t => adj m (dig n t 4) (dig n t 2) :=
  rel_E n m 8 4 2 rfl (by norm_num) (by norm_num)

theorem e9 (n m : ℕ) : getRel (L n m) 9 =
    maskOf (n ^ 4) fun t => adj m (dig n t 4) (dig n t 3) :=
  rel_E n m 9 4 3 rfl (by norm_num) (by norm_num)

theorem e10 (n m : ℕ) : getRel (L n m) 10 =
    getRel (L n m) 4 ||| getRel (L n m) 5 :=
  rel_or n m 10 4 5 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e11 (n m : ℕ) : getRel (L n m) 11 =
    getRel (L n m) 6 ||| getRel (L n m) 10 :=
  rel_or n m 11 6 10 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e12 (n m : ℕ) : getRel (L n m) 12 =
    getRel (L n m) 7 ||| getRel (L n m) 11 :=
  rel_or n m 12 7 11 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e13 (n m : ℕ) : getRel (L n m) 13 =
    getRel (L n m) 8 ||| getRel (L n m) 12 :=
  rel_or n m 13 8 12 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e14 (n m : ℕ) : getRel (L n m) 14 =
    getRel (L n m) 9 ||| getRel (L n m) 13 :=
  rel_or n m 14 9 13 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e15 (n m : ℕ) : getRel (L n m) 15 =
    (2 ^ (n ^ 4) - 1) ^^^ getRel (L n m) 14 :=
  rel_not n m 15 14 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e16 (n m : ℕ) : getRel (L n m) 16 =
    maskOf (n ^ 4) fun t => (List.range n).any fun v => (getRel (L n m) 15).testBit (setDig n t 4 v) :=
  rel_ex n m 16 4 15 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e17 (n m : ℕ) : getRel (L n m) 17 =
    (2 ^ (n ^ 4) - 1) ^^^ getRel (L n m) 16 :=
  rel_not n m 17 16 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e18 (n m : ℕ) : getRel (L n m) 18 =
    getRel (L n m) 1 &&& getRel (L n m) 2 :=
  rel_and n m 18 1 2 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e19 (n m : ℕ) : getRel (L n m) 19 =
    getRel (L n m) 3 &&& getRel (L n m) 18 :=
  rel_and n m 19 3 18 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e20 (n m : ℕ) : getRel (L n m) 20 =
    getRel (L n m) 17 &&& getRel (L n m) 19 :=
  rel_and n m 20 17 19 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e21 (n m : ℕ) : getRel (L n m) 21 =
    maskOf (n ^ 4) fun t => (List.range n).any fun v => (getRel (L n m) 20).testBit (setDig n t 3 v) :=
  rel_ex n m 21 3 20 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e22 (n m : ℕ) : getRel (L n m) 22 =
    maskOf (n ^ 4) fun t => (List.range n).any fun v => (getRel (L n m) 21).testBit (setDig n t 2 v) :=
  rel_ex n m 22 2 21 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e23 (n m : ℕ) : getRel (L n m) 23 =
    maskOf (n ^ 4) fun t => decide (dig n t 2 < dig n t 1) :=
  rel_lt n m 23 2 1 rfl (by norm_num) (by norm_num)

theorem e24 (n m : ℕ) : getRel (L n m) 24 =
    maskOf (n ^ 4) fun t => adj m (dig n t 2) (dig n t 1) :=
  rel_E n m 24 2 1 rfl (by norm_num) (by norm_num)

theorem e25 (n m : ℕ) : getRel (L n m) 25 =
    getRel (L n m) 8 ||| getRel (L n m) 11 :=
  rel_or n m 25 8 11 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e26 (n m : ℕ) : getRel (L n m) 26 =
    getRel (L n m) 7 ||| getRel (L n m) 25 :=
  rel_or n m 26 7 25 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e27 (n m : ℕ) : getRel (L n m) 27 =
    getRel (L n m) 9 ||| getRel (L n m) 26 :=
  rel_or n m 27 9 26 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e28 (n m : ℕ) : getRel (L n m) 28 =
    (2 ^ (n ^ 4) - 1) ^^^ getRel (L n m) 27 :=
  rel_not n m 28 27 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e29 (n m : ℕ) : getRel (L n m) 29 =
    maskOf (n ^ 4) fun t => (List.range n).any fun v => (getRel (L n m) 28).testBit (setDig n t 4 v) :=
  rel_ex n m 29 4 28 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e30 (n m : ℕ) : getRel (L n m) 30 =
    (2 ^ (n ^ 4) - 1) ^^^ getRel (L n m) 29 :=
  rel_not n m 30 29 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e31 (n m : ℕ) : getRel (L n m) 31 =
    getRel (L n m) 3 &&& getRel (L n m) 24 :=
  rel_and n m 31 3 24 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e32 (n m : ℕ) : getRel (L n m) 32 =
    getRel (L n m) 2 &&& getRel (L n m) 31 :=
  rel_and n m 32 2 31 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e33 (n m : ℕ) : getRel (L n m) 33 =
    getRel (L n m) 30 &&& getRel (L n m) 32 :=
  rel_and n m 33 30 32 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e34 (n m : ℕ) : getRel (L n m) 34 =
    maskOf (n ^ 4) fun t => (List.range n).any fun v => (getRel (L n m) 33).testBit (setDig n t 3 v) :=
  rel_ex n m 34 3 33 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e35 (n m : ℕ) : getRel (L n m) 35 =
    maskOf (n ^ 4) fun t => (List.range n).any fun v => (getRel (L n m) 34).testBit (setDig n t 1 v) :=
  rel_ex n m 35 1 34 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e36 (n m : ℕ) : getRel (L n m) 36 =
    getRel (L n m) 23 &&& getRel (L n m) 35 :=
  rel_and n m 36 23 35 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem e37 (n m : ℕ) : getRel (L n m) 37 =
    maskOf (n ^ 4) fun t => (List.range n).any fun v => (getRel (L n m) 36).testBit (setDig n t 2 v) :=
  rel_ex n m 37 2 36 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e38 (n m : ℕ) : getRel (L n m) 38 =
    (2 ^ (n ^ 4) - 1) ^^^ getRel (L n m) 37 :=
  rel_not n m 38 37 rfl (by norm_num) (by norm_num) (by norm_num)

theorem e39 (n m : ℕ) : getRel (L n m) 39 =
    getRel (L n m) 22 &&& getRel (L n m) 38 :=
  rel_and n m 39 22 38 rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem bit_mask {n a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n)
    (p : ℕ → Bool) : (maskOf (n ^ 4) p).testBit (enc n a b c e) = p (enc n a b c e) := by
  rw [testBit_maskOf]; simp [lt_enc ha hb hc he]

theorem bit_not {n a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) (w : ℕ) :
    ((2 ^ (n ^ 4) - 1) ^^^ w).testBit (enc n a b c e) = !w.testBit (enc n a b c e) :=
  testBit_not _ _ _ (lt_enc ha hb hc he)

theorem ex_congr' {n : ℕ} {P Q : ℕ → Prop} (h : ∀ v, v < n → (P v ↔ Q v)) :
    (∃ v, v < n ∧ P v) ↔ ∃ v, v < n ∧ Q v :=
  ⟨fun ⟨v, hv, p⟩ => ⟨v, hv, (h v hv).1 p⟩, fun ⟨v, hv, q⟩ => ⟨v, hv, (h v hv).2 q⟩⟩

def dom (n m x y z : ℕ) : Prop :=
  ∀ w, w < n → (w = x ∨ w = y ∨ w = z ∨ adj m w x = true ∨ adj m w y = true ∨ adj m w z = true)

section
variable {n m a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n)
include ha hb hc he

theorem s14 : (getRel (L n m) 14).testBit (enc n a b c e) = true ↔
    (e = a ∨ e = b ∨ e = c ∨ adj m e a = true ∨ adj m e b = true ∨ adj m e c = true) := by
  simp only [e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, Nat.testBit_or, bit_mask ha hb hc he,
    dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, dig_enc4 ha hb hc he, Bool.or_eq_true,
    beq_iff_eq]
  tauto

theorem s15 : (getRel (L n m) 15).testBit (enc n a b c e) = true ↔
    ¬ (e = a ∨ e = b ∨ e = c ∨ adj m e a = true ∨ adj m e b = true ∨ adj m e c = true) := by
  rw [e15, bit_not ha hb hc he, Bool.not_eq_true', ← Bool.not_eq_true]
  exact not_congr (s14 ha hb hc he)

theorem s27 : (getRel (L n m) 27).testBit (enc n a b c e) = true ↔
    (e = a ∨ e = b ∨ e = c ∨ adj m e a = true ∨ adj m e b = true ∨ adj m e c = true) := by
  simp only [e27, e26, e25, e11, e10, e9, e8, e7, e6, e5, e4, Nat.testBit_or, bit_mask ha hb hc he,
    dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc, dig_enc4 ha hb hc he, Bool.or_eq_true,
    beq_iff_eq]
  tauto

theorem s28 : (getRel (L n m) 28).testBit (enc n a b c e) = true ↔
    ¬ (e = a ∨ e = b ∨ e = c ∨ adj m e a = true ∨ adj m e b = true ∨ adj m e c = true) := by
  rw [e28, bit_not ha hb hc he, Bool.not_eq_true', ← Bool.not_eq_true]
  exact not_congr (s27 ha hb hc he)

theorem s16 : (getRel (L n m) 16).testBit (enc n a b c e) = true ↔ ∃ v, v < n ∧
    ¬ (v = a ∨ v = b ∨ v = c ∨ adj m v a = true ∨ adj m v b = true ∨ adj m v c = true) := by
  rw [e16, bit_mask ha hb hc he]
  simp only [List.any_eq_true, List.mem_range, setDig_enc4 ha hb hc he]
  exact ex_congr' (fun v hv => s15 ha hb hc hv)

theorem s29 : (getRel (L n m) 29).testBit (enc n a b c e) = true ↔ ∃ v, v < n ∧
    ¬ (v = a ∨ v = b ∨ v = c ∨ adj m v a = true ∨ adj m v b = true ∨ adj m v c = true) := by
  rw [e29, bit_mask ha hb hc he]
  simp only [List.any_eq_true, List.mem_range, setDig_enc4 ha hb hc he]
  exact ex_congr' (fun v hv => s28 ha hb hc hv)

theorem s17 : (getRel (L n m) 17).testBit (enc n a b c e) = true ↔ dom n m a b c := by
  rw [e17, bit_not ha hb hc he, Bool.not_eq_true', ← Bool.not_eq_true, s16 ha hb hc he]
  simp only [dom, not_exists, not_and, not_not]

theorem s30 : (getRel (L n m) 30).testBit (enc n a b c e) = true ↔ dom n m a b c := by
  rw [e30, bit_not ha hb hc he, Bool.not_eq_true', ← Bool.not_eq_true, s29 ha hb hc he]
  simp only [dom, not_exists, not_and, not_not]

theorem s20 : (getRel (L n m) 20).testBit (enc n a b c e) = true ↔
    dom n m a b c ∧ adj m b c = true ∧ adj m a b = true ∧ adj m a c = true := by
  simp only [e20, e19, e18, e1, e2, e3, Nat.testBit_and, Bool.and_eq_true, s17 ha hb hc he,
    bit_mask ha hb hc he, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc]

theorem s33 : (getRel (L n m) 33).testBit (enc n a b c e) = true ↔
    dom n m a b c ∧ adj m a c = true ∧ adj m b c = true ∧ adj m b a = true := by
  simp only [e33, e32, e31, e24, e2, e3, Nat.testBit_and, Bool.and_eq_true, s30 ha hb hc he,
    bit_mask ha hb hc he, dig_enc1 ha, dig_enc2 ha hb, dig_enc3 ha hb hc]

end

theorem s21 {n m a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    (getRel (L n m) 21).testBit (enc n a b c e) = true ↔ ∃ v, v < n ∧
      (dom n m a b v ∧ adj m b v = true ∧ adj m a b = true ∧ adj m a v = true) := by
  rw [e21, bit_mask ha hb hc he]
  simp only [List.any_eq_true, List.mem_range, setDig_enc3 ha hb hc]
  exact ex_congr' (fun v hv => s20 ha hb hv he)

theorem s22 {n m a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    (getRel (L n m) 22).testBit (enc n a b c e) = true ↔ ∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m a u v ∧ adj m u v = true ∧ adj m a u = true ∧ adj m a v = true) := by
  rw [e22, bit_mask ha hb hc he]
  simp only [List.any_eq_true, List.mem_range, setDig_enc2 ha hb]
  exact ex_congr' (fun u hu => s21 ha hu hc he)

theorem s34 {n m a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    (getRel (L n m) 34).testBit (enc n a b c e) = true ↔ ∃ v, v < n ∧
      (dom n m a b v ∧ adj m a v = true ∧ adj m b v = true ∧ adj m b a = true) := by
  rw [e34, bit_mask ha hb hc he]
  simp only [List.any_eq_true, List.mem_range, setDig_enc3 ha hb hc]
  exact ex_congr' (fun v hv => s33 ha hb hv he)

theorem s35 {n m a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    (getRel (L n m) 35).testBit (enc n a b c e) = true ↔ ∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m u b v ∧ adj m u v = true ∧ adj m b v = true ∧ adj m b u = true) := by
  rw [e35, bit_mask ha hb hc he]
  simp only [List.any_eq_true, List.mem_range, setDig_enc1 ha]
  exact ex_congr' (fun u hu => s34 hu hb hc he)

theorem s36 {n m a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    (getRel (L n m) 36).testBit (enc n a b c e) = true ↔ b < a ∧ ∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m u b v ∧ adj m u v = true ∧ adj m b v = true ∧ adj m b u = true) := by
  rw [e36, Nat.testBit_and, Bool.and_eq_true, s35 ha hb hc he, e23, bit_mask ha hb hc he,
    dig_enc1 ha, dig_enc2 ha hb, decide_eq_true_eq]

theorem s37 {n m a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    (getRel (L n m) 37).testBit (enc n a b c e) = true ↔ ∃ x, x < n ∧ (x < a ∧ ∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m u x v ∧ adj m u v = true ∧ adj m x v = true ∧ adj m x u = true)) := by
  rw [e37, bit_mask ha hb hc he]
  simp only [List.any_eq_true, List.mem_range, setDig_enc2 ha hb]
  exact ex_congr' (fun x hx => s36 ha hx hc he)

theorem s39 {n m a b c e : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n) :
    (getRel (L n m) 39).testBit (enc n a b c e) = true ↔ (∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m a u v ∧ adj m u v = true ∧ adj m a u = true ∧ adj m a v = true)) ∧
      ¬ ∃ x, x < n ∧ (x < a ∧ ∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m u x v ∧ adj m u v = true ∧ adj m x v = true ∧ adj m x u = true)) := by
  rw [e39, Nat.testBit_and, Bool.and_eq_true, s22 ha hb hc he, e38, bit_not ha hb hc he,
    Bool.not_eq_true', ← Bool.not_eq_true, s37 ha hb hc he]

def HA (n m x : ℕ) : Prop :=
  ∃ y z : ℕ, y < n ∧ z < n ∧ (adj m x y = true ∧ adj m x z = true ∧ adj m y z = true ∧
    ∀ w : ℕ, w < n → w ≠ x → w ≠ y → w ≠ z →
      (adj m w x = true ∨ adj m w y = true ∨ adj m w z = true))

theorem final {n m : ℕ} (a : ℕ) (ha : a < n) :
    ((∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m a u v ∧ adj m u v = true ∧ adj m a u = true ∧ adj m a v = true)) ∧
      ¬ ∃ x, x < n ∧ (x < a ∧ ∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m u x v ∧ adj m u v = true ∧ adj m x v = true ∧ adj m x u = true))) ↔
    (HA n m a ∧ ∀ u : ℕ, u < a → ¬ HA n m u) := by
  have h1 : ∀ x, (∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m x u v ∧ adj m u v = true ∧ adj m x u = true ∧ adj m x v = true)) ↔ HA n m x := by
    intro x
    unfold HA dom
    constructor
    · rintro ⟨u, hu, v, hv, hd, h1, h2, h3⟩
      exact ⟨u, v, hu, hv, h2, h3, h1, fun w hw h4 h5 h6 => by have := hd w hw; tauto⟩
    · rintro ⟨u, v, hu, hv, h2, h3, h1, hd⟩
      exact ⟨u, hu, v, hv, fun w hw => by
        by_cases h4 : w = x
        · exact Or.inl h4
        by_cases h5 : w = u
        · exact Or.inr (Or.inl h5)
        by_cases h6 : w = v
        · exact Or.inr (Or.inr (Or.inl h6))
        have := hd w hw h4 h5 h6
        tauto, h1, h2, h3⟩
  have h2 : ∀ x, (∃ u, u < n ∧ ∃ v, v < n ∧
      (dom n m u x v ∧ adj m u v = true ∧ adj m x v = true ∧ adj m x u = true)) ↔ HA n m x := by
    intro x
    unfold HA dom
    constructor
    · rintro ⟨u, hu, v, hv, hd, h1, h2, h3⟩
      exact ⟨u, v, hu, hv, h3, h2, h1, fun w hw h4 h5 h6 => by have := hd w hw; tauto⟩
    · rintro ⟨u, v, hu, hv, h2, h3, h1, hd⟩
      exact ⟨u, hu, v, hv, fun w hw => by
        by_cases h4 : w = x
        · exact Or.inr (Or.inl h4)
        by_cases h5 : w = u
        · exact Or.inl h5
        by_cases h6 : w = v
        · exact Or.inr (Or.inr (Or.inl h6))
        have := hd w hw h4 h5 h6
        tauto, h1, h3, h2⟩
  rw [h1 a]
  simp only [h2]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨h, fun u hu hh => hn ⟨u, by omega, hu, hh⟩⟩
  · rintro ⟨h, hn⟩
    exact ⟨h, fun ⟨x, _, hx, hh⟩ => hn x hx hh⟩

end PEqualNP.Outside.L_lib_25082

open PEqualNP.Outside.L_lib_25082 in
theorem PEqualNP.Outside.L_lib_25082 : ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.eq 4 1, PEqualNP.UniformTemplate.Rule.eq 4 2, PEqualNP.UniformTemplate.Rule.eq 4 3, PEqualNP.UniformTemplate.Rule.E 4 1, PEqualNP.UniformTemplate.Rule.E 4 2, PEqualNP.UniformTemplate.Rule.E 4 3, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 6 10, PEqualNP.UniformTemplate.Rule.or 7 11, PEqualNP.UniformTemplate.Rule.or 8 12, PEqualNP.UniformTemplate.Rule.or 9 13, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.ex 4 15, PEqualNP.UniformTemplate.Rule.not 16, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.and 3 18, PEqualNP.UniformTemplate.Rule.and 17 19, PEqualNP.UniformTemplate.Rule.ex 3 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.or 8 11, PEqualNP.UniformTemplate.Rule.or 7 25, PEqualNP.UniformTemplate.Rule.or 9 26, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.ex 4 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 3 24, PEqualNP.UniformTemplate.Rule.and 2 31, PEqualNP.UniformTemplate.Rule.and 30 32, PEqualNP.UniformTemplate.Rule.ex 3 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 23 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 22 38]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 4 m T k (T.map fun _ => 0)
  let dt : ℕ → ℕ → ℕ → Prop := fun x y z => PEqualNP.UniformTemplate.adj m x y = true ∧ PEqualNP.UniformTemplate.adj m x z = true ∧ PEqualNP.UniformTemplate.adj m y z = true ∧
    ∀ w : ℕ, w < n → w ≠ x → w ≠ y → w ≠ z →
      (PEqualNP.UniformTemplate.adj m w x = true ∨ PEqualNP.UniformTemplate.adj m w y = true ∨ PEqualNP.UniformTemplate.adj m w z = true)
  let ha : ℕ → Prop := fun x => ∃ y z : ℕ, y < n ∧ z < n ∧ dt x y z
  ∀ t : ℕ, t < n ^ 4 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 39) t = true ↔
      ha (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ ha u) := by
  intro n m k hn hk T s dt ha t ht
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hn' : 0 < n := by omega
  have hs : s = L n m := iter_eq n m k' _
  have hd : ∀ j, PEqualNP.UniformTemplate.dig n t j < n := fun j => Nat.mod_lt _ hn'
  rw [hs]
  conv_lhs => rw [← enc_dig hn' ht]
  rw [s39 (hd 1) (hd 2) (hd 3) (hd 4)]
  exact final _ (hd 1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25047_aux

open PEqualNP.UniformTemplate

def T : List Rule :=
  [ Rule.prev 26, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3,
    Rule.and 1 5, Rule.ex 1 6, Rule.not 1, Rule.E 1 2, Rule.E 1 3,
    Rule.not 4, Rule.not 7, Rule.eq 2 3, Rule.not 13, Rule.E 2 3,
    Rule.not 15, Rule.and 14 16, Rule.and 9 10, Rule.and 11 18, Rule.and 12 19,
    Rule.and 17 20, Rule.ex 3 21, Rule.ex 2 22, Rule.not 23, Rule.and 8 24,
    Rule.or 1 25 ]

theorem testBit_one_of_ne_zero {k : Nat} (hk : k ≠ 0) : (1 : Nat).testBit k = false := by
  cases h : (1 : Nat).testBit k
  · rfl
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact absurd h hk

theorem testBit_or_one_shift (acc n' j : Nat) :
    (acc ||| (1 <<< n')).testBit j = (acc.testBit j || decide (j = n')) := by
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
  by_cases h : j = n'
  · subst h; simp
  · by_cases hlt : n' ≤ j
    · have h1 : (1 : Nat).testBit (j - n') = false := testBit_one_of_ne_zero (by omega)
      simp [h, hlt, h1]
    · simp [h, hlt]

theorem foldl_or_testBit (l : List Nat) (p : Nat → Bool) (acc v : Nat) :
    (l.foldl (fun a x => if p x then a ||| (1 <<< x) else a) acc).testBit v =
      (acc.testBit v || decide (∃ x ∈ l, p x = true ∧ x = v)) := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hph : p hd = true
    · simp only [hph, ↓reduceIte, testBit_or_one_shift]
      by_cases hv : v = hd
      · subst hv; simp [hph]
      · simp [hv]
    · have hpf : p hd = false := by cases hp : p hd <;> simp_all
      by_cases hv : v = hd
      · subst hv; simp [hpf]
      · simp [hv, hpf]

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  rw [foldl_or_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_range]
  by_cases ht : t < N
  · cases hp : p t <;> simp [ht, hp]
  · simp [ht]

theorem testBit_maskOf_of_lt {N t : Nat} (p : Nat → Bool) (ht : t < N) :
    (maskOf N p).testBit t = p t := by
  rw [testBit_maskOf]; simp [ht]

theorem testBit_not_mask {N r t : Nat} (ht : t < N) :
    ((2 ^ N - 1) ^^^ r).testBit t = !r.testBit t := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [ht]

theorem pack3_lt {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n) :
    a + b * n + c * n ^ 2 < n ^ 3 := by
  have h1 : a + b * n < n ^ 2 := by
    have hle : (b + 1) * n ≤ n * n := Nat.mul_le_mul_right n hb
    have heq : n * n = n ^ 2 := by ring
    have heq2 : (b + 1) * n = n + b * n := by ring
    omega
  have hle : (c + 1) * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hc
  have heq : n * n ^ 2 = n ^ 3 := by ring
  have heq2 : (c + 1) * n ^ 2 = n ^ 2 + c * n ^ 2 := by ring
  omega

theorem dig_pack3 {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n) :
    let t := a + b * n + c * n ^ 2
    dig n t 1 = a ∧ dig n t 2 = b ∧ dig n t 3 = c := by
  have hn : 0 < n := by omega
  have hn2 : 0 < n ^ 2 := Nat.pow_pos hn
  have hdiv1 : (a + b * n + c * n ^ 2) / n = b + c * n := by
    rw [show a + b * n + c * n ^ 2 = a + (b + c * n) * n by ring,
      Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]
  have hdiv2 : (a + b * n + c * n ^ 2) / n ^ 2 = c := by
    rw [Nat.add_mul_div_right _ _ hn2]
    have hlt : a + b * n < n ^ 2 := by
      have hle : (b + 1) * n ≤ n * n := Nat.mul_le_mul_right n hb
      have heq : n * n = n ^ 2 := by ring
      have heq2 : (b + 1) * n = n + b * n := by ring
      omega
    rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · unfold dig
    simp only [Nat.sub_self, pow_zero, Nat.div_one]
    rw [show a + b * n + c * n ^ 2 = a + (b + c * n) * n by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · unfold dig
    simp only [show 2 - 1 = 1 by rfl, pow_one, hdiv1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · unfold dig
    simp only [show 3 - 1 = 2 by rfl, hdiv2, Nat.mod_eq_of_lt hc]

theorem decomp3 {n t : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    t = dig n t 1 + dig n t 2 * n + dig n t 3 * n ^ 2 := by
  have hn0 : 0 < n := by omega
  have h1 : t = t % n + (t / n) * n := by
    have := (Nat.div_add_mod t n).symm
    linarith
  have h2 : t / n = (t / n) % n + ((t / n) / n) * n := by
    have := (Nat.div_add_mod (t / n) n).symm
    linarith
  have h3 : (t / n) / n = t / n ^ 2 := by
    rw [Nat.div_div_eq_div_mul, show n * n = n ^ 2 by ring]
  have hlt : t / n ^ 2 < n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hn0)]
    simpa [show n * n ^ 2 = n ^ 3 by ring] using ht
  have hd1 : dig n t 1 = t % n := by simp [dig]
  have hd2 : dig n t 2 = (t / n) % n := by simp [dig]
  have hd3 : dig n t 3 = t / n ^ 2 := by
    simp only [dig, show 3 - 1 = 2 by rfl]
    exact Nat.mod_eq_of_lt hlt
  rw [hd1, hd2, hd3]
  have hstep : t = t % n + ((t / n) % n + (t / n ^ 2) * n) * n := by
    rw [← h3, ← h2]; exact h1
  linarith

theorem dig_lt {n t a : Nat} (hn : 1 ≤ n) : dig n t a < n :=
  Nat.mod_lt _ (by omega)

theorem setDig1_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 1 v = v + dig n t 2 * n + dig n t 3 * n ^ 2 := by
  unfold setDig
  simp only [Nat.sub_self, pow_zero, Nat.mul_one]
  have h := decomp3 hn ht
  omega

theorem setDig2_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 2 v = dig n t 1 + v * n + dig n t 3 * n ^ 2 := by
  unfold setDig
  simp only [show 2 - 1 = 1 by rfl, pow_one]
  have h := decomp3 hn ht
  omega

theorem setDig3_eq {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) :
    setDig n t 3 v = dig n t 1 + dig n t 2 * n + v * n ^ 2 := by
  unfold setDig
  simp only [show 3 - 1 = 2 by rfl]
  have h := decomp3 hn ht
  omega

theorem setDig1_props {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) (hv : v < n) :
    setDig n t 1 v < n ^ 3 ∧
      dig n (setDig n t 1 v) 1 = v ∧
      dig n (setDig n t 1 v) 2 = dig n t 2 ∧
      dig n (setDig n t 1 v) 3 = dig n t 3 := by
  rw [setDig1_eq hn ht]
  exact ⟨pack3_lt hv (dig_lt hn) (dig_lt hn), dig_pack3 hv (dig_lt hn) (dig_lt hn)⟩

theorem setDig2_props {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) (hv : v < n) :
    setDig n t 2 v < n ^ 3 ∧
      dig n (setDig n t 2 v) 1 = dig n t 1 ∧
      dig n (setDig n t 2 v) 2 = v ∧
      dig n (setDig n t 2 v) 3 = dig n t 3 := by
  rw [setDig2_eq hn ht]
  exact ⟨pack3_lt (dig_lt hn) hv (dig_lt hn), dig_pack3 (dig_lt hn) hv (dig_lt hn)⟩

theorem setDig3_props {n t v : Nat} (hn : 1 ≤ n) (ht : t < n ^ 3) (hv : v < n) :
    setDig n t 3 v < n ^ 3 ∧
      dig n (setDig n t 3 v) 1 = dig n t 1 ∧
      dig n (setDig n t 3 v) 2 = dig n t 2 ∧
      dig n (setDig n t 3 v) 3 = v := by
  rw [setDig3_eq hn ht]
  exact ⟨pack3_lt (dig_lt hn) (dig_lt hn) hv, dig_pack3 (dig_lt hn) (dig_lt hn) hv⟩

theorem lt_cube_of_lt {n u : Nat} (hn : 1 ≤ n) (hu : u < n) : u < n ^ 3 := by
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  omega

theorem dig1_of_lt {n u : Nat} (hu : u < n) : dig n u 1 = u := by
  simp [dig, Nat.mod_eq_of_lt hu]

def dep1 (n p : Nat) : Prop :=
  ∀ t1 t2 : Nat, t1 < n ^ 3 → t2 < n ^ 3 → dig n t1 1 = dig n t2 1 → p.testBit t1 = p.testBit t2

theorem dep1_eq_dig1 {n p t : Nat} (hn : 1 ≤ n) (hp : dep1 n p) (ht : t < n ^ 3) :
    p.testBit t = p.testBit (dig n t 1) := by
  have hd : dig n t 1 < n := dig_lt hn
  exact hp t (dig n t 1) ht (lt_cube_of_lt hn hd) (dig1_of_lt hd).symm

theorem iter_succ_eq (n r m : Nat) (rules : List Rule) (k : Nat) (s : List Nat) :
    iter n r m rules (k + 1) s = round n r m rules (iter n r m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n r m rules s)

def w1 (p : Nat) : Nat := p
def w2 (n : Nat) : Nat := maskOf (n ^ 3) fun t => dig n t 1 == dig n t 2
def w3 (n p : Nat) : Nat := w1 p &&& w2 n
def w4 (n p : Nat) : Nat :=
  maskOf (n ^ 3) fun t => (List.range n).any fun v => (w3 n p).testBit (setDig n t 1 v)
def w5 (n : Nat) : Nat := maskOf (n ^ 3) fun t => dig n t 1 == dig n t 3
def w6 (n p : Nat) : Nat := w1 p &&& w5 n
def w7 (n p : Nat) : Nat :=
  maskOf (n ^ 3) fun t => (List.range n).any fun v => (w6 n p).testBit (setDig n t 1 v)
def w8 (n p : Nat) : Nat := (2 ^ (n ^ 3) - 1) ^^^ w1 p
def w9 (n m : Nat) : Nat := maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 2)
def w10 (n m : Nat) : Nat := maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 3)
def w11 (n p : Nat) : Nat := (2 ^ (n ^ 3) - 1) ^^^ w4 n p
def w12 (n p : Nat) : Nat := (2 ^ (n ^ 3) - 1) ^^^ w7 n p
def w13 (n : Nat) : Nat := maskOf (n ^ 3) fun t => dig n t 2 == dig n t 3
def w14 (n : Nat) : Nat := (2 ^ (n ^ 3) - 1) ^^^ w13 n
def w15 (n m : Nat) : Nat := maskOf (n ^ 3) fun t => adj m (dig n t 2) (dig n t 3)
def w16 (n m : Nat) : Nat := (2 ^ (n ^ 3) - 1) ^^^ w15 n m
def w17 (n m : Nat) : Nat := w14 n &&& w16 n m
def w18 (n m : Nat) : Nat := w9 n m &&& w10 n m
def w19 (n m p : Nat) : Nat := w11 n p &&& w18 n m
def w20 (n m p : Nat) : Nat := w12 n p &&& w19 n m p
def w21 (n m p : Nat) : Nat := w17 n m &&& w20 n m p
def w22 (n m p : Nat) : Nat :=
  maskOf (n ^ 3) fun t => (List.range n).any fun v => (w21 n m p).testBit (setDig n t 3 v)
def w23 (n m p : Nat) : Nat :=
  maskOf (n ^ 3) fun t => (List.range n).any fun v => (w22 n m p).testBit (setDig n t 2 v)
def w24 (n m p : Nat) : Nat := (2 ^ (n ^ 3) - 1) ^^^ w23 n m p
def w25 (n m p : Nat) : Nat := w8 n p &&& w24 n m p
def w26 (n m p : Nat) : Nat := w1 p ||| w25 n m p

theorem getRel_round_T (n m : Nat) (prv : List Nat) :
    getRel (round n 3 m T prv) 26 = w26 n m (getRel prv 26) := by
  set p := getRel prv 26
  have hp : getRel prv 26 = p := rfl
  let f := fun (cur : List Nat) (rl : Rule) => cur ++ [evalRule n 3 m prv cur rl]
  have h01 : f [] (Rule.prev 26) = [w1 p] := by simp [f, evalRule, w1, hp]
  have h02 : f [w1 p] (Rule.eq 1 2) = [w1 p, w2 n] := by simp [f, evalRule, w2]
  have h03 : f [w1 p, w2 n] (Rule.and 1 2) = [w1 p, w2 n, w3 n p] := by simp [f, evalRule, getRel, w3]
  have h04 : f [w1 p, w2 n, w3 n p] (Rule.ex 1 3) = [w1 p, w2 n, w3 n p, w4 n p] := by simp [f, evalRule, getRel, w4]
  have h05 : f [w1 p, w2 n, w3 n p, w4 n p] (Rule.eq 1 3) = [w1 p, w2 n, w3 n p, w4 n p, w5 n] := by simp [f, evalRule, w5]
  have h06 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n] (Rule.and 1 5) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p] := by simp [f, evalRule, getRel, w6]
  have h07 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p] (Rule.ex 1 6) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p] := by simp [f, evalRule, getRel, w7]
  have h08 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p] (Rule.not 1) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p] := by simp [f, evalRule, getRel, w8]
  have h09 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p] (Rule.E 1 2) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m] := by simp [f, evalRule, w9]
  have h10 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m] (Rule.E 1 3) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m] := by simp [f, evalRule, w10]
  have h11 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m] (Rule.not 4) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p] := by simp [f, evalRule, getRel, w11]
  have h12 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p] (Rule.not 7) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p] := by simp [f, evalRule, getRel, w12]
  have h13 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p] (Rule.eq 2 3) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n] := by simp [f, evalRule, w13]
  have h14 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n] (Rule.not 13) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n] := by simp [f, evalRule, getRel, w14]
  have h15 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n] (Rule.E 2 3) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m] := by simp [f, evalRule, w15]
  have h16 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m] (Rule.not 15) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m] := by simp [f, evalRule, getRel, w16]
  have h17 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m] (Rule.and 14 16) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m] := by simp [f, evalRule, getRel, w17]
  have h18 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m] (Rule.and 9 10) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m] := by simp [f, evalRule, getRel, w18]
  have h19 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m] (Rule.and 11 18) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p] := by simp [f, evalRule, getRel, w19]
  have h20 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p] (Rule.and 12 19) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p] := by simp [f, evalRule, getRel, w20]
  have h21 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p] (Rule.and 17 20) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p] := by simp [f, evalRule, getRel, w21]
  have h22 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p] (Rule.ex 3 21) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p] := by simp [f, evalRule, getRel, w22]
  have h23 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p] (Rule.ex 2 22) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p, w23 n m p] := by simp [f, evalRule, getRel, w23]
  have h24 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p, w23 n m p] (Rule.not 23) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p, w23 n m p, w24 n m p] := by simp [f, evalRule, getRel, w24]
  have h25 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p, w23 n m p, w24 n m p] (Rule.and 8 24) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p, w23 n m p, w24 n m p, w25 n m p] := by simp [f, evalRule, getRel, w25]
  have h26 : f [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p, w23 n m p, w24 n m p, w25 n m p] (Rule.or 1 25) = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p, w23 n m p, w24 n m p, w25 n m p, w26 n m p] := by simp [f, evalRule, getRel, w26]
  have hround : round n 3 m T prv = [w1 p, w2 n, w3 n p, w4 n p, w5 n, w6 n p, w7 n p, w8 n p, w9 n m, w10 n m, w11 n p, w12 n p, w13 n, w14 n, w15 n m, w16 n m, w17 n m, w18 n m, w19 n m p, w20 n m p, w21 n m p, w22 n m p, w23 n m p, w24 n m p, w25 n m p, w26 n m p] := by
    change T.foldl f [] = _
    unfold T
    simp only [List.foldl_cons, List.foldl_nil, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10,
      h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26]
  rw [hround]
  rfl

theorem testBit_w4 {n p t : Nat} (hn : 1 ≤ n) (hp : dep1 n p) (ht : t < n ^ 3) :
    (w4 n p).testBit t = p.testBit (dig n t 2) := by
  unfold w4
  rw [testBit_maskOf_of_lt _ ht]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h3⟩
    rw [List.mem_range] at hv
    obtain ⟨hlt, hd1, hd2, _⟩ := setDig1_props hn ht hv
    simp only [w3, w1, w2, Nat.testBit_and, testBit_maskOf_of_lt _ hlt, Bool.and_eq_true,
      beq_iff_eq] at h3
    rw [hd1, hd2] at h3
    rcases h3 with ⟨hp1, hveq⟩
    rw [dep1_eq_dig1 hn hp hlt, hd1, hveq] at hp1
    exact hp1
  · intro hp2
    have hlt2 : dig n t 2 < n := dig_lt hn
    refine ⟨dig n t 2, List.mem_range.mpr hlt2, ?_⟩
    obtain ⟨hlt, hd1, hd2, _⟩ := setDig1_props hn ht hlt2
    simp only [w3, w1, w2, Nat.testBit_and, testBit_maskOf_of_lt _ hlt, Bool.and_eq_true,
      beq_iff_eq]
    rw [dep1_eq_dig1 hn hp hlt, hd1, hd2]
    exact ⟨hp2, rfl⟩

theorem testBit_w7 {n p t : Nat} (hn : 1 ≤ n) (hp : dep1 n p) (ht : t < n ^ 3) :
    (w7 n p).testBit t = p.testBit (dig n t 3) := by
  unfold w7
  rw [testBit_maskOf_of_lt _ ht]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h6⟩
    rw [List.mem_range] at hv
    obtain ⟨hlt, hd1, _, hd3⟩ := setDig1_props hn ht hv
    simp only [w6, w1, w5, Nat.testBit_and, testBit_maskOf_of_lt _ hlt, Bool.and_eq_true,
      beq_iff_eq] at h6
    rw [hd1, hd3] at h6
    rcases h6 with ⟨hp1, hveq⟩
    rw [dep1_eq_dig1 hn hp hlt, hd1, hveq] at hp1
    exact hp1
  · intro hp3
    have hlt3 : dig n t 3 < n := dig_lt hn
    refine ⟨dig n t 3, List.mem_range.mpr hlt3, ?_⟩
    obtain ⟨hlt, hd1, _, hd3⟩ := setDig1_props hn ht hlt3
    simp only [w6, w1, w5, Nat.testBit_and, testBit_maskOf_of_lt _ hlt, Bool.and_eq_true,
      beq_iff_eq]
    rw [dep1_eq_dig1 hn hp hlt, hd1, hd3]
    exact ⟨hp3, rfl⟩

theorem testBit_w21 {n m p t : Nat} (hn : 1 ≤ n) (hp : dep1 n p) (ht : t < n ^ 3) :
    (w21 n m p).testBit t = true ↔
      dig n t 2 ≠ dig n t 3 ∧
      adj m (dig n t 2) (dig n t 3) = false ∧
      p.testBit (dig n t 3) = false ∧
      p.testBit (dig n t 2) = false ∧
      adj m (dig n t 1) (dig n t 2) = true ∧
      adj m (dig n t 1) (dig n t 3) = true := by
  simp only [w21, w20, w19, w18, w17, w16, w15, w14, w13, w12, w11, w10, w9,
    Nat.testBit_and, testBit_not_mask ht, testBit_maskOf_of_lt _ ht,
    testBit_w4 hn hp ht, testBit_w7 hn hp ht,
    Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  tauto

theorem testBit_w23 {n m p t : Nat} (hn : 1 ≤ n) (hp : dep1 n p) (ht : t < n ^ 3) :
    (w23 n m p).testBit t = true ↔
      ∃ u w : Nat, u < n ∧ w < n ∧ u ≠ w ∧
        adj m (dig n t 1) u = true ∧ adj m (dig n t 1) w = true ∧
        p.testBit u = false ∧ p.testBit w = false ∧ adj m u w = false := by
  unfold w23
  rw [testBit_maskOf_of_lt _ ht, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, h22⟩
    rw [List.mem_range] at hu
    obtain ⟨ht2, hd1, hd2, _⟩ := setDig2_props hn ht hu
    unfold w22 at h22
    rw [testBit_maskOf_of_lt _ ht2, List.any_eq_true] at h22
    rcases h22 with ⟨w, hw, h21⟩
    rw [List.mem_range] at hw
    obtain ⟨ht3, hd1', hd2', hd3'⟩ := setDig3_props hn ht2 hw
    rw [testBit_w21 hn hp ht3, hd1', hd2', hd3', hd1, hd2] at h21
    exact ⟨u, w, hu, hw, h21.1, h21.2.2.2.2.1, h21.2.2.2.2.2, h21.2.2.2.1, h21.2.2.1, h21.2.1⟩
  · rintro ⟨u, w, hu, hw, hne, had1, had2, hpu, hpw, hna⟩
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    obtain ⟨ht2, hd1, hd2, _⟩ := setDig2_props hn ht hu
    unfold w22
    rw [testBit_maskOf_of_lt _ ht2, List.any_eq_true]
    refine ⟨w, List.mem_range.mpr hw, ?_⟩
    obtain ⟨ht3, hd1', hd2', hd3'⟩ := setDig3_props hn ht2 hw
    rw [testBit_w21 hn hp ht3, hd1', hd2', hd3', hd1, hd2]
    exact ⟨hne, hna, hpw, hpu, had1, had2⟩

theorem testBit_w26 {n m p t : Nat} (hn : 1 ≤ n) (hp : dep1 n p) (ht : t < n ^ 3) :
    (w26 n m p).testBit t = true ↔
      p.testBit t = true ∨
        ∀ u w : Nat, u < n → w < n → u ≠ w →
          adj m (dig n t 1) u = true → adj m (dig n t 1) w = true →
          p.testBit u = false → p.testBit w = false → adj m u w = true := by
  have hstep : (w26 n m p).testBit t = (p.testBit t || !(w23 n m p).testBit t) := by
    simp only [w26, w25, w24, w8, w1, Nat.testBit_lor, Nat.testBit_and, testBit_not_mask ht]
    cases p.testBit t <;> cases (w23 n m p).testBit t <;> rfl
  rw [hstep, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  refine or_congr_right ?_
  have h23 := testBit_w23 (m := m) hn hp ht
  constructor
  · intro hne u w hu hw hneuw ha1 ha2 hpu hpw
    cases h' : adj m u w
    · exfalso
      exact hne (h23.mpr ⟨u, w, hu, hw, hneuw, ha1, ha2, hpu, hpw, h'⟩)
    · rfl
  · intro hall htrue
    obtain ⟨u, w, hu, hw, hneuw, ha1, ha2, hpu, hpw, hna⟩ := h23.mp htrue
    have := hall u w hu hw hneuw ha1 ha2 hpu hpw
    rw [hna] at this
    exact Bool.false_ne_true this

theorem dep1_w26 {n m p : Nat} (hn : 1 ≤ n) (hp : dep1 n p) : dep1 n (w26 n m p) := by
  intro t1 t2 ht1 ht2 hdig
  apply Bool.eq_iff_iff.mpr
  rw [testBit_w26 hn hp ht1, testBit_w26 hn hp ht2, hp t1 t2 ht1 ht2 hdig, hdig]

theorem dep1_iter (n m : Nat) (hn : 1 ≤ n) :
    ∀ k : Nat, dep1 n (getRel (iter n 3 m T k (T.map fun _ => 0)) 26)
  | 0 => by
    intro t1 t2 _ _ _
    have h0 : getRel (iter n 3 m T 0 (T.map fun _ => 0)) 26 = 0 := rfl
    rw [h0]
    simp
  | k + 1 => by
    rw [iter_succ_eq, getRel_round_T]
    exact dep1_w26 hn (dep1_iter n m hn k)

end PEqualNP.Outside.L_lib_25047_aux

theorem PEqualNP.Outside.L_lib_25047 : (
  ∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25]
    let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let s2 : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T (k + 1) (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s2 26) t = true ↔
        (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 26) t = true ∨
          ∀ u w : ℕ, u < n → w < n → u ≠ w →
            PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) u = true → PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) w = true →
            Nat.testBit (PEqualNP.UniformTemplate.getRel s1 26) u = false → Nat.testBit (PEqualNP.UniformTemplate.getRel s1 26) w = false →
            PEqualNP.UniformTemplate.adj m u w = true))
  ) := by
  intro n m k hn T s1 s2 t ht
  change (PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.iter n 3 m PEqualNP.Outside.L_lib_25047_aux.T (k + 1)
        (PEqualNP.Outside.L_lib_25047_aux.T.map fun _ => 0)) 26).testBit t = true ↔ _
  rw [PEqualNP.Outside.L_lib_25047_aux.iter_succ_eq,
      PEqualNP.Outside.L_lib_25047_aux.getRel_round_T]
  exact PEqualNP.Outside.L_lib_25047_aux.testBit_w26 hn
    (PEqualNP.Outside.L_lib_25047_aux.dep1_iter n m hn k) ht

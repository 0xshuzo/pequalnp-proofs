import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25075
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem maskOf_ext {N : Nat} {p q : Nat → Bool} (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf, tb_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

theorem and_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem or_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf]; simp

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    maskOf N p = 2 ^ N - 1 ↔ ∀ t, t < N → p t = true := by
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [tb_maskOf, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [tb_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm

theorem setDig_enc1 {n x y z : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z) 1 v = enc n v y z := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, show 1 - 1 = 0 from rfl, pow_zero, Nat.mul_one]
  omega

def R3 (n : Nat) (f : Nat → Nat → Nat → Bool) : Nat :=
  maskOf (n ^ 3) (fun t => f (dig n t 1) (dig n t 2) (dig n t 3))

theorem R_and (n : Nat) (f g : Nat → Nat → Nat → Bool) :
    R3 n f &&& R3 n g = R3 n (fun x y z => f x y z && g x y z) := by
  unfold R3; rw [and_maskOf]

theorem R_or (n : Nat) (f g : Nat → Nat → Nat → Bool) :
    R3 n f ||| R3 n g = R3 n (fun x y z => f x y z || g x y z) := by
  unfold R3; rw [or_maskOf]

theorem R_not (n : Nat) (f : Nat → Nat → Nat → Bool) :
    (2 ^ (n ^ 3) - 1) ^^^ R3 n f = R3 n (fun x y z => !f x y z) := by
  unfold R3; rw [not_maskOf]

theorem R_ex1 (n : Nat) (f : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => (R3 n f).testBit (setDig n t 1 v)) =
      R3 n (fun x y z => (List.range n).any fun v => f v y z) := by
  unfold R3
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc2 hx hy, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc1 v hx, tb_maskOf, dig_enc1 hv, dig_enc2 hv hy, dig_enc3 hv hy hz] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc1 v hx, tb_maskOf, dig_enc1 hv, dig_enc2 hv hy, dig_enc3 hv hy hz]
    simp [enc_lt hv hy hz, h]

theorem R_ex2 (n : Nat) (f : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => (R3 n f).testBit (setDig n t 2 v)) =
      R3 n (fun x y z => (List.range n).any fun v => f x v z) := by
  unfold R3
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv, dig_enc3 hx hv hz]
    simp [enc_lt hx hv hz, h]

theorem R_ex3 (n : Nat) (f : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => (R3 n f).testBit (setDig n t 3 v)) =
      R3 n (fun x y z => (List.range n).any fun v => f x y v) := by
  unfold R3
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc2 hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv]
    simp [enc_lt hx hy hv, h]

section atoms
variable (n m : Nat)
theorem aE12 : maskOf (n ^ 3) (fun t => adj m (dig n t 1) (dig n t 2)) =
    R3 n (fun x y z => adj m x y) := rfl
theorem aE13 : maskOf (n ^ 3) (fun t => adj m (dig n t 1) (dig n t 3)) =
    R3 n (fun x y z => adj m x z) := rfl
theorem aeq12 : maskOf (n ^ 3) (fun t => dig n t 1 == dig n t 2) =
    R3 n (fun x y z => x == y) := rfl
theorem aeq13 : maskOf (n ^ 3) (fun t => dig n t 1 == dig n t 3) =
    R3 n (fun x y z => x == z) := rfl
theorem alt12 : maskOf (n ^ 3) (fun t => decide (dig n t 1 < dig n t 2)) =
    R3 n (fun x y z => decide (x < y)) := rfl
theorem alt21 : maskOf (n ^ 3) (fun t => decide (dig n t 2 < dig n t 1)) =
    R3 n (fun x y z => decide (y < x)) := rfl
theorem alt23 : maskOf (n ^ 3) (fun t => decide (dig n t 2 < dig n t 3)) =
    R3 n (fun x y z => decide (y < z)) := rfl
theorem alt32 : maskOf (n ^ 3) (fun t => decide (dig n t 3 < dig n t 2)) =
    R3 n (fun x y z => decide (z < y)) := rfl
end atoms

def w1 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := p x
def w2 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := x == y
def w3 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w1 n m p x y z && w2 n m p x y z
def w4 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w3 n m p v y z
def w5 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := x == z
def w6 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w1 n m p x y z && w5 n m p x y z
def w7 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w6 n m p v y z
def w8 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := adj m x y
def w9 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w4 n m p x y z
def w10 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := decide (z < y)
def w11 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := adj m x z
def w12 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w7 n m p x y z
def w13 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := decide (y < z)
def w14 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w8 n m p x y z && w13 n m p x y z
def w15 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w9 n m p x y z && w14 n m p x y z
def w16 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w15 n m p x v z
def w17 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w10 n m p x y z && w11 n m p x y z
def w18 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w12 n m p x y z && w17 n m p x y z
def w19 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w16 n m p x y z && w18 n m p x y z
def w20 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w19 n m p x y v
def w21 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w8 n m p x y z && w9 n m p x y z
def w22 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w20 n m p x y z && w21 n m p x y z
def w23 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w22 n m p x v z
def w24 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w23 n m p x y z
def w25 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w1 n m p x y z || w24 n m p x y z
def w26 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w25 n m p x y z
def w27 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w2 n m p x y z && w25 n m p x y z
def w28 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w27 n m p v y z
def w29 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w28 n m p x y z
def w30 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w5 n m p x y z && w25 n m p x y z
def w31 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w30 n m p v y z
def w32 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w31 n m p x y z
def w33 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := decide (x < y)
def w34 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w8 n m p x y z
def w35 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w26 n m p x y z && w33 n m p x y z
def w36 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w34 n m p x y z && w35 n m p x y z
def w37 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w36 n m p v y z
def w38 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w37 n m p x y z
def w39 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w29 n m p x y z && w38 n m p x y z
def w40 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := decide (y < x)
def w41 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w29 n m p x y z && w40 n m p x y z
def w42 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w34 n m p x y z && w41 n m p x y z
def w43 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w42 n m p x v z
def w44 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w43 n m p x y z
def w45 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w26 n m p x y z && w44 n m p x y z
def w46 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w39 n m p x y z && w40 n m p x y z
def w47 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w46 n m p x v z
def w48 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w45 n m p x y z && w47 n m p x y z
def w49 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w33 n m p x y z && w48 n m p x y z
def w50 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w49 n m p v y z
def w51 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w39 n m p x y z && w50 n m p x y z
def w52 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w40 n m p x y z && w51 n m p x y z
def w53 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w52 n m p x v z
def w54 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := w45 n m p x y z && w53 n m p x y z
def w55 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := (List.range n).any fun v => w54 n m p v y z
def w56 (n m : Nat) (p : Nat → Bool) (x y z : Nat) : Bool := !w55 n m p x y z

def rules : List Rule :=
  [Rule.prev 25, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3, Rule.and 1 5, Rule.ex 1 6, Rule.E 1 2, Rule.not 4, Rule.lt 3 2, Rule.E 1 3, Rule.not 7, Rule.lt 2 3, Rule.and 8 13, Rule.and 9 14, Rule.ex 2 15, Rule.and 10 11, Rule.and 12 17, Rule.and 16 18, Rule.ex 3 19, Rule.and 8 9, Rule.and 20 21, Rule.ex 2 22, Rule.not 23, Rule.or 1 24, Rule.not 25, Rule.and 2 25, Rule.ex 1 27, Rule.not 28, Rule.and 5 25, Rule.ex 1 30, Rule.not 31, Rule.lt 1 2, Rule.not 8, Rule.and 26 33, Rule.and 34 35, Rule.ex 1 36, Rule.not 37, Rule.and 29 38, Rule.lt 2 1, Rule.and 29 40, Rule.and 34 41, Rule.ex 2 42, Rule.not 43, Rule.and 26 44, Rule.and 39 40, Rule.ex 2 46, Rule.and 45 47, Rule.and 33 48, Rule.ex 1 49, Rule.and 39 50, Rule.and 40 51, Rule.ex 2 52, Rule.and 45 53, Rule.ex 1 54, Rule.not 55]

theorem round_spec (n m : Nat) (prv : List Nat) (p : Nat → Bool)
    (h25 : getRel prv 25 = R3 n (fun x _ _ => p x)) :
    getRel (UniformTemplate.round n 3 m rules prv) 25 = R3 n (w25 n m p) ∧
    getRel (UniformTemplate.round n 3 m rules prv) 56 = R3 n (w56 n m p) := by
  unfold UniformTemplate.round rules
  simp only [getRel] at h25
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, h25, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one,
    aE12 n m, aE13 n m, aeq12 n, aeq13 n, alt12 n, alt21 n, alt23 n, alt32 n,
    R_and, R_or, R_not, R_ex1, R_ex2, R_ex3]
  exact ⟨rfl, rfl⟩

def step (n m : Nat) (p : Nat → Bool) (x : Nat) : Bool := w25 n m p x 0 0

theorem w25_eq (n m : Nat) (p : Nat → Bool) (x y z : Nat) : w25 n m p x y z = step n m p x := rfl

theorem anyR (n : Nat) (p : Nat → Bool) (v : Nat) :
    ((List.range n).any fun u => p u && u == v) = (decide (v < n) && p v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, h, rfl⟩; exact ⟨hu, h⟩
  · rintro ⟨hv, h⟩; exact ⟨v, hv, h, rfl⟩

theorem anyL (n : Nat) (p : Nat → Bool) (v : Nat) :
    ((List.range n).any fun u => (u == v) && p u) = (decide (v < n) && p v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, rfl, h⟩; exact ⟨hu, h⟩
  · rintro ⟨hv, h⟩; exact ⟨v, hv, rfl, h⟩

section
variable (n m : Nat) (p : Nat → Bool) (x y z : Nat)
theorem w4_eq : w4 n m p x y z = (decide (y < n) && p y) := anyR n p y
theorem w7_eq : w7 n m p x y z = (decide (z < n) && p z) := anyR n p z
theorem w28_eq : w28 n m p x y z = (decide (y < n) && step n m p y) := anyL n (step n m p) y
theorem w31_eq : w31 n m p x y z = (decide (z < n) && step n m p z) := anyL n (step n m p) z
end

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

def ld (m : Nat) (q : Nat → Bool) (x : Nat) : Prop := q x = false ∧ ∀ u, u < x → q u = false → adj m u x = true

section
variable (n m : Nat) (p : Nat → Bool) (x y z : Nat)

theorem w23_iff : w23 n m p x y z = true ↔ ∃ a b c, c < b ∧ b < a ∧ a < n ∧ adj m x a = true ∧
    adj m x b = true ∧ adj m x c = true ∧ p a = false ∧ p b = false ∧ p c = false := by
  simp [w23, w22, w21, w20, w19, w18, w17, w16, w15, w14, w13, w12, w11, w10, w9, w8, w4_eq, w7_eq]
  constructor
  · rintro ⟨a, ha, ⟨b, hb, ⟨c, hc, hpc, hxc, hcb⟩, hpb, hba, hxb⟩, hxa, hpa⟩
    exact ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc, hpa.resolve_left (by omega),
      hpb.resolve_left (by omega), hpc.resolve_left (by omega)⟩
  · rintro ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc, hpa, hpb, hpc⟩
    exact ⟨a, ha, ⟨b, by omega, ⟨c, by omega, Or.inr hpc, hxc, hcb⟩, Or.inr hpb, hba, hxb⟩, hxa, Or.inr hpa⟩

theorem w45_iff (hx : x < n) : w45 n m p x y z = true ↔ ld m (step n m p) x := by
  simp [w45, w44, w43, w42, w41, w40, w34, w29, w28_eq, w26, w25_eq, w8, ld]
  intro _
  constructor
  · intro h u hu hsu
    by_contra hc
    have := h u (by omega) (by rw [adj_symm]; simpa using hc) (Or.inr hsu)
    omega
  · intro h u hu hadj hsu
    by_contra hc
    have := h u (by omega) (hsu.resolve_left (by omega))
    rw [adj_symm] at this; rw [this] at hadj; exact absurd hadj (by simp)

theorem w39_iff (hy : y < n) : w39 n m p x y z = true ↔ ld m (step n m p) y := by
  simp [w39, w38, w37, w36, w35, w34, w33, w29, w28_eq, w26, w25_eq, w8, ld]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.resolve_left (by omega), fun u hu hsu => ?_⟩
    by_contra hc
    have := h2 u (by omega) (by simpa using hc) hsu
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inr h1, fun u hu hadj hsu => ?_⟩
    by_contra hc
    have := h2 u (by omega) hsu
    rw [this] at hadj; exact absurd hadj (by simp)

theorem step_iff : step n m p x = true ↔ p x = true ∨ ¬ ∃ a b c, c < b ∧ b < a ∧ a < n ∧
    adj m x a = true ∧ adj m x b = true ∧ adj m x c = true ∧ p a = false ∧ p b = false ∧ p c = false := by
  unfold step w25 w24 w1
  rw [← w23_iff n m p x 0 0]
  cases w23 n m p x 0 0 <;> simp

theorem w55_iff : w55 n m p 0 0 0 = true ↔ ∃ a b d e, e < d ∧ d < b ∧ b < a ∧ a < n ∧
    ld m (step n m p) a ∧ ld m (step n m p) b ∧ ld m (step n m p) d ∧ ld m (step n m p) e := by
  simp [w55, w54, w53, w52, w51, w50, w49, w48, w47, w46, w40, w33]
  constructor
  · rintro ⟨a, ha, h1, b, hb, hba, h2, d, hd, hdb, h3, e, he, h4, hed⟩
    exact ⟨a, b, d, e, hed, hdb, hba, ha, (w45_iff n m p a 0 0 ha).1 h1, (w39_iff n m p a b 0 hb).1 h2,
      (w45_iff n m p d b 0 hd).1 h3, (w39_iff n m p d e 0 he).1 h4⟩
  · rintro ⟨a, b, d, e, hed, hdb, hba, ha, h1, h2, h3, h4⟩
    exact ⟨a, ha, (w45_iff n m p a 0 0 ha).2 h1, b, by omega, hba, (w39_iff n m p a b 0 (by omega)).2 h2,
      d, by omega, hdb, (w45_iff n m p d b 0 (by omega)).2 h3, e, by omega,
      (w39_iff n m p d e 0 (by omega)).2 h4, hed⟩

theorem w56_iff : w56 n m p 0 0 0 = true ↔ ¬ ∃ a b d e, e < d ∧ d < b ∧ b < a ∧ a < n ∧
    ld m (step n m p) a ∧ ld m (step n m p) b ∧ ld m (step n m p) d ∧ ld m (step n m p) e := by
  unfold w56
  rw [← w55_iff]
  cases w55 n m p 0 0 0 <;> simp

theorem step_congr (q : Nat → Bool) (hpq : ∀ y, y < n → p y = q y) (hx : x < n) :
    step n m p x = step n m q x := by
  apply Bool.eq_iff_iff.mpr
  rw [step_iff, step_iff, hpq x hx]
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨a, b, c, h1, h2, h3, h4, h5, h6, by rw [← hpq a h3]; exact h7,
      by rw [← hpq b (by omega)]; exact h8, by rw [← hpq c (by omega)]; exact h9⟩
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨a, b, c, h1, h2, h3, h4, h5, h6, by rw [hpq a h3]; exact h7,
      by rw [hpq b (by omega)]; exact h8, by rw [hpq c (by omega)]; exact h9⟩
end

def Rs (n m : Nat) : Nat → Nat → Bool
  | 0 => fun _ => false
  | k + 1 => step n m (Rs n m k)

theorem inv_iter (n m : Nat) : ∀ j k (s : List Nat), getRel s 25 = R3 n (fun x _ _ => Rs n m k x) →
    getRel (iter n 3 m rules j s) 25 = R3 n (fun x _ _ => Rs n m (k + j) x) := by
  intro j
  induction j with
  | zero => intro k s h; simpa [iter] using h
  | succ j ih =>
    intro k s h
    have h1 : getRel (UniformTemplate.round n 3 m rules s) 25 = R3 n (fun x _ _ => Rs n m (k + 1) x) := by
      rw [(round_spec n m s (Rs n m k) h).1]; rfl
    have := ih (k + 1) _ h1
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 3 m rl (k + 1) s = UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 3 m rl s)

theorem answer_iff (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m rules = true ↔ w56 n m (Rs n m (56 * n ^ 3 - 1)) 0 0 0 = true := by
  have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have hK : 56 * n ^ 3 = (56 * n ^ 3 - 1) + 1 := by omega
  have hlen : rules.length * n ^ 3 = 56 * n ^ 3 := rfl
  unfold answer
  simp only [hlen]
  rw [hK, iter_succ']
  have hI := inv_iter n m (56 * n ^ 3 - 1) 0 (rules.map fun _ => 0)
    (by show 0 = _; exact (maskOf_false _).symm)
  rw [Nat.zero_add] at hI
  have hrl : rules.length = 56 := rfl
  rw [hrl, (round_spec n m _ _ hI).2]
  simp only [beq_iff_eq]
  unfold R3
  rw [show (fun t => w56 n m (Rs n m (56 * n ^ 3 - 1)) (dig n t 1) (dig n t 2) (dig n t 3)) =
    fun _ => w56 n m (Rs n m (56 * n ^ 3 - 1)) 0 0 0 from rfl, maskOf_full]
  constructor
  · intro h; exact h 0 (by omega)
  · intro h _ _; exact h

def agree (n m k j : Nat) : Prop := ∀ x, x < n → Rs n m k x = Rs n m j x

theorem agree_step (n m k j : Nat) (h : agree n m k j) : agree n m (k + 1) (j + 1) := by
  intro x hx
  exact step_congr n m (Rs n m k) x (Rs n m j) h hx

theorem agree_forever (n m j : Nat) (h : agree n m j (j + 1)) : ∀ i, agree n m j (j + i) := by
  intro i
  induction i with
  | zero => intro x _; rfl
  | succ i ih =>
    have h2 := agree_step n m j (j + i) ih
    intro x hx
    rw [show j + (i + 1) = j + i + 1 by omega]
    exact (h x hx).trans (h2 x hx)

theorem mono (n m k x : Nat) (h : Rs n m k x = true) : Rs n m (k + 1) x = true := by
  show step n m (Rs n m k) x = true
  rw [step_iff]; exact Or.inl h

def cnt (n m k : Nat) : Nat := ((Finset.range n).filter (fun x => Rs n m k x = true)).card

theorem cnt_le (n m k : Nat) : cnt n m k ≤ n := by
  unfold cnt
  have := Finset.card_filter_le (Finset.range n) (fun x => Rs n m k x = true)
  rw [Finset.card_range] at this
  exact this

theorem cnt_lt (n m k : Nat) (h : ¬ agree n m k (k + 1)) : cnt n m k < cnt n m (k + 1) := by
  unfold agree at h
  push Not at h
  obtain ⟨x, hx, hne⟩ := h
  have s1 : (Finset.range n).filter (fun x => Rs n m k x = true) ⊆
      (Finset.range n).filter (fun x => Rs n m (k + 1) x = true) := by
    intro y; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, mono n m k y b⟩
  have hk : Rs n m k x = false := by
    cases e : Rs n m k x
    · rfl
    · exact absurd (e.trans (mono n m k x e).symm) hne
  have hk1 : Rs n m (k + 1) x = true := by
    cases e : Rs n m (k + 1) x
    · exact absurd (hk.trans e.symm) hne
    · rfl
  have : (Finset.range n).filter (fun x => Rs n m k x = true) ⊂
      (Finset.range n).filter (fun x => Rs n m (k + 1) x = true) := by
    rw [Finset.ssubset_iff_of_subset s1]
    exact ⟨x, by simp [hx, hk1], by simp [hk]⟩
  exact Finset.card_lt_card this

theorem stab_exists (n m : Nat) : ∀ k, (∃ j, j ≤ k ∧ agree n m j (j + 1)) ∨ k ≤ cnt n m k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : agree n m k (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt n m k ha; omega

theorem fixpt (n m K : Nat) (hK : n + 1 ≤ K) : agree n m K (K + 1) := by
  obtain ⟨j, hj, ha⟩ : ∃ j, j ≤ n + 1 ∧ agree n m j (j + 1) := by
    rcases stab_exists n m (n + 1) with h | h
    · exact h
    · have := cnt_le n m (n + 1); omega
  have hf := agree_forever n m j ha
  intro x hx
  have e1 := hf (K - j) x hx
  have e2 := hf (K + 1 - j) x hx
  rw [show j + (K - j) = K by omega] at e1
  rw [show j + (K + 1 - j) = K + 1 by omega] at e2
  rw [← e1, e2]

def RemP (n m x : Nat) : Prop := ∀ S : ℕ → Bool,
    (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → adj m v a = true → adj m v b = true →
      adj m v c = true → (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true

def LeadP (n m x : Nat) : Prop := ¬ RemP n m x ∧ ∀ u : ℕ, u < x → ¬ RemP n m u → adj m u x = true

theorem rs_rem (n m : Nat) : ∀ k x, x < n → Rs n m k x = true → RemP n m x := by
  intro k
  induction k with
  | zero => intro x _ h; simp [Rs] at h
  | succ k ih =>
    intro x hx h S hS
    change step n m (Rs n m k) x = true at h
    rw [step_iff] at h
    rcases h with h | h
    · exact ih x hx h S hS
    · apply hS x hx
      intro a b c hcb hba ha hxa hxb hxc
      by_contra hne
      push Not at hne
      apply h
      refine ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc, ?_, ?_, ?_⟩
      · cases e : Rs n m k a
        · rfl
        · exact absurd (ih a ha e S hS) hne.1
      · cases e : Rs n m k b
        · rfl
        · exact absurd (ih b (by omega) e S hS) hne.2.1
      · cases e : Rs n m k c
        · rfl
        · exact absurd (ih c (by omega) e S hS) hne.2.2

theorem rem_rs (n m K : Nat) (hK : agree n m K (K + 1)) (x : Nat) (hx : x < n) (h : RemP n m x) :
    Rs n m K x = true := by
  apply h (Rs n m K)
  intro v hv hcl
  rw [hK v hv]
  change step n m (Rs n m K) v = true
  rw [step_iff]
  right
  rintro ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc, pa, pb, pc⟩
  rcases hcl a b c hcb hba ha hxa hxb hxc with h | h | h
  · rw [pa] at h; exact absurd h (by simp)
  · rw [pb] at h; exact absurd h (by simp)
  · rw [pc] at h; exact absurd h (by simp)

theorem ld_iff (n m : Nat) (q : Nat → Bool) (hrem : ∀ y, y < n → (q y = true ↔ RemP n m y))
    (x : Nat) (hx : x < n) : ld m q x ↔ LeadP n m x := by
  have e : ∀ y, y < n → (q y = false ↔ ¬ RemP n m y) := by
    intro y hy; rw [← hrem y hy]; simp
  unfold ld LeadP
  rw [e x hx]
  apply and_congr Iff.rfl
  constructor
  · intro h u hu hr; exact h u hu ((e u (by omega)).2 hr)
  · intro h u hu hr; exact h u hu ((e u (by omega)).1 hr)

theorem main (n m : Nat) (hn : 1 ≤ n) : answer n 3 m rules = true ↔
    ¬ ∃ a b d e : ℕ, e < d ∧ d < b ∧ b < a ∧ a < n ∧ LeadP n m a ∧ LeadP n m b ∧ LeadP n m d ∧ LeadP n m e := by
  rw [answer_iff n m hn, w56_iff]
  have h3 : n ≤ n ^ 3 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by omega)
  have hfix := fixpt n m (56 * n ^ 3 - 1 + 1) (by omega)
  have hrem : ∀ y, y < n → (step n m (Rs n m (56 * n ^ 3 - 1)) y = true ↔ RemP n m y) := by
    intro y hy
    show Rs n m (56 * n ^ 3 - 1 + 1) y = true ↔ RemP n m y
    exact ⟨rs_rem n m _ y hy, rem_rs n m _ hfix y hy⟩
  apply not_congr
  constructor
  · rintro ⟨a, b, d, e, h1, h2, h3, h4, l1, l2, l3, l4⟩
    exact ⟨a, b, d, e, h1, h2, h3, h4, (ld_iff n m _ hrem a h4).1 l1, (ld_iff n m _ hrem b (by omega)).1 l2,
      (ld_iff n m _ hrem d (by omega)).1 l3, (ld_iff n m _ hrem e (by omega)).1 l4⟩
  · rintro ⟨a, b, d, e, h1, h2, h3, h4, l1, l2, l3, l4⟩
    exact ⟨a, b, d, e, h1, h2, h3, h4, (ld_iff n m _ hrem a h4).2 l1, (ld_iff n m _ hrem b (by omega)).2 l2,
      (ld_iff n m _ hrem d (by omega)).2 l3, (ld_iff n m _ hrem e (by omega)).2 l4⟩

theorem wf : WellFormed 3 true rules = true := by decide

end PEqualNP.Outside.L_lib_25075

theorem PEqualNP.Outside.L_lib_25075 : (
  ∀ n m : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.and 9 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.and 12 17, PEqualNP.UniformTemplate.Rule.and 16 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 8 9, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.or 1 24, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 2 25, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.and 5 25, PEqualNP.UniformTemplate.Rule.ex 1 30, PEqualNP.UniformTemplate.Rule.not 31, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 26 33, PEqualNP.UniformTemplate.Rule.and 34 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 29 38, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 29 40, PEqualNP.UniformTemplate.Rule.and 34 41, PEqualNP.UniformTemplate.Rule.ex 2 42, PEqualNP.UniformTemplate.Rule.not 43, PEqualNP.UniformTemplate.Rule.and 26 44, PEqualNP.UniformTemplate.Rule.and 39 40, PEqualNP.UniformTemplate.Rule.ex 2 46, PEqualNP.UniformTemplate.Rule.and 45 47, PEqualNP.UniformTemplate.Rule.and 33 48, PEqualNP.UniformTemplate.Rule.ex 1 49, PEqualNP.UniformTemplate.Rule.and 39 50, PEqualNP.UniformTemplate.Rule.and 40 51, PEqualNP.UniformTemplate.Rule.ex 2 52, PEqualNP.UniformTemplate.Rule.and 45 53, PEqualNP.UniformTemplate.Rule.ex 1 54, PEqualNP.UniformTemplate.Rule.not 55]
    let rem : ℕ → Prop := fun x => ∀ S : ℕ → Bool,
      (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → PEqualNP.UniformTemplate.adj m v a = true → PEqualNP.UniformTemplate.adj m v b = true → PEqualNP.UniformTemplate.adj m v c = true →
        (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true
    let lead : ℕ → Prop := fun x => ¬ rem x ∧ ∀ u : ℕ, u < x → ¬ rem u → PEqualNP.UniformTemplate.adj m u x = true
    PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      ¬ ∃ a b d e : ℕ, e < d ∧ d < b ∧ b < a ∧ a < n ∧ lead a ∧ lead b ∧ lead d ∧ lead e)
  ) := by
  intro n m hn T rem lead
  exact ⟨PEqualNP.Outside.L_lib_25075.wf, PEqualNP.Outside.L_lib_25075.main n m hn⟩

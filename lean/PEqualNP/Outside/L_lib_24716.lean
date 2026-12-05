import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24716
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

theorem dig_one {n x y : Nat} (hx : x < n) : dig n (x + n * y) 1 = x := by
  simp [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_xy {n x y : Nat} (hx : x < n) : (x + n * y) / n = y := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_succ {n x y : Nat} (a : Nat) (hx : x < n) :
    dig n (x + n * y) (a + 2) = dig n y (a + 1) := by
  simp only [dig, Nat.add_sub_cancel, show a + 2 - 1 = a + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
    div_xy hx]

theorem dig_lt {n x : Nat} (hx : x < n) : dig n x 1 = x := by
  simp [dig, Nat.mod_eq_of_lt hx]

theorem dig_mul_le (n y a : Nat) : dig n y (a + 1) * n ^ a ≤ y := by
  simp only [dig, Nat.add_sub_cancel]
  calc y / n ^ a % n * n ^ a ≤ y / n ^ a * n ^ a := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
    _ ≤ y := Nat.div_mul_le_self _ _

theorem setDig_one {n x y : Nat} (v : Nat) (hx : x < n) : setDig n (x + n * y) 1 v = v + n * y := by
  unfold setDig
  rw [dig_one hx]
  simp only [Nat.sub_self, pow_zero, Nat.mul_one]
  omega

theorem setDig_succ {n x y : Nat} (a v : Nat) (hx : x < n) :
    setDig n (x + n * y) (a + 2) v = x + n * setDig n y (a + 1) v := by
  unfold setDig
  rw [dig_succ a hx]
  have h1 := dig_mul_le n y a
  simp only [show a + 2 - 1 = a + 1 by omega, Nat.add_sub_cancel, pow_succ']
  generalize dig n y (a + 1) = D at h1 ⊢
  generalize n ^ a = P at h1 ⊢
  obtain ⟨z, rfl⟩ : ∃ z, y = D * P + z := ⟨y - D * P, by omega⟩
  have e1 : x + n * (D * P + z) - D * (n * P) = x + n * z := by
    have : x + n * (D * P + z) = (x + n * z) + D * (n * P) := by ring
    omega
  have e2 : D * P + z - D * P = z := by omega
  rw [e1, e2]; ring

def enc5 (n a b c d e : Nat) : Nat := a + n * (b + n * (c + n * (d + n * e)))

section enc
variable {n a b c d e : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) (he : e < n)
include ha
theorem e5d1 : dig n (enc5 n a b c d e) 1 = a := dig_one ha
include hb
theorem e5d2 : dig n (enc5 n a b c d e) 2 = b := by
  unfold enc5; rw [show (2:Nat) = 0 + 2 from rfl, dig_succ 0 ha, dig_one hb]
include hc
theorem e5d3 : dig n (enc5 n a b c d e) 3 = c := by
  unfold enc5; rw [show (3:Nat) = 1 + 2 from rfl, dig_succ 1 ha, dig_succ 0 hb, dig_one hc]
include hd
theorem e5d4 : dig n (enc5 n a b c d e) 4 = d := by
  unfold enc5
  rw [show (4:Nat) = 2 + 2 from rfl, dig_succ 2 ha, dig_succ 1 hb, dig_succ 0 hc, dig_one hd]
include he
theorem e5d5 : dig n (enc5 n a b c d e) 5 = e := by
  unfold enc5
  rw [show (5:Nat) = 3 + 2 from rfl, dig_succ 3 ha, dig_succ 2 hb, dig_succ 1 hc, dig_succ 0 hd,
    dig_lt he]
end enc

theorem e5s1 {n a b c d e : Nat} (v : Nat) (ha : a < n) :
    setDig n (enc5 n a b c d e) 1 v = enc5 n v b c d e := setDig_one v ha
theorem e5s2 {n a b c d e : Nat} (v : Nat) (ha : a < n) (hb : b < n) :
    setDig n (enc5 n a b c d e) 2 v = enc5 n a v c d e := by
  unfold enc5; rw [show (2:Nat) = 0 + 2 from rfl, setDig_succ 0 v ha, setDig_one v hb]
theorem e5s3 {n a b c d e : Nat} (v : Nat) (ha : a < n) (hb : b < n) (hc : c < n) :
    setDig n (enc5 n a b c d e) 3 v = enc5 n a b v d e := by
  unfold enc5; rw [show (3:Nat) = 1 + 2 from rfl, setDig_succ 1 v ha, setDig_succ 0 v hb, setDig_one v hc]
theorem e5s4 {n a b c d e : Nat} (v : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    setDig n (enc5 n a b c d e) 4 v = enc5 n a b c v e := by
  unfold enc5
  rw [show (4:Nat) = 2 + 2 from rfl, setDig_succ 2 v ha, setDig_succ 1 v hb, setDig_succ 0 v hc,
    setDig_one v hd]

theorem xy_lt {n x y M : Nat} (hx : x < n) (hy : y < M) : x + n * y < n * M := by
  have : n * y + n ≤ n * M := by
    have := Nat.mul_le_mul_left n (show y + 1 ≤ M by omega); rw [Nat.mul_add, Nat.mul_one] at this; exact this
  omega

theorem enc5_lt {n a b c d e : Nat} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) (he : e < n) :
    enc5 n a b c d e < n ^ 5 := by
  unfold enc5
  have h1 := xy_lt hd he
  have h2 := xy_lt hc h1
  have h3 := xy_lt hb h2
  have h4 := xy_lt ha h3
  calc _ < _ := h4
    _ = n ^ 5 := by ring

theorem enc5_of_lt {n t : Nat} (ht : t < n ^ 5) :
    ∃ a b c d e, a < n ∧ b < n ∧ c < n ∧ d < n ∧ e < n ∧ t = enc5 n a b c d e := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n % n, t / n / n / n % n, t / n / n / n / n,
    Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · simp only [Nat.div_div_eq_div_mul]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 5 := ht
      _ = _ := by ring
  · unfold enc5
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    have e3 := Nat.mod_add_div (t / n / n) n
    have e4 := Nat.mod_add_div (t / n / n / n) n
    rw [e4, e3, e2, e1]

def R5 (n : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Nat :=
  maskOf (n ^ 5) (fun t => f (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4) (dig n t 5))

theorem R5_ext {n : Nat} {f g : Nat → Nat → Nat → Nat → Nat → Bool}
    (h : ∀ a b c d e, a < n → b < n → c < n → d < n → e < n → f a b c d e = g a b c d e) :
    R5 n f = R5 n g := by
  unfold R5; apply maskOf_ext; intro t ht
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, rfl⟩ := enc5_of_lt ht
  rw [e5d1 ha, e5d2 ha hb, e5d3 ha hb hc, e5d4 ha hb hc hd, e5d5 ha hb hc hd he]
  exact h a b c d e ha hb hc hd he

theorem R_and (n : Nat) (f g : Nat → Nat → Nat → Nat → Nat → Bool) :
    R5 n f &&& R5 n g = R5 n (fun a b c d e => f a b c d e && g a b c d e) := by
  unfold R5; rw [and_maskOf]

theorem R_or (n : Nat) (f g : Nat → Nat → Nat → Nat → Nat → Bool) :
    R5 n f ||| R5 n g = R5 n (fun a b c d e => f a b c d e || g a b c d e) := by
  unfold R5; rw [or_maskOf]

theorem R_not (n : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) :
    (2 ^ (n ^ 5) - 1) ^^^ R5 n f = R5 n (fun a b c d e => !f a b c d e) := by
  unfold R5; rw [not_maskOf]

theorem tb_R5 {n a b c d e : Nat} (f : Nat → Nat → Nat → Nat → Nat → Bool)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) (he : e < n) :
    (R5 n f).testBit (enc5 n a b c d e) = f a b c d e := by
  unfold R5
  rw [tb_maskOf, e5d1 ha, e5d2 ha hb, e5d3 ha hb hc, e5d4 ha hb hc hd, e5d5 ha hb hc hd he]
  simp [enc5_lt ha hb hc hd he]

theorem R_ex1 (n : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 5) (fun t => (List.range n).any fun v => (R5 n f).testBit (setDig n t 1 v)) =
      R5 n (fun _ b c d e => (List.range n).any fun v => f v b c d e) := by
  conv => rhs; unfold R5
  apply maskOf_ext; intro t ht
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, rfl⟩ := enc5_of_lt ht
  rw [e5d2 ha hb, e5d3 ha hb hc, e5d4 ha hb hc hd, e5d5 ha hb hc hd he]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩; rw [e5s1 v ha, tb_R5 f hv hb hc hd he] at h; exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, by rw [e5s1 v ha, tb_R5 f hv hb hc hd he]; exact h⟩

theorem R_ex2 (n : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 5) (fun t => (List.range n).any fun v => (R5 n f).testBit (setDig n t 2 v)) =
      R5 n (fun a _ c d e => (List.range n).any fun v => f a v c d e) := by
  conv => rhs; unfold R5
  apply maskOf_ext; intro t ht
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, rfl⟩ := enc5_of_lt ht
  rw [e5d1 ha, e5d3 ha hb hc, e5d4 ha hb hc hd, e5d5 ha hb hc hd he]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩; rw [e5s2 v ha hb, tb_R5 f ha hv hc hd he] at h; exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, by rw [e5s2 v ha hb, tb_R5 f ha hv hc hd he]; exact h⟩

theorem R_ex3 (n : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 5) (fun t => (List.range n).any fun v => (R5 n f).testBit (setDig n t 3 v)) =
      R5 n (fun a b _ d e => (List.range n).any fun v => f a b v d e) := by
  conv => rhs; unfold R5
  apply maskOf_ext; intro t ht
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, rfl⟩ := enc5_of_lt ht
  rw [e5d1 ha, e5d2 ha hb, e5d4 ha hb hc hd, e5d5 ha hb hc hd he]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩; rw [e5s3 v ha hb hc, tb_R5 f ha hb hv hd he] at h; exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, by rw [e5s3 v ha hb hc, tb_R5 f ha hb hv hd he]; exact h⟩

theorem R_ex4 (n : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 5) (fun t => (List.range n).any fun v => (R5 n f).testBit (setDig n t 4 v)) =
      R5 n (fun a b c _ e => (List.range n).any fun v => f a b c v e) := by
  conv => rhs; unfold R5
  apply maskOf_ext; intro t ht
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, rfl⟩ := enc5_of_lt ht
  rw [e5d1 ha, e5d2 ha hb, e5d3 ha hb hc, e5d5 ha hb hc hd he]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩; rw [e5s4 v ha hb hc hd, tb_R5 f ha hb hc hv he] at h; exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, by rw [e5s4 v ha hb hc hd, tb_R5 f ha hb hc hv he]; exact h⟩

abbrev K5 (n : Nat) (b : Bool) : Nat := R5 n (fun _ _ _ _ _ => b)

theorem getRel_rm (V : Nat → Nat) (j i : Nat) :
    getRel ((List.range j).map V) i = if i - 1 < j then V (i - 1) else 0 := by
  unfold getRel
  split
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem fold_gen (n m : Nat) (prv : List Nat) (rule : Nat → Rule) (V : Nat → Nat) :
    ∀ L, (∀ j, j < L → evalRule n 5 m prv ((List.range j).map V) (rule j) = V j) →
    List.foldl (fun cur rl => cur ++ [evalRule n 5 m prv cur rl]) [] ((List.range L).map rule) =
      (List.range L).map V := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro h
    rw [List.range_succ, List.map_append, List.foldl_append, ih (fun j hj => h j (by omega))]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [h L (by omega)]
    simp [List.map_append]

def preRule : Nat → Rule
  | 0 => .eq 1 1 | 1 => .not 1 | 2 => .prev 1 | 3 => .not 3 | 4 => .prev 22
  | 5 => .eq 1 3 | 6 => .eq 2 4 | 7 => .and 6 7 | 8 => .and 5 8 | 9 => .ex 1 9 | 10 => .ex 2 10
  | 11 => .lt 3 1 | 12 => .eq 3 1 | 13 => .lt 4 2 | 14 => .and 13 14 | 15 => .or 12 15
  | 16 => .not 11 | 17 => .and 16 17 | 18 => .ex 3 18 | 19 => .ex 4 19 | 20 => .not 20
  | 21 => .or 5 21 | 22 => .not 5 | 23 => .and 22 23 | 24 => .E 1 2 | 25 => .and 24 25
  | 26 => .ex 1 26 | 27 => .ex 2 27 | 28 => .not 25 | 29 => .and 24 29 | 30 => .ex 1 30
  | 31 => .ex 2 31 | 32 => .ex 1 24 | 33 => .ex 2 33 | 34 => .not 34 | _ => .eq 1 1

def preV (n m c : Nat) (started : Bool) : Nat → Nat
  | 0 => K5 n true
  | 1 => K5 n false
  | 2 => K5 n started
  | 3 => K5 n (!started)
  | 4 => R5 n fun x y _ _ _ => decide (x * n + y < c)
  | 5 => R5 n fun x _ z _ _ => x == z
  | 6 => R5 n fun _ y _ w _ => y == w
  | 7 => R5 n fun x y z w _ => (x == z) && (y == w)
  | 8 => R5 n fun x y z w _ => decide (x * n + y < c) && ((x == z) && (y == w))
  | 9 => R5 n fun _ y z w _ => decide (z * n + y < c) && (y == w)
  | 10 => R5 n fun _ _ z w _ => decide (z * n + w < c)
  | 11 => R5 n fun x _ z _ _ => decide (z < x)
  | 12 => R5 n fun x _ z _ _ => z == x
  | 13 => R5 n fun _ y _ w _ => decide (w < y)
  | 14 => R5 n fun x y z w _ => (z == x) && decide (w < y)
  | 15 => R5 n fun x y z w _ => decide (z < x) || ((z == x) && decide (w < y))
  | 16 => R5 n fun _ _ z w _ => !decide (z * n + w < c)
  | 17 => R5 n fun x y z w _ => (decide (z < x) || ((z == x) && decide (w < y))) && !decide (z * n + w < c)
  | 18 => R5 n fun x y _ w _ => (List.range n).any fun v =>
      (decide (v < x) || ((v == x) && decide (w < y))) && !decide (v * n + w < c)
  | 19 => R5 n fun x y _ _ _ => decide (c < x * n + y)
  | 20 => R5 n fun x y _ _ _ => !decide (c < x * n + y)
  | 21 => R5 n fun x y _ _ _ => decide (x * n + y < c + 1)
  | 22 => R5 n fun x y _ _ _ => !decide (x * n + y < c)
  | 23 => R5 n fun x y _ _ _ => (x * n + y == c)
  | 24 => R5 n fun x y _ _ _ => adj m x y
  | 25 => R5 n fun x y _ _ _ => (x * n + y == c) && adj m x y
  | 26 => R5 n fun _ y _ _ _ => (List.range n).any fun v => (v * n + y == c) && adj m v y
  | 27 => K5 n (decide (c < n * n) && adj m (c / n) (c % n))
  | 28 => R5 n fun x y _ _ _ => !adj m x y
  | 29 => R5 n fun x y _ _ _ => (x * n + y == c) && !adj m x y
  | 30 => R5 n fun _ y _ _ _ => (List.range n).any fun v => (v * n + y == c) && !adj m v y
  | 31 => K5 n (decide (c < n * n) && !adj m (c / n) (c % n))
  | 32 => R5 n fun _ y _ _ _ => (List.range n).any fun v => (v * n + y == c)
  | 33 => K5 n (decide (c < n * n))
  | 34 => K5 n (!decide (c < n * n))
  | _ => 0

theorem lex_iff {n x y z w : Nat} (hy : y < n) (hw : w < n) :
    (z < x ∨ (z = x ∧ w < y)) ↔ z * n + w < x * n + y := by
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · have : (z + 1) * n ≤ x * n := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · omega
  · intro h
    rcases Nat.lt_trichotomy z x with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (x + 1) * n ≤ z * n := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem cell_iff {n c : Nat} (p : Nat → Nat → Prop) :
    (∃ y, y < n ∧ ∃ x, x < n ∧ x * n + y = c ∧ p x y) ↔ (c < n * n ∧ p (c / n) (c % n)) := by
  constructor
  · rintro ⟨y, hy, x, hx, rfl, h⟩
    have h1 : (x * n + y) / n = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, Nat.zero_add]
    have h2 : (x * n + y) % n = y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    refine ⟨?_, by rw [h1, h2]; exact h⟩
    have : (x + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hx
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · rintro ⟨hc, h⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hc
      · exact h0
    refine ⟨c % n, Nat.mod_lt _ hn, c / n, ?_, ?_, h⟩
    · rw [Nat.div_lt_iff_lt_mul hn]; exact hc
    · have := Nat.div_add_mod c n; rw [Nat.mul_comm] at this; exact this

section pre
variable (n m c : Nat) (started : Bool) (prv : List Nat)
  (h1 : getRel prv 1 = K5 n started)
  (h22 : getRel prv 22 = R5 n fun x y _ _ _ => decide (x * n + y < c))
include h1 h22

theorem pre_ok (hn : 1 ≤ n) : ∀ j, j < 35 →
    evalRule n 5 m prv ((List.range j).map (preV n m c started)) (preRule j) = preV n m c started j := by
  intro j hj
  interval_cases j <;> simp only [preRule, preV, evalRule, getRel_rm, h1, h22] <;> (try norm_num) <;>
    (try simp only [R_and, R_or, R_not, R_ex1, R_ex2, R_ex3, R_ex4]) <;> (try rfl)
  all_goals (apply R5_ext; intro a b c' d e ha hb hc hd he; apply Bool.eq_iff_iff.mpr)
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨v, -, h1, rfl, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨c', hc, h1, rfl, h2⟩
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨v, -, h1, rfl⟩; exact h1
    · intro h; exact ⟨d, hd, h, rfl⟩
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨w, hw, v, hv, h1, h2⟩
      have := (lex_iff hb hw).1 h1
      omega
    · intro h
      have hc2 : c < n * n := by
        have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hdm := Nat.div_add_mod' c n
      obtain ⟨y, hy, x, hx, hxy, hp⟩ := (cell_iff (n := n) (c := c)
        (fun x y => (x < a ∨ (x = a ∧ y < b)) ∧ ¬ (x * n + y < c))).2
        ⟨hc2, (lex_iff hb (Nat.mod_lt _ (by omega))).2 (by omega), by omega⟩
      exact ⟨y, hy, x, hx, hp⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
    omega
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact cell_iff (fun x y => adj m x y = true)
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact cell_iff (fun x y => (!adj m x y) = true)
  · simp only [List.any_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    have := cell_iff (n := n) (c := c) (fun _ _ => True)
    simpa using this

end pre

structure Prm where
  k : Nat
  st : Nat
  δ : Nat → Bool → Nat
  acc : Nat → Bool

structure Sem where
  started : Bool
  S : Nat → Bool
  s1 : Bool
  s0 : Bool
  nt : Bool

def SIDX (D : Prm) (q : Nat) : Nat := 36 + 4 * D.k + (2 * D.k + 1) * q + 2 * D.k
def HH (D : Prm) : Nat := 4 * D.k + (2 * D.k + 1) * D.k
def LL (D : Prm) : Nat := 35 + HH D + D.k + 1

def sr (D : Prm) (s : Nat) : Rule :=
  if s < 4 * D.k then
    match s % 4 with
    | 0 => .prev (SIDX D (s / 4))
    | 1 => .or (35 + s) (if s / 4 = D.st then 4 else 2)
    | 2 => .and (35 + s) 28
    | _ => .and (34 + s) 32
  else if s < HH D then
    match (s - 4 * D.k) % (2 * D.k + 1) with
    | 0 => .and (37 + 4 * ((s - 4 * D.k) / (2 * D.k + 1))) 35
    | v + 1 => if v % 2 = 0 then
          .or (35 + s) (if D.δ (v / 2) true = (s - 4 * D.k) / (2 * D.k + 1) then 38 + 4 * (v / 2) else 2)
        else .or (35 + s) (if D.δ (v / 2) false = (s - 4 * D.k) / (2 * D.k + 1) then 39 + 4 * (v / 2) else 2)
  else
    match s - HH D with
    | 0 => .not 1
    | w + 1 => .or (35 + s) (if D.acc w then SIDX D w else 2)

def rule (D : Prm) (j : Nat) : Rule := if j < 35 then preRule j else sr D (j - 35)
def rules (D : Prm) : List Rule := (List.range (LL D)).map (rule D)

def P (D : Prm) (Z : Sem) (p : Nat) : Bool := Z.S p || (!Z.started && (p == D.st))
def vA (D : Prm) (Z : Sem) (p r : Nat) : Bool :=
  match r with
  | 0 => Z.S p
  | 1 => P D Z p
  | 2 => P D Z p && Z.s1
  | _ => P D Z p && Z.s0
def term (D : Prm) (Z : Sem) (q v : Nat) : Bool :=
  if v % 2 = 0 then (D.δ (v / 2) true == q) && (P D Z (v / 2) && Z.s1)
  else (D.δ (v / 2) false == q) && (P D Z (v / 2) && Z.s0)
def vB (D : Prm) (Z : Sem) (q u : Nat) : Bool := (P D Z q && Z.nt) || (List.range u).any (term D Z q)
def vC (D : Prm) (Z : Sem) (v : Nat) : Bool := (List.range v).any fun w => D.acc w && vB D Z w (2 * D.k)
def vb (D : Prm) (Z : Sem) (s : Nat) : Bool :=
  if s < 4 * D.k then vA D Z (s / 4) (s % 4)
  else if s < HH D then vB D Z ((s - 4 * D.k) / (2 * D.k + 1)) ((s - 4 * D.k) % (2 * D.k + 1))
  else vC D Z (s - HH D)

def V (n m c : Nat) (D : Prm) (Z : Sem) (j : Nat) : Nat :=
  if j < 35 then preV n m c Z.started j else K5 n (vb D Z (j - 35))

theorem qbound {k q : Nat} (hq : q < k) : (2 * k + 1) * q + (2 * k + 1) ≤ (2 * k + 1) * k := by
  have := Nat.mul_le_mul_left (2 * k + 1) (show q + 1 ≤ k by omega)
  rw [Nat.mul_add, Nat.mul_one] at this; exact this

theorem decB {k q u : Nat} (hu : u < 2 * k + 1) :
    ((2 * k + 1) * q + u) / (2 * k + 1) = q ∧ ((2 * k + 1) * q + u) % (2 * k + 1) = u := by
  constructor
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

theorem vb_A (D : Prm) (Z : Sem) {p r : Nat} (hp : p < D.k) (hr : r < 4) :
    vb D Z (4 * p + r) = vA D Z p r := by
  unfold vb
  rw [if_pos (by omega)]
  congr 1 <;> omega

theorem vb_B (D : Prm) (Z : Sem) {q u : Nat} (hq : q < D.k) (hu : u < 2 * D.k + 1) :
    vb D Z (4 * D.k + (2 * D.k + 1) * q + u) = vB D Z q u := by
  have hb := qbound hq
  unfold vb
  rw [if_neg (by omega), if_pos (by unfold HH; omega)]
  have e : 4 * D.k + (2 * D.k + 1) * q + u - 4 * D.k = (2 * D.k + 1) * q + u := by omega
  rw [e, (decB hu).1, (decB hu).2]

theorem vb_C (D : Prm) (Z : Sem) {v : Nat} :
    vb D Z (HH D + v) = vC D Z v := by
  unfold vb
  have : 4 * D.k ≤ HH D := by unfold HH; omega
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem gR_suf (n m c : Nat) (D : Prm) (Z : Sem) {s i : Nat} (h1 : 36 ≤ i) (h2 : i ≤ 35 + s) :
    getRel ((List.range (35 + s)).map (V n m c D Z)) i = K5 n (vb D Z (i - 36)) := by
  rw [getRel_rm, if_pos (by omega)]
  unfold V
  rw [if_neg (by omega)]
  congr 2

theorem gR_pre (n m c : Nat) (D : Prm) (Z : Sem) {s i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ 35) :
    getRel ((List.range (35 + s)).map (V n m c D Z)) i = preV n m c Z.started (i - 1) := by
  rw [getRel_rm, if_pos (by omega)]
  unfold V
  rw [if_pos (by omega)]

theorem K5_and (n : Nat) (a b : Bool) : K5 n a &&& K5 n b = K5 n (a && b) := R_and n _ _
theorem K5_or (n : Nat) (a b : Bool) : K5 n a ||| K5 n b = K5 n (a || b) := R_or n _ _
theorem K5_not (n : Nat) (a : Bool) : (2 ^ (n ^ 5) - 1) ^^^ K5 n a = K5 n (!a) := R_not n _

theorem term_split (D : Prm) (Z : Sem) (q v : Nat) :
    K5 n (if v % 2 = 0 then (if D.δ (v / 2) true = q then P D Z (v / 2) && Z.s1 else false)
      else (if D.δ (v / 2) false = q then P D Z (v / 2) && Z.s0 else false)) = K5 n (term D Z q v) := by
  unfold term
  by_cases h1 : v % 2 = 0
  · simp only [h1, if_true]; by_cases h2 : D.δ (v / 2) true = q <;> simp [h2, beq_eq_false_iff_ne.mpr]
  · simp only [h1, if_false]; by_cases h2 : D.δ (v / 2) false = q <;> simp [h2, beq_eq_false_iff_ne.mpr]

section suf
variable (n m c : Nat) (D : Prm) (Z : Sem) (prv : List Nat)
  (hS : ∀ p, p < D.k → getRel prv (SIDX D p) = K5 n (Z.S p))
  (h27 : preV n m c Z.started 27 = K5 n Z.s1)
  (h31 : preV n m c Z.started 31 = K5 n Z.s0)
  (h34 : preV n m c Z.started 34 = K5 n Z.nt)
include hS h27 h31 h34

theorem suf_ok : ∀ s, s < HH D + D.k + 1 →
    evalRule n 5 m prv ((List.range (35 + s)).map (V n m c D Z)) (sr D s) = K5 n (vb D Z s) := by
  intro s hs
  by_cases hA : s < 4 * D.k
  · obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 4 ∧ s = 4 * p + r := ⟨s / 4, s % 4, by omega, by omega⟩
    have hp : p < D.k := by omega
    have e1 : (4 * p + r) / 4 = p := by omega
    have e2 : (4 * p + r) % 4 = r := by omega
    rw [vb_A D Z hp hr]
    unfold sr
    rw [if_pos hA, e1, e2]
    interval_cases r
    · simp only [evalRule, vA]; exact hS p hp
    · simp only [evalRule, vA, P]
      rw [gR_suf n m c D Z (by omega) (by omega), show 35 + (4 * p + 1) - 36 = 4 * p + 0 by omega,
        vb_A D Z hp (by omega)]
      by_cases hst : p = D.st
      · rw [if_pos hst, gR_pre n m c D Z (by omega) (by omega)]
        simp only [preV, K5_or, vA, hst, beq_self_eq_true, Bool.and_true]
      · rw [if_neg hst, gR_pre n m c D Z (by omega) (by omega)]
        simp only [preV, K5_or, vA, Bool.or_false]
        have : (p == D.st) = false := by simpa using hst
        simp [this]
    · simp only [evalRule, vA]
      rw [gR_suf n m c D Z (by omega) (by omega), show 35 + (4 * p + 2) - 36 = 4 * p + 1 by omega,
        vb_A D Z hp (by omega), gR_pre n m c D Z (by omega) (by omega)]
      simp only [Nat.add_one_sub_one, h27, K5_and, vA]
    · simp only [evalRule, vA]
      rw [gR_suf n m c D Z (by omega) (by omega), show 34 + (4 * p + 3) - 36 = 4 * p + 1 by omega,
        vb_A D Z hp (by omega), gR_pre n m c D Z (by omega) (by omega)]
      simp only [Nat.add_one_sub_one, h31, K5_and, vA]
  by_cases hB : s < HH D
  · obtain ⟨q, u, hu, rfl⟩ : ∃ q u, u < 2 * D.k + 1 ∧ s = 4 * D.k + (2 * D.k + 1) * q + u :=
      ⟨(s - 4 * D.k) / (2 * D.k + 1), (s - 4 * D.k) % (2 * D.k + 1), Nat.mod_lt _ (by omega), by
        have := Nat.div_add_mod (s - 4 * D.k) (2 * D.k + 1); omega⟩
    have hq : q < D.k := by
      by_contra hq
      have := Nat.mul_le_mul_left (2 * D.k + 1) (show D.k ≤ q by omega)
      unfold HH at hB; omega
    have hb := qbound hq
    rw [vb_B D Z hq hu]
    have e : 4 * D.k + (2 * D.k + 1) * q + u - 4 * D.k = (2 * D.k + 1) * q + u := by omega
    unfold sr
    rw [if_neg hA, if_pos hB, e, (decB hu).1, (decB hu).2]
    rcases u with _ | v
    · simp only [evalRule]
      rw [gR_suf n m c D Z (by omega) (by omega), show 37 + 4 * q - 36 = 4 * q + 1 by omega,
        vb_A D Z hq (by omega), gR_pre n m c D Z (by omega) (by omega)]
      simp only [Nat.add_one_sub_one, h34, K5_and, vA, vB, List.range_zero, List.any_nil, Bool.or_false]
    · have hi : v / 2 < D.k := by omega
      generalize hs' : 4 * D.k + (2 * D.k + 1) * q + (v + 1) = s at *
      have hprev : getRel ((List.range (35 + s)).map (V n m c D Z)) (35 + s) = K5 n (vB D Z q v) := by
        rw [gR_suf n m c D Z (by omega) (by omega), show 35 + s - 36 = 4 * D.k + (2 * D.k + 1) * q + v by omega,
          vb_B D Z hq (by omega)]
      have hN1 : getRel ((List.range (35 + s)).map (V n m c D Z)) (38 + 4 * (v / 2)) =
          K5 n (P D Z (v / 2) && Z.s1) := by
        rw [gR_suf n m c D Z (by omega) (by omega), show 38 + 4 * (v / 2) - 36 = 4 * (v / 2) + 2 by omega,
          vb_A D Z hi (by omega)]; rfl
      have hN0 : getRel ((List.range (35 + s)).map (V n m c D Z)) (39 + 4 * (v / 2)) =
          K5 n (P D Z (v / 2) && Z.s0) := by
        rw [gR_suf n m c D Z (by omega) (by omega), show 39 + 4 * (v / 2) - 36 = 4 * (v / 2) + 3 by omega,
          vb_A D Z hi (by omega)]; rfl
      have hE : getRel ((List.range (35 + s)).map (V n m c D Z)) 2 = K5 n false := by
        rw [gR_pre n m c D Z (by omega) (by omega)]; rfl
      have hsucc : vB D Z q (v + 1) = (vB D Z q v || term D Z q v) := by
        unfold vB; simp [List.range_succ, List.any_append, Bool.or_assoc]
      rw [hsucc]
      simp only []
      by_cases h1 : v % 2 = 0
      · rw [if_pos h1]
        by_cases h2 : D.δ (v / 2) true = q
        · rw [if_pos h2]; simp only [evalRule]; rw [hprev, hN1, K5_or]; simp [term, h1, h2]
        · rw [if_neg h2]; simp only [evalRule]; rw [hprev, hE, K5_or]
          simp [term, h1, h2, beq_eq_false_iff_ne.mpr]
      · rw [if_neg h1]
        by_cases h2 : D.δ (v / 2) false = q
        · rw [if_pos h2]; simp only [evalRule]; rw [hprev, hN0, K5_or]; simp [term, h1, h2]
        · rw [if_neg h2]; simp only [evalRule]; rw [hprev, hE, K5_or]
          simp [term, h1, h2, beq_eq_false_iff_ne.mpr]
  · have hH : 4 * D.k ≤ HH D := by unfold HH; omega
    obtain ⟨v, rfl⟩ : ∃ v, s = HH D + v := ⟨s - HH D, by omega⟩
    rw [vb_C D Z]
    unfold sr
    rw [if_neg hA, if_neg hB, Nat.add_sub_cancel_left]
    rcases v with _ | w
    · simp only [evalRule]
      rw [gR_pre n m c D Z (by omega) (by omega)]
      simp only [preV, K5_not, vC, List.range_zero, List.any_nil, Bool.not_true]
    · have hw : w < D.k := by omega
      have hb := qbound hw
      generalize hs' : HH D + (w + 1) = s at *
      have hprev : getRel ((List.range (35 + s)).map (V n m c D Z)) (35 + s) = K5 n (vC D Z w) := by
        rw [gR_suf n m c D Z (by omega) (by omega), show 35 + s - 36 = HH D + w by omega, vb_C D Z]
      have hSw : getRel ((List.range (35 + s)).map (V n m c D Z)) (SIDX D w) = K5 n (vB D Z w (2 * D.k)) := by
        rw [gR_suf n m c D Z (by unfold SIDX; omega) (by unfold SIDX; unfold HH at hs'; omega),
          show SIDX D w - 36 = 4 * D.k + (2 * D.k + 1) * w + 2 * D.k by unfold SIDX; omega,
          vb_B D Z hw (by omega)]
      have hE : getRel ((List.range (35 + s)).map (V n m c D Z)) 2 = K5 n false := by
        rw [gR_pre n m c D Z (by omega) (by omega)]; rfl
      have hsucc : vC D Z (w + 1) = (vC D Z w || (D.acc w && vB D Z w (2 * D.k))) := by
        unfold vC; simp [List.range_succ, List.any_append]
      rw [hsucc]
      simp only []
      by_cases ha : D.acc w = true
      · rw [if_pos ha]; simp only [evalRule]; rw [hprev, hSw, K5_or, ha, Bool.true_and]
      · rw [if_neg ha]; simp only [evalRule]; rw [hprev, hE, K5_or]
        simp [ha]

end suf

def mkZ (n m c : Nat) (started : Bool) (S : Nat → Bool) : Sem :=
  ⟨started, S, decide (c < n * n) && adj m (c / n) (c % n), decide (c < n * n) && !adj m (c / n) (c % n),
    !decide (c < n * n)⟩

theorem round_eq (n m c : Nat) (hn : 1 ≤ n) (D : Prm) (started : Bool) (S : Nat → Bool) (prv : List Nat)
    (h1 : getRel prv 1 = K5 n started)
    (h22 : getRel prv 22 = R5 n fun x y _ _ _ => decide (x * n + y < c))
    (hS : ∀ p, p < D.k → getRel prv (SIDX D p) = K5 n (S p)) :
    UniformTemplate.round n 5 m (rules D) prv = (List.range (LL D)).map (V n m c D (mkZ n m c started S)) := by
  unfold UniformTemplate.round rules
  apply fold_gen
  intro j hj
  by_cases hj35 : j < 35
  · have e : (List.range j).map (V n m c D (mkZ n m c started S)) = (List.range j).map (preV n m c started) := by
      apply List.map_congr_left; intro i hi
      rw [List.mem_range] at hi
      unfold V; rw [if_pos (by omega)]; rfl
    rw [e]
    unfold rule V; rw [if_pos hj35, if_pos hj35]
    exact pre_ok n m c started prv h1 h22 hn j hj35
  · obtain ⟨s, rfl⟩ : ∃ s, j = 35 + s := ⟨j - 35, by omega⟩
    unfold rule
    rw [if_neg hj35, Nat.add_sub_cancel_left]
    conv => rhs; unfold V; rw [if_neg hj35, Nat.add_sub_cancel_left]
    exact suf_ok n m c D (mkZ n m c started S) prv hS rfl rfl rfl s (by unfold LL at hj; omega)

def word (n m : Nat) : List Bool := (List.range (n * n)).map (fun i => adj m (i / n) (i % n))

def cur (D : Prm) (n m j : Nat) : Nat := ((word n m).take j).foldl D.δ D.st

theorem cur_succ (D : Prm) (n m j : Nat) :
    cur D n m (j + 1) = if j < n * n then D.δ (cur D n m j) (adj m (j / n) (j % n)) else cur D n m j := by
  unfold cur
  rw [List.take_succ]
  split
  · rename_i h
    have : (word n m)[j]? = some (adj m (j / n) (j % n)) := by
      unfold word; simp [h]
    rw [this]; simp [List.foldl_append]
  · rename_i h
    have : (word n m)[j]? = none := by
      unfold word; simp; omega
    rw [this]; simp

theorem cur_lt (D : Prm) (hst : D.st < D.k) (hδ : ∀ p b, p < D.k → D.δ p b < D.k) (n m : Nat) :
    ∀ j, cur D n m j < D.k := by
  intro j
  induction j with
  | zero => simpa [cur] using hst
  | succ j ih => rw [cur_succ]; split <;> [exact hδ _ _ ih; exact ih]

theorem vB_state (D : Prm) (Z : Sem) (x : Nat) (hP : ∀ p, p < D.k → P D Z p = (p == x)) (hx : x < D.k)
    (live b : Bool) (h1 : Z.s1 = (live && b)) (h0 : Z.s0 = (live && !b)) (hnt : Z.nt = !live)
    (q : Nat) (hq : q < D.k) :
    vB D Z q (2 * D.k) = (q == if live then D.δ x b else x) := by
  unfold vB
  rw [hP q hq, hnt]
  cases live
  · have : ∀ v, term D Z q v = false := by
      intro v; unfold term; rw [h1, h0]; split <;> simp
    simp [this]
  · simp only [Bool.not_true, Bool.and_false, Bool.false_or, if_true]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨v, hv, ht⟩
      unfold term at ht
      rw [hP (v / 2) (by omega)] at ht
      split at ht
      · simp only [Bool.and_eq_true, beq_iff_eq, h1, Bool.true_and] at ht
        obtain ⟨h2, h3, h4⟩ := ht
        rw [← h3, h4, h2]
      · simp only [Bool.and_eq_true, beq_iff_eq, h0, Bool.true_and, Bool.not_eq_true'] at ht
        obtain ⟨h2, h3, h4⟩ := ht
        rw [← h3, h4, h2]
    · intro hq'
      cases b
      · refine ⟨2 * x + 1, by omega, ?_⟩
        unfold term
        rw [if_neg (by omega), show (2 * x + 1) / 2 = x by omega, hP x hx, h0]
        simp [hq']
      · refine ⟨2 * x, by omega, ?_⟩
        unfold term
        rw [if_pos (by omega), show (2 * x) / 2 = x by omega, hP x hx, h1]
        simp [hq']

def Inv (D : Prm) (n m j : Nat) (prv : List Nat) : Prop :=
  getRel prv 1 = K5 n (j != 0) ∧ getRel prv 22 = (R5 n fun x y _ _ _ => decide (x * n + y < j)) ∧
  ∀ p, p < D.k → getRel prv (SIDX D p) = K5 n ((j != 0) && (p == cur D n m j))

theorem V_suf (n m c : Nat) (D : Prm) (Z : Sem) (i : Nat) (hi : 35 ≤ i) :
    V n m c D Z i = K5 n (vb D Z (i - 35)) := by
  unfold V; rw [if_neg (by omega)]

theorem inv_round (D : Prm) (hst : D.st < D.k) (hδ : ∀ p b, p < D.k → D.δ p b < D.k)
    (n m : Nat) (hn : 1 ≤ n) (j : Nat) (prv : List Nat) (h : Inv D n m j prv) :
    Inv D n m (j + 1) (UniformTemplate.round n 5 m (rules D) prv) ∧
    getRel (UniformTemplate.round n 5 m (rules D) prv) (LL D) =
      K5 n (D.acc (cur D n m (j + 1))) := by
  obtain ⟨h1, h22, hS⟩ := h
  rw [round_eq n m j hn D _ _ prv h1 h22 hS]
  set Z := mkZ n m j (j != 0) (fun p => (j != 0) && (p == cur D n m j)) with hZ
  have hx := cur_lt D hst hδ n m j
  have hP : ∀ p, p < D.k → P D Z p = (p == cur D n m j) := by
    intro p _
    simp only [P, hZ, mkZ]
    by_cases hj : j = 0
    · subst hj; simp [cur]
    · have : (j != 0) = true := by simpa using hj
      rw [this]; simp
  have hB : ∀ q, q < D.k → vB D Z q (2 * D.k) = (q == cur D n m (j + 1)) := by
    intro q hq
    rw [vB_state D Z (cur D n m j) hP hx (decide (j < n * n)) (adj m (j / n) (j % n)) rfl rfl rfl q hq,
      cur_succ]
    by_cases hj : j < n * n <;> simp [hj]
  have hLL : 36 ≤ LL D := by unfold LL; omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [getRel_rm, if_pos (by omega)]; unfold V; rw [if_pos (by omega)]; simp [preV]
  · rw [getRel_rm, if_pos (by omega)]; unfold V; rw [if_pos (by omega)]; rfl
  · intro p hp
    have hb := qbound hp
    rw [getRel_rm, if_pos (by unfold SIDX LL HH; omega), V_suf _ _ _ _ _ _ (by unfold SIDX; omega),
      show SIDX D p - 1 - 35 = 4 * D.k + (2 * D.k + 1) * p + 2 * D.k by unfold SIDX; omega,
      vb_B D Z hp (by omega), hB p hp]
    simp
  · rw [getRel_rm, if_pos (by omega), V_suf _ _ _ _ _ _ (by omega),
      show LL D - 1 - 35 = HH D + D.k by unfold LL; omega, vb_C]
    congr 1
    have hc := cur_lt D hst hδ n m (j + 1)
    unfold vC
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, ha, hv⟩
      rw [hB w hw] at hv
      simp only [beq_iff_eq] at hv
      rw [← hv]; exact ha
    · intro ha
      exact ⟨_, hc, ha, by rw [hB _ hc]; simp⟩

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 5 m rl (k + 1) s = UniformTemplate.round n 5 m rl (iter n 5 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 5 m rl s)

theorem inv_iter (D : Prm) (hst : D.st < D.k) (hδ : ∀ p b, p < D.k → D.δ p b < D.k)
    (n m : Nat) (hn : 1 ≤ n) : ∀ j, Inv D n m j (iter n 5 m (rules D) j ((rules D).map fun _ => 0)) := by
  intro j
  induction j with
  | zero =>
    have h0 : ∀ i, getRel ((rules D).map fun _ => 0) i = 0 := by
      intro i; unfold getRel
      rw [List.getD_eq_getElem?_getD]
      cases h : ((rules D).map fun _ => (0 : Nat))[i - 1]? with
      | none => rfl
      | some v =>
        simp only [List.getElem?_map, Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h; rfl
    have hK : K5 n false = 0 := maskOf_false _
    refine ⟨?_, ?_, ?_⟩
    · simp only [iter, h0]; simpa using hK.symm
    · simp only [iter, h0]
      rw [eq_comm]
      calc R5 n (fun x y _ _ _ => decide (x * n + y < 0)) = maskOf (n ^ 5) (fun _ => false) := by
            unfold R5; apply maskOf_ext; intro t _; simp
        _ = 0 := maskOf_false _
    · intro p _; simp only [iter, h0]; simpa using hK.symm
  | succ j ih =>
    rw [iter_succ']
    exact (inv_round D hst hδ n m hn j _ ih).1

theorem K5_full (n : Nat) (hn : 1 ≤ n) (b : Bool) : (K5 n b == 2 ^ (n ^ 5) - 1) = b := by
  cases b
  · have : K5 n false = 0 := maskOf_false _
    rw [this]
    have : 2 ≤ 2 ^ (n ^ 5) := by
      have : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ hn
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n ^ 5) := Nat.pow_le_pow_right (by omega) this
    simp only [beq_eq_false_iff_ne]; omega
  · simp only [beq_iff_eq]
    unfold K5 R5
    rw [maskOf_full]; intro _ _; rfl

theorem answer_eq (D : Prm) (hst : D.st < D.k) (hδ : ∀ p b, p < D.k → D.δ p b < D.k)
    (n m : Nat) (hn : 1 ≤ n) :
    answer n 5 m (rules D) = D.acc ((word n m).foldl D.δ D.st) := by
  have hlen : (rules D).length = LL D := by simp [rules]
  have hpow : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ hn
  have hR : LL D * n ^ 5 = (LL D * n ^ 5 - 1) + 1 := by
    have : 1 ≤ LL D * n ^ 5 := Nat.one_le_iff_ne_zero.mpr (by unfold LL; positivity)
    omega
  unfold answer
  simp only [hlen]
  rw [hR, iter_succ', (inv_round D hst hδ n m hn _ _ (inv_iter D hst hδ n m hn _)).2, ← hR, K5_full n hn]
  congr 1
  unfold cur
  rw [List.take_of_length_le]
  have : n * n ≤ n ^ 5 := by
    calc n * n = n ^ 2 := by ring
      _ ≤ n ^ 5 := Nat.pow_le_pow_right hn (by norm_num)
  have : n ^ 5 ≤ LL D * n ^ 5 := Nat.le_mul_of_pos_left _ (by unfold LL; omega)
  simp [word]; omega

theorem wfAux_append (r d : Nat) (o : Bool) : ∀ (l1 l2 : List Rule) (j : Nat),
    wfAux r d o j (l1 ++ l2) = (wfAux r d o j l1 && wfAux r d o (j + l1.length) l2) := by
  intro l1
  induction l1 with
  | nil => intro l2 j; simp [wfAux]
  | cons x l ih =>
    intro l2 j
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j + 1 + l.length = j + (l.length + 1) by omega]

theorem wf_range (r d : Nat) (o : Bool) (rule : Nat → Rule) : ∀ L,
    (∀ j, j < L → wfAux r d o j [rule j] = true) → wfAux r d o 0 ((List.range L).map rule) = true := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro h
    rw [List.range_succ, List.map_append, wfAux_append, ih (fun j hj => h j (by omega))]
    simp only [List.length_map, List.length_range, Nat.zero_add, List.map_cons, List.map_nil,
      Bool.true_and]
    exact h L (by omega)

theorem wf_suf (D : Prm) (s : Nat) (hs : s < HH D + D.k + 1) :
    wfAux 5 (LL D) true (35 + s) [sr D s] = true := by
  unfold sr
  by_cases hA : s < 4 * D.k
  · rw [if_pos hA]
    have hp : s / 4 < D.k := by omega
    have hb := qbound hp
    have h4 : s % 4 < 4 := Nat.mod_lt _ (by omega)
    unfold LL HH SIDX
    split
    · simp only [wfAux, Bool.and_true, decide_eq_true_eq]; omega
    · split_ifs <;> simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] <;> omega
    · simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    · simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  by_cases hB : s < HH D
  · rw [if_neg hA, if_pos hB]
    have hq : (s - 4 * D.k) / (2 * D.k + 1) < D.k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; unfold HH at hB
      rw [Nat.mul_comm D.k]; omega
    have hu : (s - 4 * D.k) % (2 * D.k + 1) < 2 * D.k + 1 := Nat.mod_lt _ (by omega)
    split
    · simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    · rename_i v hv
      rw [hv] at hu
      split_ifs <;> simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] <;> omega
  · rw [if_neg hA, if_neg hB]
    split
    · simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    · rename_i w hw
      have hw' : w < D.k := by omega
      have hb := qbound hw'
      unfold HH at hs hw
      unfold SIDX
      split_ifs <;> simp only [wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] <;> omega

theorem wf (D : Prm) : WellFormed 5 true (rules D) = true := by
  unfold WellFormed
  have hlen : (rules D).length = LL D := by simp [rules]
  rw [hlen]
  have hne : (rules D).isEmpty = false := by
    unfold rules LL; simp
  rw [hne, Bool.not_false, Bool.true_and]
  unfold rules
  apply wf_range
  intro j hj
  unfold rule
  by_cases hj35 : j < 35
  · rw [if_pos hj35]
    have : 35 ≤ LL D := by unfold LL; omega
    interval_cases j <;> simp [preRule, wfAux]
    all_goals omega
  · rw [if_neg hj35]
    obtain ⟨s, rfl⟩ : ∃ s, j = 35 + s := ⟨j - 35, by omega⟩
    rw [Nat.add_sub_cancel_left]
    exact wf_suf D s (by unfold LL at hj; omega)

section dfa
variable {σ : Type} [Fintype σ] (M : DFA Bool σ)

open Classical in
noncomputable def mkD : Prm :=
  ⟨Fintype.card σ, (Fintype.equivFin σ M.start : Nat),
    fun p b => if h : p < Fintype.card σ then
      ((Fintype.equivFin σ) (M.step ((Fintype.equivFin σ).symm ⟨p, h⟩) b) : Nat) else 0,
    fun w => if h : w < Fintype.card σ then decide ((Fintype.equivFin σ).symm ⟨w, h⟩ ∈ M.accept) else false⟩

theorem mkD_fold : ∀ (l : List Bool) (s : σ),
    l.foldl (mkD M).δ ((Fintype.equivFin σ s : Nat)) = (Fintype.equivFin σ (M.evalFrom s l) : Nat) := by
  intro l
  induction l with
  | nil => intro s; rfl
  | cons b l ih =>
    intro s
    rw [List.foldl_cons]
    have : (mkD M).δ ((Fintype.equivFin σ s : Nat)) b = (Fintype.equivFin σ (M.step s b) : Nat) := by
      simp only [mkD, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
    rw [this, ih]
    rfl

theorem main_dfa (n m : Nat) (hn : 1 ≤ n) :
    answer n 5 m (rules (mkD M)) = true ↔
      (List.range (n * n)).map (fun i => adj m (i / n) (i % n)) ∈ M.accepts := by
  rw [answer_eq (mkD M) (by simp [mkD]) (by intro p b hp; have hp' : p < Fintype.card σ := hp; simp [mkD, hp']) n m hn]
  have h1 : (mkD M).st = (Fintype.equivFin σ M.start : Nat) := rfl
  rw [h1, mkD_fold, DFA.mem_accepts]
  unfold word DFA.eval
  simp [mkD]

end dfa

end PEqualNP.Outside.L_lib_24716

theorem PEqualNP.Outside.L_lib_24716 : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (M : DFA Bool σ),
  ∃ T : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 5 true T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    (PEqualNP.UniformTemplate.answer n 5 m T = true ↔ (List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n)) ∈ M.accepts) := by
  intro σ _ _ M
  exact ⟨PEqualNP.Outside.L_lib_24716.rules (PEqualNP.Outside.L_lib_24716.mkD M),
    PEqualNP.Outside.L_lib_24716.wf _, fun n m hn => PEqualNP.Outside.L_lib_24716.main_dfa M n m hn⟩

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25083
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

def enc (n x y z w : Nat) : Nat := x + n * (y + n * (z + n * w))

theorem dig_eq (n t a : Nat) (_ha : 1 ≤ a) : dig n t a = t / n ^ (a - 1) % n := rfl

theorem dig_enc1 {n x y z w : Nat} (hx : x < n) : dig n (enc n x y z w) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z w : Nat} (hx : x < n) : enc n x y z w / n = y + n * (z + n * w) := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem div_enc2 {n x y z w : Nat} (hx : x < n) (hy : y < n) :
    enc n x y z w / n / n = z + n * w := by
  rw [div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy, Nat.zero_add]

theorem div_enc3 {n x y z w : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    enc n x y z w / n / n / n = w := by
  rw [div_enc2 hx hy, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hz, Nat.zero_add]

theorem dig_enc2 {n x y z w : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z w) 2 = y := by
  have : dig n (enc n x y z w) 2 = (enc n x y z w / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z w : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z w) 3 = z := by
  have : dig n (enc n x y z w) 3 = (enc n x y z w / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc2 hx hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

theorem dig_enc4 {n x y z w : Nat} (hx : x < n) (hy : y < n) (hz : z < n) (hw : w < n) :
    dig n (enc n x y z w) 4 = w := by
  have : dig n (enc n x y z w) 4 = (enc n x y z w / n / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_assoc]
  rw [this, div_enc3 hx hy hz, Nat.mod_eq_of_lt hw]

theorem setDig_enc1 {n x y z w : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z w) 1 v = enc n v y z w := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, show 1 - 1 = 0 from rfl, pow_zero, Nat.mul_one]
  omega

theorem setDig_enc2 {n x y z w : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z w) 2 v = enc n x v z w := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * (z + n * w)) = (x + n * n * (z + n * w)) + y * n := by ring
  have h2 : x + n * (v + n * (z + n * w)) = (x + n * n * (z + n * w)) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z w : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z w) 3 v = enc n x y v w := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * (z + n * w)) = (x + n * y + n ^ 3 * w) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * (v + n * w)) = (x + n * y + n ^ 3 * w) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc4 {n x y z w : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) (hw : w < n) :
    setDig n (enc n x y z w) 4 v = enc n x y z v := by
  unfold setDig
  rw [dig_enc4 hx hy hz hw]
  simp only [enc, show 4 - 1 = 3 from rfl]
  have h1 : x + n * (y + n * (z + n * w)) = (x + n * y + n ^ 2 * z) + w * n ^ 3 := by ring
  have h2 : x + n * (y + n * (z + n * v)) = (x + n * y + n ^ 2 * z) + v * n ^ 3 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z w : Nat} (hx : x < n) (hy : y < n) (hz : z < n) (hw : w < n) :
    enc n x y z w < n ^ 4 := by
  unfold enc
  have h0 : z + n * w ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show w ≤ n - 1 by omega); omega
  have h1 : y + n * (z + n * w) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h0; omega
  have h2 : x + n * (y + n * (z + n * w)) ≤ n - 1 + n * (n - 1 + n * (n - 1 + n * (n - 1))) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1 + n * (n - 1))) + 1 = n ^ 4 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 4) :
    ∃ x y z w, x < n ∧ y < n ∧ z < n ∧ w < n ∧ t = enc n x y z w := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n % n, t / n / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn,
    Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 4 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    have e3 := Nat.mod_add_div (t / n / n) n
    rw [e3, e2, e1]

def R4 (n : Nat) (f : Nat → Nat → Nat → Nat → Bool) : Nat :=
  maskOf (n ^ 4) (fun t => f (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4))

theorem R_and (n : Nat) (f g : Nat → Nat → Nat → Nat → Bool) :
    R4 n f &&& R4 n g = R4 n (fun x y z w => f x y z w && g x y z w) := by
  unfold R4; rw [and_maskOf]

theorem R_or (n : Nat) (f g : Nat → Nat → Nat → Nat → Bool) :
    R4 n f ||| R4 n g = R4 n (fun x y z w => f x y z w || g x y z w) := by
  unfold R4; rw [or_maskOf]

theorem R_not (n : Nat) (f : Nat → Nat → Nat → Nat → Bool) :
    (2 ^ (n ^ 4) - 1) ^^^ R4 n f = R4 n (fun x y z w => !f x y z w) := by
  unfold R4; rw [not_maskOf]

theorem tb_R4 {n x y z w : Nat} (f : Nat → Nat → Nat → Nat → Bool) (hx : x < n) (hy : y < n)
    (hz : z < n) (hw : w < n) : (R4 n f).testBit (enc n x y z w) = f x y z w := by
  unfold R4
  rw [tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz, dig_enc4 hx hy hz hw]
  simp [enc_lt hx hy hz hw]

theorem R_ex1 (n : Nat) (f : Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 4) (fun t => (List.range n).any fun v => (R4 n f).testBit (setDig n t 1 v)) =
      R4 n (fun x y z w => (List.range n).any fun v => f v y z w) := by
  unfold R4
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := enc_of_lt ht
  rw [dig_enc2 hx hy, dig_enc3 hx hy hz, dig_enc4 hx hy hz hw]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc1 v hx, ← R4, tb_R4 f hv hy hz hw] at h
    exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc1 v hx, ← R4, tb_R4 f hv hy hz hw]
    exact h

theorem R_ex2 (n : Nat) (f : Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 4) (fun t => (List.range n).any fun v => (R4 n f).testBit (setDig n t 2 v)) =
      R4 n (fun x y z w => (List.range n).any fun v => f x v z w) := by
  unfold R4
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc3 hx hy hz, dig_enc4 hx hy hz hw]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc2 v hx hy, ← R4, tb_R4 f hx hv hz hw] at h
    exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc2 v hx hy, ← R4, tb_R4 f hx hv hz hw]
    exact h

theorem R_ex3 (n : Nat) (f : Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 4) (fun t => (List.range n).any fun v => (R4 n f).testBit (setDig n t 3 v)) =
      R4 n (fun x y z w => (List.range n).any fun v => f x y v w) := by
  unfold R4
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc2 hx hy, dig_enc4 hx hy hz hw]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc3 v hx hy hz, ← R4, tb_R4 f hx hy hv hw] at h
    exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc3 v hx hy hz, ← R4, tb_R4 f hx hy hv hw]
    exact h

theorem R_ex4 (n : Nat) (f : Nat → Nat → Nat → Nat → Bool) :
    maskOf (n ^ 4) (fun t => (List.range n).any fun v => (R4 n f).testBit (setDig n t 4 v)) =
      R4 n (fun x y z w => (List.range n).any fun v => f x y z v) := by
  unfold R4
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hz]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc4 v hx hy hz hw, ← R4, tb_R4 f hx hy hz hv] at h
    exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [setDig_enc4 v hx hy hz hw, ← R4, tb_R4 f hx hy hz hv]
    exact h

section atoms
variable (n m : Nat)
theorem aE21 : maskOf (n ^ 4) (fun t => adj m (dig n t 2) (dig n t 1)) =
    R4 n (fun a b c d => adj m b a) := rfl
theorem aE23 : maskOf (n ^ 4) (fun t => adj m (dig n t 2) (dig n t 3)) =
    R4 n (fun a b c d => adj m b c) := rfl
theorem aE13 : maskOf (n ^ 4) (fun t => adj m (dig n t 1) (dig n t 3)) =
    R4 n (fun a b c d => adj m a c) := rfl
theorem aE12 : maskOf (n ^ 4) (fun t => adj m (dig n t 1) (dig n t 2)) =
    R4 n (fun a b c d => adj m a b) := rfl
theorem aE42 : maskOf (n ^ 4) (fun t => adj m (dig n t 4) (dig n t 2)) =
    R4 n (fun a b c d => adj m d b) := rfl
theorem aE41 : maskOf (n ^ 4) (fun t => adj m (dig n t 4) (dig n t 1)) =
    R4 n (fun a b c d => adj m d a) := rfl
theorem aE43 : maskOf (n ^ 4) (fun t => adj m (dig n t 4) (dig n t 3)) =
    R4 n (fun a b c d => adj m d c) := rfl
theorem aeq42 : maskOf (n ^ 4) (fun t => dig n t 4 == dig n t 2) =
    R4 n (fun a b c d => d == b) := rfl
theorem aeq41 : maskOf (n ^ 4) (fun t => dig n t 4 == dig n t 1) =
    R4 n (fun a b c d => d == a) := rfl
theorem aeq43 : maskOf (n ^ 4) (fun t => dig n t 4 == dig n t 3) =
    R4 n (fun a b c d => d == c) := rfl
theorem alt12 : maskOf (n ^ 4) (fun t => decide (dig n t 1 < dig n t 2)) =
    R4 n (fun a b c d => decide (a < b)) := rfl
theorem alt21 : maskOf (n ^ 4) (fun t => decide (dig n t 2 < dig n t 1)) =
    R4 n (fun a b c d => decide (b < a)) := rfl
end atoms

def T : List Rule := [Rule.E 2 1, Rule.E 2 3, Rule.E 1 3, Rule.eq 4 2, Rule.eq 4 1, Rule.eq 4 3, Rule.E 4 2, Rule.E 4 1, Rule.E 4 3, Rule.or 4 5, Rule.or 6 10, Rule.or 7 11, Rule.or 8 12, Rule.or 9 13, Rule.not 14, Rule.ex 4 15, Rule.not 16, Rule.and 1 2, Rule.and 3 18, Rule.and 17 19, Rule.ex 3 20, Rule.ex 1 21, Rule.lt 1 2, Rule.E 1 2, Rule.or 8 11, Rule.or 7 25, Rule.or 9 26, Rule.not 27, Rule.ex 4 28, Rule.not 29, Rule.and 3 24, Rule.and 2 31, Rule.and 30 32, Rule.ex 3 33, Rule.ex 2 34, Rule.and 23 35, Rule.ex 1 36, Rule.not 37, Rule.and 22 38, Rule.and 20 39, Rule.ex 3 40, Rule.ex 2 41, Rule.lt 2 1, Rule.and 22 43, Rule.ex 2 44, Rule.not 45, Rule.and 35 46, Rule.and 33 47, Rule.ex 3 48, Rule.ex 1 49, Rule.and 43 50, Rule.ex 2 51, Rule.not 52, Rule.and 42 53]

section sem
variable (n m : Nat)
def W14 (a b c d : Nat) : Bool :=
  adj m d c || (adj m d a || (adj m d b || ((d == c) || ((d == b) || (d == a)))))
def T20 (a b c : Nat) : Bool :=
  !((List.range n).any fun v => !W14 m a b c v) && (adj m a c && (adj m b a && adj m b c))
def H22 (b : Nat) : Bool := (List.range n).any fun u => (List.range n).any fun v => T20 n m u b v
def W27 (a b c d : Nat) : Bool :=
  adj m d c || (adj m d b || (adj m d a || ((d == c) || ((d == b) || (d == a)))))
def T33 (a b c : Nat) : Bool :=
  !((List.range n).any fun v => !W27 m a b c v) && (adj m b c && (adj m a c && adj m a b))
def H35 (a : Nat) : Bool := (List.range n).any fun u => (List.range n).any fun v => T33 n m a u v
def L39 (b : Nat) : Bool := H22 n m b && !((List.range n).any fun u => decide (u < b) && H35 n m u)
def G42 (a : Nat) : Bool := (List.range n).any fun u => (List.range n).any fun v => T20 n m a u v && L39 n m u
def L47 (a : Nat) : Bool := H35 n m a && !((List.range n).any fun u => H22 n m u && decide (u < a))
def G50 (b : Nat) : Bool := (List.range n).any fun u => (List.range n).any fun v => T33 n m u b v && L47 n m u
def F54 (a : Nat) : Bool := G42 n m a && !((List.range n).any fun u => decide (u < a) && G50 n m u)
end sem

theorem round_spec (n m : Nat) (prv : List Nat) :
    getRel (UniformTemplate.round n 4 m T prv) 54 = R4 n (fun a _ _ _ => F54 n m a) := by
  unfold UniformTemplate.round T
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one,
    aE21 n m, aE23 n m, aE13 n m, aE12 n m, aE42 n m, aE41 n m, aE43 n m, aeq42 n, aeq41 n,
    aeq43 n, alt12 n, alt21 n, R_and, R_or, R_not, R_ex1, R_ex2, R_ex3, R_ex4]
  rfl

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm]
  cases h : (u != v) <;> cases h' : (v != u) <;> simp_all [bne_iff_ne, ne_comm]

section sem2
variable (n m : Nat)

def DT (a b c : Nat) : Prop := adj m a b = true ∧ adj m a c = true ∧ adj m b c = true ∧
  ∀ w : ℕ, w < n → w ≠ a → w ≠ b → w ≠ c →
    (adj m w a = true ∨ adj m w b = true ∨ adj m w c = true)

theorem DT_swap (a b c : Nat) : DT n m a b c ↔ DT n m b a c := by
  unfold DT
  rw [adj_symm m a b]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h3, h2, fun w hw ha hb hc => ?_⟩
    rcases h4 w hw hb ha hc with h | h | h <;> simp [h]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h3, h2, fun w hw ha hb hc => ?_⟩
    rcases h4 w hw hb ha hc with h | h | h <;> simp [h]

theorem T20_iff (a b c : Nat) : T20 n m a b c = true ↔ DT n m a b c := by
  unfold T20 W14 DT
  rw [adj_symm m b a]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h4, h1, h2, h3⟩
    refine ⟨h2, h1, h3, fun w hw ha hb hc => ?_⟩
    have := h4 w hw
    rw [adj_symm m w a, adj_symm m w b, adj_symm m w c] at *
    tauto
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun w hw => ?_, h2, h1, h3⟩
    by_cases ha : w = a
    · tauto
    by_cases hb : w = b
    · tauto
    by_cases hc : w = c
    · tauto
    have := h4 w hw ha hb hc
    tauto

theorem T33_iff (a b c : Nat) : T33 n m a b c = true ↔ DT n m a b c := by
  unfold T33 W27 DT
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h4, h1, h2, h3⟩
    refine ⟨h3, h2, h1, fun w hw ha hb hc => ?_⟩
    have := h4 w hw
    tauto
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun w hw => ?_, h3, h2, h1⟩
    by_cases ha : w = a
    · tauto
    by_cases hb : w = b
    · tauto
    by_cases hc : w = c
    · tauto
    have := h4 w hw ha hb hc
    tauto

def HA (a : Nat) : Prop := ∃ y z : ℕ, y < n ∧ z < n ∧ DT n m a y z
def LA (a : Nat) : Prop := HA n m a ∧ ∀ u : ℕ, u < a → ¬ HA n m u
def HB (b : Nat) : Prop := ∃ x z : ℕ, x < n ∧ z < n ∧ LA n m x ∧ DT n m x b z

theorem H35_iff (a : Nat) : H35 n m a = true ↔ HA n m a := by
  unfold H35 HA
  simp only [List.any_eq_true, List.mem_range, T33_iff]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩; exact ⟨u, v, hu, hv, h⟩
  · rintro ⟨u, v, hu, hv, h⟩; exact ⟨u, hu, v, hv, h⟩

theorem H22_iff (b : Nat) : H22 n m b = true ↔ HA n m b := by
  unfold H22 HA
  simp only [List.any_eq_true, List.mem_range, T20_iff]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩; exact ⟨u, v, hu, hv, (DT_swap n m u b v).1 h⟩
  · rintro ⟨u, v, hu, hv, h⟩; exact ⟨u, hu, v, hv, (DT_swap n m u b v).2 h⟩

theorem L39_iff (b : Nat) (hb : b < n) : L39 n m b = true ↔ LA n m b := by
  unfold L39 LA
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    decide_eq_true_eq, H22_iff, Bool.not_eq_true, H35_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu h => h2 u (by omega) ⟨hu, h⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u _ h => h2 u h.1 h.2⟩

theorem L47_iff (a : Nat) (ha : a < n) : L47 n m a = true ↔ LA n m a := by
  unfold L47 LA
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    decide_eq_true_eq, H22_iff, Bool.not_eq_true, H35_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu h => h2 u (by omega) ⟨h, hu⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u _ h => h2 u h.2 h.1⟩

theorem G42_iff (a : Nat) : G42 n m a = true ↔ HB n m a := by
  unfold G42 HB
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, T20_iff]
  constructor
  · rintro ⟨u, hu, v, hv, h, hl⟩
    exact ⟨u, v, hu, hv, (L39_iff n m u hu).1 hl, (DT_swap n m a u v).1 h⟩
  · rintro ⟨u, v, hu, hv, hl, h⟩
    exact ⟨u, hu, v, hv, (DT_swap n m a u v).2 h, (L39_iff n m u hu).2 hl⟩

theorem G50_iff (b : Nat) : G50 n m b = true ↔ HB n m b := by
  unfold G50 HB
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, T33_iff]
  constructor
  · rintro ⟨u, hu, v, hv, h, hl⟩
    exact ⟨u, v, hu, hv, (L47_iff n m u hu).1 hl, h⟩
  · rintro ⟨u, v, hu, hv, hl, h⟩
    exact ⟨u, hu, v, hv, h, (L47_iff n m u hu).2 hl⟩

theorem F54_iff (a : Nat) (ha : a < n) :
    F54 n m a = true ↔ HB n m a ∧ ∀ u : ℕ, u < a → ¬ HB n m u := by
  unfold F54
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    decide_eq_true_eq, G42_iff, Bool.not_eq_true, G50_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu h => h2 u (by omega) ⟨hu, h⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u _ h => h2 u h.1 h.2⟩
end sem2

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 4 m rl (k + 1) s = UniformTemplate.round n 4 m rl (iter n 4 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 4 m rl s)

theorem main (n m k : Nat) (hk : 1 ≤ k) (t : Nat) (ht : t < n ^ 4) :
    Nat.testBit (getRel (iter n 4 m T k (T.map fun _ => 0)) 54) t = true ↔
      HB n m (dig n t 1) ∧ ∀ u : ℕ, u < dig n t 1 → ¬ HB n m u := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_succ', round_spec]
  obtain ⟨x, y, z, w, hx, hy, hz, hw, rfl⟩ := enc_of_lt ht
  rw [tb_R4 _ hx hy hz hw, dig_enc1 hx]
  exact F54_iff n m x hx

end PEqualNP.Outside.L_lib_25083

theorem PEqualNP.Outside.L_lib_25083 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.eq 4 2, PEqualNP.UniformTemplate.Rule.eq 4 1, PEqualNP.UniformTemplate.Rule.eq 4 3, PEqualNP.UniformTemplate.Rule.E 4 2, PEqualNP.UniformTemplate.Rule.E 4 1, PEqualNP.UniformTemplate.Rule.E 4 3, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 6 10, PEqualNP.UniformTemplate.Rule.or 7 11, PEqualNP.UniformTemplate.Rule.or 8 12, PEqualNP.UniformTemplate.Rule.or 9 13, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.ex 4 15, PEqualNP.UniformTemplate.Rule.not 16, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.and 3 18, PEqualNP.UniformTemplate.Rule.and 17 19, PEqualNP.UniformTemplate.Rule.ex 3 20, PEqualNP.UniformTemplate.Rule.ex 1 21, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.or 8 11, PEqualNP.UniformTemplate.Rule.or 7 25, PEqualNP.UniformTemplate.Rule.or 9 26, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.ex 4 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 3 24, PEqualNP.UniformTemplate.Rule.and 2 31, PEqualNP.UniformTemplate.Rule.and 30 32, PEqualNP.UniformTemplate.Rule.ex 3 33, PEqualNP.UniformTemplate.Rule.ex 2 34, PEqualNP.UniformTemplate.Rule.and 23 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 22 38, PEqualNP.UniformTemplate.Rule.and 20 39, PEqualNP.UniformTemplate.Rule.ex 3 40, PEqualNP.UniformTemplate.Rule.ex 2 41, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 22 43, PEqualNP.UniformTemplate.Rule.ex 2 44, PEqualNP.UniformTemplate.Rule.not 45, PEqualNP.UniformTemplate.Rule.and 35 46, PEqualNP.UniformTemplate.Rule.and 33 47, PEqualNP.UniformTemplate.Rule.ex 3 48, PEqualNP.UniformTemplate.Rule.ex 1 49, PEqualNP.UniformTemplate.Rule.and 43 50, PEqualNP.UniformTemplate.Rule.ex 2 51, PEqualNP.UniformTemplate.Rule.not 52, PEqualNP.UniformTemplate.Rule.and 42 53]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 4 m T k (T.map fun _ => 0)
    let dt : ℕ → ℕ → ℕ → Prop := fun x y z => PEqualNP.UniformTemplate.adj m x y = true ∧ PEqualNP.UniformTemplate.adj m x z = true ∧ PEqualNP.UniformTemplate.adj m y z = true ∧
      ∀ w : ℕ, w < n → w ≠ x → w ≠ y → w ≠ z →
        (PEqualNP.UniformTemplate.adj m w x = true ∨ PEqualNP.UniformTemplate.adj m w y = true ∨ PEqualNP.UniformTemplate.adj m w z = true)
    let ha : ℕ → Prop := fun x => ∃ y z : ℕ, y < n ∧ z < n ∧ dt x y z
    let hb : ℕ → Prop := fun y => ∃ x z : ℕ, x < n ∧ z < n ∧ (ha x ∧ ∀ u : ℕ, u < x → ¬ ha u) ∧ dt x y z
    ∀ t : ℕ, t < n ^ 4 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 54) t = true ↔
        hb (PEqualNP.UniformTemplate.dig n t 1) ∧ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ hb u)
  ) := by
  intro n m k _ hk T s dt ha hb t ht
  exact PEqualNP.Outside.L_lib_25083.main n m k hk t ht

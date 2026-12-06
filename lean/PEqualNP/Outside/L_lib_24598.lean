import Mathlib
import PEqualNP.Defs

/- The dominating-triangle selector is from L-lib-25083 by lizthegrey.
   Kevinxiehk and jaysonsantos proved the triangle and first-corner specifications
   in L-lib-25081 and L-lib-25082. The rule-list extension lemma is from L-lib-25082.
   The implication-graph assignment, reachability clock, and template semantics
   adapt L-lib-24597 by RicoTilgner. The remaining rules use the two selected neighbours to give each
   vertex a two-colour list. -/
namespace PEqualNP.Outside.L_lib_24598.Selectors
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

end PEqualNP.Outside.L_lib_24598.Selectors

namespace PEqualNP.Outside.L_lib_24598.Construction
open PEqualNP PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24598.Selectors
private theorem assignment {α : Type} (E : α × Bool → α × Bool → Prop)
    (rev : ∀ x y i j, E (x,i) (y,j) → E (y,!j) (x,!i))
    (ok : ¬ ∃ v, Relation.TransGen E (v,true) (v,false) ∧
      Relation.TransGen E (v,false) (v,true)) :
    ∃ s : α → Bool, ∀ x y i j, E (x,i) (y,j) → s x = i → s y = j := by
  classical
  let pred (p : α × Bool) : Set (α × Bool) := {q | Relation.ReflTransGen E q p}
  let rank (p : α × Bool) := toLinearExtension (pred p)
  have mono {p q} (h : E p q) : rank p ≤ rank q :=
    toLinearExtension.monotone (show pred p ⊆ pred q from fun _ hx => hx.tail h)
  have distinct (x : α) : rank (x,true) ≠ rank (x,false) := by
    intro he
    change pred (x,true) = pred (x,false) at he
    have h₁ : (x,true) ∈ pred (x,false) := he ▸ (show (x,true) ∈ pred (x,true) from .refl)
    have h₂ : (x,false) ∈ pred (x,true) := he.symm ▸ (show (x,false) ∈ pred (x,false) from .refl)
    apply ok ⟨x, ?_, ?_⟩
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h₁).resolve_left (by simp)
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h₂).resolve_left (by simp)
  let s (x : α) := decide (rank (x,false) < rank (x,true))
  have chosen (x : α) (i : Bool) : s x = i ↔ rank (x,!i) < rank (x,i) := by
    cases i
    · simp [s, lt_iff_le_and_ne, distinct x, (distinct x).symm, not_le]
    · simp [s]
  exact ⟨s, fun x y i j h hs => (chosen y j).2
    (lt_of_lt_of_le (lt_of_le_of_lt (mono (rev x y i j h)) ((chosen x i).1 hs)) (mono h))⟩

private theorem along {α : Type} {E : α → α → Prop} {P : α → Prop}
    (h : ∀ x y, E x y → P x → P y) {x y} (path : Relation.TransGen E x y) :
    P x → P y := by
  induction path with
  | single e => exact h _ _ e
  | tail _ e ih => exact fun hx => h _ _ e (ih hx)
def reach {V : Type} (D : V → V → Prop) : Nat → V → V → Prop
  | 0, _, _ => False
  | k+1, p, q => reach D k p q ∨ D p q ∨ ∃ z, reach D k p z ∧ D z q
theorem grow {V} {D : V → V → Prop} {j k p q} (h : j ≤ k) (hr : reach D j p q) :
    reach D k p q := by
  induction h with
  | refl => exact hr
  | step _ ih => exact Or.inl ih

theorem complete {V : Type} [Fintype V] (D : V → V → Prop) {K : Nat}
    (hk : Fintype.card (V × V) < K) (p q : V) :
    reach D K p q ↔ Relation.TransGen D p q := by
  classical
  constructor
  · intro h
    clear hk
    induction K generalizing p q with
    | zero => exact False.elim h
    | succ k ih =>
      rcases h with h | h | ⟨z,hz,h⟩
      · exact ih _ _ h
      · exact .single h
      · exact (ih _ _ hz).tail h
  · let S (k : Nat) := Finset.univ.filter (fun z : V × V => reach D k z.1 z.2)
    have sub (k : Nat) : S k ⊆ S (k+1) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (Finset.mem_filter.mp hz).2⟩
    obtain ⟨j,hj,fix⟩ : ∃ j, j < K ∧ S j = S (j+1) := by
      by_contra! h
      have hc : ∀ i, i ≤ K → i ≤ (S i).card := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro hle
          have sz := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub i,h i (by omega)⟩)
          have := ih (by omega)
          omega
      have := hc K (by omega)
      have := Finset.card_le_univ (S K)
      omega
    have back {x y : V} (h : reach D (j+1) x y) : reach D j x y := by
      have hm : (x,y) ∈ S (j+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [← fix] at hm
      exact (Finset.mem_filter.mp hm).2
    intro path
    apply grow (Nat.le_of_lt hj) (D:=D)
    induction path with
    | single h => exact back (Or.inr (Or.inl h))
    | tail _ h ih => exact back (Or.inr (Or.inr ⟨_,ih,h⟩))

private def ternary (color : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => color 0 + 3 * ternary (fun i => color (i + 1)) k

private lemma ternary_lt (color : Nat → Nat) (bound : ∀ i, color i < 3) (k : Nat) :
    ternary color k < 3 ^ k := by
  induction k generalizing color with
  | zero => simp only [ternary, Nat.pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    rw [ternary, Nat.pow_succ]
    have htail := ih (fun i => color (i + 1)) (fun i => bound (i + 1))
    have hfirst := bound 0
    omega

private lemma ternary_digit (color : Nat → Nat) (bound : ∀ i, color i < 3)
    (k u : Nat) (hu : u < k) : dig 3 (ternary color k) (u + 1) = color u := by
  induction k generalizing color u with
  | zero => omega
  | succ k ih =>
    cases u with
    | zero =>
      change (color 0 + 3 * ternary (fun i => color (i + 1)) k) / 1 % 3 = color 0
      rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound 0)]
    | succ u =>
      have hdiv : ternary color (k + 1) / 3 = ternary (fun i => color (i + 1)) k := by
        rw [ternary, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (bound 0),
          Nat.zero_add]
      have heq := ih (fun i => color (i + 1)) (fun i => bound (i + 1)) u (by omega)
      unfold dig at heq ⊢
      simp only [Nat.add_sub_cancel] at heq ⊢
      rw [show 3 ^ (u + 1) = 3 * 3 ^ u by rw [Nat.pow_succ, Nat.mul_comm],
        ← Nat.div_div_eq_div_mul, hdiv]
      exact heq

private lemma color_sound (n m : Nat) (color : Nat → Nat) (bound : ∀ i, color i < 3)
    (proper : ∀ x y, x < n → y < n → adj m x y = true → color x ≠ color y) :
    threeCol n m = true := by
  rw [threeCol, List.any_eq_true]
  refine ⟨ternary color n, List.mem_range.mpr (ternary_lt color bound n), ?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  have hx' := List.mem_range.mp hx
  have hy' := List.mem_range.mp hy
  rw [ternary_digit color bound n x hx', ternary_digit color bound n y hy']
  cases h : adj m x y with
  | false => rfl
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact proper x y hx' hy' h
theorem graphColor (n m : Nat) : threeCol n m = true ↔
    ∃ c : Fin n → Fin 3, ∀ x y : Fin n, adj m x y = true → c x ≠ c y := by
  constructor
  · intro h
    simp only [threeCol,List.any_eq_true,List.all_eq_true,List.mem_range] at h
    obtain ⟨c,_,hc⟩ := h
    refine ⟨fun x => ⟨dig 3 c (x.val+1),Nat.mod_lt _ (by decide)⟩,?_⟩
    intro x y he eq
    have heq := congrArg Fin.val eq
    have hxy := hc x x.isLt y y.isLt
    change dig 3 c (x.val+1) = dig 3 c (y.val+1) at heq
    simp [he,heq] at hxy
  · rintro ⟨c,hc⟩
    let color (i : Nat) := if h : i<n then (c ⟨i,h⟩).val else 0
    apply color_sound n m color
    · intro i; dsimp [color]; split <;> first | exact Fin.isLt _ | decide
    · intro x y hx hy he
      simpa [color,hx,hy,Fin.ext_iff] using hc ⟨x,hx⟩ ⟨y,hy⟩ he

def value (A B : Bool) (s : Bool) : Fin 3 :=
  if s then (if A || B then 2 else 1) else (if A then 1 else 0)

private theorem inPalette : ∀ a b c x : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    x = a ∨ x = b ∨ x = c := by decide

private theorem options : ∀ (A B : Bool) (u : Fin 3),
    u ≠ (if A then 0 else if B then 1 else 2) → ∃ s, value A B s = u := by decide

def edge {n : Nat} (m : Nat) (a b : Fin n) (p q : Fin n × Bool) : Prop :=
  adj m p.1 q.1 = true ∧
    value (adj m a p.1) (adj m b p.1) p.2 =
      value (adj m a q.1) (adj m b q.1) (!q.2)

theorem colorPath {n m : Nat} (a b c : Fin n)
    (hab : adj m a b = true) (hac : adj m a c = true) (hbc : adj m b c = true)
    (hcover : ∀ x : Fin n, adj m a x = true ∨ adj m b x = true ∨ adj m c x = true) :
    threeCol n m = true ↔ ¬ ∃ x : Fin n,
      Relation.TransGen (edge m a b) (x,true) (x,false) ∧
      Relation.TransGen (edge m a b) (x,false) (x,true) := by
  rw [graphColor]
  constructor
  · rintro ⟨f,hf⟩
    let norm (u : Fin 3) : Fin 3 := if u = f a then 0 else if u = f b then 1 else 2
    have dab := hf a b hab
    have dac := hf a c hac
    have dbc := hf b c hbc
    have inj : Function.Injective norm := by
      intro u v h
      rcases inPalette (f a) (f b) (f c) u dab dac dbc with h₁ | h₁ | h₁ <;>
        rcases inPalette (f a) (f b) (f c) v dab dac dbc with h₂ | h₂ | h₂ <;>
        simp_all [norm, Ne.symm dab, Ne.symm dac, Ne.symm dbc]
    have allowed (x : Fin n) : ∃ s : Bool,
        value (adj m a x) (adj m b x) s = norm (f x) := by
      apply options
      have cover := hcover x
      by_cases hA : adj m a x = true
      · have ne := (hf a x hA).symm
        simp [norm,hA,ne] <;> split <;> decide
      by_cases hB : adj m b x = true
      · have ne := (hf b x hB).symm
        simp [norm,hA,hB,ne] <;> split <;> decide
      have hC : adj m c x = true := by tauto
      have ne := (hf c x hC).symm
      rcases inPalette (f a) (f b) (f c) (f x) dab dac dbc with hx | hx | hx
      · simp [norm,hA,hB,hx]
      · simp [norm,hA,hB,hx,dab.symm]
      · exact (ne hx).elim
    choose s hs using allowed
    let Sat (p : Fin n × Bool) := s p.1 = p.2
    have step : ∀ p q, edge m a b p q → Sat p → Sat q := by
      rintro ⟨x,i⟩ ⟨y,j⟩ ⟨hxy,he⟩ hi
      change s x = i at hi
      change s y = j
      by_contra hn
      have hj : s y = !j := by cases qy : s y <;> cases j <;> simp_all
      have eq : norm (f x) = norm (f y) :=
        calc
          _ = value _ _ (s x) := (hs x).symm
          _ = value _ _ (s y) := by simpa only [hi,hj] using he
          _ = _ := hs y
      exact hf x y hxy (inj eq)
    rintro ⟨x,h1,h2⟩
    cases hsx : s x with
    | true => have bad := along (P:=Sat) step h1 hsx; exact Bool.noConfusion (hsx.symm.trans bad)
    | false => have bad := along (P:=Sat) step h2 hsx; exact Bool.noConfusion (hsx.symm.trans bad)
  · intro ok
    have rev (x y : Fin n) (i j : Bool) (h : edge m a b (x,i) (y,j)) :
        edge m a b (y,!j) (x,!i) :=
      ⟨(adj_symm m y x).trans h.1, by simpa only [Bool.not_not] using h.2.symm⟩
    obtain ⟨s,hs⟩ := assignment (edge m a b) rev ok
    refine ⟨fun x => value (adj m a x) (adj m b x) (s x), ?_⟩
    intro x y hxy eq
    have e : edge m a b (x,s x) (y,!(s y)) := ⟨hxy, by simpa using eq⟩
    have bad := hs _ _ _ _ e rfl
    exact (show ∀ v : Bool, v ≠ !v by decide) (s y) bad

theorem least_unique {P : Nat → Prop} {x y : Nat}
    (hx : P x ∧ ∀ u, u < x → ¬ P u) (hy : P y ∧ ∀ u, u < y → ¬ P u) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (hy.2 _ h hx.1).elim
  · exact h
  · exact (hx.2 _ h hy.1).elim

def Chosen {n : Nat} (m : Nat) (a b : Fin n) :=
  LA n m a ∧ HB n m b ∧ ∀ u : Nat, u < b → ¬ HB n m u

theorem anchors {n m : Nat} (h : ∃ x y z : Nat,
    x < n ∧ y < n ∧ z < n ∧ DT n m x y z) :
    ∃ a b c : Fin n, Chosen m a b ∧ DT n m a b c := by
  classical
  have hex : ∃ x : Nat, x < n ∧ HA n m x := by
    obtain ⟨x,y,z,hx,hy,hz,ht⟩ := h
    exact ⟨x,hx,y,z,hy,hz,ht⟩
  let a : Fin n := ⟨Nat.find hex,(Nat.find_spec hex).1⟩
  have hA : LA n m a := ⟨(Nat.find_spec hex).2,fun u hu hh =>
    Nat.find_min hex hu ⟨hu.trans a.isLt,hh⟩⟩
  obtain ⟨v,w,hv,hw,hvdt⟩ := hA.1
  have hey : ∃ y : Nat, y < n ∧ HB n m y := ⟨v,hv,a,w,a.isLt,hw,hA,hvdt⟩
  let b : Fin n := ⟨Nat.find hey,(Nat.find_spec hey).1⟩
  have hB : HB n m b ∧ ∀ u : Nat, u < b → ¬ HB n m u :=
    ⟨(Nat.find_spec hey).2,fun u hu hh => Nat.find_min hey hu ⟨hu.trans b.isLt,hh⟩⟩
  obtain ⟨x,z,hx,hz,hl,hd⟩ := hB.1
  rw [least_unique hl hA] at hd
  exact ⟨a,b,⟨z,hz⟩,⟨hA,hB⟩,hd⟩

theorem cover {n m : Nat} {a b c : Fin n} (h : DT n m a b c) (v : Fin n) :
    adj m a v = true ∨ adj m b v = true ∨ adj m c v = true := by
  obtain ⟨hab,hac,hbc,rest⟩ := h
  by_cases ha : v.val = a.val
  · exact Or.inr (Or.inl (by rw [ha,adj_symm]; exact hab))
  by_cases hb : v.val = b.val
  · exact Or.inl (by rwa [hb])
  by_cases hc : v.val = c.val
  · exact Or.inl (by rwa [hc])
  simpa only [adj_symm m v a,adj_symm m v b,adj_symm m v c] using rest v v.isLt ha hb hc

abbrev Env (n : Nat) := Nat → Fin n
def pack {n} (e : Env n) := enc n (e 1) (e 2) (e 3) (e 4)
theorem pack_lt {n} (e : Env n) : pack e < n^4 :=
  enc_lt (e 1).isLt (e 2).isLt (e 3).isLt (e 4).isLt
theorem digit {n i} (e : Env n) (hi : 1 ≤ i ∧ i ≤ 4) : dig n (pack e) i = (e i).val := by
  obtain ⟨h,h'⟩ := hi
  interval_cases i
  · exact dig_enc1 (e 1).isLt
  · exact dig_enc2 (e 1).isLt (e 2).isLt
  · exact dig_enc3 (e 1).isLt (e 2).isLt (e 3).isLt
  · exact dig_enc4 (e 1).isLt (e 2).isLt (e 3).isLt (e 4).isLt
theorem repack {n i} (e : Env n) (v : Fin n) (hi : 1 ≤ i ∧ i ≤ 4) :
    setDig n (pack e) i v = pack (Function.update e i v) := by
  obtain ⟨h,h'⟩ := hi
  interval_cases i <;> simp only [pack,Function.update_self, Function.update_of_ne (by decide : (2:Nat) ≠ 1),
    Function.update_of_ne (by decide : (3:Nat) ≠ 1), Function.update_of_ne (by decide : (4:Nat) ≠ 1),
    Function.update_of_ne (by decide : (1:Nat) ≠ 2), Function.update_of_ne (by decide : (3:Nat) ≠ 2),
    Function.update_of_ne (by decide : (4:Nat) ≠ 2), Function.update_of_ne (by decide : (1:Nat) ≠ 3),
    Function.update_of_ne (by decide : (2:Nat) ≠ 3), Function.update_of_ne (by decide : (4:Nat) ≠ 3),
    Function.update_of_ne (by decide : (1:Nat) ≠ 4), Function.update_of_ne (by decide : (2:Nat) ≠ 4),
    Function.update_of_ne (by decide : (3:Nat) ≠ 4)]
  · exact setDig_enc1 _ (e 1).isLt
  · exact setDig_enc2 _ (e 1).isLt (e 2).isLt
  · exact setDig_enc3 _ (e 1).isLt (e 2).isLt (e 3).isLt
  · exact setDig_enc4 _ (e 1).isLt (e 2).isLt (e 3).isLt (e 4).isLt
def deps : Rule → Nat
  | .and a b | .or a b => max a b
  | .not a | .ex _ a => a
  | _ => 0

theorem rl_len (n m : Nat) (ls : List Rule) (p : List Nat) : (round n 4 m ls p).length = ls.length := by
  induction ls using List.reverseRecOn with
  | nil => rfl
  | append_singleton ls r ih => simpa [PEqualNP.UniformTemplate.round,List.foldl_append] using ih

theorem keep {a : List Nat} (b : List Nat) {i : Nat} (hi : i-1 < a.length) :
    getRel (a++b) i = getRel a i := by
  simp [getRel, List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

def positiveReads : Rule → Prop
  | .and a b | .or a b => 0 < a ∧ 0 < b
  | .not a | .ex _ a => 0 < a
  | _ => True
theorem extendEval {n m} (p a b : List Nat) (r : Rule) (h : deps r ≤ a.length)
    (hp : positiveReads r) : evalRule n 4 m p (a++b) r = evalRule n 4 m p a r := by
  cases r <;> simp only [deps,positiveReads,max_le_iff] at h hp <;>
    simp only [evalRule] <;> try rfl
  all_goals simp (disch := omega) only [keep (a:=a) b]

theorem rule_read {n m : Nat} (ls : List Rule) (p : List Nat) {i : Nat} {r : Rule}
    (atI : ls[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) :
    getRel (round n 4 m ls p) (i+1) = evalRule n 4 m p (round n 4 m ls p) r := by
  induction ls using List.reverseRecOn with
  | nil => simp at atI
  | append_singleton ls new ih =>
    let s := round n 4 m ls p
    change getRel (round n 4 m (ls++[new]) p) _ = _
    have eqs : round n 4 m (ls++[new]) p = s ++ [evalRule n 4 m p s new] := by simp [s,PEqualNP.UniformTemplate.round,List.foldl_append]
    rw [eqs]
    by_cases hi : i < ls.length
    · rw [List.getElem?_append_left hi] at atI
      have hs : i < s.length := by simpa [s,rl_len] using hi
      rw [keep _ (by omega),extendEval _ _ _ _ (by omega) hp]
      exact ih atI
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at atI
      have hl : i = ls.length := by
        by_contra hn
        have : [new][i-ls.length]? = none := List.getElem?_eq_none (by simp; omega)
        simp_all
      subst i
      simp at atI
      subst r
      have hs : s.length = ls.length := rl_len _ _ _ _
      rw [extendEval _ _ _ _ (by omega) hp]
      simp [getRel,List.getD_eq_getElem?_getD,List.getElem?_append_right (show s.length ≤ ls.length by omega),← hs]

def Holds {n : Nat} (s : List Nat) (i : Nat) (e : Env n) : Prop :=
  (getRel s i).testBit (pack e) = true
def Tag {n : Nat} (s : List Nat) (i : Nat) (P : Env n → Prop) : Prop :=
  ∀ e, Holds s i e ↔ P e

def Sem {n} (m : Nat) (p s : List Nat) (e : Env n) : Rule → Prop
  | .E x y => adj m (e x) (e y) = true
  | .eq x y => e x = e y
  | .lt x y => e x < e y
  | .and i j => Holds s i e ∧ Holds s j e
  | .or i j => Holds s i e ∨ Holds s j e
  | .not i => ¬ Holds s i e
  | .prev i => Holds p i e
  | .ex x i => ∃ v : Fin n, Holds s i (Function.update e x v)
def varsOK : Rule → Prop
  | .E x y | .eq x y | .lt x y => (1 ≤ x ∧ x ≤ 4) ∧ (1 ≤ y ∧ y ≤ 4)
  | .ex x _ => 1 ≤ x ∧ x ≤ 4
  | _ => True

theorem ruleSem {n m : Nat} {rules : List Rule} {p : List Nat} {i : Nat} {r : Rule}
    (atI : rules[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) (hv : varsOK r) (e : Env n) :
    Holds (round n 4 m rules p) (i+1) e ↔ Sem m p (round n 4 m rules p) e r := by
  unfold Holds
  rw [rule_read _ _ atI hd hp]
  cases r with
  | E x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2]
  | eq x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2,Fin.ext_iff]
  | lt x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2]
  | and i j => simp [evalRule,Sem,Holds,Nat.testBit_and]
  | or i j => simp [evalRule,Sem,Holds,Nat.testBit_or]
  | not i => simp [evalRule,Sem,Holds,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,pack_lt]
  | prev i => rfl
  | ex x i =>
    simp only [evalRule,Sem,tb_maskOf,pack_lt,decide_true,Bool.true_and,List.any_eq_true,List.mem_range,Holds]
    constructor
    · rintro ⟨v,hv',h⟩
      exact ⟨⟨v,hv'⟩,by simpa only [← repack e (⟨v,hv'⟩ : Fin n) hv] using h⟩
    · rintro ⟨v,h⟩
      exact ⟨v,v.isLt,by rwa [repack e v hv]⟩
theorem firstAnchorRound (n m : Nat) (prv : List Nat) :
    getRel (UniformTemplate.round n 4 m T prv) 47 = R4 n (fun a _ _ _ => L47 n m a) := by
  unfold UniformTemplate.round T
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one,
    aE21 n m, aE23 n m, aE13 n m, aE12 n m, aE42 n m, aE41 n m, aE43 n m, aeq42 n, aeq41 n,
    aeq43 n, alt12 n, alt21 n, R_and, R_or, R_not, R_ex1, R_ex2, R_ex3, R_ex4]
  rfl


def suffix : List Rule := [
  .eq 1 4,
  .and 47 55,
  .ex 1 56,
  .and 54 55,
  .ex 1 58,
  .E 4 1,
  .and 57 60,
  .ex 4 61,
  .and 59 60,
  .ex 4 63,
  .or 62 64,
  .not 62,
  .not 65,
  .E 4 2,
  .and 57 68,
  .ex 4 69,
  .and 59 68,
  .ex 4 71,
  .or 70 72,
  .not 70,
  .not 73,
  .E 4 3,
  .and 57 76,
  .ex 4 77,
  .and 59 76,
  .ex 4 79,
  .or 78 80,
  .not 78,
  .not 81,
  .and 62 75,
  .E 1 2,
  .and 85 84,
  .and 66 74,
  .and 62 70,
  .or 87 88,
  .and 85 89,
  .and 67 75,
  .and 65 73,
  .or 91 92,
  .and 85 93,
  .and 67 70,
  .and 85 95,
  .and 78 75,
  .E 3 2,
  .and 98 97,
  .and 82 74,
  .and 78 70,
  .or 100 101,
  .and 98 102,
  .and 83 75,
  .and 81 73,
  .or 104 105,
  .and 98 106,
  .and 83 70,
  .and 98 108,
  .prev 129,
  .eq 2 3,
  .and 110 111,
  .ex 2 112,
  .prev 136,
  .and 114 111,
  .ex 2 115,
  .prev 143,
  .and 117 111,
  .ex 2 118,
  .prev 150,
  .and 120 111,
  .ex 2 121,
  .or 110 86,
  .and 113 99,
  .ex 3 124,
  .or 123 125,
  .and 116 107,
  .ex 3 127,
  .or 126 128,
  .or 114 90,
  .and 113 103,
  .ex 3 131,
  .or 130 132,
  .and 116 109,
  .ex 3 134,
  .or 133 135,
  .or 117 94,
  .and 119 99,
  .ex 3 138,
  .or 137 139,
  .and 122 107,
  .ex 3 141,
  .or 140 142,
  .or 120 96,
  .and 119 103,
  .ex 3 145,
  .or 144 146,
  .and 122 109,
  .ex 3 148,
  .or 147 149,
  .and 143 136,
  .eq 1 2,
  .and 152 151,
  .ex 2 153,
  .ex 1 154,
  .not 155,
  .ex 4 156]

def program := T ++ suffix

def Inv {n} (m : Nat) (a b : Fin n) (k : Nat) (p : List Nat) : Prop :=
  Tag p 129 (fun e => reach (edge m a b) (k) ((e 1),false) ((e 2),false)) ∧
  Tag p 136 (fun e => reach (edge m a b) (k) ((e 1),false) ((e 2),true)) ∧
  Tag p 143 (fun e => reach (edge m a b) (k) ((e 1),true) ((e 2),false)) ∧
  Tag p 150 (fun e => reach (edge m a b) (k) ((e 1),true) ((e 2),true))

def GoodAnswer {n} (m : Nat) (a b : Fin n) (k : Nat) (p : List Nat) : Prop :=
  Tag (n:=n) p 157 (fun _ => ¬ (∃ x : Fin n, reach (edge m a b) k (x,true) (x,false) ∧ reach (edge m a b) k (x,false) (x,true)))
theorem foldl_prefix (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (acc : List ℕ),
    ∃ t, rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc = acc ++ t ∧
      t.length = rules.length
  | [], acc => ⟨[], by simp, rfl⟩
  | rl :: rest, acc => by
    obtain ⟨t, ht, hl⟩ := foldl_prefix n r m prv rest (acc ++ [evalRule n r m prv acc rl])
    exact ⟨evalRule n r m prv acc rl :: t, by simp [ht], by simp [hl]⟩

private theorem prefix_bits (n m : Nat) (p : List Nat) (i : Nat) (hi : i-1 < 54) :
    getRel (round n 4 m program p) i = getRel (round n 4 m T p) i := by
  let s := round n 4 m T p
  obtain ⟨tail,ht,_⟩ := foldl_prefix n 4 m p suffix s
  have h : round n 4 m program p = s ++ tail := by
    unfold program PEqualNP.UniformTemplate.round
    rw [List.foldl_append]
    exact ht
  rw [h]
  apply keep
  change i-1 < (round n 4 m T p).length
  rw [rl_len]
  exact hi

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem roundSpec {n} (m : Nat) (a b : Fin n) (hc : Chosen m a b) (k : Nat) (p : List Nat)
    (hp : Inv m a b k p) : Inv m a b (k+1) (round n 4 m program p) ∧
    GoodAnswer m a b (k+1) (round n 4 m program p) := by
  classical
  letI : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨pff,pft,ptf,ptt⟩ := hp
  have h47 (e : Env n) : Holds (round n 4 m program p) 47 e ↔ e 1 = a := by
    unfold Holds pack
    rw [prefix_bits _ _ _ _ (by decide),firstAnchorRound,
      tb_R4 _ (e 1).isLt (e 2).isLt (e 3).isLt (e 4).isLt,L47_iff _ _ _ (e 1).isLt]
    exact ⟨fun h => Fin.ext (least_unique h hc.1), fun h => h ▸ hc.1⟩
  have h54 (e : Env n) : Holds (round n 4 m program p) 54 e ↔ e 1 = b := by
    unfold Holds pack
    rw [prefix_bits _ _ _ _ (by decide),round_spec,
      tb_R4 _ (e 1).isLt (e 2).isLt (e 3).isLt (e 4).isLt,F54_iff _ _ _ (e 1).isLt]
    exact ⟨fun h => Fin.ext (least_unique h hc.2), fun h => h ▸ hc.2⟩
  have h55 (e : Env n) : Holds (round n 4 m program p) 55 e ↔ (e 1) = (e 4) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=54) (r:=.eq 1 4) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h56 (e : Env n) : Holds (round n 4 m program p) 56 e ↔ (e 1) = a ∧ (e 1) = (e 4) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=55) (r:=.and 47 55) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h47,h55]
  have h57 (e : Env n) : Holds (round n 4 m program p) 57 e ↔ (e 4) = a := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=56) (r:=.ex 1 56) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h56,Function.update,eq_comm]
  have h58 (e : Env n) : Holds (round n 4 m program p) 58 e ↔ (e 1) = b ∧ (e 1) = (e 4) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=57) (r:=.and 54 55) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h54,h55]
  have h59 (e : Env n) : Holds (round n 4 m program p) 59 e ↔ (e 4) = b := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=58) (r:=.ex 1 58) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h58,Function.update,eq_comm]
  have h60 (e : Env n) : Holds (round n 4 m program p) 60 e ↔ adj m (e 4) (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=59) (r:=.E 4 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h61 (e : Env n) : Holds (round n 4 m program p) 61 e ↔ (e 4) = a ∧ adj m (e 4) (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=60) (r:=.and 57 60) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h57,h60]
  have h62 (e : Env n) : Holds (round n 4 m program p) 62 e ↔ adj m a (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=61) (r:=.ex 4 61) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h61]
  have h63 (e : Env n) : Holds (round n 4 m program p) 63 e ↔ (e 4) = b ∧ adj m (e 4) (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=62) (r:=.and 59 60) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h59,h60]
  have h64 (e : Env n) : Holds (round n 4 m program p) 64 e ↔ adj m b (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=63) (r:=.ex 4 63) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h63]
  have h65 (e : Env n) : Holds (round n 4 m program p) 65 e ↔ (adj m a (e 1) = true ∨ adj m b (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=64) (r:=.or 62 64) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h62,h64]
  have h66 (e : Env n) : Holds (round n 4 m program p) 66 e ↔ ¬ (adj m a (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=65) (r:=.not 62) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h62]
  have h67 (e : Env n) : Holds (round n 4 m program p) 67 e ↔ ¬ ((adj m a (e 1) = true ∨ adj m b (e 1) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=66) (r:=.not 65) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h65]
  have h68 (e : Env n) : Holds (round n 4 m program p) 68 e ↔ adj m (e 4) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=67) (r:=.E 4 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h69 (e : Env n) : Holds (round n 4 m program p) 69 e ↔ (e 4) = a ∧ adj m (e 4) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=68) (r:=.and 57 68) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h57,h68]
  have h70 (e : Env n) : Holds (round n 4 m program p) 70 e ↔ adj m a (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=69) (r:=.ex 4 69) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h69]
  have h71 (e : Env n) : Holds (round n 4 m program p) 71 e ↔ (e 4) = b ∧ adj m (e 4) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=70) (r:=.and 59 68) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h59,h68]
  have h72 (e : Env n) : Holds (round n 4 m program p) 72 e ↔ adj m b (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=71) (r:=.ex 4 71) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h71]
  have h73 (e : Env n) : Holds (round n 4 m program p) 73 e ↔ (adj m a (e 2) = true ∨ adj m b (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=72) (r:=.or 70 72) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h70,h72]
  have h74 (e : Env n) : Holds (round n 4 m program p) 74 e ↔ ¬ (adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=73) (r:=.not 70) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h70]
  have h75 (e : Env n) : Holds (round n 4 m program p) 75 e ↔ ¬ ((adj m a (e 2) = true ∨ adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=74) (r:=.not 73) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h73]
  have h76 (e : Env n) : Holds (round n 4 m program p) 76 e ↔ adj m (e 4) (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=75) (r:=.E 4 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h77 (e : Env n) : Holds (round n 4 m program p) 77 e ↔ (e 4) = a ∧ adj m (e 4) (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=76) (r:=.and 57 76) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h57,h76]
  have h78 (e : Env n) : Holds (round n 4 m program p) 78 e ↔ adj m a (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=77) (r:=.ex 4 77) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h77]
  have h79 (e : Env n) : Holds (round n 4 m program p) 79 e ↔ (e 4) = b ∧ adj m (e 4) (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=78) (r:=.and 59 76) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h59,h76]
  have h80 (e : Env n) : Holds (round n 4 m program p) 80 e ↔ adj m b (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=79) (r:=.ex 4 79) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h79]
  have h81 (e : Env n) : Holds (round n 4 m program p) 81 e ↔ (adj m a (e 3) = true ∨ adj m b (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=80) (r:=.or 78 80) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h78,h80]
  have h82 (e : Env n) : Holds (round n 4 m program p) 82 e ↔ ¬ (adj m a (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=81) (r:=.not 78) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h78]
  have h83 (e : Env n) : Holds (round n 4 m program p) 83 e ↔ ¬ ((adj m a (e 3) = true ∨ adj m b (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=82) (r:=.not 81) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h81]
  have h84 (e : Env n) : Holds (round n 4 m program p) 84 e ↔ (adj m a (e 1) = true ∧ ¬ ((adj m a (e 2) = true ∨ adj m b (e 2) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=83) (r:=.and 62 75) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h62,h75]
  have h85 (e : Env n) : Holds (round n 4 m program p) 85 e ↔ adj m (e 1) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=84) (r:=.E 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h86 (e : Env n) : Holds (round n 4 m program p) 86 e ↔ edge m a b ((e 1),false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=85) (r:=.and 85 84) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h85,h84,edge,Prod.fst,Prod.snd]
    apply and_congr_right
    intro _
    generalize adj m a (e 1) = A
    generalize adj m b (e 1) = B
    generalize adj m a (e 2) = C
    generalize adj m b (e 2) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide
  have h87 (e : Env n) : Holds (round n 4 m program p) 87 e ↔ (¬ (adj m a (e 1) = true) ∧ ¬ (adj m a (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=86) (r:=.and 66 74) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h66,h74]
  have h88 (e : Env n) : Holds (round n 4 m program p) 88 e ↔ (adj m a (e 1) = true ∧ adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=87) (r:=.and 62 70) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h62,h70]
  have h89 (e : Env n) : Holds (round n 4 m program p) 89 e ↔ (¬ (adj m a (e 1) = true) ∧ ¬ (adj m a (e 2) = true)) ∨ (adj m a (e 1) = true ∧ adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=88) (r:=.or 87 88) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h87,h88]
  have h90 (e : Env n) : Holds (round n 4 m program p) 90 e ↔ edge m a b ((e 1),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=89) (r:=.and 85 89) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h85,h89,edge,Prod.fst,Prod.snd]
    apply and_congr_right
    intro _
    generalize adj m a (e 1) = A
    generalize adj m b (e 1) = B
    generalize adj m a (e 2) = C
    generalize adj m b (e 2) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide
  have h91 (e : Env n) : Holds (round n 4 m program p) 91 e ↔ (¬ ((adj m a (e 1) = true ∨ adj m b (e 1) = true)) ∧ ¬ ((adj m a (e 2) = true ∨ adj m b (e 2) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=90) (r:=.and 67 75) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h67,h75]
  have h92 (e : Env n) : Holds (round n 4 m program p) 92 e ↔ ((adj m a (e 1) = true ∨ adj m b (e 1) = true) ∧ (adj m a (e 2) = true ∨ adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=91) (r:=.and 65 73) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h65,h73]
  have h93 (e : Env n) : Holds (round n 4 m program p) 93 e ↔ (¬ ((adj m a (e 1) = true ∨ adj m b (e 1) = true)) ∧ ¬ ((adj m a (e 2) = true ∨ adj m b (e 2) = true))) ∨ ((adj m a (e 1) = true ∨ adj m b (e 1) = true) ∧ (adj m a (e 2) = true ∨ adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=92) (r:=.or 91 92) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h91,h92]
  have h94 (e : Env n) : Holds (round n 4 m program p) 94 e ↔ edge m a b ((e 1),true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=93) (r:=.and 85 93) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h85,h93,edge,Prod.fst,Prod.snd]
    apply and_congr_right
    intro _
    generalize adj m a (e 1) = A
    generalize adj m b (e 1) = B
    generalize adj m a (e 2) = C
    generalize adj m b (e 2) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide
  have h95 (e : Env n) : Holds (round n 4 m program p) 95 e ↔ (¬ ((adj m a (e 1) = true ∨ adj m b (e 1) = true)) ∧ adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=94) (r:=.and 67 70) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h67,h70]
  have h96 (e : Env n) : Holds (round n 4 m program p) 96 e ↔ edge m a b ((e 1),true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=95) (r:=.and 85 95) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h85,h95,edge,Prod.fst,Prod.snd]
    apply and_congr_right
    intro _
    generalize adj m a (e 1) = A
    generalize adj m b (e 1) = B
    generalize adj m a (e 2) = C
    generalize adj m b (e 2) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide
  have h97 (e : Env n) : Holds (round n 4 m program p) 97 e ↔ (adj m a (e 3) = true ∧ ¬ ((adj m a (e 2) = true ∨ adj m b (e 2) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=96) (r:=.and 78 75) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h78,h75]
  have h98 (e : Env n) : Holds (round n 4 m program p) 98 e ↔ adj m (e 3) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=97) (r:=.E 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h99 (e : Env n) : Holds (round n 4 m program p) 99 e ↔ edge m a b ((e 3),false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=98) (r:=.and 98 97) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h98,h97,edge,Prod.fst,Prod.snd]
    apply and_congr_right
    intro _
    generalize adj m a (e 3) = A
    generalize adj m b (e 3) = B
    generalize adj m a (e 2) = C
    generalize adj m b (e 2) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide
  have h100 (e : Env n) : Holds (round n 4 m program p) 100 e ↔ (¬ (adj m a (e 3) = true) ∧ ¬ (adj m a (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=99) (r:=.and 82 74) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h82,h74]
  have h101 (e : Env n) : Holds (round n 4 m program p) 101 e ↔ (adj m a (e 3) = true ∧ adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=100) (r:=.and 78 70) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h78,h70]
  have h102 (e : Env n) : Holds (round n 4 m program p) 102 e ↔ (¬ (adj m a (e 3) = true) ∧ ¬ (adj m a (e 2) = true)) ∨ (adj m a (e 3) = true ∧ adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=101) (r:=.or 100 101) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h100,h101]
  have h103 (e : Env n) : Holds (round n 4 m program p) 103 e ↔ edge m a b ((e 3),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=102) (r:=.and 98 102) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h98,h102,edge,Prod.fst,Prod.snd]
    apply and_congr_right
    intro _
    generalize adj m a (e 3) = A
    generalize adj m b (e 3) = B
    generalize adj m a (e 2) = C
    generalize adj m b (e 2) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide
  have h104 (e : Env n) : Holds (round n 4 m program p) 104 e ↔ (¬ ((adj m a (e 3) = true ∨ adj m b (e 3) = true)) ∧ ¬ ((adj m a (e 2) = true ∨ adj m b (e 2) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=103) (r:=.and 83 75) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h83,h75]
  have h105 (e : Env n) : Holds (round n 4 m program p) 105 e ↔ ((adj m a (e 3) = true ∨ adj m b (e 3) = true) ∧ (adj m a (e 2) = true ∨ adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=104) (r:=.and 81 73) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h81,h73]
  have h106 (e : Env n) : Holds (round n 4 m program p) 106 e ↔ (¬ ((adj m a (e 3) = true ∨ adj m b (e 3) = true)) ∧ ¬ ((adj m a (e 2) = true ∨ adj m b (e 2) = true))) ∨ ((adj m a (e 3) = true ∨ adj m b (e 3) = true) ∧ (adj m a (e 2) = true ∨ adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=105) (r:=.or 104 105) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h104,h105]
  have h107 (e : Env n) : Holds (round n 4 m program p) 107 e ↔ edge m a b ((e 3),true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=106) (r:=.and 98 106) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h98,h106,edge,Prod.fst,Prod.snd]
    apply and_congr_right
    intro _
    generalize adj m a (e 3) = A
    generalize adj m b (e 3) = B
    generalize adj m a (e 2) = C
    generalize adj m b (e 2) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide
  have h108 (e : Env n) : Holds (round n 4 m program p) 108 e ↔ (¬ ((adj m a (e 3) = true ∨ adj m b (e 3) = true)) ∧ adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=107) (r:=.and 83 70) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h83,h70]
  have h109 (e : Env n) : Holds (round n 4 m program p) 109 e ↔ edge m a b ((e 3),true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=108) (r:=.and 98 108) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h98,h108,edge,Prod.fst,Prod.snd]
    apply and_congr_right
    intro _
    generalize adj m a (e 3) = A
    generalize adj m b (e 3) = B
    generalize adj m a (e 2) = C
    generalize adj m b (e 2) = D
    cases A <;> cases B <;> cases C <;> cases D <;> decide
  have h110 (e : Env n) : Holds (round n 4 m program p) 110 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=109) (r:=.prev 129) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact pff e
  have h111 (e : Env n) : Holds (round n 4 m program p) 111 e ↔ (e 2) = (e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=110) (r:=.eq 2 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h112 (e : Env n) : Holds (round n 4 m program p) 112 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 2),false) ∧ (e 2) = (e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=111) (r:=.and 110 111) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h110,h111]
  have h113 (e : Env n) : Holds (round n 4 m program p) 113 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 3),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=112) (r:=.ex 2 112) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h112]
  have h114 (e : Env n) : Holds (round n 4 m program p) 114 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=113) (r:=.prev 136) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact pft e
  have h115 (e : Env n) : Holds (round n 4 m program p) 115 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 2),true) ∧ (e 2) = (e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=114) (r:=.and 114 111) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h114,h111]
  have h116 (e : Env n) : Holds (round n 4 m program p) 116 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 3),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=115) (r:=.ex 2 115) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h115]
  have h117 (e : Env n) : Holds (round n 4 m program p) 117 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=116) (r:=.prev 143) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact ptf e
  have h118 (e : Env n) : Holds (round n 4 m program p) 118 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 2),false) ∧ (e 2) = (e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=117) (r:=.and 117 111) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h117,h111]
  have h119 (e : Env n) : Holds (round n 4 m program p) 119 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 3),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=118) (r:=.ex 2 118) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h118]
  have h120 (e : Env n) : Holds (round n 4 m program p) 120 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=119) (r:=.prev 150) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact ptt e
  have h121 (e : Env n) : Holds (round n 4 m program p) 121 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 2),true) ∧ (e 2) = (e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=120) (r:=.and 120 111) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h120,h111]
  have h122 (e : Env n) : Holds (round n 4 m program p) 122 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 3),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=121) (r:=.ex 2 121) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h121]
  have h123 (e : Env n) : Holds (round n 4 m program p) 123 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 2),false) ∨ edge m a b ((e 1),false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=122) (r:=.or 110 86) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h110,h86]
  have h124 (e : Env n) : Holds (round n 4 m program p) 124 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 3),false) ∧ edge m a b ((e 3),false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=123) (r:=.and 113 99) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h113,h99]
  have h125 (e : Env n) : Holds (round n 4 m program p) 125 e ↔ ∃ z : Fin n, reach (edge m a b) (k) ((e 1),false) (z,false) ∧ edge m a b (z,false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=124) (r:=.ex 3 124) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h124]
  have h126 (e : Env n) : Holds (round n 4 m program p) 126 e ↔ (reach (edge m a b) (k) ((e 1),false) ((e 2),false) ∨ edge m a b ((e 1),false) ((e 2),false)) ∨ (∃ z : Fin n, reach (edge m a b) (k) ((e 1),false) (z,false) ∧ edge m a b (z,false) ((e 2),false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=125) (r:=.or 123 125) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h123,h125]
  have h127 (e : Env n) : Holds (round n 4 m program p) 127 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 3),true) ∧ edge m a b ((e 3),true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=126) (r:=.and 116 107) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h116,h107]
  have h128 (e : Env n) : Holds (round n 4 m program p) 128 e ↔ ∃ z : Fin n, reach (edge m a b) (k) ((e 1),false) (z,true) ∧ edge m a b (z,true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=127) (r:=.ex 3 127) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h127]
  have h129 (e : Env n) : Holds (round n 4 m program p) 129 e ↔ reach (edge m a b) (k+1) ((e 1),false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=128) (r:=.or 126 128) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h126,h128,reach,Prod.exists,Bool.exists_bool,exists_or,or_assoc]
  have h130 (e : Env n) : Holds (round n 4 m program p) 130 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 2),true) ∨ edge m a b ((e 1),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=129) (r:=.or 114 90) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h114,h90]
  have h131 (e : Env n) : Holds (round n 4 m program p) 131 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 3),false) ∧ edge m a b ((e 3),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=130) (r:=.and 113 103) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h113,h103]
  have h132 (e : Env n) : Holds (round n 4 m program p) 132 e ↔ ∃ z : Fin n, reach (edge m a b) (k) ((e 1),false) (z,false) ∧ edge m a b (z,false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=131) (r:=.ex 3 131) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h131]
  have h133 (e : Env n) : Holds (round n 4 m program p) 133 e ↔ (reach (edge m a b) (k) ((e 1),false) ((e 2),true) ∨ edge m a b ((e 1),false) ((e 2),true)) ∨ (∃ z : Fin n, reach (edge m a b) (k) ((e 1),false) (z,false) ∧ edge m a b (z,false) ((e 2),true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=132) (r:=.or 130 132) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h130,h132]
  have h134 (e : Env n) : Holds (round n 4 m program p) 134 e ↔ reach (edge m a b) (k) ((e 1),false) ((e 3),true) ∧ edge m a b ((e 3),true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=133) (r:=.and 116 109) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h116,h109]
  have h135 (e : Env n) : Holds (round n 4 m program p) 135 e ↔ ∃ z : Fin n, reach (edge m a b) (k) ((e 1),false) (z,true) ∧ edge m a b (z,true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=134) (r:=.ex 3 134) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h134]
  have h136 (e : Env n) : Holds (round n 4 m program p) 136 e ↔ reach (edge m a b) (k+1) ((e 1),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=135) (r:=.or 133 135) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h133,h135,reach,Prod.exists,Bool.exists_bool,exists_or,or_assoc]
  have h137 (e : Env n) : Holds (round n 4 m program p) 137 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 2),false) ∨ edge m a b ((e 1),true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=136) (r:=.or 117 94) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h117,h94]
  have h138 (e : Env n) : Holds (round n 4 m program p) 138 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 3),false) ∧ edge m a b ((e 3),false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=137) (r:=.and 119 99) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h119,h99]
  have h139 (e : Env n) : Holds (round n 4 m program p) 139 e ↔ ∃ z : Fin n, reach (edge m a b) (k) ((e 1),true) (z,false) ∧ edge m a b (z,false) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=138) (r:=.ex 3 138) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h138]
  have h140 (e : Env n) : Holds (round n 4 m program p) 140 e ↔ (reach (edge m a b) (k) ((e 1),true) ((e 2),false) ∨ edge m a b ((e 1),true) ((e 2),false)) ∨ (∃ z : Fin n, reach (edge m a b) (k) ((e 1),true) (z,false) ∧ edge m a b (z,false) ((e 2),false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=139) (r:=.or 137 139) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h137,h139]
  have h141 (e : Env n) : Holds (round n 4 m program p) 141 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 3),true) ∧ edge m a b ((e 3),true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=140) (r:=.and 122 107) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h122,h107]
  have h142 (e : Env n) : Holds (round n 4 m program p) 142 e ↔ ∃ z : Fin n, reach (edge m a b) (k) ((e 1),true) (z,true) ∧ edge m a b (z,true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=141) (r:=.ex 3 141) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h141]
  have h143 (e : Env n) : Holds (round n 4 m program p) 143 e ↔ reach (edge m a b) (k+1) ((e 1),true) ((e 2),false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=142) (r:=.or 140 142) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h140,h142,reach,Prod.exists,Bool.exists_bool,exists_or,or_assoc]
  have h144 (e : Env n) : Holds (round n 4 m program p) 144 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 2),true) ∨ edge m a b ((e 1),true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=143) (r:=.or 120 96) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h120,h96]
  have h145 (e : Env n) : Holds (round n 4 m program p) 145 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 3),false) ∧ edge m a b ((e 3),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=144) (r:=.and 119 103) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h119,h103]
  have h146 (e : Env n) : Holds (round n 4 m program p) 146 e ↔ ∃ z : Fin n, reach (edge m a b) (k) ((e 1),true) (z,false) ∧ edge m a b (z,false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=145) (r:=.ex 3 145) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h145]
  have h147 (e : Env n) : Holds (round n 4 m program p) 147 e ↔ (reach (edge m a b) (k) ((e 1),true) ((e 2),true) ∨ edge m a b ((e 1),true) ((e 2),true)) ∨ (∃ z : Fin n, reach (edge m a b) (k) ((e 1),true) (z,false) ∧ edge m a b (z,false) ((e 2),true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=146) (r:=.or 144 146) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h144,h146]
  have h148 (e : Env n) : Holds (round n 4 m program p) 148 e ↔ reach (edge m a b) (k) ((e 1),true) ((e 3),true) ∧ edge m a b ((e 3),true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=147) (r:=.and 122 109) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h122,h109]
  have h149 (e : Env n) : Holds (round n 4 m program p) 149 e ↔ ∃ z : Fin n, reach (edge m a b) (k) ((e 1),true) (z,true) ∧ edge m a b (z,true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=148) (r:=.ex 3 148) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h148]
  have h150 (e : Env n) : Holds (round n 4 m program p) 150 e ↔ reach (edge m a b) (k+1) ((e 1),true) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=149) (r:=.or 147 149) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp only [Sem,h147,h149,reach,Prod.exists,Bool.exists_bool,exists_or,or_assoc]
  have h151 (e : Env n) : Holds (round n 4 m program p) 151 e ↔ reach (edge m a b) (k+1) ((e 1),true) ((e 2),false) ∧ reach (edge m a b) (k+1) ((e 1),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=150) (r:=.and 143 136) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h143,h136]
  have h152 (e : Env n) : Holds (round n 4 m program p) 152 e ↔ (e 1) = (e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=151) (r:=.eq 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h153 (e : Env n) : Holds (round n 4 m program p) 153 e ↔ (e 1) = (e 2) ∧ reach (edge m a b) (k+1) ((e 1),true) ((e 2),false) ∧ reach (edge m a b) (k+1) ((e 1),false) ((e 2),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=152) (r:=.and 152 151) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h152,h151]
  have h154 (e : Env n) : Holds (round n 4 m program p) 154 e ↔ reach (edge m a b) (k+1) ((e 1),true) ((e 1),false) ∧ reach (edge m a b) (k+1) ((e 1),false) ((e 1),true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=153) (r:=.ex 2 153) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h153]
  have h155 (e : Env n) : Holds (round n 4 m program p) 155 e ↔ ∃ x : Fin n, reach (edge m a b) (k+1) (x,true) (x,false) ∧ reach (edge m a b) (k+1) (x,false) (x,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=154) (r:=.ex 1 154) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h154]
  have h156 (e : Env n) : Holds (round n 4 m program p) 156 e ↔ ¬ (∃ x : Fin n, reach (edge m a b) (k+1) (x,true) (x,false) ∧ reach (edge m a b) (k+1) (x,false) (x,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=155) (r:=.not 155) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h155]
  have h157 (e : Env n) : Holds (round n 4 m program p) 157 e ↔ ¬ (∃ x : Fin n, reach (edge m a b) (k+1) (x,true) (x,false) ∧ reach (edge m a b) (k+1) (x,false) (x,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=156) (r:=.ex 4 156) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update,h156]
  exact ⟨⟨h129,h136,h143,h150⟩, h157⟩
theorem initial {n} (m : Nat) (a b : Fin n) : Inv m a b 0 (program.map fun _ => 0) := by
  have hz (i : Nat) : getRel (program.map fun _ => 0) i = 0 := by
    simp [getRel,List.getD_eq_getElem?_getD,List.getElem?_map]
  unfold Inv Tag Holds
  simp only [hz,reach]
  simp
theorem everyRound {n} (m : Nat) (a b : Fin n) (hc : Chosen m a b) (k : Nat) :
    Inv m a b k (iter n 4 m program k (program.map fun _ => 0)) := by
  induction k with
  | zero => exact initial m a b
  | succ k ih =>
    rw [iter_succ']
    exact (roundSpec m a b hc k _ ih).1

theorem allBits {n m} (a : Fin n) (p : List Nat) {Q : Prop}
    (h : Tag (n:=n) (round n 4 m program p) 157 (fun _ => Q)) :
    getRel (round n 4 m program p) 157 = 2 ^ (n^4) - 1 ↔ Q := by
  constructor
  · intro eq
    apply (h (fun _ => a)).1
    unfold Holds
    rw [eq,Nat.testBit_two_pow_sub_one]
    simpa using pack_lt (fun _ => a)
  · intro hq
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n^4
    · obtain ⟨x,y,z,w,hx,hy,hz,hw,he⟩ := enc_of_lt ht
      let e : Env n := fun i => if i=1 then ⟨x,hx⟩ else if i=2 then ⟨y,hy⟩ else if i=3 then ⟨z,hz⟩ else ⟨w,hw⟩
      have hp : pack e = t := by simpa [pack,e] using he.symm
      have ok := (h e).2 hq
      simpa only [Holds,hp,ht,decide_true] using ok
    · rw [rule_read (i:=156) (r:=.ex 4 156) program p (by rfl) (by decide) (by unfold positiveReads; decide)]
      simp [evalRule,tb_maskOf,ht]

set_option maxRecDepth 8000 in
theorem solve {n m : Nat} (hn : 1 ≤ n) (a b c : Fin n)
    (hc : Chosen m a b) (dt : DT n m a b c) :
    answer n 4 m program = threeCol n m := by
  have len : program.length = 157 := by decide
  let K := program.length * n ^ 4
  have bound : Fintype.card ((Fin n × Bool) × (Fin n × Bool)) < K := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,K,len]
    have hle : n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
    have hpos : 0 < n^2 := by positivity
    rw [show n * 2 * (n * 2) = 4 * n^2 by ring]
    omega
  obtain ⟨j,hj⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
  let start := program.map (fun _ => 0)
  let p := iter n 4 m program j start
  have good := (roundSpec m a b hc j p (everyRound m a b hc j)).2
  apply Bool.eq_iff_iff.mpr
  change (getRel (iter n 4 m program K start) program.length == 2^(n^4)-1) = true ↔ _
  rw [hj,iter_succ',len,beq_iff_eq]
  rw [allBits a p good, colorPath a b c dt.1 dt.2.1 dt.2.2.1 (cover dt)]
  simp only [← hj,complete _ bound]


end PEqualNP.Outside.L_lib_24598.Construction
open PEqualNP.Outside.L_lib_24598.Construction PEqualNP.Outside.L_lib_24598.Selectors in
set_option maxRecDepth 8000 in
theorem PEqualNP.Outside.L_lib_24598 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 4 true rules = true ∧ rules.length ≤ 512 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ a b c : ℕ, a < n ∧ b < n ∧ c < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧
      ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c →
        (PEqualNP.UniformTemplate.adj m a v = true ∨ PEqualNP.UniformTemplate.adj m b v = true ∨ PEqualNP.UniformTemplate.adj m c v = true)) →
    PEqualNP.UniformTemplate.answer n 4 m rules = PEqualNP.UniformTemplate.threeCol n m := by
  refine ⟨program, by decide, by decide, ?_⟩
  rintro n m hn ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,rest⟩
  have ht : DT n m x y z := ⟨hxy,hxz,hyz,fun v hv dx dy dz => by
    simpa only [adj_symm m v x,adj_symm m v y,adj_symm m v z] using rest v hv dx dy dz⟩
  obtain ⟨a,b,c,hc,hd⟩ := anchors (n:=n) (m:=m) ⟨x,y,z,hx,hy,hz,ht⟩
  exact solve hn a b c hc hd

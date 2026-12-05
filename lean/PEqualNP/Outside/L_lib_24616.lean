import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24616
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
theorem aE23 : maskOf (n ^ 3) (fun t => adj m (dig n t 2) (dig n t 3)) =
    R3 n (fun x y z => adj m y z) := rfl
theorem aE21 : maskOf (n ^ 3) (fun t => adj m (dig n t 2) (dig n t 1)) =
    R3 n (fun x y z => adj m y x) := rfl
theorem aE32 : maskOf (n ^ 3) (fun t => adj m (dig n t 3) (dig n t 2)) =
    R3 n (fun x y z => adj m z y) := rfl
theorem aeq12 : maskOf (n ^ 3) (fun t => dig n t 1 == dig n t 2) =
    R3 n (fun x y z => x == y) := rfl
theorem aeq13 : maskOf (n ^ 3) (fun t => dig n t 1 == dig n t 3) =
    R3 n (fun x y z => x == z) := rfl
theorem aeq23 : maskOf (n ^ 3) (fun t => dig n t 2 == dig n t 3) =
    R3 n (fun x y z => y == z) := rfl
theorem alt12 : maskOf (n ^ 3) (fun t => decide (dig n t 1 < dig n t 2)) =
    R3 n (fun x y z => decide (x < y)) := rfl
theorem alt21 : maskOf (n ^ 3) (fun t => decide (dig n t 2 < dig n t 1)) =
    R3 n (fun x y z => decide (y < x)) := rfl
end atoms

def rules : List Rule :=
  [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.E 2 1, Rule.eq 1 2, Rule.eq 1 3,
   Rule.eq 2 3, Rule.lt 1 2, Rule.lt 2 1, Rule.not 2, Rule.not 6, Rule.and 11 10,
   Rule.and 12 3, Rule.ex 3 13, Rule.not 1, Rule.not 5, Rule.and 16 15, Rule.and 17 14,
   Rule.ex 2 18, Rule.not 19, Rule.not 3, Rule.not 7, Rule.and 22 21, Rule.and 23 2,
   Rule.ex 3 24, Rule.not 4, Rule.and 16 26, Rule.and 27 25, Rule.ex 1 28, Rule.not 29,
   Rule.and 9 30, Rule.ex 2 31, Rule.not 32, Rule.and 20 33, Rule.and 8 20, Rule.ex 1 35,
   Rule.not 36, Rule.and 30 37, Rule.and 38 4, Rule.ex 2 39, Rule.and 38 3, Rule.ex 2 41,
   Rule.and 34 1, Rule.ex 1 43, Rule.and 1 40, Rule.and 45 44, Rule.E 3 2, Rule.and 47 42,
   Rule.and 48 44, Rule.prev 61, Rule.prev 56, Rule.and 50 7, Rule.ex 2 52, Rule.and 53 49,
   Rule.ex 3 54, Rule.or 46 55, Rule.and 51 7, Rule.ex 2 57, Rule.and 58 49, Rule.ex 3 59,
   Rule.or 5 60, Rule.and 56 5, Rule.not 62]

section sem
variable (n m : Nat)

def P1 (x : Nat) : Bool :=
  !((List.range n).any fun v => ((!(x == v)) && !adj m x v) &&
    (List.range n).any fun w => ((!(x == w)) && !adj m x w) && adj m v w)
def P2 (y : Nat) : Bool :=
  !((List.range n).any fun v => ((!(v == y)) && !adj m y v) &&
    (List.range n).any fun w => ((!(y == w)) && !adj m y w) && adj m v w)
def L1 (x : Nat) : Bool := P1 n m x && !((List.range n).any fun v => decide (v < x) && P2 n m v)
def L2 (y : Nat) : Bool := P2 n m y && !((List.range n).any fun v => decide (v < y) && P1 n m v)
def NA (u : Nat) : Bool := (List.range n).any fun v => L2 n m v && adj m v u
def NB (u : Nat) : Bool := (List.range n).any fun v => L1 n m v && adj m v u
def g (u v : Nat) : Bool := (adj m u v && NA n m u) && NB n m v
end sem

def newO (n : Nat) (gg E : Nat → Nat → Bool) (u v : Nat) : Bool :=
  gg u v || (List.range n).any fun w => ((List.range n).any fun v' => E u v' && (v' == w)) && gg w v
def newE (n : Nat) (gg O : Nat → Nat → Bool) (u v : Nat) : Bool :=
  (u == v) || (List.range n).any fun w => ((List.range n).any fun v' => O u v' && (v' == w)) && gg w v

theorem round_spec (n m : Nat) (prv : List Nat) (O E : Nat → Nat → Bool)
    (h56 : getRel prv 56 = R3 n (fun x y _ => O x y))
    (h61 : getRel prv 61 = R3 n (fun x y _ => E x y)) :
    getRel (UniformTemplate.round n 3 m rules prv) 56 = R3 n (fun x y _ => newO n (g n m) E x y) ∧
    getRel (UniformTemplate.round n 3 m rules prv) 61 = R3 n (fun x y _ => newE n (g n m) O x y) ∧
    getRel (UniformTemplate.round n 3 m rules prv) 63 =
      R3 n (fun x y _ => !(newO n (g n m) E x y && (x == y))) := by
  unfold UniformTemplate.round rules
  simp only [getRel] at h56 h61
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, h56, h61, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one,
    aE12 n m, aE13 n m, aE23 n m, aE21 n m, aE32 n m, aeq12 n, aeq13 n, aeq23 n, alt12 n, alt21 n,
    R_and, R_or, R_not, R_ex1, R_ex2, R_ex3]
  refine ⟨rfl, rfl, rfl⟩

theorem newO_iff (n : Nat) (gg E : Nat → Nat → Bool) (u v : Nat) :
    newO n gg E u v = true ↔ gg u v = true ∨ ∃ w, w < n ∧ E u w = true ∧ gg w v = true := by
  simp only [newO, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h | ⟨w, hw, ⟨v', hv', h1, rfl⟩, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v', hv', h1, h2⟩
  · rintro (h | ⟨w, hw, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, ⟨w, hw, h1, rfl⟩, h2⟩

theorem newE_iff (n : Nat) (gg O : Nat → Nat → Bool) (u v : Nat) :
    newE n gg O u v = true ↔ u = v ∨ ∃ w, w < n ∧ O u w = true ∧ gg w v = true := by
  simp only [newE, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h | ⟨w, hw, ⟨v', hv', h1, rfl⟩, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v', hv', h1, h2⟩
  · rintro (h | ⟨w, hw, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, ⟨w, hw, h1, rfl⟩, h2⟩

def OE (n : Nat) (gg : Nat → Nat → Bool) : Nat → (Nat → Nat → Bool) × (Nat → Nat → Bool)
  | 0 => (fun _ _ => false, fun _ _ => false)
  | k + 1 => (newO n gg (OE n gg k).2, newE n gg (OE n gg k).1)

def Inv (n m k : Nat) (s : List Nat) : Prop :=
  getRel s 56 = R3 n (fun x y _ => (OE n (g n m) k).1 x y) ∧
  getRel s 61 = R3 n (fun x y _ => (OE n (g n m) k).2 x y)

theorem inv_round (n m k : Nat) (s : List Nat) (h : Inv n m k s) :
    Inv n m (k + 1) (UniformTemplate.round n 3 m rules s) := by
  have := round_spec n m s _ _ h.1 h.2
  exact ⟨this.1, this.2.1⟩

theorem inv_iter (n m : Nat) : ∀ j k (s : List Nat), Inv n m k s →
    Inv n m (k + j) (iter n 3 m rules j s) := by
  intro j
  induction j with
  | zero => intro k s h; simpa [iter] using h
  | succ j ih =>
    intro k s h
    have := ih (k + 1) _ (inv_round n m k s h)
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 3 m rl (k + 1) s = UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 3 m rl s)

theorem inv_zero (n m : Nat) : Inv n m 0 (rules.map fun _ => 0) := by
  constructor
  · show 0 = _; exact (maskOf_false _).symm
  · show 0 = _; exact (maskOf_false _).symm

theorem answer_iff (n m : Nat) (hn : 1 ≤ n) :
    answer n 3 m rules = true ↔ ∀ x, x < n → (OE n (g n m) (63 * n ^ 3)).1 x x = false := by
  have hK : 63 * n ^ 3 = (63 * n ^ 3 - 1) + 1 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    omega
  have hlen : rules.length * n ^ 3 = 63 * n ^ 3 := rfl
  unfold answer
  simp only [hlen]
  rw [hK, iter_succ']
  have hI := inv_iter n m (63 * n ^ 3 - 1) 0 _ (inv_zero n m)
  rw [Nat.zero_add] at hI
  have hrl : rules.length = 63 := rfl
  rw [hrl, (round_spec n m _ _ _ hI.1 hI.2).2.2]
  simp only [beq_iff_eq]
  unfold R3
  rw [maskOf_full]
  constructor
  · intro h x hx
    have := h (enc n x x 0) (enc_lt hx hx (by omega))
    rw [dig_enc1 hx, dig_enc2 hx hx] at this
    simpa [OE] using this
  · intro h t ht
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
    rw [dig_enc1 hx, dig_enc2 hx hy]
    by_cases hxy : x = y
    · subst hxy
      have := h x hx
      simp only [OE] at this
      simp [this]
    · simp [hxy]

section gen
variable (n : Nat) (gg : Nat → Nat → Bool)

theorem sound (c : Nat → Bool)
    (hc : ∀ u v : Nat, u < n → v < n → gg u v = true → c u ≠ c v) :
    ∀ k u v, u < n → v < n →
      ((OE n gg k).1 u v = true → c u ≠ c v) ∧ ((OE n gg k).2 u v = true → c u = c v) := by
  intro k
  induction k with
  | zero => intro u v _ _; simp [OE]
  | succ k ih =>
    intro u v hu hv
    simp only [OE, newO_iff, newE_iff]
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact hc u v hu hv h
      · have e1 := (ih u w hu hw).2 h1
        have e2 := hc w v hw hv h2
        rw [e1]; exact e2
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · rw [h]
      · have e1 := (ih u w hu hw).1 h1
        have e2 := hc w v hw hv h2
        revert e1 e2
        cases c u <;> cases c w <;> cases c v <;> simp

theorem mono : ∀ k u v,
    ((OE n gg k).1 u v = true → (OE n gg (k + 1)).1 u v = true) ∧
    ((OE n gg k).2 u v = true → (OE n gg (k + 1)).2 u v = true) := by
  intro k
  induction k with
  | zero => intro u v; simp [OE]
  | succ k ih =>
    intro u v
    simp only [OE, newO_iff, newE_iff] at ih ⊢
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).2 h1, h2⟩
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).1 h1, h2⟩

theorem mono_le (k : Nat) : ∀ j u v, k ≤ j →
    ((OE n gg k).1 u v = true → (OE n gg j).1 u v = true) ∧
    ((OE n gg k).2 u v = true → (OE n gg j).2 u v = true) := by
  intro j
  induction j with
  | zero => intro u v h; rw [show k = 0 by omega]; exact ⟨id, id⟩
  | succ j ih =>
    intro u v h
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; exact ⟨id, id⟩
    · have := ih u v (by omega)
      exact ⟨fun x => (mono n gg j u v).1 (this.1 x), fun x => (mono n gg j u v).2 (this.2 x)⟩

def agree (k j : Nat) : Prop :=
  ∀ u v, u < n → v < n → (OE n gg k).1 u v = (OE n gg j).1 u v ∧ (OE n gg k).2 u v = (OE n gg j).2 u v

theorem agree_step (k j : Nat) (h : agree n gg k j) : agree n gg (k + 1) (j + 1) := by
  intro u v hu hv
  simp only [OE]
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [newO_iff, newO_iff]
    constructor
    · rintro (h1 | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
    · rintro (h1 | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
  · apply Bool.eq_iff_iff.mpr
    rw [newE_iff, newE_iff]
    constructor
    · rintro (h1 | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩
    · rintro (h1 | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩

end gen

theorem agree_forever (n : Nat) (gg : Nat → Nat → Bool) (j : Nat) (h : agree n gg j (j + 1)) : ∀ i, agree n gg j (j + i) := by
  intro i
  induction i with
  | zero => intro u v _ _; exact ⟨rfl, rfl⟩
  | succ i ih =>
    have h2 := agree_step n gg j (j + i) ih
    intro u v hu hv
    have a := h u v hu hv
    have b := h2 u v hu hv
    rw [show j + (i + 1) = j + i + 1 by omega]
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

def cnt (n : Nat) (gg : Nat → Nat → Bool) (k : Nat) : Nat :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg k).1 p.1 p.2 = true)).card +
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg k).2 p.1 p.2 = true)).card

theorem cnt_le (n : Nat) (gg : Nat → Nat → Bool) (k : Nat) : cnt n gg k ≤ 2 * (n * n) := by
  unfold cnt
  have h1 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n gg k).1 p.1 p.2 = true)
  have h2 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n gg k).2 p.1 p.2 = true)
  rw [Finset.card_product, Finset.card_range] at h1 h2
  omega

theorem cnt_lt (n : Nat) (gg : Nat → Nat → Bool) (k : Nat) (h : ¬ agree n gg k (k + 1)) : cnt n gg k < cnt n gg (k + 1) := by
  unfold agree at h
  push Not at h
  obtain ⟨u, v, hu, hv, hne⟩ := h
  have s1 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg k).1 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg (k + 1)).1 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n gg k p.1 p.2).1 b⟩
  have s2 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg k).2 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg (k + 1)).2 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n gg k p.1 p.2).2 b⟩
  have hm : (u, v) ∈ Finset.range n ×ˢ Finset.range n := by simp [hu, hv]
  unfold cnt
  by_cases h1 : (OE n gg k).1 u v = (OE n gg (k + 1)).1 u v
  · have h2 := hne h1
    have hk : (OE n gg k).2 u v = false := by
      cases e : (OE n gg k).2 u v
      · rfl
      · exact absurd ((mono n gg k u v).2 e) (by rw [← e]; exact Ne.symm h2 ∘ Eq.symm ∘ Eq.symm)
    have hk1 : (OE n gg (k + 1)).2 u v = true := by
      cases e : (OE n gg (k + 1)).2 u v
      · exact absurd (hk.trans e.symm) h2
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg k).2 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg (k + 1)).2 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s2]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s1
    omega
  · have hk : (OE n gg k).1 u v = false := by
      cases e : (OE n gg k).1 u v
      · rfl
      · exact absurd (e.trans ((mono n gg k u v).1 e).symm) h1
    have hk1 : (OE n gg (k + 1)).1 u v = true := by
      cases e : (OE n gg (k + 1)).1 u v
      · exact absurd (hk.trans e.symm) h1
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg k).1 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n gg (k + 1)).1 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s1]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s2
    omega

theorem stab_exists (n : Nat) (gg : Nat → Nat → Bool) : ∀ k, (∃ j, j ≤ k ∧ agree n gg j (j + 1)) ∨ k ≤ cnt n gg k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : agree n gg k (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt n gg k ha; omega

theorem stab (n : Nat) (gg : Nat → Nat → Bool) (hn : 1 ≤ n) : ∀ k u v, u < n → v < n →
    (OE n gg k).1 u v = true → (OE n gg (63 * n ^ 3)).1 u v = true := by
  intro k u v hu hv hk
  have hK : 2 * (n * n) + 1 ≤ 63 * n ^ 3 := by
    have : n * n ≤ n ^ 3 := by
      rw [show n ^ 3 = n * n * n by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  obtain ⟨j, hj, ha⟩ : ∃ j, j ≤ 2 * (n * n) + 1 ∧ agree n gg j (j + 1) := by
    rcases stab_exists n gg (2 * (n * n) + 1) with h | h
    · exact h
    · have := cnt_le n gg (2 * (n * n) + 1); omega
  have hf := agree_forever n gg j ha
  have h1 := (mono_le n gg k (max k j) u v (le_max_left _ _)).1 hk
  have e1 := (hf (max k j - j) u v hu hv).1
  rw [show j + (max k j - j) = max k j by omega] at e1
  have e2 := (hf (63 * n ^ 3 - j) u v hu hv).1
  rw [show j + (63 * n ^ 3 - j) = 63 * n ^ 3 by omega] at e2
  rw [← e2, e1]; exact h1

def Gr (n : Nat) (gg : Nat → Nat → Bool) (hs : ∀ u v, gg u v = gg v u) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ gg i j = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [hs]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem walk_lemma (n : Nat) (gg : Nat → Nat → Bool) (hs : ∀ u v, gg u v = gg v u) :
    ∀ (a b : Fin n) (p : (Gr n gg hs).Walk a b) (k : Nat), p.length < k →
    (Odd p.length → (OE n gg k).1 b a = true) ∧ (Even p.length → (OE n gg k).2 b a = true) := by
  intro a b p
  induction p with
  | nil =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp [OE, newE_iff]
  | @cons a c b h q ih =>
    intro k hk
    simp only [SimpleGraph.Walk.length_cons] at hk ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hq := ih k (by omega)
    have hadj : gg c a = true := by
      have : gg a c = true := h.2
      rwa [hs] at this
    simp only [OE, newO_iff, newE_iff]
    constructor
    · intro ho
      have he : Even q.length := by
        rcases Nat.even_or_odd q.length with e | e
        · exact e
        · exact absurd ho (Nat.not_odd_iff_even.mpr (Odd.add_one e))
      exact Or.inr ⟨c, c.isLt, hq.2 he, hadj⟩
    · intro he
      have ho : Odd q.length := by
        rcases Nat.even_or_odd q.length with e | e
        · exact absurd he (Nat.not_even_iff_odd.mpr (Even.add_one e))
        · exact e
      exact Or.inr ⟨c, c.isLt, hq.1 ho, hadj⟩

theorem main_gen (n : Nat) (gg : Nat → Nat → Bool) (hs : ∀ u v, gg u v = gg v u)
    (hl : ∀ u, gg u u = false) (hn : 1 ≤ n) :
    (∀ x, x < n → (OE n gg (63 * n ^ 3)).1 x x = false) ↔
      ∃ c : Nat → Bool, ∀ u v : Nat, u < n → v < n → gg u v = true → c u ≠ c v := by
  constructor
  · intro h
    have hb : (Gr n gg hs).IsBipartite := by
      rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
      intro v p
      by_contra hne
      have ho : Odd p.length := Nat.not_even_iff_odd.mp hne
      have h1 := (walk_lemma n gg hs v v p (p.length + 1) (by omega)).1 ho
      have h2 := stab n gg hn _ v v v.isLt v.isLt h1
      rw [h v v.isLt] at h2
      exact Bool.false_ne_true h2
    obtain ⟨C⟩ := hb
    refine ⟨fun u => if hu : u < n then decide (C ⟨u, hu⟩ = 0) else false, ?_⟩
    intro u v hu hv huv
    have hne' : (⟨u, hu⟩ : Fin n) ≠ ⟨v, hv⟩ := by
      intro e
      have : u = v := Fin.mk.inj_iff.mp e
      subst this
      rw [hl] at huv
      exact Bool.false_ne_true huv
    have hne : C ⟨u, hu⟩ ≠ C ⟨v, hv⟩ :=
      C.valid (show (Gr n gg hs).Adj ⟨u, hu⟩ ⟨v, hv⟩ from ⟨hne', huv⟩)
    simp only [hu, hv, dite_true]
    revert hne
    generalize C ⟨u, hu⟩ = a
    generalize C ⟨v, hv⟩ = b
    revert a b
    decide
  · rintro ⟨c, hc⟩ x hx
    cases e : (OE n gg (63 * n ^ 3)).1 x x
    · rfl
    · exact absurd rfl ((sound n gg c hc (63 * n ^ 3) x x hx hx).1 e)

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_self (m u : Nat) : adj m u u = false := by
  simp [adj]

section sem2
variable (n m : Nat)

theorem nbeq (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun e => h e.symm
    simp [h, h']

theorem P2_eq (x : Nat) : P2 n m x = P1 n m x := by
  unfold P1 P2
  simp only [show ∀ v, (v == x) = (x == v) from fun v => nbeq v x]

theorem L2_eq (x : Nat) : L2 n m x = L1 n m x := by
  unfold L1 L2
  simp only [P2_eq]

theorem NA_eq (x : Nat) : NA n m x = NB n m x := by
  unfold NA NB
  simp only [L2_eq]

theorem g_eq (u v : Nat) : g n m u v = ((adj m u v && NB n m u) && NB n m v) := by
  unfold g; rw [NA_eq]

theorem g_symm (u v : Nat) : g n m u v = g n m v u := by
  rw [g_eq, g_eq, adj_symm m u v]
  cases NB n m u <;> cases NB n m v <;> simp

theorem g_self (u : Nat) : g n m u u = false := by
  rw [g_eq, adj_self]; rfl

def Pp (a : Nat) : Prop := ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a →
  adj m a u = false → adj m a v = false → adj m u v = false

theorem P1_iff (x : Nat) : P1 n m x = true ↔ Pp n m x := by
  unfold Pp
  simp [P1]
  constructor
  · intro h u v hu hv hux hvx hau hav
    exact h u hu (Ne.symm hux) hau v hv (Ne.symm hvx) hav
  · intro h u hu hux hau v hv hvx hav
    exact h u v hu hv (Ne.symm hux) (Ne.symm hvx) hau hav

end sem2

section fin
variable (n m : Nat)

theorem L1_iff (v : Nat) :
    L1 n m v = true ↔ P1 n m v = true ∧ ∀ w, w < n → w < v → P1 n m w = false := by
  simp [L1, P2_eq]

theorem least_exists (hyp : ∃ a, a < n ∧ Pp n m a) :
    ∃ a0, a0 < n ∧ P1 n m a0 = true ∧ ∀ v, v < a0 → P1 n m v = false := by
  classical
  obtain ⟨a, ha, hp⟩ := hyp
  have hex : ∃ a, a < n ∧ P1 n m a = true := ⟨a, ha, (P1_iff n m a).mpr hp⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun v hv => ?_⟩
  have h1 := Nat.find_min hex hv
  have h2 : v < n := lt_trans hv (Nat.find_spec hex).1
  cases e : P1 n m v
  · rfl
  · exact absurd ⟨h2, e⟩ h1

theorem NB_eq (a0 : Nat) (ha0 : a0 < n) (hp : P1 n m a0 = true)
    (hmin : ∀ v, v < a0 → P1 n m v = false) (u : Nat) : NB n m u = adj m a0 u := by
  unfold NB
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨v, hv, hL, hadj⟩
    rw [L1_iff] at hL
    rcases lt_trichotomy v a0 with h | h | h
    · rw [hmin v h] at hL; exact absurd hL.1 Bool.false_ne_true
    · subst h; exact hadj
    · rw [hL.2 a0 ha0 h] at hp; exact absurd hp Bool.false_ne_true
  · intro h
    exact ⟨a0, ha0, (L1_iff n m a0).mpr ⟨hp, fun w _ hw => hmin w hw⟩, h⟩

theorem encode3 (col : ℕ → ℕ) (hcol : ∀ i, col i < 3) :
    ∀ n, ∃ c < 3 ^ n, ∀ i < n, dig 3 c (i + 1) = col i := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c, hc, hdig⟩ := ih
    refine ⟨c + col n * 3 ^ n, ?_, fun i hi => ?_⟩
    · have : col n ≤ 2 := by have := hcol n; omega
      have : (col n + 1) * 3 ^ n ≤ 3 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [pow_succ']
      omega
    · unfold dig
      simp only [Nat.add_sub_cancel]
      by_cases hin : i = n
      · subst hin
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
          Nat.mod_eq_of_lt (hcol i)]
      · have hilt : i < n := by omega
        have hpow : 3 ^ n = 3 ^ i * 3 ^ (n - i) := by rw [← pow_add]; congr 1; omega
        have hpow2 : 3 ^ (n - i) = 3 * 3 ^ (n - i - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow, ← mul_assoc, mul_comm (col n) (3 ^ i), mul_assoc,
          Nat.add_mul_div_left _ _ (by positivity), hpow2, ← mul_assoc, mul_comm (col n) 3, mul_assoc,
          Nat.add_mul_mod_self_left]
        exact hdig i hilt

theorem threeCol_of_col (col : ℕ → ℕ) (hcol : ∀ i, col i < 3)
    (hv : ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v) : threeCol n m = true := by
  obtain ⟨c, hc, hdig⟩ := encode3 col hcol n
  unfold threeCol
  rw [List.any_eq_true]
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  simp only [List.all_eq_true, List.mem_range]
  intro u hu v hv'
  cases hadj : adj m u v
  · rfl
  · rw [hdig u hu, hdig v hv']
    have := hv u v hu hv' hadj
    simp [this]

theorem col_of_threeCol (h : threeCol n m = true) :
    ∃ col : ℕ → ℕ, (∀ i, col i < 3) ∧ ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v := by
  unfold threeCol at h
  rw [List.any_eq_true] at h
  obtain ⟨c, _, hc⟩ := h
  simp only [List.all_eq_true, List.mem_range] at hc
  refine ⟨fun u => dig 3 c (u + 1), fun i => Nat.mod_lt _ (by omega), ?_⟩
  intro u v hu hv hadj e
  have := hc u hu v hv
  rw [hadj] at this
  simp [e] at this

theorem tc_iff (a0 : Nat) (ha0 : a0 < n) (hP : Pp n m a0) (hNB : ∀ u, NB n m u = adj m a0 u) :
    threeCol n m = true ↔ ∃ c : Nat → Bool, ∀ u v, u < n → v < n → g n m u v = true → c u ≠ c v := by
  have hg : ∀ u v, g n m u v = true ↔ adj m u v = true ∧ adj m a0 u = true ∧ adj m a0 v = true := by
    intro u v
    rw [g_eq, hNB, hNB]
    simp only [Bool.and_eq_true]
    tauto
  constructor
  · intro h
    obtain ⟨col, hcol, hv⟩ := col_of_threeCol n m h
    refine ⟨fun u => decide (col u = (col a0 + 1) % 3), ?_⟩
    intro u v hu hv' huv
    obtain ⟨h1, h2, h3⟩ := (hg u v).mp huv
    have d1 := hv u v hu hv' h1
    have d2 := hv a0 u ha0 hu h2
    have d3 := hv a0 v ha0 hv' h3
    have c1 := hcol u
    have c2 := hcol v
    have c3 := hcol a0
    intro e
    by_cases eu : col u = (col a0 + 1) % 3
    · have ev : col v = (col a0 + 1) % 3 := by
        have := e; simp only [eu, decide_true] at this
        exact of_decide_eq_true this.symm
      omega
    · have ev : ¬ col v = (col a0 + 1) % 3 := by
        intro ev; apply eu
        have := e; simp only [ev, decide_true] at this
        exact of_decide_eq_true this
      omega
  · rintro ⟨c, hc⟩
    apply threeCol_of_col n m (fun u => if adj m a0 u then (if c u then 1 else 2) else 0)
    · intro i; split <;> [split <;> omega; omega]
    · intro u v hu hv huv
      by_cases au : adj m a0 u = true
      · by_cases av : adj m a0 v = true
        · have := hc u v hu hv ((hg u v).mpr ⟨huv, au, av⟩)
          simp only [au, av, ite_true]
          cases hcu : c u <;> cases hcv : c v <;> simp_all
        · have hav : adj m a0 v = false := Bool.eq_false_iff.mpr av
          cases hcu : c u <;> simp [au, hav,]
      · by_cases av : adj m a0 v = true
        · have hau : adj m a0 u = false := Bool.eq_false_iff.mpr au
          cases hcv : c v <;> simp [av, hau,]
        · exfalso
          by_cases hua : u = a0
          · subst hua; exact av huv
          · by_cases hva : v = a0
            · subst hva; rw [adj_symm] at huv; exact au huv
            · have := hP u v hu hv hua hva (Bool.eq_false_iff.mpr au) (Bool.eq_false_iff.mpr av)
              rw [this] at huv; exact Bool.false_ne_true huv

end fin

theorem wf : WellFormed 3 true rules = true := by decide

end PEqualNP.Outside.L_lib_24616

theorem PEqualNP.Outside.L_lib_24616 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 128 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ a : ℕ, a < n ∧ ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a →
      PEqualNP.UniformTemplate.adj m a u = false → PEqualNP.UniformTemplate.adj m a v = false →
      PEqualNP.UniformTemplate.adj m u v = false) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m := by
  refine ⟨PEqualNP.Outside.L_lib_24616.rules, PEqualNP.Outside.L_lib_24616.wf, by decide, ?_⟩
  intro n m hn hyp
  obtain ⟨a0, ha0, hp, hmin⟩ := PEqualNP.Outside.L_lib_24616.least_exists n m hyp
  have hNB := PEqualNP.Outside.L_lib_24616.NB_eq n m a0 ha0 hp hmin
  apply Bool.eq_iff_iff.mpr
  rw [PEqualNP.Outside.L_lib_24616.answer_iff n m hn,
    PEqualNP.Outside.L_lib_24616.main_gen n _ (PEqualNP.Outside.L_lib_24616.g_symm n m)
      (PEqualNP.Outside.L_lib_24616.g_self n m) hn,
    PEqualNP.Outside.L_lib_24616.tc_iff n m a0 ha0 ((PEqualNP.Outside.L_lib_24616.P1_iff n m a0).mp hp) hNB]

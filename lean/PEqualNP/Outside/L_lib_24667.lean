import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24667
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
theorem aeq32 : maskOf (n ^ 3) (fun t => dig n t 3 == dig n t 2) =
    R3 n (fun x y z => z == y) := rfl
end atoms

def rules : List Rule :=
  [Rule.prev 13, Rule.eq 2 3, Rule.and 1 2, Rule.ex 2 3, Rule.eq 1 2, Rule.eq 3 2, Rule.not 6,
   Rule.E 3 2, Rule.not 8, Rule.and 7 9, Rule.and 4 10, Rule.ex 3 11, Rule.or 5 12, Rule.eq 1 3,
   Rule.and 13 14, Rule.ex 1 15, Rule.and 8 16, Rule.ex 3 17, Rule.and 13 18, Rule.ex 2 19]

def newJ (n m : Nat) (J : Nat → Nat → Bool) (x y : Nat) : Bool :=
  (x == y) || (List.range n).any fun w =>
    ((List.range n).any fun v => J x v && (v == w)) && (!(w == y) && !adj m w y)

def F (n m : Nat) (J : Nat → Nat → Bool) (x : Nat) : Bool :=
  (List.range n).any fun u => J x u &&
    ((List.range n).any fun w => adj m w u && ((List.range n).any fun v => J v u && (v == w)))

theorem round_spec (n m : Nat) (prv : List Nat) (J : Nat → Nat → Bool)
    (h13 : getRel prv 13 = R3 n (fun x y _ => J x y)) :
    getRel (UniformTemplate.round n 3 m rules prv) 13 = R3 n (fun x y _ => newJ n m J x y) ∧
    getRel (UniformTemplate.round n 3 m rules prv) 20 = R3 n (fun x _ _ => F n m (newJ n m J) x) := by
  unfold UniformTemplate.round rules
  simp only [getRel] at h13
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, h13, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one,
    aE32 n m, aeq12 n, aeq13 n, aeq23 n, aeq32 n,
    R_and, R_or, R_not, R_ex1, R_ex2, R_ex3]
  refine ⟨rfl, rfl⟩

def Jk (n m : Nat) : Nat → Nat → Nat → Bool
  | 0 => fun _ _ => false
  | k + 1 => newJ n m (Jk n m k)

def Inv (n m k : Nat) (s : List Nat) : Prop :=
  getRel s 13 = R3 n (fun x y _ => Jk n m k x y)

theorem inv_iter (n m : Nat) : ∀ j k (s : List Nat), Inv n m k s →
    Inv n m (k + j) (iter n 3 m rules j s) := by
  intro j
  induction j with
  | zero => intro k s h; simpa [iter] using h
  | succ j ih =>
    intro k s h
    have := ih (k + 1) _ (round_spec n m s _ h).1
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem iter_succ' (n m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n 3 m rl (k + 1) s = UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 3 m rl s)

theorem inv_zero (n m : Nat) : Inv n m 0 (rules.map fun _ => 0) := by
  show 0 = _; exact (maskOf_false _).symm

theorem final (n m k : Nat) (hk : 1 ≤ k) :
    getRel (iter n 3 m rules k (rules.map fun _ => 0)) 20 = R3 n (fun x _ _ => F n m (Jk n m k) x) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_succ']
  have hI := inv_iter n m k 0 _ (inv_zero n m)
  rw [Nat.zero_add] at hI
  exact (round_spec n m _ _ hI).2

theorem newJ_iff (n m : Nat) (J : Nat → Nat → Bool) (x y : Nat) :
    newJ n m J x y = true ↔ x = y ∨ ∃ w, w < n ∧ J x w = true ∧ w ≠ y ∧ adj m w y = false := by
  simp only [newJ, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro (h | ⟨w, hw, ⟨v', hv', h1, rfl⟩, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v', hv', h1, h2, h3⟩
  · rintro (h | ⟨w, hw, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨w, hw, ⟨w, hw, h1, rfl⟩, h2, h3⟩

theorem F_iff (n m : Nat) (J : Nat → Nat → Bool) (x : Nat) :
    F n m J x = true ↔ ∃ u, u < n ∧ J x u = true ∧ ∃ w, w < n ∧ adj m w u = true ∧ J w u = true := by
  simp only [F, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨u, hu, h1, w, hw, h2, v, hv, h3, rfl⟩
    exact ⟨u, hu, h1, v, hv, h2, h3⟩
  · rintro ⟨u, hu, h1, w, hw, h2, h3⟩
    exact ⟨u, hu, h1, w, hw, h2, w, hw, h3, rfl⟩

section reach
variable (n m : Nat)

def conn (x y : Nat) : Prop := ∀ S : ℕ → Bool, S x = true →
    (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → adj m u v = false → S v = true) → S y = true

theorem J_conn : ∀ k x y, y < n → Jk n m k x y = true → conn n m x y := by
  intro k
  induction k with
  | zero => intro x y _ h; simp [Jk] at h
  | succ k ih =>
    intro x y hy h
    simp only [Jk] at h
    rcases (newJ_iff n m _ x y).1 h with rfl | ⟨w, hw, h1, h2, h3⟩
    · intro S hS _; exact hS
    · intro S hS hc
      exact hc w y hw hy (ih x w hw h1 S hS hc) h2 h3

open Classical in
theorem conn_J (x y : Nat) (hx : x < n) (h : conn n m x y) : ∃ k, Jk n m k x y = true := by
  have := h (fun y => decide (∃ k, Jk n m k x y = true)) (by
      simp only [decide_eq_true_eq]
      exact ⟨1, by simp only [Jk]; exact (newJ_iff n m _ x x).2 (Or.inl rfl)⟩)
    (by
      intro u v hu _ hS huv ha
      simp only [decide_eq_true_eq] at hS ⊢
      obtain ⟨k, hk⟩ := hS
      exact ⟨k + 1, by simp only [Jk]; exact (newJ_iff n m _ x v).2 (Or.inr ⟨u, hu, hk, huv, ha⟩)⟩)
  simpa using this

theorem mono (x : Nat) : ∀ k y, Jk n m k x y = true → Jk n m (k + 1) x y = true := by
  intro k
  induction k with
  | zero => intro y h; simp [Jk] at h
  | succ k ih =>
    intro y h
    simp only [Jk] at h ⊢
    rcases (newJ_iff n m _ x y).1 h with rfl | ⟨w, hw, h1, h2, h3⟩
    · exact (newJ_iff n m _ x x).2 (Or.inl rfl)
    · exact (newJ_iff n m _ x y).2 (Or.inr ⟨w, hw, ih w h1, h2, h3⟩)

theorem mono_le (x k : Nat) : ∀ j y, k ≤ j → Jk n m k x y = true → Jk n m j x y = true := by
  intro j
  induction j with
  | zero => intro y h; rw [show k = 0 by omega]; exact id
  | succ j ih =>
    intro y h
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; exact id
    · exact fun e => mono n m x j y (ih y (by omega) e)

def agree (x k j : Nat) : Prop := ∀ y, y < n → Jk n m k x y = Jk n m j x y

theorem agree_step (x k j : Nat) (h : agree n m x k j) : agree n m x (k + 1) (j + 1) := by
  intro y _
  simp only [Jk]
  apply Bool.eq_iff_iff.mpr
  rw [newJ_iff, newJ_iff]
  constructor
  · rintro (h1 | ⟨w, hw, h1, h2, h3⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨w, hw, h w hw ▸ h1, h2, h3⟩
  · rintro (h1 | ⟨w, hw, h1, h2, h3⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨w, hw, (h w hw).symm ▸ h1, h2, h3⟩

theorem agree_forever (x j : Nat) (h : agree n m x j (j + 1)) : ∀ i, agree n m x j (j + i) := by
  intro i
  induction i with
  | zero => intro y _; rfl
  | succ i ih =>
    have h2 := agree_step n m x j (j + i) ih
    intro y hy
    rw [show j + (i + 1) = j + i + 1 by omega]
    exact (h y hy).trans (h2 y hy)

def cnt (x k : Nat) : Nat := ((Finset.range n).filter (fun y => Jk n m k x y = true)).card

theorem cnt_le (x k : Nat) : cnt n m x k ≤ n := by
  unfold cnt
  have := Finset.card_filter_le (Finset.range n) (fun y => Jk n m k x y = true)
  rw [Finset.card_range] at this; exact this

theorem cnt_lt (x k : Nat) (h : ¬ agree n m x k (k + 1)) : cnt n m x k < cnt n m x (k + 1) := by
  unfold agree at h
  push Not at h
  obtain ⟨y, hy, hne⟩ := h
  have s1 : (Finset.range n).filter (fun y => Jk n m k x y = true) ⊆
      (Finset.range n).filter (fun y => Jk n m (k + 1) x y = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, mono n m x k p b⟩
  have hk : Jk n m k x y = false := by
    cases e : Jk n m k x y
    · rfl
    · exact absurd (e.trans (mono n m x k y e).symm) hne
  have hk1 : Jk n m (k + 1) x y = true := by
    cases e : Jk n m (k + 1) x y
    · exact absurd (hk.trans e.symm) hne
    · rfl
  have : (Finset.range n).filter (fun y => Jk n m k x y = true) ⊂
      (Finset.range n).filter (fun y => Jk n m (k + 1) x y = true) := by
    rw [Finset.ssubset_iff_of_subset s1]
    exact ⟨y, by simp [hy, hk1], by simp [hk]⟩
  unfold cnt
  exact Finset.card_lt_card this

theorem stab_exists (x : Nat) : ∀ k, (∃ j, j < k ∧ agree n m x j (j + 1)) ∨ k ≤ cnt n m x k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : agree n m x k (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt n m x k ha; omega

theorem stab (x : Nat) : ∀ i y, y < n → Jk n m i x y = true → Jk n m n x y = true := by
  intro i y hy hi
  obtain ⟨j, hj, ha⟩ : ∃ j, j < n + 1 ∧ agree n m x j (j + 1) := by
    rcases stab_exists n m x (n + 1) with h | h
    · exact h
    · have := cnt_le n m x (n + 1); omega
  by_cases hin : i ≤ n
  · exact mono_le n m x i n y hin hi
  · have e1 := agree_forever n m x j ha (i - j) y hy
    rw [show j + (i - j) = i by omega] at e1
    exact mono_le n m x j n y (by omega) (e1.trans hi)

theorem J_iff (k x y : Nat) (hk : n ≤ k) (hx : x < n) (hy : y < n) :
    Jk n m k x y = true ↔ conn n m x y := by
  constructor
  · exact J_conn n m k x y hy
  · intro h
    obtain ⟨i, hi⟩ := conn_J n m x y hx h
    exact mono_le n m x n k y hk (stab n m x i y hy hi)

theorem adj_symm (u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

open Classical in
theorem conn_symm (x y : Nat) (h : conn n m x y) : conn n m y x := by
  have := h (fun z => decide (conn n m z x)) (by
      simp only [decide_eq_true_eq]; intro S hS _; exact hS)
    (by
      intro u v hu hv hS huv ha
      simp only [decide_eq_true_eq] at hS ⊢
      intro S hSv hc
      exact hS S (hc v u hv hu hSv (Ne.symm huv) (by rw [adj_symm]; exact ha)) hc)
  simpa using this

theorem conn_trans (x y z : Nat) (h1 : conn n m x y) (h2 : conn n m y z) : conn n m x z := by
  intro S hS hc
  exact h2 S (h1 S hS hc) hc

end reach

end PEqualNP.Outside.L_lib_24667

open PEqualNP.Outside.L_lib_24667 in
theorem PEqualNP.Outside.L_lib_24667 : (
  ∀ n m k : ℕ, 1 ≤ n → n ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 13, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 2 3, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 3 11, PEqualNP.UniformTemplate.Rule.or 5 12, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 13 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 3 17, PEqualNP.UniformTemplate.Rule.and 13 18, PEqualNP.UniformTemplate.Rule.ex 2 19]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let conn : ℕ → ℕ → Prop := fun x y => ∀ S : ℕ → Bool, S x = true →
      (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → PEqualNP.UniformTemplate.adj m u v = false → S v = true) → S y = true
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 20) t = true ↔
        ∃ u v : ℕ, u < n ∧ v < n ∧ conn (PEqualNP.UniformTemplate.dig n t 1) u ∧ conn (PEqualNP.UniformTemplate.dig n t 1) v ∧ PEqualNP.UniformTemplate.adj m u v = true)
  ) := by
  intro n m k hn hk T s cn t ht
  have hT : T = rules := rfl
  have hs : s = PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0) := by rw [← hT]
  have hc : ∀ x y, cn x y ↔ conn n m x y := fun _ _ => Iff.rfl
  rw [hs, final n m k (by omega), R3, tb_maskOf]
  simp only [ht, decide_true, Bool.true_and, F_iff]
  have hx : PEqualNP.UniformTemplate.dig n t 1 < n := Nat.mod_lt _ (by omega)
  generalize PEqualNP.UniformTemplate.dig n t 1 = x at hx ⊢
  simp only [hc]
  constructor
  · rintro ⟨u, hu, h1, w, hw, h2, h3⟩
    rw [J_iff n m k x u hk hx hu] at h1
    rw [J_iff n m k w u hk hw hu] at h3
    exact ⟨w, u, hw, hu, conn_trans n m x u w h1 (conn_symm n m w u h3), h1, h2⟩
  · rintro ⟨u, v, hu, hv, h1, h2, h3⟩
    refine ⟨v, hv, (J_iff n m k x v hk hx hv).2 h2, u, hu, h3, (J_iff n m k u v hk hu hv).2 ?_⟩
    exact conn_trans n m u x v (conn_symm n m x u h1) h2

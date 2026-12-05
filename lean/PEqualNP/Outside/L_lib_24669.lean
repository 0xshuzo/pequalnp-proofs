import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24669

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

def pack {n : ℕ} (x y z : Fin n) : ℕ := x.val + n * (y.val + n * z.val)

private theorem join_lt {n k u v : ℕ} (hu : u < n) (hv : v < k) :
    u + n * v < n * k := by
  calc
    u + n * v < n + n * v := by omega
    _ = n * (v + 1) := by ring
    _ ≤ n * k := Nat.mul_le_mul_left _ hv

theorem pack_lt {n : ℕ} (x y z : Fin n) : pack x y z < n ^ 3 := by
  simpa [pack, pow_succ, Nat.mul_comm, Nat.mul_assoc] using
    join_lt x.isLt (join_lt y.isLt z.isLt)

theorem pack_surj {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ x y z : Fin n, pack x y z = t := by
  have hz : t / n / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul hn]
    simpa [pow_succ] using ht
  exact ⟨⟨_, Nat.mod_lt t hn⟩, ⟨_, Nat.mod_lt (t / n) hn⟩, ⟨_, hz⟩, by
    simp only [pack, Nat.mod_add_div]⟩

theorem digit1 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

theorem digit2 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

theorem digit3 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 3 = z := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

theorem replace1 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 1 v = pack v y z := by
  simp only [setDig, digit1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

theorem replace2 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 2 v = pack x v z := by
  simp only [setDig, digit2, Nat.reduceSub, pow_one]
  unfold pack
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n]
  omega

theorem replace3 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 3 v = pack x y v := by
  simp only [setDig, digit3, Nat.reduceSub]
  unfold pack
  have expand (a : ℕ) : (x : ℕ) + n * ((y : ℕ) + n * a) = x + n * y + a * n ^ 2 := by ring
  rw [expand, expand]
  omega

def T : List Rule := [Rule.lt 2 3, Rule.E 1 2, Rule.and 1 2, Rule.ex 2 3, Rule.lt 3 2, Rule.E 1 3,
  Rule.and 5 6, Rule.and 4 7, Rule.ex 3 8, Rule.and 2 9, Rule.ex 2 10]

def W1 (n : ℕ) : ℕ := maskOf (n ^ 3) fun t => decide (dig n t 2 < dig n t 3)
def W2 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 2)
def W3 (n m : ℕ) : ℕ := W1 n &&& W2 n m
def W4 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit (W3 n m) (setDig n t 2 v)
def W5 (n : ℕ) : ℕ := maskOf (n ^ 3) fun t => decide (dig n t 3 < dig n t 2)
def W6 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 3)
def W7 (n m : ℕ) : ℕ := W5 n &&& W6 n m
def W8 (n m : ℕ) : ℕ := W4 n m &&& W7 n m
def W9 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit (W8 n m) (setDig n t 3 v)
def W10 (n m : ℕ) : ℕ := W2 n m &&& W9 n m
def W11 (n m : ℕ) : ℕ := maskOf (n ^ 3) fun t => (List.range n).any fun v => Nat.testBit (W10 n m) (setDig n t 2 v)

theorem round_indep (n m : ℕ) (p q : List ℕ) :
    PEqualNP.UniformTemplate.round n 3 m T p = PEqualNP.UniformTemplate.round n 3 m T q := by
  simp [PEqualNP.UniformTemplate.round, T, evalRule]

theorem iter_eq (n m k : ℕ) (hk : 1 ≤ k) (s : List ℕ) :
    iter n 3 m T k s = PEqualNP.UniformTemplate.round n 3 m T [] := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [iter]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [iter]; exact round_indep n m s []
    · rw [ih hpos]

theorem rel11 (n m : ℕ) : getRel (PEqualNP.UniformTemplate.round n 3 m T []) 11 = W11 n m := by
  simp [PEqualNP.UniformTemplate.round, T, evalRule, getRel, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11]

theorem any_fin {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨⟨v, hv⟩, h⟩
  · rintro ⟨v, h⟩; exact ⟨v, v.isLt, h⟩

theorem b3 {n m : ℕ} (x y z : Fin n) :
    Nat.testBit (W3 n m) (pack x y z) = true ↔ (y : ℕ) < z ∧ adj m x y = true := by
  simp [W3, W1, W2, Nat.testBit_and, testBit_maskOf, pack_lt, digit1, digit2, digit3]

theorem b4 {n m : ℕ} (x y z : Fin n) :
    Nat.testBit (W4 n m) (pack x y z) = true ↔ ∃ v : Fin n, (v : ℕ) < z ∧ adj m x v = true := by
  simp only [W4, testBit_maskOf, pack_lt, decide_true, Bool.true_and]
  rw [any_fin]
  simp only [replace2, b3]

theorem b7 {n m : ℕ} (x y z : Fin n) :
    Nat.testBit (W7 n m) (pack x y z) = true ↔ (z : ℕ) < y ∧ adj m x z = true := by
  simp [W7, W5, W6, Nat.testBit_and, testBit_maskOf, pack_lt, digit1, digit2, digit3]

theorem b9 {n m : ℕ} (x y z : Fin n) :
    Nat.testBit (W9 n m) (pack x y z) = true ↔
      ∃ w : Fin n, (∃ v : Fin n, (v : ℕ) < w ∧ adj m x v = true) ∧ (w : ℕ) < y ∧ adj m x w = true := by
  simp only [W9, testBit_maskOf, pack_lt, decide_true, Bool.true_and]
  rw [any_fin]
  simp only [replace3, W8, Nat.testBit_and, Bool.and_eq_true, b4, b7]

theorem b10 {n m : ℕ} (x y z : Fin n) :
    Nat.testBit (W10 n m) (pack x y z) = true ↔ adj m x y = true ∧
      ∃ w : Fin n, (∃ v : Fin n, (v : ℕ) < w ∧ adj m x v = true) ∧ (w : ℕ) < y ∧ adj m x w = true := by
  simp only [W10, Nat.testBit_and, Bool.and_eq_true, b9]
  simp [W2, testBit_maskOf, pack_lt, digit1, digit2]

theorem b11 {n m : ℕ} (x y z : Fin n) :
    Nat.testBit (W11 n m) (pack x y z) = true ↔ ∃ u : Fin n, adj m x u = true ∧
      ∃ w : Fin n, (∃ v : Fin n, (v : ℕ) < w ∧ adj m x v = true) ∧ (w : ℕ) < u ∧ adj m x w = true := by
  simp only [W11, testBit_maskOf, pack_lt, decide_true, Bool.true_and]
  rw [any_fin]
  simp only [replace2, b10]

end PEqualNP.Outside.L_lib_24669

theorem PEqualNP.Outside.L_lib_24669 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 2 3, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.and 5 6, PEqualNP.UniformTemplate.Rule.and 4 7, PEqualNP.UniformTemplate.Rule.ex 3 8, PEqualNP.UniformTemplate.Rule.and 2 9, PEqualNP.UniformTemplate.Rule.ex 2 10]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 11) t = true ↔
        ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) a = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) b = true ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) c = true)
  ) := by
  intro n m k hn hk T' s t ht
  show (Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m PEqualNP.Outside.L_lib_24669.T k
    (PEqualNP.Outside.L_lib_24669.T.map fun _ => 0)) 11) t = true ↔ _)
  rw [PEqualNP.Outside.L_lib_24669.iter_eq n m k hk, PEqualNP.Outside.L_lib_24669.rel11]
  obtain ⟨x, y, z, rfl⟩ := PEqualNP.Outside.L_lib_24669.pack_surj (by omega) ht
  rw [PEqualNP.Outside.L_lib_24669.b11, PEqualNP.Outside.L_lib_24669.digit1]
  constructor
  · rintro ⟨u, hu, w, ⟨v, hvw, hv⟩, hwu, hw⟩
    exact ⟨u, w, v, hvw, hwu, u.isLt, hu, hw, hv⟩
  · rintro ⟨a, b, c, hcb, hba, han, ha, hb, hc⟩
    exact ⟨⟨a, han⟩, ha, ⟨b, by omega⟩, ⟨⟨c, by omega⟩, hcb, hc⟩, hba, hb⟩

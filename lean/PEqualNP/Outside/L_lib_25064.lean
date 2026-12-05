import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25064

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

@[local simp] theorem digit1 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

@[local simp] theorem digit2 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

@[local simp] theorem digit3 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 3 = z := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

@[local simp] theorem replace1 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 1 v = pack v y z := by
  simp only [setDig, digit1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

@[local simp] theorem replace2 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 2 v = pack x v z := by
  simp only [setDig, digit2, Nat.reduceSub, pow_one]
  unfold pack
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n]
  omega

@[local simp] theorem replace3 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 3 v = pack x y v := by
  simp only [setDig, digit3, Nat.reduceSub]
  unfold pack
  have expand (a : ℕ) : (x : ℕ) + n * ((y : ℕ) + n * a) = x + n * y + a * n ^ 2 := by ring
  rw [expand, expand]
  omega

def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 3 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 3 m s acc r])
    exact ⟨evalRule n 3 m s acc r :: tail, h.trans (by simp)⟩

theorem run_length (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    (run n m s rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [run]
  | cons r rs ih =>
    change (run _ _ _ rs (_ ++ [_])).length = _
    rw [ih]
    simp
    omega

def needed : Rule → ℕ
  | .and i j | .or i j => max (i - 1 + 1) (j - 1 + 1)
  | .not i | .ex _ i => i - 1 + 1
  | _ => 0

theorem eval_extend (n m : ℕ) (s l tail : List ℕ) (r : Rule) (h : needed r ≤ l.length) :
    evalRule n 3 m s l r = evalRule n 3 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def template : List Rule :=
  [.eq 1 2, .not 1, .E 1 2, .not 3, .and 2 4, .lt 3 2, .eq 1 3, .not 7, .E 1 3, .not 9, .and 8 10, .lt 2 3, .and 5 12, .ex 2 13, .and 6 11, .and 14 15, .ex 3 16, .and 5 17, .ex 2 18, .not 19]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : template = template.take (i - 1) ++ r :: template.drop i)
    (len : (template.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 3 m template s
    getRel out i = evalRule n 3 m s out r := by
  let l := run n m s (template.take (i - 1)) []
  let v := evalRule n 3 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 3 m template s = run n m s (template.drop i) (l ++ [v]) := by
    unfold UniformTemplate.round
    conv_lhs => rw [split, List.foldl_append]
    rfl
  obtain ⟨tail, ht⟩ := run_extends n m s (template.drop i) (l ++ [v])
  dsimp only
  rw [expand, ht, List.append_assoc]
  have he := eval_extend n m s l ([v] ++ tail) r (hl ▸ hr)
  rw [← he]
  unfold getRel
  rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
  rfl

def Holds {n : ℕ} (s : List ℕ) (i : ℕ) (x y z : Fin n) : Prop :=
  (getRel s i).testBit (pack x y z) = true

theorem any_vertex {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, h, hv⟩ => ⟨⟨v, h⟩, hv⟩, fun ⟨v, hv⟩ => ⟨_, v.isLt, hv⟩⟩

section
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y z : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 3 m s o (.prev j)) :
    Holds o i x y z ↔ Holds s j x y z := by
  unfold Holds; rw [h]; rfl

theorem bit_and (h : getRel o i = evalRule n 3 m s o (.and j k)) :
    Holds o i x y z ↔ Holds o j x y z ∧ Holds o k x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 3 m s o (.or j k)) :
    Holds o i x y z ↔ Holds o j x y z ∨ Holds o k x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 3 m s o (.not j)) :
    Holds o i x y z ↔ ¬ Holds o j x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_E12 (h : getRel o i = evalRule n 3 m s o (.E 1 2)) :
    Holds o i x y z ↔ adj m x y = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_E13 (h : getRel o i = evalRule n 3 m s o (.E 1 3)) :
    Holds o i x y z ↔ adj m x z = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 3 m s o (.eq 1 2)) :
    Holds o i x y z ↔ x = y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq13 (h : getRel o i = evalRule n 3 m s o (.eq 1 3)) :
    Holds o i x y z ↔ x = z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_lt23 (h : getRel o i = evalRule n 3 m s o (.lt 2 3)) :
    Holds o i x y z ↔ y < z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_lt32 (h : getRel o i = evalRule n 3 m s o (.lt 3 2)) :
    Holds o i x y z ↔ z < y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_ex1 (h : getRel o i = evalRule n 3 m s o (.ex 1 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j v y z := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 3 m s o (.ex 2 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x v z := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace2]

theorem bit_ex3 (h : getRel o i = evalRule n 3 m s o (.ex 3 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x y v := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace3]

end

section
variable {n : ℕ}

def G1 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := x = y
def G2 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := ¬ (G1 m x y)
def G3 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := adj m x y = true
def G4 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := ¬ (G3 m x y)
def G5 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G2 m x y) ∧ (G4 m x y)
def G6 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := z < y
def G7 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := x = z
def G8 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := ¬ (G7 m x z)
def G9 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := adj m x z = true
def G10 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := ¬ (G9 m x z)
def G11 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := (G8 m x z) ∧ (G10 m x z)
def G12 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := y < z
def G13 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G5 m x y) ∧ (G12 m y z)
def G14 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := ∃ v : Fin n, (G13 m x v z)
def G15 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G6 m y z) ∧ (G11 m x z)
def G16 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G14 m x z) ∧ (G15 m x y z)
def G17 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G16 m x y v)
def G18 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G5 m x y) ∧ (G17 m x y)
def G19 (m : ℕ) (x : Fin n) : Prop := ∃ v : Fin n, (G18 m x v)
def G20 (m : ℕ) (x : Fin n) : Prop := ¬ (G19 m x)

end

section
variable {n m : ℕ} {s : List ℕ}

theorem S1 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 1 x y z ↔ G1 m x y := by
  exact bit_eq12 (row_eq n m s 1 (.eq 1 2) rfl rfl (by decide))

theorem S2 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 2 x y z ↔ G2 m x y := by
  refine (bit_not (row_eq n m s 2 (.not 1) rfl rfl (by decide))).trans ?_
  simp only [S1, G2]

theorem S3 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 3 x y z ↔ G3 m x y := by
  exact bit_E12 (row_eq n m s 3 (.E 1 2) rfl rfl (by decide))

theorem S4 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 4 x y z ↔ G4 m x y := by
  refine (bit_not (row_eq n m s 4 (.not 3) rfl rfl (by decide))).trans ?_
  simp only [S3, G4]

theorem S5 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 5 x y z ↔ G5 m x y := by
  refine (bit_and (row_eq n m s 5 (.and 2 4) rfl rfl (by decide))).trans ?_
  simp only [S2, S4, G5]

theorem S6 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 6 x y z ↔ G6 m y z := by
  exact bit_lt32 (row_eq n m s 6 (.lt 3 2) rfl rfl (by decide))

theorem S7 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 7 x y z ↔ G7 m x z := by
  exact bit_eq13 (row_eq n m s 7 (.eq 1 3) rfl rfl (by decide))

theorem S8 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 8 x y z ↔ G8 m x z := by
  refine (bit_not (row_eq n m s 8 (.not 7) rfl rfl (by decide))).trans ?_
  simp only [S7, G8]

theorem S9 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 9 x y z ↔ G9 m x z := by
  exact bit_E13 (row_eq n m s 9 (.E 1 3) rfl rfl (by decide))

theorem S10 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 10 x y z ↔ G10 m x z := by
  refine (bit_not (row_eq n m s 10 (.not 9) rfl rfl (by decide))).trans ?_
  simp only [S9, G10]

theorem S11 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 11 x y z ↔ G11 m x z := by
  refine (bit_and (row_eq n m s 11 (.and 8 10) rfl rfl (by decide))).trans ?_
  simp only [S8, S10, G11]

theorem S12 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 12 x y z ↔ G12 m y z := by
  exact bit_lt23 (row_eq n m s 12 (.lt 2 3) rfl rfl (by decide))

theorem S13 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 13 x y z ↔ G13 m x y z := by
  refine (bit_and (row_eq n m s 13 (.and 5 12) rfl rfl (by decide))).trans ?_
  simp only [S5, S12, G13]

theorem S14 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 14 x y z ↔ G14 m x z := by
  refine (bit_ex2 (row_eq n m s 14 (.ex 2 13) rfl rfl (by decide))).trans ?_
  simp only [S13, G14]

theorem S15 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 15 x y z ↔ G15 m x y z := by
  refine (bit_and (row_eq n m s 15 (.and 6 11) rfl rfl (by decide))).trans ?_
  simp only [S6, S11, G15]

theorem S16 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 16 x y z ↔ G16 m x y z := by
  refine (bit_and (row_eq n m s 16 (.and 14 15) rfl rfl (by decide))).trans ?_
  simp only [S14, S15, G16]

theorem S17 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 17 x y z ↔ G17 m x y := by
  refine (bit_ex3 (row_eq n m s 17 (.ex 3 16) rfl rfl (by decide))).trans ?_
  simp only [S16, G17]

theorem S18 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 18 x y z ↔ G18 m x y := by
  refine (bit_and (row_eq n m s 18 (.and 5 17) rfl rfl (by decide))).trans ?_
  simp only [S5, S17, G18]

theorem S19 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 19 x y z ↔ G19 m x := by
  refine (bit_ex2 (row_eq n m s 19 (.ex 2 18) rfl rfl (by decide))).trans ?_
  simp only [S18, G19]

theorem S20 {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 20 x y z ↔ G20 m x := by
  refine (bit_not (row_eq n m s 20 (.not 19) rfl rfl (by decide))).trans ?_
  simp only [S19, G20]

end

section
variable {n : ℕ}

theorem iter_succ' (m : ℕ) (rl : List Rule) : ∀ k (s : List ℕ),
    iter n 3 m rl (k + 1) s = UniformTemplate.round n 3 m rl (iter n 3 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 3 m rl s)

theorem unpack (hn : 0 < n) {t : ℕ} (ht : t < n ^ 3) : ∃ x y z : Fin n, pack x y z = t := by
  have h1 : t / n / n < n := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = n * (n * n) := by ring
  refine ⟨⟨t % n, Nat.mod_lt _ hn⟩, ⟨t / n % n, Nat.mod_lt _ hn⟩, ⟨t / n / n, h1⟩, ?_⟩
  simp only [pack]
  rw [Nat.mod_add_div (t / n) n, Nat.mod_add_div t n]

theorem G20_iff (m : ℕ) (x : Fin n) : G20 m x ↔ ∀ a b c : ℕ, c < b → b < a → a < n →
    a ≠ x.val → b ≠ x.val → c ≠ x.val →
    adj m x a = false → adj m x b = false → adj m x c = false → False := by
  simp only [G20, G19, G18, G17, G16, G15, G14, G13, G12, G11, G10, G9, G8, G7, G6, G5, G4,
    G3, G2, G1]
  constructor
  · intro h a b c hcb hba han hax hbx hcx ha hb hc
    apply h
    refine ⟨⟨a, han⟩, ⟨?_, ?_⟩, ⟨b, by omega⟩, ⟨⟨c, by omega⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · intro e; exact hax (congrArg Fin.val e).symm
    · simp [ha]
    · intro e; exact hcx (congrArg Fin.val e).symm
    · simp [hc]
    · exact Fin.mk_lt_mk.mpr hcb
    · exact Fin.mk_lt_mk.mpr hba
    · intro e; exact hbx (congrArg Fin.val e).symm
    · simp [hb]
  · rintro h ⟨a, ⟨hax, ha⟩, b, ⟨c, ⟨hcx, hc⟩, hcb⟩, hba, hbx, hb⟩
    refine h a b c hcb hba a.isLt (fun e => hax (Fin.ext e.symm)) (fun e => hbx (Fin.ext e.symm))
      (fun e => hcx (Fin.ext e.symm)) ?_ ?_ ?_
    · simpa using ha
    · simpa using hb
    · simpa using hc

end

theorem main (n m k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (t : ℕ) (ht : t < n ^ 3) :
    (Nat.testBit (getRel (iter n 3 m template k (template.map fun _ => 0)) 20) t = true ↔
      ∀ a b c : ℕ, c < b → b < a → a < n → a ≠ dig n t 1 → b ≠ dig n t 1 → c ≠ dig n t 1 →
        adj m (dig n t 1) a = false → adj m (dig n t 1) b = false →
        adj m (dig n t 1) c = false → False) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨x, y, z, rfl⟩ := unpack (by omega) ht
  rw [iter_succ']
  have h := S20 (m := m) (s := iter n 3 m template j (template.map fun _ => 0)) (x := x) (y := y) (z := z)
  unfold Holds at h
  rw [h, G20_iff, digit1]

end PEqualNP.Outside.L_lib_25064

theorem PEqualNP.Outside.L_lib_25064 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 8 10, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 5 12, PEqualNP.UniformTemplate.Rule.ex 2 13, PEqualNP.UniformTemplate.Rule.and 6 11, PEqualNP.UniformTemplate.Rule.and 14 15, PEqualNP.UniformTemplate.Rule.ex 3 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 2 18, PEqualNP.UniformTemplate.Rule.not 19]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let Q : ℕ → Prop := fun x => ∀ a b c : ℕ, c < b → b < a → a < n → a ≠ x → b ≠ x → c ≠ x →
      PEqualNP.UniformTemplate.adj m x a = false → PEqualNP.UniformTemplate.adj m x b = false → PEqualNP.UniformTemplate.adj m x c = false → False
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 20) t = true ↔
        Q (PEqualNP.UniformTemplate.dig n t 1))
  ) := by
  intro n m k hn hk
  exact PEqualNP.Outside.L_lib_25064.main n m k hn hk

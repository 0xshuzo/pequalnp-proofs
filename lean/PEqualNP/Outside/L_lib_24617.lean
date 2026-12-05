import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24617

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
  [.prev 66, .prev 69, .prev 87, .prev 90, .E 1 2, .E 1 3, .E 2 3, .eq 1 2, .eq 1 3, .eq 2 3, .lt 2 3, .lt 3 2, .lt 2 1, .or 5 8, .not 14, .or 6 9, .not 16, .and 11 15, .and 18 17, .ex 2 19, .and 10 20, .ex 3 21, .and 11 22, .and 23 17, .ex 2 24, .ex 3 25, .not 26, .and 8 27, .ex 1 28, .and 13 29, .ex 2 30, .not 31, .and 27 32, .and 12 17, .and 34 7, .ex 3 35, .not 36, .and 15 37, .or 8 38, .and 33 39, .ex 1 40, .not 41, .and 11 17, .and 43 7, .ex 3 44, .not 45, .and 15 46, .or 8 47, .and 33 48, .ex 1 49, .not 50, .and 8 42, .ex 2 52, .and 10 42, .ex 2 54, .and 5 53, .and 56 42, .and 7 55, .and 58 42, .and 10 2, .ex 2 60, .and 10 1, .ex 2 62, .and 61 59, .ex 3 64, .or 57 65, .and 63 59, .ex 3 67, .or 8 68, .and 8 66, .ex 2 70, .ex 1 71, .and 8 51, .ex 2 73, .and 10 51, .ex 2 75, .and 5 74, .and 77 51, .and 7 76, .and 79 51, .and 10 4, .ex 2 81, .and 10 3, .ex 2 83, .and 82 80, .ex 3 85, .or 78 86, .and 84 80, .ex 3 88, .or 8 89, .and 8 87, .ex 2 91, .ex 1 92, .and 72 93, .not 94]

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

theorem bit_E23 (h : getRel o i = evalRule n 3 m s o (.E 2 3)) :
    Holds o i x y z ↔ adj m y z = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 3 m s o (.eq 1 2)) :
    Holds o i x y z ↔ x = y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq13 (h : getRel o i = evalRule n 3 m s o (.eq 1 3)) :
    Holds o i x y z ↔ x = z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq23 (h : getRel o i = evalRule n 3 m s o (.eq 2 3)) :
    Holds o i x y z ↔ y = z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_lt21 (h : getRel o i = evalRule n 3 m s o (.lt 2 1)) :
    Holds o i x y z ↔ y < x := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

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

structure Ab (n : ℕ) where
  o1 : ℕ → ℕ → Bool
  e1 : ℕ → ℕ → Bool
  o2 : ℕ → ℕ → Bool
  e2 : ℕ → ℕ → Bool

structure Rep {n : ℕ} (s : List ℕ) (A : Ab n) : Prop where

  o1 : ∀ x y z : Fin n, Holds s 66 x y z ↔ A.o1 x y = true
  e1 : ∀ x y z : Fin n, Holds s 69 x y z ↔ A.e1 x y = true
  o2 : ∀ x y z : Fin n, Holds s 87 x y z ↔ A.o2 x y = true
  e2 : ∀ x y z : Fin n, Holds s 90 x y z ↔ A.e2 x y = true

section
variable {n : ℕ}

def G1 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.o1 x y = true
def G2 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.e1 x y = true
def G3 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.o2 x y = true
def G4 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.e2 x y = true
def G5 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := adj m x y = true
def G6 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := adj m x z = true
def G7 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := adj m y z = true
def G8 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := x = y
def G9 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := x = z
def G10 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := y = z
def G11 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := y < z
def G12 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := z < y
def G13 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := y < x
def G14 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G5 m x y) ∨ (G8 m x y)
def G15 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := ¬ (G14 m x y)
def G16 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := (G6 m x z) ∨ (G9 m x z)
def G17 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := ¬ (G16 m x z)
def G18 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G11 m y z) ∧ (G15 m x y)
def G19 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G18 m x y z) ∧ (G17 m x z)
def G20 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := ∃ v : Fin n, (G19 m x v z)
def G21 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G10 m y z) ∧ (G20 m x z)
def G22 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G20 m x y)
def G23 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G11 m y z) ∧ (G22 m x y)
def G24 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G23 m x y z) ∧ (G17 m x z)
def G25 (m : ℕ) (x : Fin n) (z : Fin n) : Prop := ∃ v : Fin n, (G24 m x v z)
def G26 (m : ℕ) (x : Fin n) : Prop := ∃ v : Fin n, (G25 m x v)
def G27 (m : ℕ) (x : Fin n) : Prop := ¬ (G26 m x)
def G28 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∧ (G27 m x)
def G29 (m : ℕ) (y : Fin n) : Prop := (G27 m y)
def G30 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G13 m x y) ∧ (G29 m y)
def G31 (m : ℕ) (x : Fin n) : Prop := ∃ v : Fin n, (G30 m x v)
def G32 (m : ℕ) (x : Fin n) : Prop := ¬ (G31 m x)
def G33 (m : ℕ) (x : Fin n) : Prop := (G27 m x) ∧ (G32 m x)
def G34 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G12 m y z) ∧ (G17 m x z)
def G35 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G34 m x y z) ∧ (G7 m y z)
def G36 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G35 m x y v)
def G37 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := ¬ (G36 m x y)
def G38 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G15 m x y) ∧ (G37 m x y)
def G39 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∨ (G38 m x y)
def G40 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G33 m x) ∧ (G39 m x y)
def G41 (m : ℕ) (y : Fin n) : Prop := ∃ v : Fin n, (G40 m v y)
def G42 (m : ℕ) (y : Fin n) : Prop := ¬ (G41 m y)
def G43 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G11 m y z) ∧ (G17 m x z)
def G44 (m : ℕ) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G43 m x y z) ∧ (G7 m y z)
def G45 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G44 m x y v)
def G46 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := ¬ (G45 m x y)
def G47 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G15 m x y) ∧ (G46 m x y)
def G48 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∨ (G47 m x y)
def G49 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G33 m x) ∧ (G48 m x y)
def G50 (m : ℕ) (y : Fin n) : Prop := ∃ v : Fin n, (G49 m v y)
def G51 (m : ℕ) (y : Fin n) : Prop := ¬ (G50 m y)
def G52 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∧ (G42 m y)
def G53 (m : ℕ) (x : Fin n) : Prop := (G42 m x)
def G54 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := (G10 m y z) ∧ (G42 m y)
def G55 (m : ℕ) (z : Fin n) : Prop := (G42 m z)
def G56 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G5 m x y) ∧ (G53 m x)
def G57 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G56 m x y) ∧ (G42 m y)
def G58 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := (G7 m y z) ∧ (G55 m z)
def G59 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := (G58 m y z) ∧ (G42 m y)
def G60 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G10 m y z) ∧ (G2 m A x y)
def G61 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G2 m A x z)
def G62 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G10 m y z) ∧ (G1 m A x y)
def G63 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G1 m A x z)
def G64 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G61 m A x z) ∧ (G59 m y z)
def G65 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G64 m A x y v)
def G66 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G57 m x y) ∨ (G65 m A x y)
def G67 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G63 m A x z) ∧ (G59 m y z)
def G68 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G67 m A x y v)
def G69 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∨ (G68 m A x y)
def G70 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∧ (G66 m A x y)
def G71 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G66 m A x x)
def G72 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G71 m A v)
def G73 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∧ (G51 m y)
def G74 (m : ℕ) (x : Fin n) : Prop := (G51 m x)
def G75 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := (G10 m y z) ∧ (G51 m y)
def G76 (m : ℕ) (z : Fin n) : Prop := (G51 m z)
def G77 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G5 m x y) ∧ (G74 m x)
def G78 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G77 m x y) ∧ (G51 m y)
def G79 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := (G7 m y z) ∧ (G76 m z)
def G80 (m : ℕ) (y : Fin n) (z : Fin n) : Prop := (G79 m y z) ∧ (G51 m y)
def G81 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G10 m y z) ∧ (G4 m A x y)
def G82 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G4 m A x z)
def G83 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G10 m y z) ∧ (G3 m A x y)
def G84 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G3 m A x z)
def G85 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G82 m A x z) ∧ (G80 m y z)
def G86 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G85 m A x y v)
def G87 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G78 m x y) ∨ (G86 m A x y)
def G88 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G84 m A x z) ∧ (G80 m y z)
def G89 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G88 m A x y v)
def G90 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∨ (G89 m A x y)
def G91 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G8 m x y) ∧ (G87 m A x y)
def G92 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G87 m A x x)
def G93 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G92 m A v)
def G94 (m : ℕ) (A : Ab n) : Prop := (G72 m A) ∧ (G93 m A)
def G95 (m : ℕ) (A : Ab n) : Prop := ¬ (G94 m A)

end

section
variable {n m : ℕ} {s : List ℕ} {A : Ab n}

theorem S1 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 1 x y z ↔ G1 m A x y := by
  exact (bit_prev (row_eq n m s 1 (.prev 66) rfl rfl (by decide))).trans (hR.o1 x y z)

theorem S2 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 2 x y z ↔ G2 m A x y := by
  exact (bit_prev (row_eq n m s 2 (.prev 69) rfl rfl (by decide))).trans (hR.e1 x y z)

theorem S3 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 3 x y z ↔ G3 m A x y := by
  exact (bit_prev (row_eq n m s 3 (.prev 87) rfl rfl (by decide))).trans (hR.o2 x y z)

theorem S4 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 4 x y z ↔ G4 m A x y := by
  exact (bit_prev (row_eq n m s 4 (.prev 90) rfl rfl (by decide))).trans (hR.e2 x y z)

theorem S5 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 5 x y z ↔ G5 m x y := by
  exact bit_E12 (row_eq n m s 5 (.E 1 2) rfl rfl (by decide))

theorem S6 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 6 x y z ↔ G6 m x z := by
  exact bit_E13 (row_eq n m s 6 (.E 1 3) rfl rfl (by decide))

theorem S7 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 7 x y z ↔ G7 m y z := by
  exact bit_E23 (row_eq n m s 7 (.E 2 3) rfl rfl (by decide))

theorem S8 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 8 x y z ↔ G8 m x y := by
  exact bit_eq12 (row_eq n m s 8 (.eq 1 2) rfl rfl (by decide))

theorem S9 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 9 x y z ↔ G9 m x z := by
  exact bit_eq13 (row_eq n m s 9 (.eq 1 3) rfl rfl (by decide))

theorem S10 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 10 x y z ↔ G10 m y z := by
  exact bit_eq23 (row_eq n m s 10 (.eq 2 3) rfl rfl (by decide))

theorem S11 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 11 x y z ↔ G11 m y z := by
  exact bit_lt23 (row_eq n m s 11 (.lt 2 3) rfl rfl (by decide))

theorem S12 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 12 x y z ↔ G12 m y z := by
  exact bit_lt32 (row_eq n m s 12 (.lt 3 2) rfl rfl (by decide))

theorem S13 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 13 x y z ↔ G13 m x y := by
  exact bit_lt21 (row_eq n m s 13 (.lt 2 1) rfl rfl (by decide))

theorem S14 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 14 x y z ↔ G14 m x y := by
  refine (bit_or (row_eq n m s 14 (.or 5 8) rfl rfl (by decide))).trans ?_
  simp only [S5 hR, S8 hR, G14]

theorem S15 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 15 x y z ↔ G15 m x y := by
  refine (bit_not (row_eq n m s 15 (.not 14) rfl rfl (by decide))).trans ?_
  simp only [S14 hR, G15]

theorem S16 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 16 x y z ↔ G16 m x z := by
  refine (bit_or (row_eq n m s 16 (.or 6 9) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S9 hR, G16]

theorem S17 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 17 x y z ↔ G17 m x z := by
  refine (bit_not (row_eq n m s 17 (.not 16) rfl rfl (by decide))).trans ?_
  simp only [S16 hR, G17]

theorem S18 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 18 x y z ↔ G18 m x y z := by
  refine (bit_and (row_eq n m s 18 (.and 11 15) rfl rfl (by decide))).trans ?_
  simp only [S11 hR, S15 hR, G18]

theorem S19 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 19 x y z ↔ G19 m x y z := by
  refine (bit_and (row_eq n m s 19 (.and 18 17) rfl rfl (by decide))).trans ?_
  simp only [S18 hR, S17 hR, G19]

theorem S20 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 20 x y z ↔ G20 m x z := by
  refine (bit_ex2 (row_eq n m s 20 (.ex 2 19) rfl rfl (by decide))).trans ?_
  simp only [S19 hR, G20]

theorem S21 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 21 x y z ↔ G21 m x y z := by
  refine (bit_and (row_eq n m s 21 (.and 10 20) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S20 hR, G21]

theorem S22 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 22 x y z ↔ G22 m x y := by
  refine (bit_ex3 (row_eq n m s 22 (.ex 3 21) rfl rfl (by decide))).trans ?_
  simp only [S21 hR, G22, G21, G10, exists_eq_left, exists_eq_left']

theorem S23 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 23 x y z ↔ G23 m x y z := by
  refine (bit_and (row_eq n m s 23 (.and 11 22) rfl rfl (by decide))).trans ?_
  simp only [S11 hR, S22 hR, G23]

theorem S24 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 24 x y z ↔ G24 m x y z := by
  refine (bit_and (row_eq n m s 24 (.and 23 17) rfl rfl (by decide))).trans ?_
  simp only [S23 hR, S17 hR, G24]

theorem S25 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 25 x y z ↔ G25 m x z := by
  refine (bit_ex2 (row_eq n m s 25 (.ex 2 24) rfl rfl (by decide))).trans ?_
  simp only [S24 hR, G25]

theorem S26 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 26 x y z ↔ G26 m x := by
  refine (bit_ex3 (row_eq n m s 26 (.ex 3 25) rfl rfl (by decide))).trans ?_
  simp only [S25 hR, G26]

theorem S27 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 27 x y z ↔ G27 m x := by
  refine (bit_not (row_eq n m s 27 (.not 26) rfl rfl (by decide))).trans ?_
  simp only [S26 hR, G27]

theorem S28 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 28 x y z ↔ G28 m x y := by
  refine (bit_and (row_eq n m s 28 (.and 8 27) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S27 hR, G28]

theorem S29 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 29 x y z ↔ G29 m y := by
  refine (bit_ex1 (row_eq n m s 29 (.ex 1 28) rfl rfl (by decide))).trans ?_
  simp only [S28 hR, G29, G28, G8, exists_eq_left, exists_eq_left']

theorem S30 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 30 x y z ↔ G30 m x y := by
  refine (bit_and (row_eq n m s 30 (.and 13 29) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, S29 hR, G30]

theorem S31 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 31 x y z ↔ G31 m x := by
  refine (bit_ex2 (row_eq n m s 31 (.ex 2 30) rfl rfl (by decide))).trans ?_
  simp only [S30 hR, G31]

theorem S32 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 32 x y z ↔ G32 m x := by
  refine (bit_not (row_eq n m s 32 (.not 31) rfl rfl (by decide))).trans ?_
  simp only [S31 hR, G32]

theorem S33 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 33 x y z ↔ G33 m x := by
  refine (bit_and (row_eq n m s 33 (.and 27 32) rfl rfl (by decide))).trans ?_
  simp only [S27 hR, S32 hR, G33]

theorem S34 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 34 x y z ↔ G34 m x y z := by
  refine (bit_and (row_eq n m s 34 (.and 12 17) rfl rfl (by decide))).trans ?_
  simp only [S12 hR, S17 hR, G34]

theorem S35 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 35 x y z ↔ G35 m x y z := by
  refine (bit_and (row_eq n m s 35 (.and 34 7) rfl rfl (by decide))).trans ?_
  simp only [S34 hR, S7 hR, G35]

theorem S36 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 36 x y z ↔ G36 m x y := by
  refine (bit_ex3 (row_eq n m s 36 (.ex 3 35) rfl rfl (by decide))).trans ?_
  simp only [S35 hR, G36]

theorem S37 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 37 x y z ↔ G37 m x y := by
  refine (bit_not (row_eq n m s 37 (.not 36) rfl rfl (by decide))).trans ?_
  simp only [S36 hR, G37]

theorem S38 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 38 x y z ↔ G38 m x y := by
  refine (bit_and (row_eq n m s 38 (.and 15 37) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, S37 hR, G38]

theorem S39 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 39 x y z ↔ G39 m x y := by
  refine (bit_or (row_eq n m s 39 (.or 8 38) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S38 hR, G39]

theorem S40 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 40 x y z ↔ G40 m x y := by
  refine (bit_and (row_eq n m s 40 (.and 33 39) rfl rfl (by decide))).trans ?_
  simp only [S33 hR, S39 hR, G40]

theorem S41 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 41 x y z ↔ G41 m y := by
  refine (bit_ex1 (row_eq n m s 41 (.ex 1 40) rfl rfl (by decide))).trans ?_
  simp only [S40 hR, G41]

theorem S42 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 42 x y z ↔ G42 m y := by
  refine (bit_not (row_eq n m s 42 (.not 41) rfl rfl (by decide))).trans ?_
  simp only [S41 hR, G42]

theorem S43 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 43 x y z ↔ G43 m x y z := by
  refine (bit_and (row_eq n m s 43 (.and 11 17) rfl rfl (by decide))).trans ?_
  simp only [S11 hR, S17 hR, G43]

theorem S44 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 44 x y z ↔ G44 m x y z := by
  refine (bit_and (row_eq n m s 44 (.and 43 7) rfl rfl (by decide))).trans ?_
  simp only [S43 hR, S7 hR, G44]

theorem S45 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 45 x y z ↔ G45 m x y := by
  refine (bit_ex3 (row_eq n m s 45 (.ex 3 44) rfl rfl (by decide))).trans ?_
  simp only [S44 hR, G45]

theorem S46 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 46 x y z ↔ G46 m x y := by
  refine (bit_not (row_eq n m s 46 (.not 45) rfl rfl (by decide))).trans ?_
  simp only [S45 hR, G46]

theorem S47 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 47 x y z ↔ G47 m x y := by
  refine (bit_and (row_eq n m s 47 (.and 15 46) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, S46 hR, G47]

theorem S48 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 48 x y z ↔ G48 m x y := by
  refine (bit_or (row_eq n m s 48 (.or 8 47) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S47 hR, G48]

theorem S49 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 49 x y z ↔ G49 m x y := by
  refine (bit_and (row_eq n m s 49 (.and 33 48) rfl rfl (by decide))).trans ?_
  simp only [S33 hR, S48 hR, G49]

theorem S50 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 50 x y z ↔ G50 m y := by
  refine (bit_ex1 (row_eq n m s 50 (.ex 1 49) rfl rfl (by decide))).trans ?_
  simp only [S49 hR, G50]

theorem S51 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 51 x y z ↔ G51 m y := by
  refine (bit_not (row_eq n m s 51 (.not 50) rfl rfl (by decide))).trans ?_
  simp only [S50 hR, G51]

theorem S52 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 52 x y z ↔ G52 m x y := by
  refine (bit_and (row_eq n m s 52 (.and 8 42) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S42 hR, G52]

theorem S53 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 53 x y z ↔ G53 m x := by
  refine (bit_ex2 (row_eq n m s 53 (.ex 2 52) rfl rfl (by decide))).trans ?_
  simp only [S52 hR, G53, G52, G8, exists_eq_left, exists_eq_left']

theorem S54 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 54 x y z ↔ G54 m y z := by
  refine (bit_and (row_eq n m s 54 (.and 10 42) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S42 hR, G54]

theorem S55 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 55 x y z ↔ G55 m z := by
  refine (bit_ex2 (row_eq n m s 55 (.ex 2 54) rfl rfl (by decide))).trans ?_
  simp only [S54 hR, G55, G54, G10, exists_eq_left, exists_eq_left']

theorem S56 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 56 x y z ↔ G56 m x y := by
  refine (bit_and (row_eq n m s 56 (.and 5 53) rfl rfl (by decide))).trans ?_
  simp only [S5 hR, S53 hR, G56]

theorem S57 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 57 x y z ↔ G57 m x y := by
  refine (bit_and (row_eq n m s 57 (.and 56 42) rfl rfl (by decide))).trans ?_
  simp only [S56 hR, S42 hR, G57]

theorem S58 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 58 x y z ↔ G58 m y z := by
  refine (bit_and (row_eq n m s 58 (.and 7 55) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, S55 hR, G58]

theorem S59 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 59 x y z ↔ G59 m y z := by
  refine (bit_and (row_eq n m s 59 (.and 58 42) rfl rfl (by decide))).trans ?_
  simp only [S58 hR, S42 hR, G59]

theorem S60 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 60 x y z ↔ G60 m A x y z := by
  refine (bit_and (row_eq n m s 60 (.and 10 2) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S2 hR, G60]

theorem S61 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 61 x y z ↔ G61 m A x z := by
  refine (bit_ex2 (row_eq n m s 61 (.ex 2 60) rfl rfl (by decide))).trans ?_
  simp only [S60 hR, G61, G60, G10, exists_eq_left, exists_eq_left']

theorem S62 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 62 x y z ↔ G62 m A x y z := by
  refine (bit_and (row_eq n m s 62 (.and 10 1) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S1 hR, G62]

theorem S63 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 63 x y z ↔ G63 m A x z := by
  refine (bit_ex2 (row_eq n m s 63 (.ex 2 62) rfl rfl (by decide))).trans ?_
  simp only [S62 hR, G63, G62, G10, exists_eq_left, exists_eq_left']

theorem S64 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 64 x y z ↔ G64 m A x y z := by
  refine (bit_and (row_eq n m s 64 (.and 61 59) rfl rfl (by decide))).trans ?_
  simp only [S61 hR, S59 hR, G64]

theorem S65 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 65 x y z ↔ G65 m A x y := by
  refine (bit_ex3 (row_eq n m s 65 (.ex 3 64) rfl rfl (by decide))).trans ?_
  simp only [S64 hR, G65]

theorem S66 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 66 x y z ↔ G66 m A x y := by
  refine (bit_or (row_eq n m s 66 (.or 57 65) rfl rfl (by decide))).trans ?_
  simp only [S57 hR, S65 hR, G66]

theorem S67 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 67 x y z ↔ G67 m A x y z := by
  refine (bit_and (row_eq n m s 67 (.and 63 59) rfl rfl (by decide))).trans ?_
  simp only [S63 hR, S59 hR, G67]

theorem S68 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 68 x y z ↔ G68 m A x y := by
  refine (bit_ex3 (row_eq n m s 68 (.ex 3 67) rfl rfl (by decide))).trans ?_
  simp only [S67 hR, G68]

theorem S69 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 69 x y z ↔ G69 m A x y := by
  refine (bit_or (row_eq n m s 69 (.or 8 68) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S68 hR, G69]

theorem S70 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 70 x y z ↔ G70 m A x y := by
  refine (bit_and (row_eq n m s 70 (.and 8 66) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S66 hR, G70]

theorem S71 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 71 x y z ↔ G71 m A x := by
  refine (bit_ex2 (row_eq n m s 71 (.ex 2 70) rfl rfl (by decide))).trans ?_
  simp only [S70 hR, G71, G70, G8, exists_eq_left, exists_eq_left']

theorem S72 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 72 x y z ↔ G72 m A := by
  refine (bit_ex1 (row_eq n m s 72 (.ex 1 71) rfl rfl (by decide))).trans ?_
  simp only [S71 hR, G72]

theorem S73 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 73 x y z ↔ G73 m x y := by
  refine (bit_and (row_eq n m s 73 (.and 8 51) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S51 hR, G73]

theorem S74 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 74 x y z ↔ G74 m x := by
  refine (bit_ex2 (row_eq n m s 74 (.ex 2 73) rfl rfl (by decide))).trans ?_
  simp only [S73 hR, G74, G73, G8, exists_eq_left, exists_eq_left']

theorem S75 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 75 x y z ↔ G75 m y z := by
  refine (bit_and (row_eq n m s 75 (.and 10 51) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S51 hR, G75]

theorem S76 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 76 x y z ↔ G76 m z := by
  refine (bit_ex2 (row_eq n m s 76 (.ex 2 75) rfl rfl (by decide))).trans ?_
  simp only [S75 hR, G76, G75, G10, exists_eq_left, exists_eq_left']

theorem S77 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 77 x y z ↔ G77 m x y := by
  refine (bit_and (row_eq n m s 77 (.and 5 74) rfl rfl (by decide))).trans ?_
  simp only [S5 hR, S74 hR, G77]

theorem S78 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 78 x y z ↔ G78 m x y := by
  refine (bit_and (row_eq n m s 78 (.and 77 51) rfl rfl (by decide))).trans ?_
  simp only [S77 hR, S51 hR, G78]

theorem S79 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 79 x y z ↔ G79 m y z := by
  refine (bit_and (row_eq n m s 79 (.and 7 76) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, S76 hR, G79]

theorem S80 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 80 x y z ↔ G80 m y z := by
  refine (bit_and (row_eq n m s 80 (.and 79 51) rfl rfl (by decide))).trans ?_
  simp only [S79 hR, S51 hR, G80]

theorem S81 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 81 x y z ↔ G81 m A x y z := by
  refine (bit_and (row_eq n m s 81 (.and 10 4) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S4 hR, G81]

theorem S82 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 82 x y z ↔ G82 m A x z := by
  refine (bit_ex2 (row_eq n m s 82 (.ex 2 81) rfl rfl (by decide))).trans ?_
  simp only [S81 hR, G82, G81, G10, exists_eq_left, exists_eq_left']

theorem S83 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 83 x y z ↔ G83 m A x y z := by
  refine (bit_and (row_eq n m s 83 (.and 10 3) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S3 hR, G83]

theorem S84 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 84 x y z ↔ G84 m A x z := by
  refine (bit_ex2 (row_eq n m s 84 (.ex 2 83) rfl rfl (by decide))).trans ?_
  simp only [S83 hR, G84, G83, G10, exists_eq_left, exists_eq_left']

theorem S85 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 85 x y z ↔ G85 m A x y z := by
  refine (bit_and (row_eq n m s 85 (.and 82 80) rfl rfl (by decide))).trans ?_
  simp only [S82 hR, S80 hR, G85]

theorem S86 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 86 x y z ↔ G86 m A x y := by
  refine (bit_ex3 (row_eq n m s 86 (.ex 3 85) rfl rfl (by decide))).trans ?_
  simp only [S85 hR, G86]

theorem S87 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 87 x y z ↔ G87 m A x y := by
  refine (bit_or (row_eq n m s 87 (.or 78 86) rfl rfl (by decide))).trans ?_
  simp only [S78 hR, S86 hR, G87]

theorem S88 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 88 x y z ↔ G88 m A x y z := by
  refine (bit_and (row_eq n m s 88 (.and 84 80) rfl rfl (by decide))).trans ?_
  simp only [S84 hR, S80 hR, G88]

theorem S89 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 89 x y z ↔ G89 m A x y := by
  refine (bit_ex3 (row_eq n m s 89 (.ex 3 88) rfl rfl (by decide))).trans ?_
  simp only [S88 hR, G89]

theorem S90 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 90 x y z ↔ G90 m A x y := by
  refine (bit_or (row_eq n m s 90 (.or 8 89) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S89 hR, G90]

theorem S91 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 91 x y z ↔ G91 m A x y := by
  refine (bit_and (row_eq n m s 91 (.and 8 87) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S87 hR, G91]

theorem S92 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 92 x y z ↔ G92 m A x := by
  refine (bit_ex2 (row_eq n m s 92 (.ex 2 91) rfl rfl (by decide))).trans ?_
  simp only [S91 hR, G92, G91, G8, exists_eq_left, exists_eq_left']

theorem S93 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 93 x y z ↔ G93 m A := by
  refine (bit_ex1 (row_eq n m s 93 (.ex 1 92) rfl rfl (by decide))).trans ?_
  simp only [S92 hR, G93]

theorem S94 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 94 x y z ↔ G94 m A := by
  refine (bit_and (row_eq n m s 94 (.and 72 93) rfl rfl (by decide))).trans ?_
  simp only [S72 hR, S93 hR, G94]

theorem S95 (hR : Rep s A) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 95 x y z ↔ G95 m A := by
  refine (bit_not (row_eq n m s 95 (.not 94) rfl rfl (by decide))).trans ?_
  simp only [S94 hR, G95]

end

section Clean
variable {n : ℕ}

def NN (m : ℕ) (x y : Fin n) : Prop := ¬ (adj m x y = true ∨ x = y)

def IsA (m : ℕ) (x : Fin n) : Prop := G27 m x ∧ ¬ ∃ v : Fin n, v < x ∧ G27 m v

def InI1 (m : ℕ) (y : Fin n) : Prop :=
  ∃ x, IsA m x ∧ (x = y ∨ (NN m x y ∧ ¬ ∃ z, (z < y ∧ NN m x z) ∧ adj m y z = true))

def InI2 (m : ℕ) (y : Fin n) : Prop :=
  ∃ x, IsA m x ∧ (x = y ∨ (NN m x y ∧ ¬ ∃ z, (y < z ∧ NN m x z) ∧ adj m y z = true))

theorem g27 {m : ℕ} {x : Fin n} : G27 m x ↔
    ¬ ∃ r q : Fin n, (q < r ∧ ∃ p : Fin n, (p < q ∧ NN m x p) ∧ NN m x q) ∧ NN m x r := Iff.rfl

theorem g33 {m : ℕ} {x : Fin n} : G33 m x ↔ IsA m x := Iff.rfl
theorem g42 {m : ℕ} {y : Fin n} : G42 m y ↔ ¬ InI1 m y := Iff.rfl
theorem g51 {m : ℕ} {y : Fin n} : G51 m y ↔ ¬ InI2 m y := Iff.rfl

theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_self (m u : ℕ) : adj m u u = false := by
  simp [adj]

theorem low_lt {m : ℕ} {x p q r : Fin n} (h : G27 m x) (h1 : p < q) (h2 : q < r)
    (hp : NN m x p) (hq : NN m x q) (hr : NN m x r) : False :=
  g27.mp h ⟨r, q, ⟨h2, p, ⟨h1, hp⟩, hq⟩, hr⟩

theorem low3 {m : ℕ} {x p q r : Fin n} (h : G27 m x)
    (hp : NN m x p) (hq : NN m x q) (hr : NN m x r) (a : p ≠ q) (b : q ≠ r) (c : p ≠ r) :
    False := by
  rcases lt_or_gt_of_ne a with h1 | h1 <;> rcases lt_or_gt_of_ne b with h2 | h2 <;>
    rcases lt_or_gt_of_ne c with h3 | h3
  all_goals first
    | exact low_lt h h1 h2 hp hq hr
    | exact low_lt h h2 h1 hr hq hp
    | exact low_lt h h1 h3 hq hp hr
    | exact low_lt h h3 h1 hr hp hq
    | exact low_lt h h2 h3 hq hr hp
    | exact low_lt h h3 h2 hp hr hq
    | exact absurd (lt_trans h1 h2) (not_lt.mpr h3.le)
    | exact absurd (lt_trans h2 h1) (not_lt.mpr h3.le)

theorem isA_unique {m : ℕ} {x x' : Fin n} (h : IsA m x) (h' : IsA m x') : x = x' := by
  rcases lt_trichotomy x x' with e | e | e
  · exact absurd ⟨x, e, h.1⟩ h'.2
  · exact e
  · exact absurd ⟨x', e, h'.1⟩ h.2

theorem nn_adj {m : ℕ} {x y : Fin n} (h : NN m x y) : adj m x y = false := by
  unfold NN at h
  cases e : adj m x y
  · rfl
  · exact absurd (Or.inl e) h

theorem indep1 {m : ℕ} {u v : Fin n} (hu : InI1 m u) (hv : InI1 m v) :
    adj m u v = false := by
  obtain ⟨x, hx, hu⟩ := hu
  obtain ⟨x', hx', hv⟩ := hv
  obtain rfl := isA_unique hx hx'
  rcases hu with rfl | ⟨hu1, hu2⟩ <;> rcases hv with rfl | ⟨hv1, hv2⟩
  · exact adj_self _ _
  · exact nn_adj hv1
  · rw [adj_symm]; exact nn_adj hu1
  · rcases lt_trichotomy u v with e | e | e
    · cases h : adj m u v
      · rfl
      · exact absurd ⟨u, ⟨e, hu1⟩, by rw [adj_symm]; exact h⟩ hv2
    · subst e; exact adj_self _ _
    · cases h : adj m u v
      · rfl
      · exact absurd ⟨v, ⟨e, hv1⟩, h⟩ hu2

theorem indep2 {m : ℕ} {u v : Fin n} (hu : InI2 m u) (hv : InI2 m v) :
    adj m u v = false := by
  obtain ⟨x, hx, hu⟩ := hu
  obtain ⟨x', hx', hv⟩ := hv
  obtain rfl := isA_unique hx hx'
  rcases hu with rfl | ⟨hu1, hu2⟩ <;> rcases hv with rfl | ⟨hv1, hv2⟩
  · exact adj_self _ _
  · exact nn_adj hv1
  · rw [adj_symm]; exact nn_adj hu1
  · rcases lt_trichotomy u v with e | e | e
    · cases h : adj m u v
      · rfl
      · exact absurd ⟨v, ⟨e, hv1⟩, h⟩ hu2
    · subst e; exact adj_self _ _
    · cases h : adj m u v
      · rfl
      · exact absurd ⟨u, ⟨e, hu1⟩, by rw [adj_symm]; exact h⟩ hv2

theorem exists_isA {m : ℕ}
    (hyp : ∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → adj m a v = true) :
    ∃ x : Fin n, IsA m x := by
  classical
  obtain ⟨a, b, c, ha, hv⟩ := hyp
  have mem : ∀ p : Fin n, NN m ⟨a, ha⟩ p → (p : ℕ) = b ∨ (p : ℕ) = c := by
    intro p hp
    by_contra hbc
    push_neg at hbc
    have hpa : (p : ℕ) ≠ a := fun e => hp (Or.inr (Fin.ext e.symm))
    exact hp (Or.inl (hv p p.isLt hpa hbc.1 hbc.2))
  have low : G27 m (⟨a, ha⟩ : Fin n) := by
    rw [g27]
    rintro ⟨r, q, ⟨hqr, p, ⟨hpq, hp⟩, hq⟩, hr⟩
    have h1 := mem p hp
    have h2 := mem q hq
    have h3 := mem r hr
    have e1 : (p : ℕ) < q := hpq
    have e2 : (q : ℕ) < r := hqr
    omega
  have hex : ∃ k, ∃ h : k < n, G27 m (⟨k, h⟩ : Fin n) := ⟨a, ha, low⟩
  refine ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2, ?_⟩
  rintro ⟨v, hv, hlow⟩
  have := Nat.find_min' hex ⟨v.isLt, hlow⟩
  have : (v : ℕ) < Nat.find hex := hv
  omega

theorem complete {m : ℕ} {a : Fin n} (ha : IsA m a) (f : ℕ → ℕ)
    (hf : ∀ u v : ℕ, u < n → v < n → adj m u v = true → f u ≠ f v) :
    (∀ u : Fin n, ¬ InI1 m u → f u ≠ f a) ∨ (∀ u : Fin n, ¬ InI2 m u → f u ≠ f a) := by
  by_contra hc
  push_neg at hc
  obtain ⟨⟨u, hu, fu⟩, ⟨u', hu', fu'⟩⟩ := hc
  have nnOf : ∀ w : Fin n, f w = f a → w ≠ a → NN m a w := by
    intro w hw hwa h
    rcases h with h | h
    · exact hf a w a.isLt w.isLt h hw.symm
    · exact hwa h.symm
  have ua : u ≠ a := fun e => hu ⟨a, ha, Or.inl e.symm⟩
  have ua' : u' ≠ a := fun e => hu' ⟨a, ha, Or.inl e.symm⟩
  have nu := nnOf u fu ua
  have nu' := nnOf u' fu' ua'
  have hz : ∃ z, (z < u ∧ NN m a z) ∧ adj m u z = true := by
    by_contra h; exact hu ⟨a, ha, Or.inr ⟨nu, h⟩⟩
  have hz' : ∃ z, (u' < z ∧ NN m a z) ∧ adj m u' z = true := by
    by_contra h; exact hu' ⟨a, ha, Or.inr ⟨nu', h⟩⟩
  obtain ⟨z, ⟨zu, nz⟩, az⟩ := hz
  obtain ⟨z', ⟨zu', nz'⟩, az'⟩ := hz'
  have fz : f z ≠ f a := fu ▸ (hf u z u.isLt z.isLt az).symm
  by_cases e : u = u'
  · subst e
    exact low_lt ha.1 zu zu' nz nu nz'
  · have zne : z ≠ u' := fun h => fz (h ▸ fu')
    exact low3 ha.1 nz nu nu' (ne_of_lt zu) e zne

end Clean

def newO (n : ℕ) (B : ℕ → ℕ → Bool) (E : ℕ → ℕ → Bool) (u v : ℕ) : Bool :=
  B u v || (List.range n).any fun w => E u w && B w v

def newE (n : ℕ) (B : ℕ → ℕ → Bool) (O : ℕ → ℕ → Bool) (u v : ℕ) : Bool :=
  (u == v) || (List.range n).any fun w => O u w && B w v

def OE (n : ℕ) (B : ℕ → ℕ → Bool) : ℕ → (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)
  | 0 => (fun _ _ => false, fun _ _ => false)
  | k + 1 => (newO n B (OE n B k).2, newE n B (OE n B k).1)

section Engine
variable (n : ℕ) (B : ℕ → ℕ → Bool)

theorem sound (c : ℕ → Bool)
    (hc : ∀ u v : ℕ, u < n → v < n → B u v = true → c u ≠ c v) :
    ∀ k u v, u < n → v < n →
      ((OE n B k).1 u v = true → c u ≠ c v) ∧ ((OE n B k).2 u v = true → c u = c v) := by
  intro k
  induction k with
  | zero => intro u v _ _; simp [OE]
  | succ k ih =>
    intro u v hu hv
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq]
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
    ((OE n B k).1 u v = true → (OE n B (k + 1)).1 u v = true) ∧
    ((OE n B k).2 u v = true → (OE n B (k + 1)).2 u v = true) := by
  intro k
  induction k with
  | zero => intro u v; simp [OE]
  | succ k ih =>
    intro u v
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq] at ih ⊢
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).2 h1, h2⟩
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, (ih u w).1 h1, h2⟩

theorem mono_le (k : ℕ) : ∀ j u v, k ≤ j →
    ((OE n B k).1 u v = true → (OE n B j).1 u v = true) ∧
    ((OE n B k).2 u v = true → (OE n B j).2 u v = true) := by
  intro j
  induction j with
  | zero => intro u v h; rw [show k = 0 by omega]; exact ⟨id, id⟩
  | succ j ih =>
    intro u v h
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; exact ⟨id, id⟩
    · have := ih u v (by omega)
      exact ⟨fun x => (mono n B j u v).1 (this.1 x), fun x => (mono n B j u v).2 (this.2 x)⟩

def agree (k j : ℕ) : Prop :=
  ∀ u v, u < n → v < n → (OE n B k).1 u v = (OE n B j).1 u v ∧ (OE n B k).2 u v = (OE n B j).2 u v

theorem agree_step (k j : ℕ) (h : agree n B k j) : agree n B (k + 1) (j + 1) := by
  intro u v hu hv
  simp only [OE, newO, newE]
  constructor
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).2 ▸ h1, h2⟩
  · congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩; exact ⟨w, hw, (h u w hu hw).1 ▸ h1, h2⟩

theorem agree_forever (j : ℕ) (h : agree n B j (j + 1)) : ∀ i, agree n B j (j + i) := by
  intro i
  induction i with
  | zero => intro u v _ _; exact ⟨rfl, rfl⟩
  | succ i ih =>
    have h2 := agree_step n B j (j + i) ih
    intro u v hu hv
    have a := h u v hu hv
    have b := h2 u v hu hv
    rw [show j + (i + 1) = j + i + 1 by omega]
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

def cnt (k : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).1 p.1 p.2 = true)).card +
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).2 p.1 p.2 = true)).card

theorem cnt_le (k : ℕ) : cnt n B k ≤ 2 * (n * n) := by
  unfold cnt
  have h1 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n B k).1 p.1 p.2 = true)
  have h2 := Finset.card_filter_le (Finset.range n ×ˢ Finset.range n)
    (fun p => (OE n B k).2 p.1 p.2 = true)
  rw [Finset.card_product, Finset.card_range] at h1 h2
  omega

theorem cnt_lt (k : ℕ) (h : ¬ agree n B k (k + 1)) : cnt n B k < cnt n B (k + 1) := by
  unfold agree at h
  push_neg at h
  obtain ⟨u, v, hu, hv, hne⟩ := h
  have s1 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).1 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B (k + 1)).1 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n B k p.1 p.2).1 b⟩
  have s2 : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).2 p.1 p.2 = true) ⊆
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B (k + 1)).2 p.1 p.2 = true) := by
    intro p; simp only [Finset.mem_filter]; exact fun ⟨a, b⟩ => ⟨a, (mono n B k p.1 p.2).2 b⟩
  unfold cnt
  by_cases h1 : (OE n B k).1 u v = (OE n B (k + 1)).1 u v
  · have h2 := hne h1
    have hk : (OE n B k).2 u v = false := by
      cases e : (OE n B k).2 u v
      · rfl
      · exact absurd (e.trans ((mono n B k u v).2 e).symm) h2
    have hk1 : (OE n B (k + 1)).2 u v = true := by
      cases e : (OE n B (k + 1)).2 u v
      · exact absurd (hk.trans e.symm) h2
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).2 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B (k + 1)).2 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s2]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s1
    omega
  · have hk : (OE n B k).1 u v = false := by
      cases e : (OE n B k).1 u v
      · rfl
      · exact absurd (e.trans ((mono n B k u v).1 e).symm) h1
    have hk1 : (OE n B (k + 1)).1 u v = true := by
      cases e : (OE n B (k + 1)).1 u v
      · exact absurd (hk.trans e.symm) h1
      · rfl
    have : (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B k).1 p.1 p.2 = true) ⊂
      (Finset.range n ×ˢ Finset.range n).filter (fun p => (OE n B (k + 1)).1 p.1 p.2 = true) := by
      rw [Finset.ssubset_iff_of_subset s1]
      exact ⟨(u, v), by simp [hu, hv, hk1], by simp [hk]⟩
    have := Finset.card_lt_card this
    have := Finset.card_le_card s2
    omega

theorem stab_exists : ∀ k, (∃ j, j ≤ k ∧ agree n B j (j + 1)) ∨ k ≤ cnt n B k := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : agree n B k (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt n B k ha; omega

theorem stab (K : ℕ) (hK : 2 * (n * n) + 1 ≤ K) : ∀ k u v, u < n → v < n →
    (OE n B k).1 u v = true → (OE n B K).1 u v = true := by
  intro k u v hu hv hk
  obtain ⟨j, hj, ha⟩ : ∃ j, j ≤ 2 * (n * n) + 1 ∧ agree n B j (j + 1) := by
    rcases stab_exists n B (2 * (n * n) + 1) with h | h
    · exact h
    · have := cnt_le n B (2 * (n * n) + 1); omega
  have hf := agree_forever n B j ha
  have h1 := (mono_le n B k (max k j) u v (le_max_left _ _)).1 hk
  have e1 := (hf (max k j - j) u v hu hv).1
  rw [show j + (max k j - j) = max k j by omega] at e1
  have e2 := (hf (K - j) u v hu hv).1
  rw [show j + (K - j) = K by omega] at e2
  rw [← e2, e1]; exact h1

def GB (hs : ∀ u v, B u v = B v u) (hi : ∀ u, B u u = false) : SimpleGraph (Fin n) where
  Adj i j := B i j = true
  symm := ⟨fun i j h => by simpa [hs] using h⟩
  loopless := ⟨fun i h => by simp [hi] at h⟩

theorem walk_lemma (hs : ∀ u v, B u v = B v u) (hi : ∀ u, B u u = false) :
    ∀ (a b : Fin n) (p : (GB n B hs hi).Walk a b) (k : ℕ), p.length < k →
    (Odd p.length → (OE n B k).1 b a = true) ∧ (Even p.length → (OE n B k).2 b a = true) := by
  intro a b p
  induction p with
  | nil =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp [OE, newE]
  | @cons a c b h q ih =>
    intro k hk
    simp only [SimpleGraph.Walk.length_cons] at hk ⊢
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hq := ih k (by omega)
    have hadj : B c a = true := by
      have : B a c = true := h
      rwa [hs] at this
    simp only [OE, newO, newE, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true]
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

theorem engine (hs : ∀ u v, B u v = B v u) (hi : ∀ u, B u u = false)
    (K : ℕ) (hK : 2 * (n * n) + 1 ≤ K) :
    (∀ x, x < n → (OE n B K).1 x x = false) ↔
      ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → B u v = true → c u ≠ c v := by
  constructor
  · intro h
    have hb : (GB n B hs hi).IsBipartite := by
      rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
      intro v p
      by_contra hne
      have ho : Odd p.length := Nat.not_even_iff_odd.mp hne
      have h1 := (walk_lemma n B hs hi v v p (p.length + 1) (by omega)).1 ho
      have h2 := stab n B K hK _ v v v.isLt v.isLt h1
      rw [h v v.isLt] at h2
      exact Bool.false_ne_true h2
    obtain ⟨C⟩ := hb
    refine ⟨fun u => if hu : u < n then decide (C ⟨u, hu⟩ = 0) else false, ?_⟩
    intro u v hu hv huv
    have hne : C ⟨u, hu⟩ ≠ C ⟨v, hv⟩ := C.valid (show (GB n B hs hi).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    simp only [hu, hv, dite_true]
    revert hne
    generalize C ⟨u, hu⟩ = a
    generalize C ⟨v, hv⟩ = b
    revert a b
    decide
  · rintro ⟨c, hc⟩ x hx
    cases e : (OE n B K).1 x x
    · rfl
    · exact absurd rfl ((sound n B c hc K x x hx hx).1 e)

end Engine

section Round
variable {n : ℕ}

open Classical in
noncomputable def Sb (P : Fin n → Prop) (u : ℕ) : Bool := decide (∃ h : u < n, P ⟨u, h⟩)

noncomputable def Bm (m : ℕ) (P : Fin n → Prop) (u v : ℕ) : Bool := adj m u v && Sb P u && Sb P v

open Classical in
theorem sb_fin (P : Fin n → Prop) (x : Fin n) : Sb P x = true ↔ P x := by
  unfold Sb
  rw [decide_eq_true_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.isLt, h⟩⟩

open Classical in
theorem sb_lt {P : Fin n → Prop} {u : ℕ} (h : Sb P u = true) : ∃ hu : u < n, P ⟨u, hu⟩ := by
  unfold Sb at h
  exact of_decide_eq_true h

theorem bm_symm (m : ℕ) (P : Fin n → Prop) (u v : ℕ) : Bm m P u v = Bm m P v u := by
  unfold Bm; rw [adj_symm]; cases adj m v u <;> cases Sb P u <;> cases Sb P v <;> rfl

theorem bm_self (m : ℕ) (P : Fin n → Prop) (u : ℕ) : Bm m P u u = false := by
  unfold Bm; rw [adj_self]; rfl

theorem newO_iff (m : ℕ) (P : Fin n → Prop) (E : ℕ → ℕ → Bool) (x y : Fin n) :
    newO n (Bm m P) E x y = true ↔ ((adj m x y = true ∧ P x) ∧ P y) ∨
      ∃ v : Fin n, E x v = true ∧ ((adj m y v = true ∧ P v) ∧ P y) := by
  unfold newO Bm
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, sb_fin]
  constructor
  · rintro (h | ⟨w, hw, h1, ⟨h2, h3⟩, h4⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨w, hw⟩, h1, ⟨by rw [adj_symm]; exact h2, ?_⟩, h4⟩
      exact (sb_fin P ⟨w, hw⟩).mp h3
  · rintro (h | ⟨v, h1, ⟨h2, h3⟩, h4⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, v.isLt, h1, ⟨by rw [adj_symm]; exact h2, (sb_fin P v).mpr h3⟩, h4⟩

theorem newE_iff (m : ℕ) (P : Fin n → Prop) (O : ℕ → ℕ → Bool) (x y : Fin n) :
    newE n (Bm m P) O x y = true ↔ x = y ∨
      ∃ v : Fin n, O x v = true ∧ ((adj m y v = true ∧ P v) ∧ P y) := by
  unfold newE Bm
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, sb_fin,
    beq_iff_eq, Fin.val_inj]
  constructor
  · rintro (h | ⟨w, hw, h1, ⟨h2, h3⟩, h4⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨w, hw⟩, h1, ⟨by rw [adj_symm]; exact h2, ?_⟩, h4⟩
      exact (sb_fin P ⟨w, hw⟩).mp h3
  · rintro (h | ⟨v, h1, ⟨h2, h3⟩, h4⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, v.isLt, h1, ⟨by rw [adj_symm]; exact h2, (sb_fin P v).mpr h3⟩, h4⟩

noncomputable def B1 (n m : ℕ) : ℕ → ℕ → Bool := Bm m (fun y : Fin n => G42 m y)
noncomputable def B2 (n m : ℕ) : ℕ → ℕ → Bool := Bm m (fun y : Fin n => G51 m y)

noncomputable def Aof (n m k : ℕ) : Ab n :=
  ⟨(OE n (B1 n m) k).1, (OE n (B1 n m) k).2, (OE n (B2 n m) k).1, (OE n (B2 n m) k).2⟩

section
variable {m : ℕ} {A : Ab n} {x y : Fin n}
theorem c66 : G66 m A x y ↔ ((adj m x y = true ∧ G42 m x) ∧ G42 m y) ∨
    ∃ v : Fin n, A.e1 x v = true ∧ ((adj m y v = true ∧ G42 m v) ∧ G42 m y) := Iff.rfl
theorem c69 : G69 m A x y ↔ x = y ∨
    ∃ v : Fin n, A.o1 x v = true ∧ ((adj m y v = true ∧ G42 m v) ∧ G42 m y) := Iff.rfl
theorem c87 : G87 m A x y ↔ ((adj m x y = true ∧ G51 m x) ∧ G51 m y) ∨
    ∃ v : Fin n, A.e2 x v = true ∧ ((adj m y v = true ∧ G51 m v) ∧ G51 m y) := Iff.rfl
theorem c90 : G90 m A x y ↔ x = y ∨
    ∃ v : Fin n, A.o2 x v = true ∧ ((adj m y v = true ∧ G51 m v) ∧ G51 m y) := Iff.rfl
theorem c95 : G95 m A ↔ ¬ ((∃ v : Fin n, G66 m A v v) ∧ (∃ v : Fin n, G87 m A v v)) := Iff.rfl
end

theorem rep_step {m k : ℕ} {s : List ℕ} (hR : Rep s (Aof n m k)) :
    Rep (UniformTemplate.round n 3 m template s) (Aof n m (k + 1)) where
  o1 x y z := (S66 hR).trans (c66.trans (newO_iff m _ _ x y).symm)
  e1 x y z := (S69 hR).trans (c69.trans (newE_iff m _ _ x y).symm)
  o2 x y z := (S87 hR).trans (c87.trans (newO_iff m _ _ x y).symm)
  e2 x y z := (S90 hR).trans (c90.trans (newE_iff m _ _ x y).symm)

theorem rep_zero (m : ℕ) : Rep (n := n) (template.map fun _ => 0) (Aof n m 0) where
  o1 x y z := by simp [Holds, getRel, template, Aof, OE]
  e1 x y z := by simp [Holds, getRel, template, Aof, OE]
  o2 x y z := by simp [Holds, getRel, template, Aof, OE]
  e2 x y z := by simp [Holds, getRel, template, Aof, OE]

theorem rep_iter (m : ℕ) : ∀ j k (s : List ℕ), Rep s (Aof n m k) →
    Rep (iter n 3 m template j s) (Aof n m (k + j)) := by
  intro j
  induction j with
  | zero => intro k s h; simpa [iter] using h
  | succ j ih =>
    intro k s h
    have := ih (k + 1) _ (rep_step h)
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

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

theorem last_bits (m : ℕ) (s : List ℕ) (t : ℕ) (ht : n ^ 3 ≤ t) :
    (getRel (UniformTemplate.round n 3 m template s) 95).testBit t = false := by
  rw [row_eq n m s 95 (.not 94) rfl rfl (by decide)]
  simp only [evalRule]
  rw [Nat.testBit_xor, row_eq n m s 94 (.and 72 93) rfl rfl (by decide)]
  simp only [evalRule]
  rw [Nat.testBit_and, row_eq n m s 72 (.ex 1 71) rfl rfl (by decide)]
  simp only [evalRule, testBit_maskOf, Nat.testBit_two_pow_sub_one]
  have : ¬ t < n ^ 3 := by omega
  simp [this]

theorem full_iff (hn : 0 < n) (o : List ℕ) (hb : ∀ t, n ^ 3 ≤ t → (getRel o 95).testBit t = false) :
    getRel o 95 = 2 ^ n ^ 3 - 1 ↔ ∀ x y z : Fin n, Holds o 95 x y z := by
  constructor
  · intro h x y z
    unfold Holds
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [pack_lt]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ 3
    · obtain ⟨x, y, z, rfl⟩ := unpack hn ht
      rw [h x y z]; simp [pack_lt]
    · rw [hb t (by omega)]; simp [ht]

def col (n : ℕ) (B : ℕ → ℕ → Bool) : Prop :=
  ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → B u v = true → c u ≠ c v

theorem bad_iff (n : ℕ) (B : ℕ → ℕ → Bool) (hs : ∀ u v, B u v = B v u) (hi : ∀ u, B u u = false)
    (K : ℕ) (hK : 2 * (n * n) + 1 ≤ K) :
    (∃ v : Fin n, (OE n B K).1 v v = true) ↔ ¬ col n B := by
  rw [col, ← engine n B hs hi K hK]
  constructor
  · rintro ⟨v, hv⟩ h
    rw [h v v.isLt] at hv
    exact Bool.false_ne_true hv
  · intro h
    by_contra h'
    apply h
    intro x hx
    cases e : (OE n B K).1 x x
    · rfl
    · exact absurd ⟨⟨x, hx⟩, e⟩ h'

theorem answer_iff (n m : ℕ) (hn : 1 ≤ n) :
    answer n 3 m template = true ↔ col n (B1 n m) ∨ col n (B2 n m) := by
  have hlen : template.length * n ^ 3 = 95 * n ^ 3 := rfl
  have hp : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
  have hK : 2 * (n * n) + 1 ≤ 95 * n ^ 3 := by
    have : n * n ≤ n ^ 3 := by
      rw [show n ^ 3 = n * n * n by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hK' : 95 * n ^ 3 = (95 * n ^ 3 - 1) + 1 := by omega
  have hR := rep_iter (n := n) m (95 * n ^ 3 - 1) 0 _ (rep_zero m)
  rw [Nat.zero_add] at hR
  unfold answer
  simp only [hlen]
  rw [hK', iter_succ']
  have tl : template.length = 95 := rfl
  simp only [tl, beq_iff_eq]
  rw [full_iff (by omega) _ (fun t ht => last_bits m _ t ht)]
  simp only [S95 hR, c95, c66.symm, c87.symm]
  have e1 : ∀ v : Fin n, G66 m (Aof n m (95 * n ^ 3 - 1)) v v ↔
      (OE n (B1 n m) (95 * n ^ 3)).1 v v = true := by
    intro v
    rw [hK']
    exact c66.trans (newO_iff m _ _ v v).symm
  have e2 : ∀ v : Fin n, G87 m (Aof n m (95 * n ^ 3 - 1)) v v ↔
      (OE n (B2 n m) (95 * n ^ 3)).1 v v = true := by
    intro v
    rw [hK']
    exact c87.trans (newO_iff m _ _ v v).symm
  simp only [e1, e2]
  rw [bad_iff n (B1 n m) (bm_symm m _) (bm_self m _) _ hK,
    bad_iff n (B2 n m) (bm_symm m _) (bm_self m _) _ hK]
  have x0 : Fin n := ⟨0, hn⟩
  constructor
  · intro h
    have := h x0 x0 x0
    tauto
  · intro h _ _ _
    tauto

end Round

def enc3 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f 0 + 3 * enc3 k (fun i => f (i + 1))

theorem enc3_spec : ∀ k (f : ℕ → ℕ), (∀ u, u < k → f u < 3) →
    enc3 k f < 3 ^ k ∧ ∀ u, u < k → enc3 k f / 3 ^ u % 3 = f u := by
  intro k
  induction k with
  | zero => intro f _; simp [enc3]
  | succ k ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih (fun i => f (i + 1)) (fun u hu => hf (u + 1) (by omega))
    have f0 := hf 0 (by omega)
    simp only [enc3]
    constructor
    · rw [pow_succ]; omega
    · intro u hu
      cases u with
      | zero => simp; omega
      | succ u =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have : (f 0 + 3 * enc3 k (fun i => f (i + 1))) / 3 = enc3 k (fun i => f (i + 1)) := by
          omega
        rw [this]
        exact h2 u (by omega)

theorem threeCol_iff (n m : ℕ) : threeCol n m = true ↔
    ∃ f : ℕ → ℕ, (∀ u, u < n → f u < 3) ∧
      ∀ u v : ℕ, u < n → v < n → adj m u v = true → f u ≠ f v := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, _, h⟩
    refine ⟨fun u => dig 3 c (u + 1), fun u _ => Nat.mod_lt _ (by omega), ?_⟩
    intro u v hu hv huv
    have := h u hu v hv
    simpa [huv] using this
  · rintro ⟨f, hf, hp⟩
    obtain ⟨h1, h2⟩ := enc3_spec n f hf
    refine ⟨enc3 n f, h1, ?_⟩
    intro u hu v hv
    have du : dig 3 (enc3 n f) (u + 1) = f u := by simp only [dig, Nat.add_sub_cancel]; exact h2 u hu
    have dv : dig 3 (enc3 n f) (v + 1) = f v := by simp only [dig, Nat.add_sub_cancel]; exact h2 v hv
    rw [du, dv]
    cases e : adj m u v
    · rfl
    · simpa using hp u v hu hv e

theorem key (n m : ℕ)
    (hyp : ∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → adj m a v = true) :
    threeCol n m = true ↔ col n (B1 n m) ∨ col n (B2 n m) := by
  rw [threeCol_iff]
  constructor
  · rintro ⟨f, hf, hp⟩
    obtain ⟨a, ha⟩ := exists_isA hyp
    have fa := hf a a.isLt
    have two : ∀ P : Fin n → Prop, (∀ u : Fin n, P u → f u ≠ f a) → col n (Bm m P) := by
      intro P hP
      refine ⟨fun u => decide (f u = (f a + 1) % 3), ?_⟩
      intro u v hu hv huv
      unfold Bm at huv
      simp only [Bool.and_eq_true] at huv
      obtain ⟨⟨e, su⟩, sv⟩ := huv
      obtain ⟨hu', pu⟩ := sb_lt su
      obtain ⟨hv', pv⟩ := sb_lt sv
      have a1 := hP _ pu
      have a2 := hP _ pv
      have a3 := hp u v hu hv e
      have b1 := hf u hu
      have b2 := hf v hv
      simp only at a1 a2
      by_cases c1 : f u = (f a + 1) % 3 <;> by_cases c2 : f v = (f a + 1) % 3 <;>
        simp only [c1, c2, decide_true, decide_false, ne_eq, not_false_eq_true,
          Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false] <;> omega
    rcases complete ha f hp with h | h
    · left
      exact two _ (fun u hu => h u (g42.mp hu))
    · right
      exact two _ (fun u hu => h u (g51.mp hu))
  · have three : ∀ P : Fin n → Prop, (∀ u v : Fin n, ¬ P u → ¬ P v → adj m u v = false) →
        col n (Bm m P) → ∃ f : ℕ → ℕ, (∀ u, u < n → f u < 3) ∧
          ∀ u v : ℕ, u < n → v < n → adj m u v = true → f u ≠ f v := by
      rintro P hI ⟨c, hc⟩
      refine ⟨fun u => if Sb P u then (if c u then 0 else 1) else 2, ?_, ?_⟩
      · intro u _
        dsimp only
        split <;> (try split) <;> omega
      · intro u v hu hv e
        dsimp only
        have hb := hc u v hu hv
        unfold Bm at hb
        cases su : Sb P u <;> cases sv : Sb P v
        · exfalso
          have nu : ¬ P ⟨u, hu⟩ := fun h => by rw [(sb_fin P ⟨u, hu⟩).mpr h] at su; exact absurd su (by decide)
          have nv : ¬ P ⟨v, hv⟩ := fun h => by rw [(sb_fin P ⟨v, hv⟩).mpr h] at sv; exact absurd sv (by decide)
          have := hI _ _ nu nv
          simp only at this
          rw [this] at e
          exact absurd e (by decide)
        · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
        · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
        · rw [e, su, sv] at hb
          have := hb rfl
          simp only [↓reduceIte]
          revert this
          cases c u <;> cases c v <;> simp
    rintro (h | h)
    · exact three _ (fun u v hu hv => indep1 (not_not.mp (g42.not.mp hu))
        (not_not.mp (g42.not.mp hv))) h
    · exact three _ (fun u v hu hv => indep2 (not_not.mp (g51.not.mp hu))
        (not_not.mp (g51.not.mp hv))) h

theorem formed : WellFormed 3 true template = true := by decide +kernel

theorem main (n m : ℕ) (hn : 1 ≤ n)
    (hyp : ∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c → adj m a v = true) :
    answer n 3 m template = threeCol n m := by
  apply Bool.eq_iff_iff.mpr
  rw [answer_iff n m hn, key n m hyp]

end PEqualNP.Outside.L_lib_24617

theorem PEqualNP.Outside.L_lib_24617 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 256 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∃ a b c : ℕ, a < n ∧ ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c →
        PEqualNP.UniformTemplate.adj m a v = true) →
      PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m
  ) :=
  ⟨PEqualNP.Outside.L_lib_24617.template, PEqualNP.Outside.L_lib_24617.formed, by decide,
    fun n m hn hyp => PEqualNP.Outside.L_lib_24617.main n m hn hyp⟩

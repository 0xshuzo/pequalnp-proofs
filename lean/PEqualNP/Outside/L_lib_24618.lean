import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24618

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
  [.prev 14, .prev 21, .prev 26, .eq 1 2, .eq 1 3, .eq 2 3, .E 1 2, .E 3 2, .and 6 1, .ex 2 9, .not 8, .and 10 11, .ex 3 12, .or 4 13, .and 5 1, .ex 1 15, .and 8 16, .and 6 3, .ex 2 18, .and 19 17, .ex 3 20, .and 6 2, .ex 2 22, .and 23 17, .ex 3 24, .or 4 25, .and 4 2, .and 7 1, .ex 2 28, .and 4 29, .ex 1 30, .not 1, .and 29 31, .and 33 32, .not 10, .not 16, .and 29 32, .and 37 35, .and 38 36, .lt 2 1, .and 40 1, .ex 2 41, .not 42, .and 4 43, .ex 1 44, .and 40 45, .ex 2 46, .and 43 47, .and 4 48, .ex 1 49, .and 40 50, .ex 2 51, .and 43 52, .and 4 53, .ex 1 54, .and 40 55, .ex 2 56, .and 43 57, .or 27 34, .or 59 39, .or 60 58, .not 61]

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

theorem bit_edge12 (h : getRel o i = evalRule n 3 m s o (.E 1 2)) :
    Holds o i x y z ↔ adj m x y = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_edge32 (h : getRel o i = evalRule n 3 m s o (.E 3 2)) :
    Holds o i x y z ↔ adj m z y = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less (h : getRel o i = evalRule n 3 m s o (.lt 2 1)) :
    Holds o i x y z ↔ y < x := by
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

abbrev Mark {n : ℕ} (m : ℕ) (s : List ℕ) (i : ℕ) (x y z : Fin n) :=
  Holds (UniformTemplate.round n 3 m template s) i x y z

structure Ab (n : ℕ) where
  R : Fin n → Fin n → Prop
  O : Fin n → Fin n → Prop
  E : Fin n → Fin n → Prop

structure Rep {n : ℕ} (s : List ℕ) (A : Ab n) : Prop where
  R : ∀ x y z : Fin n, Holds s 14 x y z ↔ A.R x y
  O : ∀ x y z : Fin n, Holds s 21 x y z ↔ A.O x y
  E : ∀ x y z : Fin n, Holds s 26 x y z ↔ A.E x y

section
variable {n : ℕ}

def G1 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.R x y
def G2 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.O x y
def G3 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := A.E x y
def G4 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := x = y
def G5 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := x = z
def G6 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := y = z
def G7 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := adj m x y = true
def G8 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := adj m z y = true
def G9 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G6 m A y z) ∧ (G1 m A x y)
def G10 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G1 m A x z)
def G11 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := ¬ (G8 m A y z)
def G12 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G10 m A x z) ∧ (G11 m A y z)
def G13 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G12 m A x y v)
def G14 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G4 m A x y) ∨ (G13 m A x y)
def G15 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G5 m A x z) ∧ (G1 m A x y)
def G16 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := (G1 m A z y)
def G17 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := (G8 m A y z) ∧ (G16 m A y z)
def G18 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G6 m A y z) ∧ (G3 m A x y)
def G19 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G3 m A x z)
def G20 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G19 m A x z) ∧ (G17 m A y z)
def G21 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G20 m A x y v)
def G22 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G6 m A y z) ∧ (G2 m A x y)
def G23 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G2 m A x z)
def G24 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G23 m A x z) ∧ (G17 m A y z)
def G25 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G24 m A x y v)
def G26 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G4 m A x y) ∨ (G25 m A x y)
def G27 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G4 m A x y) ∧ (G2 m A x y)
def G28 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G7 m A x y) ∧ (G1 m A x y)
def G29 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G28 m A x v)
def G30 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G4 m A x y) ∧ (G29 m A x)
def G31 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G29 m A y)
def G32 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ¬ (G1 m A x y)
def G33 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G29 m A x) ∧ (G31 m A y)
def G34 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G33 m A x y) ∧ (G32 m A x y)
def G35 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := ¬ (G10 m A x z)
def G36 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := ¬ (G16 m A y z)
def G37 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G29 m A x) ∧ (G32 m A x y)
def G38 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G37 m A x y) ∧ (G35 m A x z)
def G39 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G38 m A x y z) ∧ (G36 m A y z)
def G40 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := y < x
def G41 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G40 m A x y) ∧ (G1 m A x y)
def G42 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G41 m A x v)
def G43 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G42 m A x)
def G44 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G4 m A x y) ∧ (G43 m A x)
def G45 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G43 m A y)
def G46 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G40 m A x y) ∧ (G45 m A y)
def G47 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G46 m A x v)
def G48 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G43 m A x) ∧ (G47 m A x)
def G49 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G4 m A x y) ∧ (G48 m A x)
def G50 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G48 m A y)
def G51 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G40 m A x y) ∧ (G50 m A y)
def G52 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G51 m A x v)
def G53 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G43 m A x) ∧ (G52 m A x)
def G54 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G4 m A x y) ∧ (G53 m A x)
def G55 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G53 m A y)
def G56 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G40 m A x y) ∧ (G55 m A y)
def G57 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G56 m A x v)
def G58 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G43 m A x) ∧ (G57 m A x)
def G59 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G27 m A x y) ∨ (G34 m A x y)
def G60 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G59 m A x y) ∨ (G39 m A x y z)
def G61 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G60 m A x y z) ∨ (G58 m A x)
def G62 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := ¬ (G61 m A x y z)

end

section
variable {n m : ℕ} {s : List ℕ} {A : Ab n}

theorem S1 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 1 x y z ↔ G1 m A x y := by
  exact (bit_prev (row_eq n m s 1 (.prev 14) rfl rfl (by decide))).trans (hR.R x y z)

theorem S2 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 2 x y z ↔ G2 m A x y := by
  exact (bit_prev (row_eq n m s 2 (.prev 21) rfl rfl (by decide))).trans (hR.O x y z)

theorem S3 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 3 x y z ↔ G3 m A x y := by
  exact (bit_prev (row_eq n m s 3 (.prev 26) rfl rfl (by decide))).trans (hR.E x y z)

theorem S4 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 4 x y z ↔ G4 m A x y := by
  refine (bit_eq12 (row_eq n m s 4 (.eq 1 2) rfl rfl (by decide))).trans ?_
  rfl

theorem S5 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 5 x y z ↔ G5 m A x z := by
  refine (bit_eq13 (row_eq n m s 5 (.eq 1 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S6 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 6 x y z ↔ G6 m A y z := by
  refine (bit_eq23 (row_eq n m s 6 (.eq 2 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S7 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 7 x y z ↔ G7 m A x y := by
  refine (bit_edge12 (row_eq n m s 7 (.E 1 2) rfl rfl (by decide))).trans ?_
  rfl

theorem S8 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 8 x y z ↔ G8 m A y z := by
  refine (bit_edge32 (row_eq n m s 8 (.E 3 2) rfl rfl (by decide))).trans ?_
  rfl

theorem S9 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 9 x y z ↔ G9 m A x y z := by
  refine (bit_and (row_eq n m s 9 (.and 6 1) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S1 hR, G9]

theorem S10 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 10 x y z ↔ G10 m A x z := by
  refine (bit_ex2 (row_eq n m s 10 (.ex 2 9) rfl rfl (by decide))).trans ?_
  simp only [S9 hR, G10, G9, G6, exists_eq_left, exists_eq_left']

theorem S11 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 11 x y z ↔ G11 m A y z := by
  refine (bit_not (row_eq n m s 11 (.not 8) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, G11]

theorem S12 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 12 x y z ↔ G12 m A x y z := by
  refine (bit_and (row_eq n m s 12 (.and 10 11) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, S11 hR, G12]

theorem S13 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 13 x y z ↔ G13 m A x y := by
  refine (bit_ex3 (row_eq n m s 13 (.ex 3 12) rfl rfl (by decide))).trans ?_
  simp only [S12 hR, G13]

theorem S14 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 14 x y z ↔ G14 m A x y := by
  refine (bit_or (row_eq n m s 14 (.or 4 13) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, S13 hR, G14]

theorem S15 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 15 x y z ↔ G15 m A x y z := by
  refine (bit_and (row_eq n m s 15 (.and 5 1) rfl rfl (by decide))).trans ?_
  simp only [S5 hR, S1 hR, G15]

theorem S16 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 16 x y z ↔ G16 m A y z := by
  refine (bit_ex1 (row_eq n m s 16 (.ex 1 15) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, G16, G15, G5, exists_eq_left, exists_eq_left']

theorem S17 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 17 x y z ↔ G17 m A y z := by
  refine (bit_and (row_eq n m s 17 (.and 8 16) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S16 hR, G17]

theorem S18 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 18 x y z ↔ G18 m A x y z := by
  refine (bit_and (row_eq n m s 18 (.and 6 3) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S3 hR, G18]

theorem S19 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 19 x y z ↔ G19 m A x z := by
  refine (bit_ex2 (row_eq n m s 19 (.ex 2 18) rfl rfl (by decide))).trans ?_
  simp only [S18 hR, G19, G18, G6, exists_eq_left, exists_eq_left']

theorem S20 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 20 x y z ↔ G20 m A x y z := by
  refine (bit_and (row_eq n m s 20 (.and 19 17) rfl rfl (by decide))).trans ?_
  simp only [S19 hR, S17 hR, G20]

theorem S21 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 21 x y z ↔ G21 m A x y := by
  refine (bit_ex3 (row_eq n m s 21 (.ex 3 20) rfl rfl (by decide))).trans ?_
  simp only [S20 hR, G21]

theorem S22 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 22 x y z ↔ G22 m A x y z := by
  refine (bit_and (row_eq n m s 22 (.and 6 2) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S2 hR, G22]

theorem S23 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 23 x y z ↔ G23 m A x z := by
  refine (bit_ex2 (row_eq n m s 23 (.ex 2 22) rfl rfl (by decide))).trans ?_
  simp only [S22 hR, G23, G22, G6, exists_eq_left, exists_eq_left']

theorem S24 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 24 x y z ↔ G24 m A x y z := by
  refine (bit_and (row_eq n m s 24 (.and 23 17) rfl rfl (by decide))).trans ?_
  simp only [S23 hR, S17 hR, G24]

theorem S25 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 25 x y z ↔ G25 m A x y := by
  refine (bit_ex3 (row_eq n m s 25 (.ex 3 24) rfl rfl (by decide))).trans ?_
  simp only [S24 hR, G25]

theorem S26 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 26 x y z ↔ G26 m A x y := by
  refine (bit_or (row_eq n m s 26 (.or 4 25) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, S25 hR, G26]

theorem S27 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 27 x y z ↔ G27 m A x y := by
  refine (bit_and (row_eq n m s 27 (.and 4 2) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, S2 hR, G27]

theorem S28 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 28 x y z ↔ G28 m A x y := by
  refine (bit_and (row_eq n m s 28 (.and 7 1) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, S1 hR, G28]

theorem S29 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 29 x y z ↔ G29 m A x := by
  refine (bit_ex2 (row_eq n m s 29 (.ex 2 28) rfl rfl (by decide))).trans ?_
  simp only [S28 hR, G29]

theorem S30 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 30 x y z ↔ G30 m A x y := by
  refine (bit_and (row_eq n m s 30 (.and 4 29) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, S29 hR, G30]

theorem S31 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 31 x y z ↔ G31 m A y := by
  refine (bit_ex1 (row_eq n m s 31 (.ex 1 30) rfl rfl (by decide))).trans ?_
  simp only [S30 hR, G31, G30, G4, exists_eq_left, exists_eq_left']

theorem S32 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 32 x y z ↔ G32 m A x y := by
  refine (bit_not (row_eq n m s 32 (.not 1) rfl rfl (by decide))).trans ?_
  simp only [S1 hR, G32]

theorem S33 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 33 x y z ↔ G33 m A x y := by
  refine (bit_and (row_eq n m s 33 (.and 29 31) rfl rfl (by decide))).trans ?_
  simp only [S29 hR, S31 hR, G33]

theorem S34 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 34 x y z ↔ G34 m A x y := by
  refine (bit_and (row_eq n m s 34 (.and 33 32) rfl rfl (by decide))).trans ?_
  simp only [S33 hR, S32 hR, G34]

theorem S35 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 35 x y z ↔ G35 m A x z := by
  refine (bit_not (row_eq n m s 35 (.not 10) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, G35]

theorem S36 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 36 x y z ↔ G36 m A y z := by
  refine (bit_not (row_eq n m s 36 (.not 16) rfl rfl (by decide))).trans ?_
  simp only [S16 hR, G36]

theorem S37 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 37 x y z ↔ G37 m A x y := by
  refine (bit_and (row_eq n m s 37 (.and 29 32) rfl rfl (by decide))).trans ?_
  simp only [S29 hR, S32 hR, G37]

theorem S38 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 38 x y z ↔ G38 m A x y z := by
  refine (bit_and (row_eq n m s 38 (.and 37 35) rfl rfl (by decide))).trans ?_
  simp only [S37 hR, S35 hR, G38]

theorem S39 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 39 x y z ↔ G39 m A x y z := by
  refine (bit_and (row_eq n m s 39 (.and 38 36) rfl rfl (by decide))).trans ?_
  simp only [S38 hR, S36 hR, G39]

theorem S40 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 40 x y z ↔ G40 m A x y := by
  refine (bit_less (row_eq n m s 40 (.lt 2 1) rfl rfl (by decide))).trans ?_
  rfl

theorem S41 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 41 x y z ↔ G41 m A x y := by
  refine (bit_and (row_eq n m s 41 (.and 40 1) rfl rfl (by decide))).trans ?_
  simp only [S40 hR, S1 hR, G41]

theorem S42 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 42 x y z ↔ G42 m A x := by
  refine (bit_ex2 (row_eq n m s 42 (.ex 2 41) rfl rfl (by decide))).trans ?_
  simp only [S41 hR, G42]

theorem S43 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 43 x y z ↔ G43 m A x := by
  refine (bit_not (row_eq n m s 43 (.not 42) rfl rfl (by decide))).trans ?_
  simp only [S42 hR, G43]

theorem S44 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 44 x y z ↔ G44 m A x y := by
  refine (bit_and (row_eq n m s 44 (.and 4 43) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, S43 hR, G44]

theorem S45 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 45 x y z ↔ G45 m A y := by
  refine (bit_ex1 (row_eq n m s 45 (.ex 1 44) rfl rfl (by decide))).trans ?_
  simp only [S44 hR, G45, G44, G4, exists_eq_left, exists_eq_left']

theorem S46 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 46 x y z ↔ G46 m A x y := by
  refine (bit_and (row_eq n m s 46 (.and 40 45) rfl rfl (by decide))).trans ?_
  simp only [S40 hR, S45 hR, G46]

theorem S47 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 47 x y z ↔ G47 m A x := by
  refine (bit_ex2 (row_eq n m s 47 (.ex 2 46) rfl rfl (by decide))).trans ?_
  simp only [S46 hR, G47]

theorem S48 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 48 x y z ↔ G48 m A x := by
  refine (bit_and (row_eq n m s 48 (.and 43 47) rfl rfl (by decide))).trans ?_
  simp only [S43 hR, S47 hR, G48]

theorem S49 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 49 x y z ↔ G49 m A x y := by
  refine (bit_and (row_eq n m s 49 (.and 4 48) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, S48 hR, G49]

theorem S50 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 50 x y z ↔ G50 m A y := by
  refine (bit_ex1 (row_eq n m s 50 (.ex 1 49) rfl rfl (by decide))).trans ?_
  simp only [S49 hR, G50, G49, G4, exists_eq_left, exists_eq_left']

theorem S51 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 51 x y z ↔ G51 m A x y := by
  refine (bit_and (row_eq n m s 51 (.and 40 50) rfl rfl (by decide))).trans ?_
  simp only [S40 hR, S50 hR, G51]

theorem S52 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 52 x y z ↔ G52 m A x := by
  refine (bit_ex2 (row_eq n m s 52 (.ex 2 51) rfl rfl (by decide))).trans ?_
  simp only [S51 hR, G52]

theorem S53 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 53 x y z ↔ G53 m A x := by
  refine (bit_and (row_eq n m s 53 (.and 43 52) rfl rfl (by decide))).trans ?_
  simp only [S43 hR, S52 hR, G53]

theorem S54 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 54 x y z ↔ G54 m A x y := by
  refine (bit_and (row_eq n m s 54 (.and 4 53) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, S53 hR, G54]

theorem S55 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 55 x y z ↔ G55 m A y := by
  refine (bit_ex1 (row_eq n m s 55 (.ex 1 54) rfl rfl (by decide))).trans ?_
  simp only [S54 hR, G55, G54, G4, exists_eq_left, exists_eq_left']

theorem S56 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 56 x y z ↔ G56 m A x y := by
  refine (bit_and (row_eq n m s 56 (.and 40 55) rfl rfl (by decide))).trans ?_
  simp only [S40 hR, S55 hR, G56]

theorem S57 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 57 x y z ↔ G57 m A x := by
  refine (bit_ex2 (row_eq n m s 57 (.ex 2 56) rfl rfl (by decide))).trans ?_
  simp only [S56 hR, G57]

theorem S58 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 58 x y z ↔ G58 m A x := by
  refine (bit_and (row_eq n m s 58 (.and 43 57) rfl rfl (by decide))).trans ?_
  simp only [S43 hR, S57 hR, G58]

theorem S59 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 59 x y z ↔ G59 m A x y := by
  refine (bit_or (row_eq n m s 59 (.or 27 34) rfl rfl (by decide))).trans ?_
  simp only [S27 hR, S34 hR, G59]

theorem S60 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 60 x y z ↔ G60 m A x y z := by
  refine (bit_or (row_eq n m s 60 (.or 59 39) rfl rfl (by decide))).trans ?_
  simp only [S59 hR, S39 hR, G60]

theorem S61 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 61 x y z ↔ G61 m A x y z := by
  refine (bit_or (row_eq n m s 61 (.or 60 58) rfl rfl (by decide))).trans ?_
  simp only [S60 hR, S58 hR, G61]

theorem S62 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 62 x y z ↔ G62 m A x y z := by
  refine (bit_not (row_eq n m s 62 (.not 61) rfl rfl (by decide))).trans ?_
  simp only [S61 hR, G62]

end
section
variable {n : ℕ}

def Ab.next (m : ℕ) (A : Ab n) : Ab n := ⟨G14 m A, G21 m A, G26 m A⟩

theorem rep_next {m : ℕ} {s : List ℕ} {A : Ab n} (hR : Rep s A) :
    Rep (UniformTemplate.round n 3 m template s) (A.next m) :=
  ⟨fun _ _ _ => S14 hR, fun _ _ _ => S21 hR, fun _ _ _ => S26 hR⟩

theorem next_R (m : ℕ) (A : Ab n) (x y : Fin n) :
    (A.next m).R x y ↔ x = y ∨ ∃ v, A.R x v ∧ ¬ adj m v y = true := Iff.rfl

theorem next_O (m : ℕ) (A : Ab n) (x y : Fin n) :
    (A.next m).O x y ↔ ∃ v, A.E x v ∧ (adj m v y = true ∧ A.R v y) := Iff.rfl

theorem next_E (m : ℕ) (A : Ab n) (x y : Fin n) :
    (A.next m).E x y ↔ x = y ∨ ∃ v, A.O x v ∧ (adj m v y = true ∧ A.R v y) := Iff.rfl

def A0 : Ab n := ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

theorem clearRel (i : ℕ) : getRel (template.map fun _ => 0) i = 0 := by
  simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases template[i - 1]? <;> rfl

theorem rep_init : Rep (template.map fun _ => 0) (A0 : Ab n) := by
  constructor <;> intro x y z <;> simp only [Holds, clearRel, Nat.zero_testBit] <;> simp [A0]

def stF (m : ℕ) : Ab n → ℕ → Ab n
  | A, 0 => A
  | A, k + 1 => stF m (A.next m) k

theorem stF_succ (m : ℕ) : ∀ (k : ℕ) (A : Ab n), stF m A (k + 1) = (stF m A k).next m := by
  intro k
  induction k with
  | zero => intro A; rfl
  | succ k ih => intro A; exact ih (A.next m)

def st (m k : ℕ) : Ab n := stF m A0 k

theorem st_succ (m k : ℕ) : (st m (k + 1) : Ab n) = (st m k).next m := stF_succ m k A0

theorem good_iter (m k : ℕ) : ∀ (s : List ℕ) (A : Ab n), Rep s A →
    Rep (iter n 3 m template k s) (stF m A k) := by
  induction k with
  | zero => intro s A h; exact h
  | succ k ih => intro s A h; exact ih _ _ (rep_next h)

theorem iter_succ' (m k : ℕ) (s : List ℕ) :
    iter n 3 m template (k + 1) s =
      UniformTemplate.round n 3 m template (iter n 3 m template k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (UniformTemplate.round n 3 m template s)

def Ab.le (A B : Ab n) : Prop :=
  ∀ x y, (A.R x y → B.R x y) ∧ (A.O x y → B.O x y) ∧ (A.E x y → B.E x y)

theorem next_mono (m : ℕ) {A B : Ab n} (h : A.le B) : (A.next m).le (B.next m) := by
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · rintro (h1 | ⟨v, h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨v, (h x v).1 h1, h2⟩
  · rintro ⟨v, h1, h2, h3⟩
    exact ⟨v, (h x v).2.2 h1, h2, (h v y).1 h3⟩
  · rintro (h1 | ⟨v, h1, h2, h3⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨v, (h x v).2.1 h1, h2, (h v y).1 h3⟩

theorem st_mono (m : ℕ) : ∀ k, (st m k : Ab n).le (st m (k + 1)) := by
  intro k
  induction k with
  | zero => intro x y; simp [st, stF, A0]
  | succ k ih =>
    have := next_mono m ih
    rw [← st_succ m k, ← st_succ m (k + 1)] at this
    exact this

theorem Ab.ext' {A B : Ab n} (hR : ∀ x y, A.R x y ↔ B.R x y) (hO : ∀ x y, A.O x y ↔ B.O x y)
    (hE : ∀ x y, A.E x y ↔ B.E x y) : A = B := by
  cases A; cases B
  simp only [Ab.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext x y <;> apply propext
  · exact hR x y
  · exact hO x y
  · exact hE x y

open Classical in
noncomputable def fR (A : Ab n) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => A.R p.1 p.2
open Classical in
noncomputable def fO (A : Ab n) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => A.O p.1 p.2
open Classical in
noncomputable def fE (A : Ab n) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => A.E p.1 p.2

noncomputable def cnt (A : Ab n) : ℕ := (fR A).card + (fO A).card + (fE A).card

theorem cnt_le (A : Ab n) : cnt A ≤ 3 * (n * n) := by
  have h1 : (fR A).card ≤ n * n := by
    have := Finset.card_le_univ (fR A); simpa using this
  have h2 : (fO A).card ≤ n * n := by
    have := Finset.card_le_univ (fO A); simpa using this
  have h3 : (fE A).card ≤ n * n := by
    have := Finset.card_le_univ (fE A); simpa using this
  unfold cnt; omega

theorem cnt_lt {A B : Ab n} (h : A.le B) (hne : A ≠ B) : cnt A < cnt B := by
  have s1 : fR A ⊆ fR B := by
    intro p hp; simp only [fR, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (h p.1 p.2).1 hp
  have s2 : fO A ⊆ fO B := by
    intro p hp; simp only [fO, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (h p.1 p.2).2.1 hp
  have s3 : fE A ⊆ fE B := by
    intro p hp; simp only [fE, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (h p.1 p.2).2.2 hp
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have c3 := Finset.card_le_card s3
  by_contra hlt
  unfold cnt at hlt
  have e1 := Finset.eq_of_subset_of_card_le s1 (by omega)
  have e2 := Finset.eq_of_subset_of_card_le s2 (by omega)
  have e3 := Finset.eq_of_subset_of_card_le s3 (by omega)
  apply hne
  apply Ab.ext'
  · intro x y
    have := congrArg (fun S => (x, y) ∈ S) e1
    simpa [fR] using this
  · intro x y
    have := congrArg (fun S => (x, y) ∈ S) e2
    simpa [fO] using this
  · intro x y
    have := congrArg (fun S => (x, y) ∈ S) e3
    simpa [fE] using this

theorem st_forever (m j : ℕ) (h : (st m j : Ab n) = st m (j + 1)) :
    ∀ i, (st m (j + i) : Ab n) = st m j := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show j + (i + 1) = j + i + 1 by omega, st_succ, ih, ← st_succ, ← h]

theorem stab_exists (m : ℕ) : ∀ k, (∃ j, j < k ∧ (st m j : Ab n) = st m (j + 1)) ∨
    k ≤ cnt (st m k : Ab n) := by
  intro k
  induction k with
  | zero => right; omega
  | succ k ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · left; exact ⟨j, by omega, h⟩
    · by_cases ha : (st m k : Ab n) = st m (k + 1)
      · left; exact ⟨k, by omega, ha⟩
      · right; have := cnt_lt (st_mono m k) ha; omega

theorem fixpoint (m K : ℕ) (hK : 3 * (n * n) ≤ K) : (st m K : Ab n).next m = st m K := by
  obtain ⟨j, hj, ha⟩ : ∃ j, j < 3 * (n * n) + 1 ∧ (st m j : Ab n) = st m (j + 1) := by
    rcases stab_exists (n := n) m (3 * (n * n) + 1) with h | h
    · exact h
    · have := cnt_le (st m (3 * (n * n) + 1) : Ab n); omega
  have e1 := st_forever m j ha (K - j)
  have e2 := st_forever m j ha (K + 1 - j)
  rw [show j + (K - j) = K by omega] at e1
  rw [show j + (K + 1 - j) = K + 1 by omega] at e2
  rw [← st_succ, e1, e2]

end
theorem tri (a b d : ℕ) (ha : a < 3) (hb : b < 3) (hd : d < 3) (h1 : a ≠ d) (h2 : b ≠ d)
    (h3 : a ≠ b) : (a = (d + 1) % 3 ↔ ¬ b = (d + 1) % 3) := by
  constructor <;> intro h <;> omega

theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_self (m u : ℕ) : adj m u u = false := by
  simp [adj]

section
variable {n m K : ℕ}

theorem st_zero_R (u v : Fin n) : ¬ (st m 0 : Ab n).R u v := fun h => h
theorem st_zero_O (u v : Fin n) : ¬ (st m 0 : Ab n).O u v := fun h => h
theorem st_zero_E (u v : Fin n) : ¬ (st m 0 : Ab n).E u v := fun h => h

theorem fix_R (hF : (st m K : Ab n).next m = st m K) (x y : Fin n) :
    (st m K).R x y ↔ x = y ∨ ∃ v, (st m K).R x v ∧ ¬ adj m v y = true := by
  have := next_R m (st m K) x y
  rw [hF] at this
  exact this

theorem fix_O (hF : (st m K : Ab n).next m = st m K) (x y : Fin n) :
    (st m K).O x y ↔ ∃ v, (st m K).E x v ∧ (adj m v y = true ∧ (st m K).R v y) := by
  have := next_O m (st m K) x y
  rw [hF] at this
  exact this

theorem fix_E (hF : (st m K : Ab n).next m = st m K) (x y : Fin n) :
    (st m K).E x y ↔ x = y ∨ ∃ v, (st m K).O x v ∧ (adj m v y = true ∧ (st m K).R v y) := by
  have := next_E m (st m K) x y
  rw [hF] at this
  exact this

theorem R_refl (hF : (st m K : Ab n).next m = st m K) (x : Fin n) : (st m K).R x x :=
  (fix_R hF x x).2 (Or.inl rfl)

theorem R_close (hF : (st m K : Ab n).next m = st m K) {x v y : Fin n} (h1 : (st m K).R x v)
    (h2 : ¬ adj m v y = true) : (st m K).R x y :=
  (fix_R hF x y).2 (Or.inr ⟨v, h1, h2⟩)

theorem R_nadj (hF : (st m K : Ab n).next m = st m K) {x y : Fin n} (h : ¬ adj m x y = true) :
    (st m K).R x y :=
  R_close hF (R_refl hF x) h

theorem adj_of_nR (hF : (st m K : Ab n).next m = st m K) {x y : Fin n} (h : ¬ (st m K).R x y) :
    adj m x y = true := by
  by_contra h'
  exact h (R_nadj hF h')

theorem R_trans_aux (hF : (st m K : Ab n).next m = st m K) (a : Fin n) :
    ∀ k (b c : Fin n), (st m k).R b c → (st m K).R a b → (st m K).R a c := by
  intro k
  induction k with
  | zero => intro b c h; exact absurd h (st_zero_R b c)
  | succ k ih =>
    intro b c h hab
    rw [st_succ, next_R] at h
    rcases h with rfl | ⟨v, h1, h2⟩
    · exact hab
    · exact R_close hF (ih b v h1 hab) h2

theorem R_trans (hF : (st m K : Ab n).next m = st m K) {a b c : Fin n} (h1 : (st m K).R a b)
    (h2 : (st m K).R b c) : (st m K).R a c :=
  R_trans_aux hF a K b c h2 h1

theorem R_symm_aux (hF : (st m K : Ab n).next m = st m K) :
    ∀ k (a b : Fin n), (st m k).R a b → (st m K).R b a := by
  intro k
  induction k with
  | zero => intro a b h; exact absurd h (st_zero_R a b)
  | succ k ih =>
    intro a b h
    rw [st_succ, next_R] at h
    rcases h with rfl | ⟨v, h1, h2⟩
    · exact R_refl hF a
    · have h3 : ¬ adj m b v = true := by rwa [adj_symm]
      exact R_trans hF (R_nadj hF h3) (ih a v h1)

theorem R_symm (hF : (st m K : Ab n).next m = st m K) {a b : Fin n} (h : (st m K).R a b) :
    (st m K).R b a :=
  R_symm_aux hF K a b h

variable {s : ℕ → Bool}
  (hs : ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true)
include hs

theorem s_eq_of_nadj (u v : Fin n) (h : ¬ adj m u v = true) : s u = s v := by
  cases hu : s u <;> cases hv : s v
  · rfl
  · exfalso; apply h; rw [adj_symm]; exact hs v u v.isLt u.isLt hv hu
  · exfalso; exact h (hs u v u.isLt v.isLt hu hv)
  · rfl

theorem adj_of_s_ne (u v : Fin n) (h : s u ≠ s v) : adj m u v = true := by
  by_contra h'
  exact h (s_eq_of_nadj hs u v h')

theorem R_s : ∀ k (u v : Fin n), (st m k).R u v → s u = s v := by
  intro k
  induction k with
  | zero => intro u v h; exact absurd h (st_zero_R u v)
  | succ k ih =>
    intro u v h
    rw [st_succ, next_R] at h
    rcases h with rfl | ⟨w, h1, h2⟩
    · rfl
    · exact (ih u w h1).trans (s_eq_of_nadj hs w v h2)

theorem OE_s (c : ℕ → ℕ) (hc3 : ∀ u, c u < 3)
    (hc : ∀ u v : Fin n, adj m u v = true → c u ≠ c v) (b : Fin n) : ∀ k (u v : Fin n),
    ((st m k).O u v → s u = s v ∧ (s u ≠ s b → (c u = (c b + 1) % 3 ↔ ¬ c v = (c b + 1) % 3))) ∧
    ((st m k).E u v → s u = s v ∧ (s u ≠ s b → (c u = (c b + 1) % 3 ↔ c v = (c b + 1) % 3))) := by
  intro k
  induction k with
  | zero => intro u v; exact ⟨fun h => absurd h (st_zero_O u v), fun h => absurd h (st_zero_E u v)⟩
  | succ k ih =>
    intro u v
    rw [st_succ, next_O, next_E]
    constructor
    · rintro ⟨w, h1, h2, h3⟩
      obtain ⟨e1, e2⟩ := (ih u w).2 h1
      have e3 := R_s hs k w v h3
      refine ⟨e1.trans e3, fun hne => ?_⟩
      rw [e2 hne]
      have hw : s w ≠ s b := by rwa [← e1]
      have hv : s v ≠ s b := by rwa [← e3]
      exact tri (c w) (c v) (c b) (hc3 _) (hc3 _) (hc3 _) (hc w b (adj_of_s_ne hs w b hw))
        (hc v b (adj_of_s_ne hs v b hv)) (hc w v h2)
    · rintro (rfl | ⟨w, h1, h2, h3⟩)
      · exact ⟨rfl, fun _ => Iff.rfl⟩
      · obtain ⟨e1, e2⟩ := (ih u w).1 h1
        have e3 := R_s hs k w v h3
        refine ⟨e1.trans e3, fun hne => ?_⟩
        rw [e2 hne]
        have hw : s w ≠ s b := by rwa [← e1]
        have hv : s v ≠ s b := by rwa [← e3]
        have := tri (c w) (c v) (c b) (hc3 _) (hc3 _) (hc3 _) (hc w b (adj_of_s_ne hs w b hw))
          (hc v b (adj_of_s_ne hs v b hv)) (hc w v h2)
        constructor
        · intro h; by_contra h'; exact h (this.2 h')
        · intro h hw; exact this.1 hw h
end
theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  exact Or.inl hi

theorem getD_lt (B : ℕ) (hB : 0 < B) (l : List ℕ) (hl : ∀ x ∈ l, x < B) (j : ℕ) :
    l.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[j]? with
  | none => exact hB
  | some x => exact hl x (List.mem_of_getElem? h)

theorem eval_lt (n m : ℕ) (prv cur : List ℕ) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ 3))
    (hc : ∀ x ∈ cur, x < 2 ^ (n ^ 3)) (r : Rule) : evalRule n 3 m prv cur r < 2 ^ (n ^ 3) := by
  have hB : 0 < 2 ^ (n ^ 3) := by positivity
  cases r with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getD_lt _ hB cur hc _)
  | or i k => exact Nat.or_lt_two_pow (getD_lt _ hB cur hc _) (getD_lt _ hB cur hc _)
  | ex a i => exact maskOf_lt _ _
  | not i => exact Nat.xor_lt_two_pow (by omega) (getD_lt _ hB cur hc _)
  | prev i => exact getD_lt _ hB prv hp _

theorem round_lt (n m : ℕ) (prv : List ℕ) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ 3)) (rl : List Rule) :
    ∀ x ∈ UniformTemplate.round n 3 m rl prv, x < 2 ^ (n ^ 3) := by
  unfold UniformTemplate.round
  suffices h : ∀ (rl : List Rule) (acc : List ℕ), (∀ x ∈ acc, x < 2 ^ (n ^ 3)) →
      ∀ x ∈ rl.foldl (fun cur rl => cur ++ [evalRule n 3 m prv cur rl]) acc, x < 2 ^ (n ^ 3) from
    h rl [] (by simp)
  intro rl
  induction rl with
  | nil => intro acc h; exact h
  | cons r rs ih =>
    intro acc h
    apply ih
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · rw [List.mem_singleton.1 hx]; exact eval_lt n m prv acc hp h r

theorem iter_lt (n m : ℕ) (rl : List Rule) : ∀ k (s : List ℕ), (∀ x ∈ s, x < 2 ^ (n ^ 3)) →
    ∀ x ∈ iter n 3 m rl k s, x < 2 ^ (n ^ 3) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih => intro s h; exact ih _ (round_lt n m s h rl)

theorem full_iff (N x : ℕ) (hx : x < 2 ^ N) :
    x = 2 ^ N - 1 ↔ ∀ t, t < N → x.testBit t = true := by
  constructor
  · intro h t ht; rw [h, Nat.testBit_two_pow_sub_one]; simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp only [ht, decide_false]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem unpack {n t : ℕ} (ht : t < n ^ 3) : ∃ x y z : Fin n, pack x y z = t := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  have hz : t / n / n < n := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  refine ⟨⟨t % n, Nat.mod_lt _ hn⟩, ⟨t / n % n, Nat.mod_lt _ hn⟩, ⟨t / n / n, hz⟩, ?_⟩
  unfold pack
  simp only
  have e1 := Nat.mod_add_div t n
  have e2 := Nat.mod_add_div (t / n) n
  rw [e2]; exact e1

theorem answer_iff (n m : ℕ) (hn : 1 ≤ n) :
    answer n 3 m template = true ↔ ∀ x y z : Fin n, G62 m (st m (62 * n ^ 3 - 1)) x y z := by
  have len : template.length = 62 := rfl
  have pos : 1 ≤ 62 * n ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    omega
  have hk : 62 * n ^ 3 = (62 * n ^ 3 - 1) + 1 := by omega
  generalize hK : 62 * n ^ 3 - 1 = k at hk
  unfold answer
  simp only [len]
  rw [hk, iter_succ']
  have hR : Rep (iter n 3 m template k (template.map fun _ => 0)) (st m k : Ab n) :=
    good_iter m k _ A0 rep_init
  have h0 : ∀ x ∈ (template.map fun _ => 0), x < 2 ^ (n ^ 3) := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    positivity
  have hlt := round_lt n m _ (iter_lt n m template k _ h0) template
  have hb : getRel (UniformTemplate.round n 3 m template
      (iter n 3 m template k (template.map fun _ => 0))) 62 < 2 ^ (n ^ 3) :=
    getD_lt _ (by positivity) _ hlt _
  rw [beq_iff_eq, full_iff _ _ hb]
  constructor
  · intro h x y z
    exact (S62 hR).1 (h _ (pack_lt x y z))
  · intro h t ht
    obtain ⟨x, y, z, rfl⟩ := unpack ht
    exact (S62 hR).2 (h x y z)
theorem k4 {a b c d : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (h1 : a ≠ b)
    (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : False := by
  omega

section
variable {n m K : ℕ}

theorem noOdd (hF : (st m K : Ab n).next m = st m K) {s : ℕ → Bool}
    (hs : ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true)
    (hu0 : ∃ u : ℕ, u < n ∧ s u = true) (hv0 : ∃ v : ℕ, v < n ∧ s v = false)
    (c : ℕ → ℕ) (hc3 : ∀ u, c u < 3) (hc : ∀ u v : Fin n, adj m u v = true → c u ≠ c v)
    (x : Fin n) : ¬ (st m K).O x x := by
  intro hO
  obtain ⟨b, hb⟩ : ∃ b : Fin n, s x ≠ s b := by
    cases hsx : s x
    · obtain ⟨u, hu, h⟩ := hu0; exact ⟨⟨u, hu⟩, by simp [h]⟩
    · obtain ⟨v, hv, h⟩ := hv0; exact ⟨⟨v, hv⟩, by simp [h]⟩
  exact iff_not_self (((OE_s hs c hc3 hc b K x x).1 hO).2 hb)

theorem accept_of_col (hF : (st m K : Ab n).next m = st m K) {s : ℕ → Bool}
    (hs : ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true)
    (hu0 : ∃ u : ℕ, u < n ∧ s u = true) (hv0 : ∃ v : ℕ, v < n ∧ s v = false)
    (c : ℕ → ℕ) (hc3 : ∀ u, c u < 3) (hc : ∀ u v : Fin n, adj m u v = true → c u ≠ c v) :
    ∀ x y z : Fin n, G62 m (st m K) x y z := by
  intro x y z hbad
  have adjR : ∀ {p q : Fin n}, ¬ (st m K).R p q → c p ≠ c q := fun h => hc _ _ (adj_of_nR hF h)
  have lead_ne : ∀ {p q : Fin n}, ¬ (∃ r, r < p ∧ (st m K).R p r) → q < p → c p ≠ c q :=
    fun hL hq => adjR (fun h => hL ⟨_, hq, h⟩)
  rcases hbad with ((⟨rfl, hO⟩ | ⟨⟨⟨x1, hx1, hxx1⟩, ⟨y1, hy1, hyy1⟩⟩, hnxy⟩) |
      ⟨⟨⟨⟨x1, hx1, hxx1⟩, hnxy⟩, hnxz⟩, hnzy⟩) | ⟨hLx, v, hvx, hLv, w, hwv, hLw, u, huw, hLu⟩
  · exact noOdd hF hs hu0 hv0 c hc3 hc _ hO
  · exact k4 (hc3 x) (hc3 x1) (hc3 y) (hc3 y1) (hc x x1 hx1) (adjR hnxy)
      (adjR (fun h => hnxy (R_trans hF h (R_symm hF hyy1))))
      (adjR (fun h => hnxy (R_trans hF hxx1 h)))
      (adjR (fun h => hnxy (R_trans hF hxx1 (R_trans hF h (R_symm hF hyy1)))))
      (hc y y1 hy1)
  · exact k4 (hc3 x) (hc3 x1) (hc3 y) (hc3 z) (hc x x1 hx1) (adjR hnxy) (adjR hnxz)
      (adjR (fun h => hnxy (R_trans hF hxx1 h)))
      (adjR (fun h => hnxz (R_trans hF hxx1 h)))
      (Ne.symm (adjR hnzy))
  · exact k4 (hc3 x) (hc3 v) (hc3 w) (hc3 u) (lead_ne hLx hvx) (lead_ne hLx (lt_trans hwv hvx))
      (lead_ne hLx (lt_trans huw (lt_trans hwv hvx))) (lead_ne hLv hwv)
      (lead_ne hLv (lt_trans huw hwv)) (lead_ne hLw huw)

end
theorem encode (f : ℕ → ℕ) (hf : ∀ i, f i < 3) (k : ℕ) :
    ∃ code, code < 3 ^ k ∧ ∀ i < k, dig 3 code (i + 1) = f i := by
  induction k generalizing f with
  | zero => exact ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨c, hc, hd⟩ := ih (fun i => f (i + 1)) (fun i => hf _)
    have h0 := hf 0
    refine ⟨f 0 + 3 * c, by rw [pow_succ]; omega, fun i hi => ?_⟩
    cases i with
    | zero =>
      show (f 0 + 3 * c) / 3 ^ 0 % 3 = f 0
      rw [pow_zero, Nat.div_one]; omega
    | succ i =>
      show (f 0 + 3 * c) / 3 ^ (i + 1) % 3 = f (i + 1)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, (by omega : (f 0 + 3 * c) / 3 = c)]
      exact hd i (by omega)

theorem threeCol_of (n m : ℕ) (col : Fin n → ℕ) (h3 : ∀ u, col u < 3)
    (pr : ∀ u v : Fin n, adj m u v = true → col u ≠ col v) : threeCol n m = true := by
  obtain ⟨code, hcode, hdig⟩ := encode (fun i => if h : i < n then col ⟨i, h⟩ else 0)
    (fun i => by by_cases h : i < n <;> simp [h, h3]) n
  simp only [threeCol, List.any_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨code, hcode, fun u hu v hv => ?_⟩
  have du := hdig u hu
  have dv := hdig v hv
  simp only [hu, hv, dite_true] at du dv
  rw [du, dv]
  by_cases h : adj m u v = true
  · have := pr ⟨u, hu⟩ ⟨v, hv⟩ h
    simp [h, this]
  · simp [h]

section
variable {n m K : ℕ}

theorem col_of_accept (hF : (st m K : Ab n).next m = st m K)
    (hacc : ∀ x y z : Fin n, G62 m (st m K) x y z) : threeCol n m = true := by
  classical
  have noOdd : ∀ x, ¬ (st m K).O x x :=
    fun x h => hacc x x x (Or.inl (Or.inl (Or.inl ⟨rfl, h⟩)))
  have no2 : ∀ x y, G29 m (st m K) x → G29 m (st m K) y → ¬ ¬ (st m K).R x y :=
    fun x y hx hy hn => hacc x y x (Or.inl (Or.inl (Or.inr ⟨⟨hx, hy⟩, hn⟩)))
  have no3 : ∀ x y z, G29 m (st m K) x → ¬ (st m K).R x y → ¬ (st m K).R x z →
      ¬ (st m K).R z y → False :=
    fun x y z h1 h2 h3 h4 => hacc x y z (Or.inl (Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩))
  have noC3 : ∀ x, ¬ G58 m (st m K) x := fun x h => hacc x x x (Or.inr h)
  by_cases hD : ∃ e : Fin n, G29 m (st m K) e
  · obtain ⟨e, he⟩ := hD
    let H : SimpleGraph (Fin n) :=
      { Adj := fun u v => adj m u v = true ∧ (st m K).R u v
        symm := ⟨fun u v h => ⟨by rw [adj_symm]; exact h.1, R_symm hF h.2⟩⟩
        loopless := ⟨fun u h => by simp [adj_self] at h⟩ }
    have walk : ∀ (a b : Fin n) (p : H.Walk a b),
        (Odd p.length → (st m K).O b a) ∧ (Even p.length → (st m K).E b a) := by
      intro a b p
      induction p with
      | nil => exact ⟨fun h => by simp at h, fun _ => (fix_E hF _ _).2 (Or.inl rfl)⟩
      | @cons a c b h q ih =>
        simp only [SimpleGraph.Walk.length_cons]
        have h' : adj m a c = true ∧ (st m K).R a c := h
        have hca : adj m c a = true := by rw [adj_symm]; exact h'.1
        have hRca : (st m K).R c a := R_symm hF h'.2
        constructor
        · intro ho
          have he : Even q.length := by
            rcases Nat.even_or_odd q.length with e | e
            · exact e
            · exact absurd ho (Nat.not_odd_iff_even.mpr (Odd.add_one e))
          exact (fix_O hF _ _).2 ⟨c, ih.2 he, hca, hRca⟩
        · intro he
          have ho : Odd q.length := by
            rcases Nat.even_or_odd q.length with e | e
            · exact absurd he (Nat.not_even_iff_odd.mpr (Even.add_one e))
            · exact e
          exact (fix_E hF _ _).2 (Or.inr ⟨c, ih.1 ho, hca, hRca⟩)
    have hb : H.IsBipartite := by
      rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
      intro v p
      by_contra hne
      exact noOdd v ((walk v v p).1 (Nat.not_even_iff_odd.mp hne))
    obtain ⟨C⟩ := hb
    apply threeCol_of n m (fun u => if (st m K).R u e then (C u).val else 2)
    · intro u
      have := (C u).isLt
      split <;> omega
    · intro u v huv heq
      by_cases hu : (st m K).R u e <;> by_cases hv : (st m K).R v e <;>
        simp only [hu, hv, if_true, if_false] at heq
      · have hne : C u ≠ C v :=
          C.valid (show H.Adj u v from ⟨huv, R_trans hF hu (R_symm hF hv)⟩)
        exact hne (Fin.ext heq)
      · have := (C u).isLt; omega
      · have := (C v).isLt; omega
      · by_cases hRuv : (st m K).R u v
        · exact no2 e u he ⟨v, huv, hRuv⟩ (fun h => hu (R_symm hF h))
        · exact no3 e u v he (fun h => hu (R_symm hF h)) (fun h => hv (R_symm hF h))
            (fun h => hRuv (R_symm hF h))
  · have nD : ∀ e, ¬ G29 m (st m K) e := fun e h => hD ⟨e, h⟩
    have exl : ∀ u : Fin n, ∃ l, (st m K).R u l ∧ G43 m (st m K) l := by
      intro u
      suffices h : ∀ k : ℕ, ∀ v : Fin n, v.val = k → (st m K).R u v →
          ∃ l, (st m K).R u l ∧ G43 m (st m K) l from h u.val u rfl (R_refl hF u)
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro v hv huv
        by_cases hL : G43 m (st m K) v
        · exact ⟨v, huv, hL⟩
        · obtain ⟨q, hq, hvq⟩ : ∃ q, q < v ∧ (st m K).R v q := by
            by_contra h; exact hL h
          exact ih q.val (by rw [← hv]; exact hq) q rfl (R_trans hF huv hvq)
    let lead : Fin n → Fin n := fun u => Classical.choose (exl u)
    have hlead : ∀ u, (st m K).R u (lead u) ∧ G43 m (st m K) (lead u) :=
      fun u => Classical.choose_spec (exl u)
    let colL : Fin n → ℕ := fun l =>
      if G53 m (st m K) l then 2 else if G48 m (st m K) l then 1 else 0
    have rank : ∀ a b : Fin n, a < b → G43 m (st m K) a → G43 m (st m K) b → colL a ≠ colL b := by
      intro a b hab ha hb
      have c1b : G48 m (st m K) b := ⟨hb, a, hab, ha⟩
      by_cases h2a : G53 m (st m K) a
      · exact absurd ⟨hb, a, hab, h2a⟩ (noC3 b)
      · by_cases h1a : G48 m (st m K) a
        · have c2b : G53 m (st m K) b := ⟨hb, a, hab, h1a⟩
          simp only [colL, h2a, h1a, c2b, if_true, if_false]
          omega
        · simp only [colL, h2a, h1a, c1b, if_true, if_false]
          split <;> omega
    apply threeCol_of n m (fun u => colL (lead u))
    · intro u
      simp only [colL]
      split_ifs <;> omega
    · intro u v huv heq
      by_cases hR : (st m K).R u v
      · exact nD u ⟨v, huv, hR⟩
      · have hne : lead u ≠ lead v := by
          intro h
          apply hR
          have e : (st m K).R v (lead u) := by rw [h]; exact (hlead v).1
          exact R_trans hF (hlead u).1 (R_symm hF e)
        rcases lt_or_gt_of_ne hne with h | h
        · exact rank _ _ h (hlead u).2 (hlead v).2 heq
        · exact rank _ _ h (hlead v).2 (hlead u).2 heq.symm

end
theorem main (n m : ℕ) (hn : 1 ≤ n)
    (hsep : ∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧
      ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true) :
    answer n 3 m template = threeCol n m := by
  obtain ⟨s, hu0, hv0, hs⟩ := hsep
  have hK : 3 * (n * n) ≤ 62 * n ^ 3 - 1 := by
    have : n * n ≤ n ^ 3 := by
      rw [show n ^ 3 = n * n * n by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hF := fixpoint (n := n) m _ hK
  apply Bool.eq_iff_iff.mpr
  rw [answer_iff n m hn]
  constructor
  · exact col_of_accept hF
  · intro h3
    simp only [threeCol, List.any_eq_true, List.all_eq_true, List.mem_range] at h3
    obtain ⟨code, -, hcode⟩ := h3
    apply accept_of_col hF hs hu0 hv0 (fun u => dig 3 code (u + 1))
    · intro u; simp only [dig]; exact Nat.mod_lt _ (by omega)
    · intro u v huv heq
      have := hcode u u.isLt v v.isLt
      simp [huv, heq] at this

end PEqualNP.Outside.L_lib_24618

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_24618 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 128 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧
        ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → PEqualNP.UniformTemplate.adj m u v = true) →
      PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m
  ) :=
  ⟨PEqualNP.Outside.L_lib_24618.template, by decide, by decide,
    fun n m hn h => PEqualNP.Outside.L_lib_24618.main n m hn h⟩

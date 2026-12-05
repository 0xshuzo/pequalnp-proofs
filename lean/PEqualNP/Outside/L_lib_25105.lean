import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25105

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
  [.prev 26, .eq 1 2, .and 1 2, .ex 1 3, .eq 1 3, .and 1 5, .ex 1 6, .not 1, .E 1 2, .E 1 3, .not 4, .not 7, .eq 2 3, .not 13, .E 2 3, .not 15, .and 14 16, .and 9 10, .and 11 18, .and 12 19, .and 17 20, .ex 3 21, .ex 2 22, .not 23, .and 8 24, .or 1 25]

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

theorem bit_edge13 (h : getRel o i = evalRule n 3 m s o (.E 1 3)) :
    Holds o i x y z ↔ adj m x z = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_edge23 (h : getRel o i = evalRule n 3 m s o (.E 2 3)) :
    Holds o i x y z ↔ adj m y z = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_lt23 (h : getRel o i = evalRule n 3 m s o (.lt 2 3)) :
    Holds o i x y z ↔ y < z := by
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
  D : Fin n → Prop

structure Rep {n : ℕ} (s : List ℕ) (A : Ab n) : Prop where
  D : ∀ x y z : Fin n, Holds s 26 x y z ↔ A.D x

section
variable {n : ℕ}
def G1 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.D x
def G2 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := x = y
def G3 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G1 m A x) ∧ (G2 m A x y)
def G4 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G1 m A y)
def G5 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := x = z
def G6 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G1 m A x) ∧ (G5 m A x z)
def G7 (m : ℕ) (A : Ab n) (z : Fin n) : Prop := (G1 m A z)
def G8 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G1 m A x)
def G9 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := adj m x y = true
def G10 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := adj m x z = true
def G11 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := ¬ (G4 m A y)
def G12 (m : ℕ) (A : Ab n) (z : Fin n) : Prop := ¬ (G7 m A z)
def G13 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := y = z
def G14 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := ¬ (G13 m A y z)
def G15 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := adj m y z = true
def G16 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := ¬ (G15 m A y z)
def G17 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := (G14 m A y z) ∧ (G16 m A y z)
def G18 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G9 m A x y) ∧ (G10 m A x z)
def G19 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G11 m A y) ∧ (G18 m A x y z)
def G20 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G12 m A z) ∧ (G19 m A x y z)
def G21 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G17 m A y z) ∧ (G20 m A x y z)
def G22 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G21 m A x y v)
def G23 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G22 m A x v)
def G24 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G23 m A x)
def G25 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G8 m A x) ∧ (G24 m A x)
def G26 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := (G1 m A x) ∨ (G25 m A x)

end

section
variable {n m : ℕ} {s : List ℕ} {A : Ab n}

theorem S1 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 1 x y z ↔ G1 m A x := by
  exact (bit_prev (row_eq n m s 1 (.prev 26) rfl rfl (by decide))).trans (hR.D x y z)

theorem S2 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 2 x y z ↔ G2 m A x y := by
  refine (bit_eq12 (row_eq n m s 2 (.eq 1 2) rfl rfl (by decide))).trans ?_
  rfl

theorem S3 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 3 x y z ↔ G3 m A x y := by
  refine (bit_and (row_eq n m s 3 (.and 1 2) rfl rfl (by decide))).trans ?_
  simp only [S1 hR, S2 hR, G3]

theorem S4 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 4 x y z ↔ G4 m A y := by
  refine (bit_ex1 (row_eq n m s 4 (.ex 1 3) rfl rfl (by decide))).trans ?_
  simp only [S3 hR, G4, G3, G2, exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right']

theorem S5 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 5 x y z ↔ G5 m A x z := by
  refine (bit_eq13 (row_eq n m s 5 (.eq 1 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S6 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 6 x y z ↔ G6 m A x z := by
  refine (bit_and (row_eq n m s 6 (.and 1 5) rfl rfl (by decide))).trans ?_
  simp only [S1 hR, S5 hR, G6]

theorem S7 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 7 x y z ↔ G7 m A z := by
  refine (bit_ex1 (row_eq n m s 7 (.ex 1 6) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, G7, G6, G5, exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right']

theorem S8 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 8 x y z ↔ G8 m A x := by
  refine (bit_not (row_eq n m s 8 (.not 1) rfl rfl (by decide))).trans ?_
  simp only [S1 hR, G8]

theorem S9 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 9 x y z ↔ G9 m A x y := by
  refine (bit_edge12 (row_eq n m s 9 (.E 1 2) rfl rfl (by decide))).trans ?_
  rfl

theorem S10 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 10 x y z ↔ G10 m A x z := by
  refine (bit_edge13 (row_eq n m s 10 (.E 1 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S11 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 11 x y z ↔ G11 m A y := by
  refine (bit_not (row_eq n m s 11 (.not 4) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, G11]

theorem S12 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 12 x y z ↔ G12 m A z := by
  refine (bit_not (row_eq n m s 12 (.not 7) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, G12]

theorem S13 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 13 x y z ↔ G13 m A y z := by
  refine (bit_eq23 (row_eq n m s 13 (.eq 2 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S14 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 14 x y z ↔ G14 m A y z := by
  refine (bit_not (row_eq n m s 14 (.not 13) rfl rfl (by decide))).trans ?_
  simp only [S13 hR, G14]

theorem S15 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 15 x y z ↔ G15 m A y z := by
  refine (bit_edge23 (row_eq n m s 15 (.E 2 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S16 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 16 x y z ↔ G16 m A y z := by
  refine (bit_not (row_eq n m s 16 (.not 15) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, G16]

theorem S17 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 17 x y z ↔ G17 m A y z := by
  refine (bit_and (row_eq n m s 17 (.and 14 16) rfl rfl (by decide))).trans ?_
  simp only [S14 hR, S16 hR, G17]

theorem S18 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 18 x y z ↔ G18 m A x y z := by
  refine (bit_and (row_eq n m s 18 (.and 9 10) rfl rfl (by decide))).trans ?_
  simp only [S9 hR, S10 hR, G18]

theorem S19 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 19 x y z ↔ G19 m A x y z := by
  refine (bit_and (row_eq n m s 19 (.and 11 18) rfl rfl (by decide))).trans ?_
  simp only [S11 hR, S18 hR, G19]

theorem S20 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 20 x y z ↔ G20 m A x y z := by
  refine (bit_and (row_eq n m s 20 (.and 12 19) rfl rfl (by decide))).trans ?_
  simp only [S12 hR, S19 hR, G20]

theorem S21 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 21 x y z ↔ G21 m A x y z := by
  refine (bit_and (row_eq n m s 21 (.and 17 20) rfl rfl (by decide))).trans ?_
  simp only [S17 hR, S20 hR, G21]

theorem S22 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 22 x y z ↔ G22 m A x y := by
  refine (bit_ex3 (row_eq n m s 22 (.ex 3 21) rfl rfl (by decide))).trans ?_
  simp only [S21 hR, G22]

theorem S23 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 23 x y z ↔ G23 m A x := by
  refine (bit_ex2 (row_eq n m s 23 (.ex 2 22) rfl rfl (by decide))).trans ?_
  simp only [S22 hR, G23]

theorem S24 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 24 x y z ↔ G24 m A x := by
  refine (bit_not (row_eq n m s 24 (.not 23) rfl rfl (by decide))).trans ?_
  simp only [S23 hR, G24]

theorem S25 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 25 x y z ↔ G25 m A x := by
  refine (bit_and (row_eq n m s 25 (.and 8 24) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S24 hR, G25]

theorem S26 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 26 x y z ↔ G26 m A x := by
  refine (bit_or (row_eq n m s 26 (.or 1 25) rfl rfl (by decide))).trans ?_
  simp only [S1 hR, S25 hR, G26]

end
section
variable {n : ℕ}

def Ab.next (m : ℕ) (A : Ab n) : Ab n := ⟨G26 m A⟩

theorem rep_next {m : ℕ} {s : List ℕ} {A : Ab n} (hR : Rep s A) :
    Rep (UniformTemplate.round n 3 m template s) (A.next m) :=
  ⟨fun _ _ _ => S26 hR⟩

def A0 : Ab n := ⟨fun _ => False⟩

theorem clearRel (i : ℕ) : getRel (template.map fun _ => 0) i = 0 := by
  simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases template[i - 1]? <;> rfl

theorem rep_init : Rep (template.map fun _ => 0) (A0 : Ab n) := by
  constructor; intro x y z; simp only [Holds, clearRel, Nat.zero_testBit]; simp [A0]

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

theorem removed_now (m : ℕ) (A : Ab n) (v : Fin n) (h : (A.next m).D v) (hv : ¬ A.D v)
    (u w : Fin n) (huw : u ≠ w) (hu : adj m v u = true) (hw : adj m v w = true)
    (du : ¬ A.D u) (dw : ¬ A.D w) : adj m u w = true := by
  rcases h with h | ⟨_, h⟩
  · exact absurd h hv
  · by_contra hc
    exact h ⟨u, w, ⟨huw, hc⟩, dw, du, hu, hw⟩

theorem all_removed (m k : ℕ) (hT : getRel (iter n 3 m template k (template.map fun _ => 0)) 26 = 2 ^ (n ^ 3) - 1)
    (x : Fin n) : (st m k : Ab n).D x := by
  have hR := good_iter m k _ _ (rep_init (n := n))
  refine (hR.D x x x).1 ?_
  unfold Holds; rw [hT]; simp [Nat.testBit_two_pow_sub_one, pack_lt]

end

open Classical in
theorem main (n m k : ℕ)
    (hT : getRel (iter n 3 m template k (template.map fun _ => 0)) 26 = 2 ^ (n ^ 3) - 1) :
    ∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n →
      u ≠ w → adj m v u = true → adj m v w = true → p v < p u → p v < p w → adj m u w = true := by
  have ex : ∀ x : Fin n, ∃ j, (st m j : Ab n).D x := fun x => ⟨k, all_removed m k hT x⟩
  let r : Fin n → ℕ := fun x => Nat.find (ex x)
  let p : ℕ → ℕ := fun v => if h : v < n then r ⟨v, h⟩ * n + v else 0
  have hp : ∀ v (h : v < n), p v = r ⟨v, h⟩ * n + v := fun v h => by simp [p, h]
  refine ⟨p, ?_, ?_⟩
  · intro u v hu hv huv he
    rw [hp u hu, hp v hv] at he
    apply huv
    have h1 := congrArg (· % n) he
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h1
    exact h1
  · intro v u w hv hu hw huw a1 a2 l1 l2
    rw [hp v hv, hp u hu] at l1
    rw [hp v hv, hp w hw] at l2
    have key : ∀ (a b c d : ℕ), d < n → a * n + c < b * n + d → a ≤ b := by
      intro a b c d hd hlt
      by_contra hab
      have h2 : (b + 1) * n ≤ a * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, one_mul] at h2
      omega
    have ru := key _ _ _ _ hu l1
    have rw' := key _ _ _ _ hw l2
    have hjD : (st m (r ⟨v, hv⟩) : Ab n).D ⟨v, hv⟩ := Nat.find_spec (ex ⟨v, hv⟩)
    have j0 : r ⟨v, hv⟩ ≠ 0 := by
      intro h0; rw [h0] at hjD; exact hjD
    obtain ⟨i, hi⟩ : ∃ i, r ⟨v, hv⟩ = i + 1 := ⟨r ⟨v, hv⟩ - 1, by omega⟩
    rw [hi] at hjD
    have nv : ¬ (st m i : Ab n).D ⟨v, hv⟩ := Nat.find_min (ex ⟨v, hv⟩) (by simp only [r] at hi; omega)
    have nu : ¬ (st m i : Ab n).D ⟨u, hu⟩ := Nat.find_min (ex ⟨u, hu⟩) (by simp only [r] at ru hi; omega)
    have nw : ¬ (st m i : Ab n).D ⟨w, hw⟩ := Nat.find_min (ex ⟨w, hw⟩) (by simp only [r] at rw' hi; omega)
    rw [st_succ] at hjD
    exact removed_now m _ ⟨v, hv⟩ hjD nv ⟨u, hu⟩ ⟨w, hw⟩ (fun e => huw (congrArg Fin.val e)) a1 a2 nu nw
end PEqualNP.Outside.L_lib_25105

theorem PEqualNP.Outside.L_lib_25105 : ∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25]
  PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)) 26 = 2 ^ (n ^ 3) - 1 →
  (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w → PEqualNP.UniformTemplate.adj m u w = true) := by
  intro n m k _ T hT
  exact PEqualNP.Outside.L_lib_25105.main n m k hT

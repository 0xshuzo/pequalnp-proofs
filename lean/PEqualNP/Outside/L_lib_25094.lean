import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25094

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
  [.prev 24, .eq 1 2, .and 2 1, .ex 1 3, .not 4, .E 1 2, .and 6 5, .eq 1 3, .and 8 1, .ex 1 9, .not 10, .E 1 3, .and 12 11, .lt 2 3, .and 14 13, .ex 3 15, .eq 2 3, .and 17 16, .ex 2 18, .and 15 19, .ex 3 20, .and 7 21, .ex 2 22, .not 23, .and 2 23, .ex 1 25, .and 8 23, .ex 1 27, .E 2 3, .not 29, .not 6, .and 12 31, .and 32 30, .and 33 23, .and 34 26, .and 35 28, .ex 1 36, .ex 2 37, .ex 3 38, .not 39]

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
  D : ∀ x y z : Fin n, Holds s 24 x y z ↔ A.D x

section
variable {n : ℕ}
def G1 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := A.D x
def G2 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := x = y
def G3 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G2 m A x y) ∧ (G1 m A x)
def G4 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G1 m A y)
def G5 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := ¬ (G4 m A y)
def G6 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := adj m x y = true
def G7 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G6 m A x y) ∧ (G5 m A y)
def G8 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := x = z
def G9 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G8 m A x z) ∧ (G1 m A x)
def G10 (m : ℕ) (A : Ab n) (z : Fin n) : Prop := (G1 m A z)
def G11 (m : ℕ) (A : Ab n) (z : Fin n) : Prop := ¬ (G10 m A z)
def G12 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := adj m x z = true
def G13 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G12 m A x z) ∧ (G11 m A z)
def G14 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := y < z
def G15 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G14 m A y z) ∧ (G13 m A x z)
def G16 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G15 m A x y v)
def G17 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := y = z
def G18 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G17 m A y z) ∧ (G16 m A x y)
def G19 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G16 m A x z)
def G20 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G15 m A x y z) ∧ (G19 m A x z)
def G21 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ∃ v : Fin n, (G20 m A x y v)
def G22 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G7 m A x y) ∧ (G21 m A x y)
def G23 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ∃ v : Fin n, (G22 m A x v)
def G24 (m : ℕ) (A : Ab n) (x : Fin n) : Prop := ¬ (G23 m A x)
def G25 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := (G2 m A x y) ∧ (G23 m A x)
def G26 (m : ℕ) (A : Ab n) (y : Fin n) : Prop := (G23 m A y)
def G27 (m : ℕ) (A : Ab n) (x : Fin n) (z : Fin n) : Prop := (G8 m A x z) ∧ (G23 m A x)
def G28 (m : ℕ) (A : Ab n) (z : Fin n) : Prop := (G23 m A z)
def G29 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := adj m y z = true
def G30 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := ¬ (G29 m A y z)
def G31 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) : Prop := ¬ (G6 m A x y)
def G32 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G12 m A x z) ∧ (G31 m A x y)
def G33 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G32 m A x y z) ∧ (G30 m A y z)
def G34 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G33 m A x y z) ∧ (G23 m A x)
def G35 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G34 m A x y z) ∧ (G26 m A y)
def G36 (m : ℕ) (A : Ab n) (x : Fin n) (y : Fin n) (z : Fin n) : Prop := (G35 m A x y z) ∧ (G28 m A z)
def G37 (m : ℕ) (A : Ab n) (y : Fin n) (z : Fin n) : Prop := ∃ v : Fin n, (G36 m A v y z)
def G38 (m : ℕ) (A : Ab n) (z : Fin n) : Prop := ∃ v : Fin n, (G37 m A v z)
def G39 (m : ℕ) (A : Ab n) : Prop := ∃ v : Fin n, (G38 m A v)
def G40 (m : ℕ) (A : Ab n) : Prop := ¬ (G39 m A)

end

section
variable {n m : ℕ} {s : List ℕ} {A : Ab n}

theorem S1 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 1 x y z ↔ G1 m A x := by
  exact (bit_prev (row_eq n m s 1 (.prev 24) rfl rfl (by decide))).trans (hR.D x y z)

theorem S2 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 2 x y z ↔ G2 m A x y := by
  refine (bit_eq12 (row_eq n m s 2 (.eq 1 2) rfl rfl (by decide))).trans ?_
  rfl

theorem S3 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 3 x y z ↔ G3 m A x y := by
  refine (bit_and (row_eq n m s 3 (.and 2 1) rfl rfl (by decide))).trans ?_
  simp only [S2 hR, S1 hR, G3]

theorem S4 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 4 x y z ↔ G4 m A y := by
  refine (bit_ex1 (row_eq n m s 4 (.ex 1 3) rfl rfl (by decide))).trans ?_
  simp only [S3 hR, G4, G3, G2, exists_eq_left, exists_eq_left']

theorem S5 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 5 x y z ↔ G5 m A y := by
  refine (bit_not (row_eq n m s 5 (.not 4) rfl rfl (by decide))).trans ?_
  simp only [S4 hR, G5]

theorem S6 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 6 x y z ↔ G6 m A x y := by
  refine (bit_edge12 (row_eq n m s 6 (.E 1 2) rfl rfl (by decide))).trans ?_
  rfl

theorem S7 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 7 x y z ↔ G7 m A x y := by
  refine (bit_and (row_eq n m s 7 (.and 6 5) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, S5 hR, G7]

theorem S8 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 8 x y z ↔ G8 m A x z := by
  refine (bit_eq13 (row_eq n m s 8 (.eq 1 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S9 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 9 x y z ↔ G9 m A x z := by
  refine (bit_and (row_eq n m s 9 (.and 8 1) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S1 hR, G9]

theorem S10 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 10 x y z ↔ G10 m A z := by
  refine (bit_ex1 (row_eq n m s 10 (.ex 1 9) rfl rfl (by decide))).trans ?_
  simp only [S9 hR, G10, G9, G8, exists_eq_left, exists_eq_left']

theorem S11 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 11 x y z ↔ G11 m A z := by
  refine (bit_not (row_eq n m s 11 (.not 10) rfl rfl (by decide))).trans ?_
  simp only [S10 hR, G11]

theorem S12 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 12 x y z ↔ G12 m A x z := by
  refine (bit_edge13 (row_eq n m s 12 (.E 1 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S13 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 13 x y z ↔ G13 m A x z := by
  refine (bit_and (row_eq n m s 13 (.and 12 11) rfl rfl (by decide))).trans ?_
  simp only [S12 hR, S11 hR, G13]

theorem S14 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 14 x y z ↔ G14 m A y z := by
  refine (bit_lt23 (row_eq n m s 14 (.lt 2 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S15 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 15 x y z ↔ G15 m A x y z := by
  refine (bit_and (row_eq n m s 15 (.and 14 13) rfl rfl (by decide))).trans ?_
  simp only [S14 hR, S13 hR, G15]

theorem S16 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 16 x y z ↔ G16 m A x y := by
  refine (bit_ex3 (row_eq n m s 16 (.ex 3 15) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, G16]

theorem S17 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 17 x y z ↔ G17 m A y z := by
  refine (bit_eq23 (row_eq n m s 17 (.eq 2 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S18 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 18 x y z ↔ G18 m A x y z := by
  refine (bit_and (row_eq n m s 18 (.and 17 16) rfl rfl (by decide))).trans ?_
  simp only [S17 hR, S16 hR, G18]

theorem S19 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 19 x y z ↔ G19 m A x z := by
  refine (bit_ex2 (row_eq n m s 19 (.ex 2 18) rfl rfl (by decide))).trans ?_
  simp only [S18 hR, G19, G18, G17, exists_eq_left, exists_eq_left']

theorem S20 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 20 x y z ↔ G20 m A x y z := by
  refine (bit_and (row_eq n m s 20 (.and 15 19) rfl rfl (by decide))).trans ?_
  simp only [S15 hR, S19 hR, G20]

theorem S21 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 21 x y z ↔ G21 m A x y := by
  refine (bit_ex3 (row_eq n m s 21 (.ex 3 20) rfl rfl (by decide))).trans ?_
  simp only [S20 hR, G21]

theorem S22 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 22 x y z ↔ G22 m A x y := by
  refine (bit_and (row_eq n m s 22 (.and 7 21) rfl rfl (by decide))).trans ?_
  simp only [S7 hR, S21 hR, G22]

theorem S23 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 23 x y z ↔ G23 m A x := by
  refine (bit_ex2 (row_eq n m s 23 (.ex 2 22) rfl rfl (by decide))).trans ?_
  simp only [S22 hR, G23]

theorem S24 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 24 x y z ↔ G24 m A x := by
  refine (bit_not (row_eq n m s 24 (.not 23) rfl rfl (by decide))).trans ?_
  simp only [S23 hR, G24]

theorem S25 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 25 x y z ↔ G25 m A x y := by
  refine (bit_and (row_eq n m s 25 (.and 2 23) rfl rfl (by decide))).trans ?_
  simp only [S2 hR, S23 hR, G25]

theorem S26 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 26 x y z ↔ G26 m A y := by
  refine (bit_ex1 (row_eq n m s 26 (.ex 1 25) rfl rfl (by decide))).trans ?_
  simp only [S25 hR, G26, G25, G2, exists_eq_left, exists_eq_left']

theorem S27 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 27 x y z ↔ G27 m A x z := by
  refine (bit_and (row_eq n m s 27 (.and 8 23) rfl rfl (by decide))).trans ?_
  simp only [S8 hR, S23 hR, G27]

theorem S28 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 28 x y z ↔ G28 m A z := by
  refine (bit_ex1 (row_eq n m s 28 (.ex 1 27) rfl rfl (by decide))).trans ?_
  simp only [S27 hR, G28, G27, G8, exists_eq_left, exists_eq_left']

theorem S29 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 29 x y z ↔ G29 m A y z := by
  refine (bit_edge23 (row_eq n m s 29 (.E 2 3) rfl rfl (by decide))).trans ?_
  rfl

theorem S30 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 30 x y z ↔ G30 m A y z := by
  refine (bit_not (row_eq n m s 30 (.not 29) rfl rfl (by decide))).trans ?_
  simp only [S29 hR, G30]

theorem S31 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 31 x y z ↔ G31 m A x y := by
  refine (bit_not (row_eq n m s 31 (.not 6) rfl rfl (by decide))).trans ?_
  simp only [S6 hR, G31]

theorem S32 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 32 x y z ↔ G32 m A x y z := by
  refine (bit_and (row_eq n m s 32 (.and 12 31) rfl rfl (by decide))).trans ?_
  simp only [S12 hR, S31 hR, G32]

theorem S33 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 33 x y z ↔ G33 m A x y z := by
  refine (bit_and (row_eq n m s 33 (.and 32 30) rfl rfl (by decide))).trans ?_
  simp only [S32 hR, S30 hR, G33]

theorem S34 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 34 x y z ↔ G34 m A x y z := by
  refine (bit_and (row_eq n m s 34 (.and 33 23) rfl rfl (by decide))).trans ?_
  simp only [S33 hR, S23 hR, G34]

theorem S35 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 35 x y z ↔ G35 m A x y z := by
  refine (bit_and (row_eq n m s 35 (.and 34 26) rfl rfl (by decide))).trans ?_
  simp only [S34 hR, S26 hR, G35]

theorem S36 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 36 x y z ↔ G36 m A x y z := by
  refine (bit_and (row_eq n m s 36 (.and 35 28) rfl rfl (by decide))).trans ?_
  simp only [S35 hR, S28 hR, G36]

theorem S37 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 37 x y z ↔ G37 m A y z := by
  refine (bit_ex1 (row_eq n m s 37 (.ex 1 36) rfl rfl (by decide))).trans ?_
  simp only [S36 hR, G37]

theorem S38 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 38 x y z ↔ G38 m A z := by
  refine (bit_ex2 (row_eq n m s 38 (.ex 2 37) rfl rfl (by decide))).trans ?_
  simp only [S37 hR, G38]

theorem S39 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 39 x y z ↔ G39 m A := by
  refine (bit_ex3 (row_eq n m s 39 (.ex 3 38) rfl rfl (by decide))).trans ?_
  simp only [S38 hR, G39]

theorem S40 (hR : Rep s A) {x y z : Fin n} : Holds (UniformTemplate.round n 3 m template s) 40 x y z ↔ G40 m A := by
  refine (bit_not (row_eq n m s 40 (.not 39) rfl rfl (by decide))).trans ?_
  simp only [S39 hR, G40]

end
section
variable {n : ℕ}

def Ab.next (m : ℕ) (A : Ab n) : Ab n := ⟨G24 m A⟩

theorem rep_next {m : ℕ} {s : List ℕ} {A : Ab n} (hR : Rep s A) :
    Rep (UniformTemplate.round n 3 m template s) (A.next m) :=
  ⟨fun _ _ _ => S24 hR⟩

def Three (m : ℕ) (A : Ab n) (x : Fin n) : Prop :=
  ∃ y : Fin n, (adj m x y = true ∧ ¬ A.D y) ∧ ∃ z : Fin n, (y < z ∧ (adj m x z = true ∧ ¬ A.D z)) ∧
    ∃ w : Fin n, (z < w ∧ (adj m x w = true ∧ ¬ A.D w))

theorem three_iff (m : ℕ) (A : Ab n) (x : Fin n) : G23 m A x ↔ Three m A x := Iff.rfl

theorem next_D (m : ℕ) (A : Ab n) (x : Fin n) : (A.next m).D x ↔ ¬ Three m A x := Iff.rfl

theorem final_iff (m : ℕ) (A : Ab n) : G40 m A ↔ ¬ ∃ z y x : Fin n,
    ((((adj m x z = true ∧ ¬ adj m x y = true) ∧ ¬ adj m y z = true) ∧ Three m A x) ∧
      Three m A y) ∧ Three m A z := Iff.rfl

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

theorem st_zero_D (m : ℕ) (u : Fin n) : ¬ (st m 0 : Ab n).D u := fun h => h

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

def Ab.le (A B : Ab n) : Prop := ∀ x, A.D x → B.D x

theorem three_anti (m : ℕ) {A B : Ab n} (h : A.le B) (x : Fin n) : Three m B x → Three m A x := by
  rintro ⟨y, ⟨a1, d1⟩, z, ⟨l1, a2, d2⟩, w, ⟨l2, a3, d3⟩⟩
  exact ⟨y, ⟨a1, fun e => d1 (h _ e)⟩, z, ⟨l1, a2, fun e => d2 (h _ e)⟩, w, ⟨l2, a3, fun e => d3 (h _ e)⟩⟩

theorem next_mono (m : ℕ) {A B : Ab n} (h : A.le B) : (A.next m).le (B.next m) := by
  intro x hx
  rw [next_D] at hx ⊢
  exact fun h3 => hx (three_anti m h x h3)

theorem st_mono (m : ℕ) : ∀ k, (st m k : Ab n).le (st m (k + 1)) := by
  intro k
  induction k with
  | zero => intro x h; exact absurd h (st_zero_D m x)
  | succ k ih =>
    have := next_mono m ih
    rw [← st_succ m k, ← st_succ m (k + 1)] at this
    exact this

theorem Ab.ext' {A B : Ab n} (hD : ∀ x, A.D x ↔ B.D x) : A = B := by
  cases A; cases B
  simp only [Ab.mk.injEq]
  funext x; apply propext; exact hD x

open Classical in
noncomputable def fD (A : Ab n) : Finset (Fin n) := Finset.univ.filter fun p => A.D p

noncomputable def cnt (A : Ab n) : ℕ := (fD A).card

theorem cnt_le (A : Ab n) : cnt A ≤ n := by
  have := Finset.card_le_univ (fD A); simpa [cnt] using this

theorem cnt_lt {A B : Ab n} (h : A.le B) (hne : A ≠ B) : cnt A < cnt B := by
  have s1 : fD A ⊆ fD B := by
    intro p hp; simp only [fD, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact h p hp
  have c1 := Finset.card_le_card s1
  by_contra hlt
  unfold cnt at hlt
  have e1 := Finset.eq_of_subset_of_card_le s1 (by omega)
  apply hne
  apply Ab.ext'
  intro x
  have := congrArg (fun S => x ∈ S) e1
  simpa [fD] using this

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

theorem st_stable (m K : ℕ) (hK : n ≤ K) : (st m K : Ab n) = st m n ∧ (st m K : Ab n).next m = st m K := by
  obtain ⟨j, hj, ha⟩ : ∃ j, j < n + 1 ∧ (st m j : Ab n) = st m (j + 1) := by
    rcases stab_exists (n := n) m (n + 1) with h | h
    · exact h
    · have := cnt_le (st m (n + 1) : Ab n); omega
  have e1 := st_forever m j ha (K - j)
  have e2 := st_forever m j ha (K + 1 - j)
  have e3 := st_forever m j ha (n - j)
  rw [show j + (K - j) = K by omega] at e1
  rw [show j + (K + 1 - j) = K + 1 by omega] at e2
  rw [show j + (n - j) = n by omega] at e3
  exact ⟨e1.trans e3.symm, by rw [← st_succ, e1, e2]⟩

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

theorem final_bit (n m k : ℕ) (hn : 1 ≤ n) :
    (getRel (iter n 3 m template (k + 1) (template.map fun _ => 0)) 40 == 2 ^ (n ^ 3) - 1) = true ↔
      G40 m (st m k : Ab n) := by
  rw [iter_succ']
  have hR : Rep (iter n 3 m template k (template.map fun _ => 0)) (st m k : Ab n) :=
    good_iter m k _ A0 rep_init
  have h0 : ∀ x ∈ (template.map fun _ => 0), x < 2 ^ (n ^ 3) := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    positivity
  have hlt := round_lt n m _ (iter_lt n m template k _ h0) template
  have hb : getRel (UniformTemplate.round n 3 m template
      (iter n 3 m template k (template.map fun _ => 0))) 40 < 2 ^ (n ^ 3) :=
    getD_lt _ (by positivity) _ hlt _
  rw [beq_iff_eq, full_iff _ _ hb]
  constructor
  · intro h
    exact (S40 hR (x := ⟨0, hn⟩) (y := ⟨0, hn⟩) (z := ⟨0, hn⟩)).1 (h _ (pack_lt _ _ _))
  · intro h t ht
    obtain ⟨x, y, z, rfl⟩ := unpack ht
    exact (S40 hR).2 h
theorem adj_self (m u : ℕ) : adj m u u = false := by
  simp [adj]

section
variable {n m K : ℕ}

theorem sort3 (A : Ab n) (x : Fin n) {u1 u2 u3 : Fin n}
    (q1 : adj m x u1 = true ∧ ¬ A.D u1) (q2 : adj m x u2 = true ∧ ¬ A.D u2)
    (q3 : adj m x u3 = true ∧ ¬ A.D u3) (h12 : (u1 : ℕ) ≠ u2) (h13 : (u1 : ℕ) ≠ u3)
    (h23 : (u2 : ℕ) ≠ u3) : Three m A x := by
  rcases Nat.lt_or_gt_of_ne h12 with a | a <;> rcases Nat.lt_or_gt_of_ne h13 with b | b <;>
    rcases Nat.lt_or_gt_of_ne h23 with c | c <;>
    first
    | exact ⟨u1, q1, u2, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q2⟩, u3, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q3⟩⟩
    | exact ⟨u1, q1, u3, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q3⟩, u2, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q2⟩⟩
    | exact ⟨u2, q2, u1, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q1⟩, u3, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q3⟩⟩
    | exact ⟨u2, q2, u3, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q3⟩, u1, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q1⟩⟩
    | exact ⟨u3, q3, u1, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q1⟩, u2, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q2⟩⟩
    | exact ⟨u3, q3, u2, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q2⟩, u1, ⟨Fin.lt_iff_val_lt_val.2 (by omega), q1⟩⟩
    | (exfalso; omega)

variable (hF : (st m K : Ab n).next m = st m K)
include hF

theorem fixD (x : Fin n) : (st m K).D x ↔ ¬ Three m (st m K) x := by
  have := next_D m (st m K) x
  rw [hF] at this
  exact this

theorem le_K : ∀ j, (st m j : Ab n).le (st m K) := by
  intro j
  induction j with
  | zero => intro x h; exact absurd h (st_zero_D m x)
  | succ j ih =>
    have := next_mono m ih
    rw [hF, ← st_succ] at this
    exact this

theorem nonC_in_D (c : ℕ → Bool) (p : ℕ → ℕ)
    (h1 : ∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
        adj m v u1 = true → adj m v u2 = true → adj m v u3 = true →
        (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) :
    ∀ v : Fin n, c v = false → (st m K).D v := by
  suffices h : ∀ N, ∀ v : Fin n, p v = N → c v = false → (st m K).D v from
    fun v => h _ v rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro v hv hc
    by_contra hD
    rw [fixD hF, not_not] at hD
    obtain ⟨y, ⟨ay, dy⟩, z, ⟨yz, az, dz⟩, w, ⟨zw, aw, dw⟩⟩ := hD
    have key : ∀ u : Fin n, ¬ (st m K).D u → (c u = true ∨ p v ≤ p u) := by
      intro u hu
      cases hcu : c u
      · right; by_contra hlt; exact hu (ih (p u) (by omega) u rfl hcu)
      · left; rfl
    have yz' := Fin.lt_iff_val_lt_val.1 yz
    have zw' := Fin.lt_iff_val_lt_val.1 zw
    exact h1 v y z w v.isLt y.isLt z.isLt w.isLt hc (by omega) (by omega) (by omega) ay az aw
      (key y dy) (key z dz) (key w dw)

theorem accept_of (c : ℕ → Bool) (p : ℕ → ℕ)
    (h1 : ∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
        adj m v u1 = true → adj m v u2 = true → adj m v u3 = true →
        (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False)
    (h2 : ∀ u v w : ℕ, u < n → v < n → w < n → c u = true → c v = true → c w = true →
        u ≠ v → v ≠ w → u ≠ w →
        adj m u v = false → adj m v w = false → adj m u w = false) :
    G40 m (st m K : Ab n) := by
  rw [final_iff]
  rintro ⟨z, y, x, ⟨⟨⟨⟨axz, nxy⟩, nyz⟩, tx⟩, ty⟩, tz⟩
  have cT : ∀ u : Fin n, Three m (st m K) u → c u = true := by
    intro u hu
    cases hcu : c u
    · exact absurd ((fixD hF u).1 (nonC_in_D hF c p h1 u hcu)) (not_not.2 hu)
    · rfl
  have hxy : (x : ℕ) ≠ y := by
    intro e; rw [e] at axz; exact nyz axz
  have hyz : (y : ℕ) ≠ z := by
    intro e; rw [e] at nxy; exact nxy axz
  have hxz : (x : ℕ) ≠ z := by
    intro e; rw [e, adj_self] at axz; exact Bool.false_ne_true axz
  have := h2 x y z x.isLt y.isLt z.isLt (cT x tx) (cT y ty) (cT z tz) hxy hyz hxz
    (by simpa using nxy) (by simpa using nyz)
  rw [this] at axz
  exact Bool.false_ne_true axz

end
open Classical in
noncomputable def cF (n m K u : ℕ) : Bool :=
  if h : u < n then decide (¬ (st m K : Ab n).D ⟨u, h⟩) else false

open Classical in
noncomputable def pF (n m u : ℕ) : ℕ :=
  if h : u < n then (if hx : ∃ k, (st m k : Ab n).D ⟨u, h⟩ then Nat.find hx else 0) else 0

section
variable {n m K : ℕ}

theorem cF_true (v : Fin n) : cF n m K v = true ↔ ¬ (st m K : Ab n).D v := by
  unfold cF
  simp [v.isLt]

theorem pF_spec (v : Fin n) (hx : ∃ k, (st m k : Ab n).D v) :
    (st m (pF n m v) : Ab n).D v ∧ ∀ j < pF n m v, ¬ (st m j : Ab n).D v := by
  classical
  unfold pF
  rw [dif_pos v.isLt]
  simp only [Fin.eta]
  rw [dif_pos hx]
  exact ⟨Nat.find_spec hx, fun j hj => Nat.find_min hx hj⟩

variable (hF : (st m K : Ab n).next m = st m K)
include hF

theorem cond1 : ∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → cF n m K v = false →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
        adj m v u1 = true → adj m v u2 = true → adj m v u3 = true →
        (cF n m K u1 = true ∨ pF n m v ≤ pF n m u1) → (cF n m K u2 = true ∨ pF n m v ≤ pF n m u2) →
        (cF n m K u3 = true ∨ pF n m v ≤ pF n m u3) → False := by
  intro v u1 u2 u3 hv h1 h2 h3 hc n12 n13 n23 a1 a2 a3 o1 o2 o3
  have hD : (st m K : Ab n).D ⟨v, hv⟩ := by
    by_contra h
    have := (cF_true (m := m) (K := K) ⟨v, hv⟩).2 h
    simp only at this
    rw [hc] at this; exact Bool.false_ne_true this
  obtain ⟨hk, hmin⟩ := pF_spec (m := m) ⟨v, hv⟩ ⟨K, hD⟩
  simp only at hk hmin
  cases hk0 : pF n m v with
  | zero => rw [hk0] at hk; exact st_zero_D m _ hk
  | succ j =>
    rw [hk0, st_succ, next_D] at hk
    apply hk
    have side : ∀ (u : ℕ) (hu : u < n), (cF n m K u = true ∨ pF n m v ≤ pF n m u) →
        ¬ (st m j : Ab n).D ⟨u, hu⟩ := by
      intro u hu o hj
      have hK := le_K hF j _ hj
      have c1 : ¬ cF n m K u = true := by
        intro e
        exact ((cF_true (m := m) (K := K) ⟨u, hu⟩).1 e) hK
      have p1 := (pF_spec (m := m) ⟨u, hu⟩ ⟨j, hj⟩).2
      have p2 : pF n m u ≤ j := by
        by_contra hlt
        exact p1 j (by simp only; omega) hj
      rcases o with o | o
      · exact c1 o
      · omega
    exact sort3 (st m j) ⟨v, hv⟩ (u1 := ⟨u1, h1⟩) (u2 := ⟨u2, h2⟩) (u3 := ⟨u3, h3⟩)
      ⟨a1, side u1 h1 o1⟩ ⟨a2, side u2 h2 o2⟩ ⟨a3, side u3 h3 o3⟩ n12 n13 n23

theorem cond2 (hG : G40 m (st m K : Ab n)) : ∀ u v w : ℕ, u < n → v < n → w < n →
    cF n m K u = true → cF n m K v = true → cF n m K w = true →
    u ≠ v → v ≠ w → u ≠ w →
    adj m u v = false → adj m v w = false → adj m u w = false := by
  intro u v w hu hv hw cu cv cw _ _ _ auv avw
  rw [final_iff] at hG
  cases h : adj m u w
  · rfl
  · exfalso
    apply hG
    refine ⟨⟨w, hw⟩, ⟨v, hv⟩, ⟨u, hu⟩, ⟨⟨⟨⟨h, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [auv]
    · simp [avw]
    · exact not_not.1 (fun t => ((cF_true (m := m) (K := K) ⟨u, hu⟩).1 cu) ((fixD hF _).2 t))
    · exact not_not.1 (fun t => ((cF_true (m := m) (K := K) ⟨v, hv⟩).1 cv) ((fixD hF _).2 t))
    · exact not_not.1 (fun t => ((cF_true (m := m) (K := K) ⟨w, hw⟩).1 cw) ((fixD hF _).2 t))

end

theorem final_eq (n m k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    (getRel (iter n 3 m template (k + 1) (template.map fun _ => 0)) 40 == 2 ^ (n ^ 3) - 1) =
      true ↔ G40 m (st m n : Ab n) := by
  rw [final_bit n m k hn, (st_stable m k hk).1]

theorem big (n : ℕ) (hn : 1 ≤ n) : n ≤ 40 * n ^ 3 - 1 := by
  have : n ≤ n ^ 3 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by omega)
  omega

theorem main (n m : ℕ) (hn : 1 ≤ n) :
    (∀ k : ℕ, template.length * n ^ 3 ≤ k →
      (getRel (iter n 3 m template k (template.map fun _ => 0)) template.length == 2 ^ (n ^ 3) - 1) =
        answer n 3 m template) ∧
    (answer n 3 m template = true ↔
    (∃ (c : ℕ → Bool) (p : ℕ → ℕ),
      (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
        adj m v u1 = true → adj m v u2 = true → adj m v u3 = true →
        (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧
      (∀ u v w : ℕ, u < n → v < n → w < n → c u = true → c v = true → c w = true →
        u ≠ v → v ≠ w → u ≠ w →
        adj m u v = false → adj m v w = false → adj m u w = false))) := by
  have len : template.length = 40 := rfl
  have hB := big n hn
  have ans : answer n 3 m template = true ↔ G40 m (st m n : Ab n) := by
    unfold answer
    rw [len, show 40 * n ^ 3 = (40 * n ^ 3 - 1) + 1 by omega]
    exact final_eq n m _ hn hB
  have hF := (st_stable (n := n) m n le_rfl).2
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [len] at hk ⊢
    rw [show k = (k - 1) + 1 by omega]
    exact Bool.eq_iff_iff.mpr ((final_eq n m _ hn (by omega)).trans ans.symm)
  · rw [ans]
    constructor
    · intro hG
      exact ⟨cF n m n, pF n m, cond1 hF, cond2 hF hG⟩
    · rintro ⟨c, p, h1, h2⟩
      exact accept_of hF c p h1 h2

end PEqualNP.Outside.L_lib_25094

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_25094 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 56 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
      (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
      (∃ (c : ℕ → Bool) (p : ℕ → ℕ),
        (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
          u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
          PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true → PEqualNP.UniformTemplate.adj m v u3 = true →
          (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧
        (∀ u v w : ℕ, u < n → v < n → w < n → c u = true → c v = true → c w = true →
          u ≠ v → v ≠ w → u ≠ w →
          PEqualNP.UniformTemplate.adj m u v = false → PEqualNP.UniformTemplate.adj m v w = false → PEqualNP.UniformTemplate.adj m u w = false)))
  ) :=
  ⟨PEqualNP.Outside.L_lib_25094.template, by decide, by decide,
    fun n m hn => PEqualNP.Outside.L_lib_25094.main n m hn⟩

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25056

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

def pack {n : ℕ} (x y : Fin n) : ℕ := x.val + n * y.val

theorem pack_lt {n : ℕ} (x y : Fin n) : pack x y < n ^ 2 := by
  have hx := x.isLt; have hy := y.isLt
  calc x.val + n * y.val < n + n * y.val := by omega
    _ = n * (y.val + 1) := by ring
    _ ≤ n * n := Nat.mul_le_mul_left _ hy
    _ = n ^ 2 := by ring

@[local simp] theorem digit1 {n : ℕ} (x y : Fin n) : dig n (pack x y) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

@[local simp] theorem digit2 {n : ℕ} (x y : Fin n) : dig n (pack x y) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

@[local simp] theorem replace1 {n : ℕ} (x y v : Fin n) :
    setDig n (pack x y) 1 v = pack v y := by
  simp only [setDig, digit1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

@[local simp] theorem replace2 {n : ℕ} (x y v : Fin n) :
    setDig n (pack x y) 2 v = pack x v := by
  simp only [setDig, digit2, Nat.reduceSub, pow_one]
  unfold pack
  rw [Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n]
  omega

def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 2 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 2 m s acc r])
    exact ⟨evalRule n 2 m s acc r :: tail, h.trans (by simp)⟩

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
    evalRule n 2 m s l r = evalRule n 2 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def template : List Rule :=
  [.eq 2 2, .lt 2 1, .E 1 2, .and 2 3, .and 1 4, .ex 2 5, .lt 1 2, .and 3 7, .and 6 8, .ex 1 9, .and 4 10, .ex 2 11, .ex 1 12, .not 13]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : template = template.take (i - 1) ++ r :: template.drop i)
    (len : (template.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 2 m template s
    getRel out i = evalRule n 2 m s out r := by
  let l := run n m s (template.take (i - 1)) []
  let v := evalRule n 2 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 2 m template s = run n m s (template.drop i) (l ++ [v]) := by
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

def Holds {n : ℕ} (s : List ℕ) (i : ℕ) (x y : Fin n) : Prop :=
  (getRel s i).testBit (pack x y) = true

theorem any_vertex {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, h, hv⟩ => ⟨⟨v, h⟩, hv⟩, fun ⟨v, hv⟩ => ⟨_, v.isLt, hv⟩⟩

section
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 2 m s o (.prev j)) :
    Holds o i x y ↔ Holds s j x y := by
  unfold Holds; rw [h]; rfl

theorem bit_and (h : getRel o i = evalRule n 2 m s o (.and j k)) :
    Holds o i x y ↔ Holds o j x y ∧ Holds o k x y := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 2 m s o (.or j k)) :
    Holds o i x y ↔ Holds o j x y ∨ Holds o k x y := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 2 m s o (.not j)) :
    Holds o i x y ↔ ¬ Holds o j x y := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_E12 (h : getRel o i = evalRule n 2 m s o (.E 1 2)) :
    Holds o i x y ↔ adj m x y = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq22 (h : getRel o i = evalRule n 2 m s o (.eq 2 2)) :
    Holds o i x y ↔ y = y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_lt12 (h : getRel o i = evalRule n 2 m s o (.lt 1 2)) :
    Holds o i x y ↔ x < y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_lt21 (h : getRel o i = evalRule n 2 m s o (.lt 2 1)) :
    Holds o i x y ↔ y < x := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_ex1 (h : getRel o i = evalRule n 2 m s o (.ex 1 j)) :
    Holds o i x y ↔ ∃ v : Fin n, Holds o j v y := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 2 m s o (.ex 2 j)) :
    Holds o i x y ↔ ∃ v : Fin n, Holds o j x v := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y), Bool.true_and, any_vertex, replace2]

end

section
variable {n : ℕ}

def G1 (m : ℕ) (y : Fin n) : Prop := y = y
def G2 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := y < x
def G3 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := adj m x y = true
def G4 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G2 m x y) ∧ (G3 m x y)
def G5 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G1 m y) ∧ (G4 m x y)
def G6 (m : ℕ) (x : Fin n) : Prop := ∃ v : Fin n, (G5 m x v)
def G7 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := x < y
def G8 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G3 m x y) ∧ (G7 m x y)
def G9 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G6 m x) ∧ (G8 m x y)
def G10 (m : ℕ) (y : Fin n) : Prop := ∃ v : Fin n, (G9 m v y)
def G11 (m : ℕ) (x : Fin n) (y : Fin n) : Prop := (G4 m x y) ∧ (G10 m y)
def G12 (m : ℕ) (x : Fin n) : Prop := ∃ v : Fin n, (G11 m x v)
def G13 (m : ℕ) : Prop := ∃ v : Fin n, (G12 m v)
def G14 (m : ℕ) : Prop := ¬ (G13 (n := n) m)

end

section
variable {n m : ℕ} {s : List ℕ}

theorem S1 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 1 x y ↔ (G1 m y) := by
  exact bit_eq22 (row_eq n m s 1 (.eq 2 2) rfl rfl (by decide))

theorem S2 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 2 x y ↔ (G2 m x y) := by
  exact bit_lt21 (row_eq n m s 2 (.lt 2 1) rfl rfl (by decide))

theorem S3 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 3 x y ↔ (G3 m x y) := by
  exact bit_E12 (row_eq n m s 3 (.E 1 2) rfl rfl (by decide))

theorem S4 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 4 x y ↔ (G4 m x y) := by
  refine (bit_and (row_eq n m s 4 (.and 2 3) rfl rfl (by decide))).trans ?_
  simp only [S2, S3, G4]

theorem S5 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 5 x y ↔ (G5 m x y) := by
  refine (bit_and (row_eq n m s 5 (.and 1 4) rfl rfl (by decide))).trans ?_
  simp only [S1, S4, G5]

theorem S6 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 6 x y ↔ (G6 m x) := by
  refine (bit_ex2 (row_eq n m s 6 (.ex 2 5) rfl rfl (by decide))).trans ?_
  simp only [S5, G6]

theorem S7 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 7 x y ↔ (G7 m x y) := by
  exact bit_lt12 (row_eq n m s 7 (.lt 1 2) rfl rfl (by decide))

theorem S8 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 8 x y ↔ (G8 m x y) := by
  refine (bit_and (row_eq n m s 8 (.and 3 7) rfl rfl (by decide))).trans ?_
  simp only [S3, S7, G8]

theorem S9 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 9 x y ↔ (G9 m x y) := by
  refine (bit_and (row_eq n m s 9 (.and 6 8) rfl rfl (by decide))).trans ?_
  simp only [S6, S8, G9]

theorem S10 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 10 x y ↔ (G10 m y) := by
  refine (bit_ex1 (row_eq n m s 10 (.ex 1 9) rfl rfl (by decide))).trans ?_
  simp only [S9, G10]

theorem S11 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 11 x y ↔ (G11 m x y) := by
  refine (bit_and (row_eq n m s 11 (.and 4 10) rfl rfl (by decide))).trans ?_
  simp only [S4, S10, G11]

theorem S12 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 12 x y ↔ (G12 m x) := by
  refine (bit_ex2 (row_eq n m s 12 (.ex 2 11) rfl rfl (by decide))).trans ?_
  simp only [S11, G12]

theorem S13 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 13 x y ↔ (G13 (n := n) m) := by
  refine (bit_ex1 (row_eq n m s 13 (.ex 1 12) rfl rfl (by decide))).trans ?_
  simp only [S12, G13]

theorem S14 {x y : Fin n} :
    Holds (UniformTemplate.round n 2 m template s) 14 x y ↔ (G14 (n := n) m) := by
  refine (bit_not (row_eq n m s 14 (.not 13) rfl rfl (by decide))).trans ?_
  simp only [S13, G14]

end

section
variable {n : ℕ}

theorem iter_succ' (m : ℕ) (rl : List Rule) : ∀ k (s : List ℕ),
    iter n 2 m rl (k + 1) s = UniformTemplate.round n 2 m rl (iter n 2 m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (UniformTemplate.round n 2 m rl s)

theorem unpack (hn : 0 < n) {t : ℕ} (ht : t < n ^ 2) : ∃ x y : Fin n, pack x y = t := by
  have h1 : t / n < n := by
    rw [Nat.div_lt_iff_lt_mul hn]
    calc t < n ^ 2 := ht
      _ = n * n := by ring
  refine ⟨⟨t % n, Nat.mod_lt _ hn⟩, ⟨t / n, h1⟩, ?_⟩
  simp only [pack]
  exact Nat.mod_add_div t n

theorem adj_comm (m u v : ℕ) : adj m u v = adj m v u := by
  simp only [adj, pairIdx, min_comm u v, max_comm u v, bne_comm]

def Chain (n m : ℕ) : Prop := ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧
  adj m a b = true ∧ adj m b c = true ∧ adj m c d = true

theorem G13_iff (m : ℕ) : G13 (n := n) m ↔ Chain n m := by
  simp only [G13, G12, G11, G10, G9, G8, G7, G6, G5, G4, G3, G2, G1]
  constructor
  · rintro ⟨a, b, ⟨hba, hab⟩, c, ⟨d, -, hdc, hcd⟩, hcb, hcb'⟩
    refine ⟨a, b, c, d, hdc, hcb', hba, a.isLt, hab, ?_, hcd⟩
    rw [adj_comm]; exact hcb
  · rintro ⟨a, b, c, d, hdc, hcb, hba, han, hab, hbc, hcd⟩
    refine ⟨⟨a, han⟩, ⟨b, by omega⟩, ⟨Fin.mk_lt_mk.mpr hba, hab⟩, ⟨c, by omega⟩,
      ⟨⟨d, by omega⟩, trivial, Fin.mk_lt_mk.mpr hdc, hcd⟩, ?_, Fin.mk_lt_mk.mpr hcb⟩
    show adj m c b = true
    rw [adj_comm]; exact hbc

end

theorem main (n m : ℕ) (hn : 1 ≤ n) : answer n 2 m template = true ↔ ¬ Chain n m := by
  unfold answer
  have hlen : template.length = 14 := rfl
  obtain ⟨j, hj⟩ : ∃ j, template.length * n ^ 2 = j + 1 :=
    ⟨template.length * n ^ 2 - 1, by
      have : 0 < n ^ 2 := by positivity
      rw [hlen]; omega⟩
  rw [hj, iter_succ', hlen]
  have h14 := row_eq n m (iter n 2 m template j (template.map fun _ => 0)) 14 (.not 13) rfl rfl
    (by decide)
  have h13 := row_eq n m (iter n 2 m template j (template.map fun _ => 0)) 13 (.ex 1 12) rfl rfl
    (by decide)
  simp only [beq_iff_eq]
  constructor
  · intro h hc
    have x0 : Fin n := ⟨0, hn⟩
    have := (S14 (m := m) (s := iter n 2 m template j (template.map fun _ => 0))
      (x := x0) (y := x0)).mp (by
        unfold Holds; rw [h, Nat.testBit_two_pow_sub_one]; simp [pack_lt])
    exact this ((G13_iff m).mpr hc)
  · intro hc
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ 2
    · obtain ⟨x, y, rfl⟩ := unpack (by omega) ht
      have := (S14 (m := m) (s := iter n 2 m template j (template.map fun _ => 0))
        (x := x) (y := y)).mpr (fun g => hc ((G13_iff m).mp g))
      unfold Holds at this
      rw [this]; simp [pack_lt]
    · rw [h14]
      simp only [evalRule]
      rw [h13]
      simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, ht]

end PEqualNP.Outside.L_lib_25056

theorem PEqualNP.Outside.L_lib_25056 : ∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 2 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.and 1 4, PEqualNP.UniformTemplate.Rule.ex 2 5, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.and 6 8, PEqualNP.UniformTemplate.Rule.ex 1 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 2 11, PEqualNP.UniformTemplate.Rule.ex 1 12, PEqualNP.UniformTemplate.Rule.not 13]
  PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  (PEqualNP.UniformTemplate.answer n 2 m T = true ↔
    ¬ ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m c d = true) := by
  intro n m hn
  exact ⟨by decide, PEqualNP.Outside.L_lib_25056.main n m hn⟩

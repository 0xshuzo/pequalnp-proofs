import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25073_aux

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
  [.prev 25, .eq 1 2, .and 1 2, .ex 1 3, .eq 1 3, .and 1 5, .ex 1 6, .E 1 2, .not 4, .lt 3 2, .E 1 3, .not 7, .lt 2 3, .and 8 13, .and 9 14, .ex 2 15, .and 10 11, .and 12 17, .and 16 18, .ex 3 19, .and 8 9, .and 20 21, .ex 2 22, .not 23, .or 1 24, .not 25, .and 2 25, .ex 1 27, .not 28, .lt 2 1, .not 8, .and 29 30, .and 31 32, .ex 2 33, .not 34, .and 26 35]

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

theorem bit_edge (h : getRel o i = evalRule n 3 m s o (.E 1 2)) :
    Holds o i x y z ↔ adj m x y = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less (h : getRel o i = evalRule n 3 m s o (.lt 2 1)) :
    Holds o i x y z ↔ y < x := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem edge13 (h : getRel o i = evalRule n 3 m s o (.E 1 3)) :
    Holds o i x y z ↔ adj m x z = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem lt32 (h : getRel o i = evalRule n 3 m s o (.lt 3 2)) :
    Holds o i x y z ↔ z < y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem lt23 (h : getRel o i = evalRule n 3 m s o (.lt 2 3)) :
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


def Can {n : ℕ} (m : ℕ) (A : Fin n → Prop) (x : Fin n) : Prop :=
  ∀ a b c : Fin n, c < b → b < a → adj m x a = true → adj m x b = true →
    adj m x c = true → A a ∨ A b ∨ A c
def Next {n : ℕ} (m : ℕ) (A : Fin n → Prop) (x : Fin n) := A x ∨ Can m A x
section
variable {n m : ℕ} {s : List ℕ} {A : Fin n → Prop}
def Rep (s : List ℕ) (A : Fin n → Prop) := ∀ x y z : Fin n, Holds s 25 x y z ↔ A x
abbrev Out (n m : ℕ) (s : List ℕ) := UniformTemplate.round n 3 m template s
lemma r1 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 1 x y z ↔ (A x) := by
  rw [bit_prev (row_eq n m s 1 (.prev 25) rfl rfl (by decide))]
  exact h _ _ _
lemma r2 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 2 x y z ↔ (x = y) := by
  rw [bit_eq12 (row_eq n m s 2 (.eq 1 2) rfl rfl (by decide))]
lemma r3 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 3 x y z ↔ (A x ∧ x = y) := by
  rw [bit_and (row_eq n m s 3 (.and 1 2) rfl rfl (by decide))]
  simp only [r1 h, r2 h]
lemma r4 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 4 x y z ↔ (A y) := by
  rw [bit_ex1 (row_eq n m s 4 (.ex 1 3) rfl rfl (by decide))]
  simp only [r3 h] <;> simp
lemma r5 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 5 x y z ↔ (x = z) := by
  rw [bit_eq13 (row_eq n m s 5 (.eq 1 3) rfl rfl (by decide))]
lemma r6 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 6 x y z ↔ (A x ∧ x = z) := by
  rw [bit_and (row_eq n m s 6 (.and 1 5) rfl rfl (by decide))]
  simp only [r1 h, r5 h]
lemma r7 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 7 x y z ↔ (A z) := by
  rw [bit_ex1 (row_eq n m s 7 (.ex 1 6) rfl rfl (by decide))]
  simp only [r6 h] <;> simp
lemma r8 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 8 x y z ↔ (adj m x y = true) := by
  rw [bit_edge (row_eq n m s 8 (.E 1 2) rfl rfl (by decide))]
lemma r9 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 9 x y z ↔ (¬ A y) := by
  rw [bit_not (row_eq n m s 9 (.not 4) rfl rfl (by decide))]
  simp only [r4 h]
lemma r10 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 10 x y z ↔ (z < y) := by
  rw [lt32 (row_eq n m s 10 (.lt 3 2) rfl rfl (by decide))]
lemma r11 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 11 x y z ↔ (adj m x z = true) := by
  rw [edge13 (row_eq n m s 11 (.E 1 3) rfl rfl (by decide))]
lemma r12 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 12 x y z ↔ (¬ A z) := by
  rw [bit_not (row_eq n m s 12 (.not 7) rfl rfl (by decide))]
  simp only [r7 h]
lemma r13 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 13 x y z ↔ (y < z) := by
  rw [lt23 (row_eq n m s 13 (.lt 2 3) rfl rfl (by decide))]
lemma r14 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 14 x y z ↔ (adj m x y = true ∧ y < z) := by
  rw [bit_and (row_eq n m s 14 (.and 8 13) rfl rfl (by decide))]
  simp only [r8 h, r13 h]
lemma r15 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 15 x y z ↔ (¬A y ∧ adj m x y = true ∧ y < z) := by
  rw [bit_and (row_eq n m s 15 (.and 9 14) rfl rfl (by decide))]
  simp only [r9 h, r14 h]
lemma r16 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 16 x y z ↔ (∃ c : Fin n, ¬A c ∧ adj m x c = true ∧ c < z) := by
  rw [bit_ex2 (row_eq n m s 16 (.ex 2 15) rfl rfl (by decide))]
  simp only [r15 h]
lemma r17 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 17 x y z ↔ (z < y ∧ adj m x z = true) := by
  rw [bit_and (row_eq n m s 17 (.and 10 11) rfl rfl (by decide))]
  simp only [r10 h, r11 h]
lemma r18 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 18 x y z ↔ (¬A z ∧ z < y ∧ adj m x z = true) := by
  rw [bit_and (row_eq n m s 18 (.and 12 17) rfl rfl (by decide))]
  simp only [r12 h, r17 h]
lemma r19 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 19 x y z ↔ ((∃ c : Fin n, ¬A c ∧ adj m x c = true ∧ c < z) ∧ ¬A z ∧ z < y ∧ adj m x z = true) := by
  rw [bit_and (row_eq n m s 19 (.and 16 18) rfl rfl (by decide))]
  simp only [r16 h, r18 h]
lemma r20 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 20 x y z ↔ (∃ b : Fin n, (∃ c : Fin n, ¬A c ∧ adj m x c = true ∧ c < b) ∧ ¬A b ∧ b < y ∧ adj m x b = true) := by
  rw [bit_ex3 (row_eq n m s 20 (.ex 3 19) rfl rfl (by decide))]
  simp only [r19 h]
lemma r21 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 21 x y z ↔ (adj m x y = true ∧ ¬A y) := by
  rw [bit_and (row_eq n m s 21 (.and 8 9) rfl rfl (by decide))]
  simp only [r8 h, r9 h]
lemma r22 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 22 x y z ↔ ((∃ b : Fin n, (∃ c : Fin n, ¬A c ∧ adj m x c = true ∧ c < b) ∧ ¬A b ∧ b < y ∧ adj m x b = true) ∧ adj m x y = true ∧ ¬A y) := by
  rw [bit_and (row_eq n m s 22 (.and 20 21) rfl rfl (by decide))]
  simp only [r20 h, r21 h]
lemma r23 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 23 x y z ↔ (∃ a : Fin n, (∃ b : Fin n, (∃ c : Fin n, ¬A c ∧ adj m x c = true ∧ c < b) ∧ ¬A b ∧ b < a ∧ adj m x b = true) ∧ adj m x a = true ∧ ¬A a) := by
  rw [bit_ex2 (row_eq n m s 23 (.ex 2 22) rfl rfl (by decide))]
  simp only [r22 h]
lemma r24 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 24 x y z ↔ (Can m A x) := by
  rw [bit_not (row_eq n m s 24 (.not 23) rfl rfl (by decide))]
  rw [r23 h]
  classical
  constructor
  · intro hn a b c cb ba ea eb ec
    by_contra! h
    exact hn ⟨a, ⟨⟨b, ⟨⟨c, h.2.2, ec, cb⟩, h.2.1, ba, eb⟩⟩, ea, h.1⟩⟩
  · rintro hc ⟨a, ⟨⟨b, ⟨⟨c, nc, ec, cb⟩, nb, ba, eb⟩⟩, ea, na⟩⟩
    rcases hc a b c cb ba ea eb ec with ha|hb|hc
    · exact na ha
    · exact nb hb
    · exact nc hc
lemma r25 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 25 x y z ↔ (Next m A x) := by
  rw [bit_or (row_eq n m s 25 (.or 1 24) rfl rfl (by decide))]
  simp only [r1 h, r24 h, Next]
lemma r26 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 26 x y z ↔ (¬Next m A x) := by
  rw [bit_not (row_eq n m s 26 (.not 25) rfl rfl (by decide))]
  simp only [r25 h]
lemma r27 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 27 x y z ↔ (x = y ∧ Next m A x) := by
  rw [bit_and (row_eq n m s 27 (.and 2 25) rfl rfl (by decide))]
  simp only [r2 h, r25 h]
lemma r28 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 28 x y z ↔ (Next m A y) := by
  rw [bit_ex1 (row_eq n m s 28 (.ex 1 27) rfl rfl (by decide))]
  simp only [r27 h] <;> simp
lemma r29 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 29 x y z ↔ (¬Next m A y) := by
  rw [bit_not (row_eq n m s 29 (.not 28) rfl rfl (by decide))]
  simp only [r28 h]
lemma r30 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 30 x y z ↔ (y < x) := by
  rw [bit_less (row_eq n m s 30 (.lt 2 1) rfl rfl (by decide))]
lemma r31 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 31 x y z ↔ (¬adj m x y = true) := by
  rw [bit_not (row_eq n m s 31 (.not 8) rfl rfl (by decide))]
  simp only [r8 h]
lemma r32 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 32 x y z ↔ (¬Next m A y ∧ y < x) := by
  rw [bit_and (row_eq n m s 32 (.and 29 30) rfl rfl (by decide))]
  simp only [r29 h, r30 h]
lemma r33 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 33 x y z ↔ (¬adj m x y = true ∧ ¬Next m A y ∧ y < x) := by
  rw [bit_and (row_eq n m s 33 (.and 31 32) rfl rfl (by decide))]
  simp only [r31 h, r32 h]
lemma r34 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 34 x y z ↔ (∃ u : Fin n, ¬adj m x u = true ∧ ¬Next m A u ∧ u < x) := by
  rw [bit_ex2 (row_eq n m s 34 (.ex 2 33) rfl rfl (by decide))]
  simp only [r33 h]
lemma r35 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 35 x y z ↔ (¬∃ u : Fin n, ¬adj m x u = true ∧ ¬Next m A u ∧ u < x) := by
  rw [bit_not (row_eq n m s 35 (.not 34) rfl rfl (by decide))]
  simp only [r34 h]
lemma r36 (h : Rep s A) (x y z : Fin n) : Holds (Out n m s) 36 x y z ↔ (¬Next m A x ∧ ¬∃ u : Fin n, ¬adj m x u = true ∧ ¬Next m A u ∧ u < x) := by
  rw [bit_and (row_eq n m s 36 (.and 26 35) rfl rfl (by decide))]
  simp only [r26 h, r35 h]
end
noncomputable def grow {n : ℕ} (m : ℕ) (s : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Next m (· ∈ s))
noncomputable def stage {n : ℕ} (m : ℕ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | k+1 => grow m (stage m k)
lemma mem_step {n m k : ℕ} (x : Fin n) : x ∈ stage m (k+1) ↔ Next m (· ∈ stage m k) x := by
  classical
  simp [stage,grow]
lemma asc {n : ℕ} (m k : ℕ) : @stage n m k ⊆ stage m (k+1) :=
  fun x hx => (mem_step x).mpr (Or.inl hx)
lemma fixed_succ {n m k : ℕ} (h : @stage n m k = stage m (k+1)) :
    @stage n m (k+1) = stage m (k+2) := congrArg (grow m) h
lemma card_progress {n : ℕ} (m k : ℕ) :
    @stage n m k = stage m (k+1) ∨ k ≤ (@stage n m k).card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    rcases ih with hf | hc
    · exact Or.inl (fixed_succ hf)
    by_cases h : @stage n m k = stage m (k+1)
    · exact Or.inl (fixed_succ h)
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨asc (n:=n) m k,h⟩)
      exact Or.inr (by omega)
lemma fixed_round {n : ℕ} (m : ℕ) : ∀ k, n ≤ k → @stage n m k = stage m (k+1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rcases card_progress (n:=n) m n with h|h
    · exact h
    · apply Finset.eq_of_subset_of_card_le (asc m n)
      exact le_trans (by simpa using (Finset.card_le_univ (@stage n m (n+1)))) h
  | succ k hk ih => exact fixed_succ ih
def Removed (n m x : ℕ) : Prop := ∀ S : ℕ → Bool,
    (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n →
      adj m v a = true → adj m v b = true → adj m v c = true →
      (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true
lemma stage_sound {n m : ℕ} (k : ℕ) : ∀ x : Fin n, x ∈ stage m k → Removed n m x := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
    intro x hx S hs
    rcases (mem_step x).mp hx with hx | hx
    · exact ih x hx S hs
    apply hs x x.isLt
    intro a b c cb ba an ea eb ec
    let va : Fin n := ⟨a,an⟩
    let vb : Fin n := ⟨b,by omega⟩
    let vc : Fin n := ⟨c,by omega⟩
    rcases hx va vb vc cb ba ea eb ec with ha|hb|hc
    · exact Or.inl (ih va ha S hs)
    · exact Or.inr (Or.inl (ih vb hb S hs))
    · exact Or.inr (Or.inr (ih vc hc S hs))
lemma stage_complete {n m k : ℕ} (hk : n ≤ k) (x : Fin n) : Removed n m x ↔ x ∈ stage m k := by
  classical
  refine ⟨?_,stage_sound k x⟩
  intro hr
  let S : ℕ → Bool := fun u => if h : u < n then decide ((⟨u,h⟩ : Fin n) ∈ stage m k) else false
  have test (u : Fin n) : S u = true ↔ u ∈ stage m k := by simp [S,u.isLt]
  apply (test x).mp
  apply hr S
  intro v hv h
  let y : Fin n := ⟨v,hv⟩
  apply (test y).mpr
  rw [fixed_round m k hk]
  apply (mem_step y).mpr
  right
  intro a b c cb ba ea eb ec
  rcases h a b c cb ba a.isLt ea eb ec with ha|hb|hc
  · exact Or.inl ((test a).mp ha)
  · exact Or.inr (Or.inl ((test b).mp hb))
  · exact Or.inr (Or.inr ((test c).mp hc))
lemma sym_adj (m a b : ℕ) : adj m a b = adj m b a := by
  have h : (a != b) = (b != a) := by
    by_cases hab : a = b
    · subst hab; rfl
    · exact Bool.eq_iff_iff.mpr (by simp [bne_iff_ne,ne_comm])
  simp only [adj,pairIdx,h,min_comm a b,max_comm a b]
lemma clear (i : ℕ) : getRel (template.map fun _ => 0) i = 0 := by
  simp only [getRel, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases template[i - 1]? <;> rfl
lemma iterStep (n m k : ℕ) (s : List ℕ) :
    iter n 3 m template (k+1) s = Out n m (iter n 3 m template k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (UniformTemplate.round n 3 m template s)
def states (n m k : ℕ) := iter n 3 m template k (template.map fun _ => 0)
lemma statesRep (n m k : ℕ) : Rep (states n m k) (fun x : Fin n => x ∈ stage m k) := by
  induction k with
  | zero =>
    intro x y z
    change (getRel (template.map fun _ => 0) 25).testBit (pack x y z) = true ↔ x ∈ (∅ : Finset (Fin n))
    rw [clear]
    simp
  | succ k ih =>
    intro x y z
    change Holds (iter n 3 m template (k+1) _) 25 x y z ↔ _
    rw [iterStep]
    exact (r25 (m:=m) ih x y z).trans (mem_step x).symm
lemma packed (n m k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) (x y z : Fin n) :
    Holds (states n m k) 36 x y z ↔
      ¬ Removed n m x ∧ ∀ u : ℕ, u < x → ¬ Removed n m u → adj m u x = true := by
  cases k with
  | zero => omega
  | succ k =>
    change Holds (iter n 3 m template (k+1) _) 36 x y z ↔ _
    rw [iterStep]
    change Holds (Out n m (states n m k)) 36 x y z ↔ _
    rw [r36 (m:=m) (statesRep n m k) x y z]
    have elem (w : Fin n) : Next m (fun u : Fin n => u ∈ stage m k) w ↔ Removed n m w :=
      (mem_step w).symm.trans (stage_complete hk w).symm
    simp only [elem]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro u ux hu
      by_contra no
      exact h ⟨⟨u,lt_trans ux x.isLt⟩,fun e => no ((sym_adj m u x).trans e),hu,ux⟩
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      rintro ⟨u,no,hu,ux⟩
      exact no ((sym_adj m x u).trans (h u ux hu))
lemma repack (n t : ℕ) (hn : 0 < n) (ht : t < n^3) :
    pack (⟨dig n t 1,Nat.mod_lt _ hn⟩ : Fin n) ⟨dig n t 2,Nat.mod_lt _ hn⟩
      ⟨dig n t 3,Nat.mod_lt _ hn⟩ = t := by
  have h3 : t / n / n < n := by
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    simpa [pow_succ] using ht
  simp only [pack,dig,Nat.reduceSub,pow_zero,pow_one,Nat.div_one,pow_two,← Nat.div_div_eq_div_mul,
    Nat.mod_eq_of_lt h3,Nat.mod_add_div]
end PEqualNP.Outside.L_lib_25073_aux

open PEqualNP.Outside.L_lib_25073_aux in
theorem PEqualNP.Outside.L_lib_25073 : ∀ n m k : ℕ, 1 ≤ n → n ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.and 9 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.and 12 17, PEqualNP.UniformTemplate.Rule.and 16 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 8 9, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.or 1 24, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 2 25, PEqualNP.UniformTemplate.Rule.ex 1 27, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 29 30, PEqualNP.UniformTemplate.Rule.and 31 32, PEqualNP.UniformTemplate.Rule.ex 2 33, PEqualNP.UniformTemplate.Rule.not 34, PEqualNP.UniformTemplate.Rule.and 26 35]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let rem : ℕ → Prop := fun x => ∀ S : ℕ → Bool,
    (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → PEqualNP.UniformTemplate.adj m v a = true → PEqualNP.UniformTemplate.adj m v b = true → PEqualNP.UniformTemplate.adj m v c = true →
      (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true
  let lead : ℕ → Prop := fun x => ¬ rem x ∧ ∀ u : ℕ, u < x → ¬ rem u → PEqualNP.UniformTemplate.adj m u x = true
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 36) t = true ↔
      lead (PEqualNP.UniformTemplate.dig n t 1)) := by
  intro n m k hn hk
  dsimp only
  intro t ht
  let x : Fin n := ⟨PEqualNP.UniformTemplate.dig n t 1,Nat.mod_lt _ hn⟩
  let y : Fin n := ⟨PEqualNP.UniformTemplate.dig n t 2,Nat.mod_lt _ hn⟩
  let z : Fin n := ⟨PEqualNP.UniformTemplate.dig n t 3,Nat.mod_lt _ hn⟩
  have hh := packed n m k hn hk x y z
  unfold Holds at hh
  rw [show pack x y z = t from repack n t hn ht] at hh
  exact hh

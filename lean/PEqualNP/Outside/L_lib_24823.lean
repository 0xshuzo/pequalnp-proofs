import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24823_aux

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
          simp [h1, h2, h3]

def pack {n : ℕ} (x y : Fin n) : ℕ := x.val + n * y.val

theorem pack_lt {n : ℕ} (x y : Fin n) : pack x y < n ^ 2 := by
  calc
    _ < n * (y.val + 1) := by rw [Nat.mul_succ]; have := x.isLt; unfold pack; omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ y.isLt

theorem pack_surj {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    ∃ x y : Fin n, pack x y = t := by
  have hy : t / n < n := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [pow_two] using ht)
  exact ⟨⟨_, Nat.mod_lt t hn⟩, ⟨_, hy⟩, Nat.mod_add_div ..⟩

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
  simp [pack, Nat.mul_comm]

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

def T23 : List Rule :=
  [.eq 1 1, .lt 2 1, .ex 2 2, .not 3, .prev 1, .eq 1 2, .prev 23, .not 7, .ex 1 8,
   .not 9, .and 6 7, .ex 1 11, .not 12, .and 2 13, .ex 2 14, .not 15, .or 7 16,
   .and 17 9, .not 1, .and 7 19, .and 18 1, .or 20 21, .or 4 22]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : T23 = T23.take (i - 1) ++ r :: T23.drop i)
    (len : (T23.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 2 m T23 s
    getRel out i = evalRule n 2 m s out r := by
  let l := run n m s (T23.take (i - 1)) []
  let v := evalRule n 2 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 2 m T23 s = run n m s (T23.drop i) (l ++ [v]) := by
    unfold UniformTemplate.round
    conv_lhs => rw [split, List.foldl_append]
    rfl
  obtain ⟨tail, ht⟩ := run_extends n m s (T23.drop i) (l ++ [v])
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

section Bits
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 2 m s o (.prev j)) :
    Holds o i x y ↔ Holds s j x y := by
  unfold Holds
  rw [h]
  rfl

theorem bit_and (h : getRel o i = evalRule n 2 m s o (.and j k)) :
    Holds o i x y ↔ Holds o j x y ∧ Holds o k x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 2 m s o (.or j k)) :
    Holds o i x y ↔ Holds o j x y ∨ Holds o k x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 2 m s o (.not j)) :
    Holds o i x y ↔ ¬ Holds o j x y := by
  unfold Holds
  rw [h]
  simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_less (h : getRel o i = evalRule n 2 m s o (.lt 2 1)) :
    Holds o i x y ↔ y < x := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 2 m s o (.eq 1 2)) :
    Holds o i x y ↔ x = y := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_ex1 (h : getRel o i = evalRule n 2 m s o (.ex 1 j)) :
    Holds o i x y ↔ ∃ v : Fin n, Holds o j v y := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 2 m s o (.ex 2 j)) :
    Holds o i x y ↔ ∃ v : Fin n, Holds o j x v := by
  unfold Holds
  rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y), Bool.true_and, any_vertex, replace2]

theorem bit_eq11 (h : getRel o i = evalRule n 2 m s o (.eq 1 1)) :
    Holds o i x y ↔ True := by
  unfold Holds
  rw [h]
  simp [evalRule, testBit_maskOf, pack_lt]

end Bits

abbrev Mark {n : ℕ} (m : ℕ) (s : List ℕ) (i : ℕ) (x y : Fin n) :=
  Holds (UniformTemplate.round n 2 m T23 s) i x y

theorem iter_succ_round (n r m : ℕ) (rules : List Rule) (j : ℕ) (s : List ℕ) :
    iter n r m rules (j + 1) s = round n r m rules (iter n r m rules j s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    have e1 : iter n r m rules (j + 1 + 1) s = iter n r m rules (j + 1) (round n r m rules s) := rfl
    have e2 : iter n r m rules (j + 1) s = iter n r m rules j (round n r m rules s) := rfl
    calc
      iter n r m rules (j + 1 + 1) s = iter n r m rules (j + 1) (round n r m rules s) := e1
      _ = round n r m rules (iter n r m rules j (round n r m rules s)) := ih (round n r m rules s)
      _ = round n r m rules (iter n r m rules (j + 1) s) := by rw [e2]

section Rows
variable {n m : ℕ} {s : List ℕ} {x y : Fin n}

theorem row1 : Mark m s 1 x y ↔ True :=
  bit_eq11 (row_eq n m s 1 (.eq 1 1) rfl rfl (by decide))

theorem row2 : Mark m s 2 x y ↔ y < x :=
  bit_less (row_eq n m s 2 (.lt 2 1) rfl rfl (by decide))

theorem row3 : Mark m s 3 x y ↔ ∃ v : Fin n, Mark m s 2 x v :=
  bit_ex2 (row_eq n m s 3 (.ex 2 2) rfl rfl (by decide))

theorem row4 : Mark m s 4 x y ↔ ¬ Mark m s 3 x y :=
  bit_not (row_eq n m s 4 (.not 3) rfl rfl (by decide))

theorem row6 : Mark m s 6 x y ↔ x = y :=
  bit_eq12 (row_eq n m s 6 (.eq 1 2) rfl rfl (by decide))

theorem row7 : Mark m s 7 x y ↔ Holds s 23 x y :=
  bit_prev (row_eq n m s 7 (.prev 23) rfl rfl (by decide))

theorem row8 : Mark m s 8 x y ↔ ¬ Mark m s 7 x y :=
  bit_not (row_eq n m s 8 (.not 7) rfl rfl (by decide))

theorem row9 : Mark m s 9 x y ↔ ∃ v : Fin n, Mark m s 8 v y :=
  bit_ex1 (row_eq n m s 9 (.ex 1 8) rfl rfl (by decide))

theorem row11 : Mark m s 11 x y ↔ Mark m s 6 x y ∧ Mark m s 7 x y :=
  bit_and (row_eq n m s 11 (.and 6 7) rfl rfl (by decide))

theorem row12 : Mark m s 12 x y ↔ ∃ v : Fin n, Mark m s 11 v y :=
  bit_ex1 (row_eq n m s 12 (.ex 1 11) rfl rfl (by decide))

theorem row13 : Mark m s 13 x y ↔ ¬ Mark m s 12 x y :=
  bit_not (row_eq n m s 13 (.not 12) rfl rfl (by decide))

theorem row14 : Mark m s 14 x y ↔ Mark m s 2 x y ∧ Mark m s 13 x y :=
  bit_and (row_eq n m s 14 (.and 2 13) rfl rfl (by decide))

theorem row15 : Mark m s 15 x y ↔ ∃ v : Fin n, Mark m s 14 x v :=
  bit_ex2 (row_eq n m s 15 (.ex 2 14) rfl rfl (by decide))

theorem row16 : Mark m s 16 x y ↔ ¬ Mark m s 15 x y :=
  bit_not (row_eq n m s 16 (.not 15) rfl rfl (by decide))

theorem row17 : Mark m s 17 x y ↔ Mark m s 7 x y ∨ Mark m s 16 x y :=
  bit_or (row_eq n m s 17 (.or 7 16) rfl rfl (by decide))

theorem row18 : Mark m s 18 x y ↔ Mark m s 17 x y ∧ Mark m s 9 x y :=
  bit_and (row_eq n m s 18 (.and 17 9) rfl rfl (by decide))

theorem row19 : Mark m s 19 x y ↔ ¬ Mark m s 1 x y :=
  bit_not (row_eq n m s 19 (.not 1) rfl rfl (by decide))

theorem row20 : Mark m s 20 x y ↔ Mark m s 7 x y ∧ Mark m s 19 x y :=
  bit_and (row_eq n m s 20 (.and 7 19) rfl rfl (by decide))

theorem row21 : Mark m s 21 x y ↔ Mark m s 18 x y ∧ Mark m s 1 x y :=
  bit_and (row_eq n m s 21 (.and 18 1) rfl rfl (by decide))

theorem row22 : Mark m s 22 x y ↔ Mark m s 20 x y ∨ Mark m s 21 x y :=
  bit_or (row_eq n m s 22 (.or 20 21) rfl rfl (by decide))

theorem row23 : Mark m s 23 x y ↔ Mark m s 4 x y ∨ Mark m s 22 x y :=
  bit_or (row_eq n m s 23 (.or 4 22) rfl rfl (by decide))

theorem round23_iff (hn : 1 ≤ n) (S : ℕ → Bool)
    (hS : ∀ a b : Fin n, Holds s 23 a b ↔ S (a : ℕ) = true) :
    Mark m s 23 x y ↔
      ((x : ℕ) = 0 ∨ ((S (x : ℕ) = true ∨ ∀ v : Fin n, v < x → S (v : ℕ) = true) ∧
        ∃ v : Fin n, S (v : ℕ) = false)) := by
  have e0 : (∃ v : Fin n, v < x) ↔ (x : ℕ) ≠ 0 := by
    constructor
    · rintro ⟨v, hv⟩
      intro hx
      have hv' : (v : ℕ) < (x : ℕ) := hv
      omega
    · intro hx
      exact ⟨⟨0, hn⟩, by show (0 : ℕ) < (x : ℕ); omega⟩
  have e1 : ∀ z : Fin n, (∃ v : Fin n, v = z ∧ S (v : ℕ) = true) ↔ S (z : ℕ) = true := by
    intro z
    constructor
    · rintro ⟨v, hv, hv'⟩
      subst hv
      exact hv'
    · intro hz
      exact ⟨z, rfl, hz⟩
  have e2 : (¬ ∃ v : Fin n, v < x ∧ S (v : ℕ) = false) ↔
      ∀ v : Fin n, v < x → S (v : ℕ) = true := by
    constructor
    · intro h v hv
      by_contra hns
      exact h ⟨v, hv, Bool.eq_false_of_not_eq_true hns⟩
    · intro h hex
      obtain ⟨v, hv, hv'⟩ := hex
      have hne : ¬S (v : ℕ) = true := by rw [Bool.eq_false_eq_not_eq_true]; exact hv'
      exact hne (h v hv)
  simp [row1, row2, row3, row4, row6, row7, row8, row9, row11, row12, row13, row14,
    row15, row16, row17, row18, row19, row20, row21, row22, row23, hS, e0, e1, e2]

end Rows

end PEqualNP.Outside.L_lib_24823_aux

theorem PEqualNP.Outside.L_lib_24823 : (
  ∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22]
    let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)
    ∀ S : ℕ → Bool,
      (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel s0 23) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
      ∀ t : ℕ, t < n ^ 2 →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 23) t = true ↔
          (PEqualNP.UniformTemplate.dig n t 1 = 0 ∨ ((S (PEqualNP.UniformTemplate.dig n t 1) = true ∨ ∀ u : ℕ, u < PEqualNP.UniformTemplate.dig n t 1 → S u = true) ∧ ∃ u : ℕ, u < n ∧ S u = false)))
  ) := by
  intro n m k hn T s0 s1 S h t ht
  have hs1 : s1 = PEqualNP.UniformTemplate.round n 2 m PEqualNP.Outside.L_lib_24823_aux.T23 s0 :=
    PEqualNP.Outside.L_lib_24823_aux.iter_succ_round n 2 m PEqualNP.Outside.L_lib_24823_aux.T23 k
      (PEqualNP.Outside.L_lib_24823_aux.T23.map fun _ => 0)
  rw [hs1]
  obtain ⟨x, y, hxy⟩ := PEqualNP.Outside.L_lib_24823_aux.pack_surj (by omega) ht
  subst hxy
  have hHyp : ∀ a b : Fin n, PEqualNP.Outside.L_lib_24823_aux.Holds s0 23 a b ↔ S (a : ℕ) = true := by
    intro a b
    have := h (PEqualNP.Outside.L_lib_24823_aux.pack a b) (PEqualNP.Outside.L_lib_24823_aux.pack_lt a b)
    simpa [PEqualNP.Outside.L_lib_24823_aux.Holds, PEqualNP.Outside.L_lib_24823_aux.digit1] using this
  have key : PEqualNP.Outside.L_lib_24823_aux.Mark m s0 23 x y ↔
      ((x : ℕ) = 0 ∨ ((S (x : ℕ) = true ∨ ∀ v : Fin n, v < x → S (v : ℕ) = true) ∧
        ∃ v : Fin n, S (v : ℕ) = false)) :=
    PEqualNP.Outside.L_lib_24823_aux.round23_iff hn S hHyp
  have conv1 : (∀ u : ℕ, u < (x : ℕ) → S u = true) ↔ ∀ v : Fin n, v < x → S (v : ℕ) = true := by
    constructor
    · intro H v hv
      exact H (v : ℕ) hv
    · intro H u hu
      exact H ⟨u, by omega⟩ hu
  have conv2 : (∃ u : ℕ, u < n ∧ S u = false) ↔ ∃ v : Fin n, S (v : ℕ) = false := by
    constructor
    · rintro ⟨u, hu, hu'⟩
      exact ⟨⟨u, hu⟩, hu'⟩
    · rintro ⟨v, hv⟩
      exact ⟨(v : ℕ), v.isLt, hv⟩
  simp only [PEqualNP.Outside.L_lib_24823_aux.digit1, conv1, conv2]
  exact key

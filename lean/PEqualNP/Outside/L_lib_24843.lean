import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24843_aux

open PEqualNP.UniformTemplate

private theorem testBit_foldMask (p : ℕ → Bool) (t : ℕ) (l : List ℕ) (m : ℕ) :
    Nat.testBit (l.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) m) t =
      (m.testBit t || l.any (fun i => decide (i = t) && p i)) := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    by_cases hi : p i = true
    · simp [hi, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    · simp [hi]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  rw [maskOf, testBit_foldMask]
  apply Bool.eq_iff_iff.mpr
  simp

theorem testBit_maskOf_of_lt {N t : ℕ} (p : ℕ → Bool) (ht : t < N) :
    Nat.testBit (maskOf N p) t = p t := by
  simp [testBit_maskOf, ht]

def pack (n : ℕ) (x y : Fin n) : ℕ := (x : ℕ) + n * (y : ℕ)

theorem pack_lt (n : ℕ) (x y : Fin n) : pack n x y < n ^ 2 := by
  unfold pack
  have hx := x.isLt
  have hy := y.isLt
  calc (x : ℕ) + n * (y : ℕ) < n * ((y : ℕ) + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * n := Nat.mul_le_mul_left n hy
    _ = n ^ 2 := (sq n).symm

theorem pack_div (n : ℕ) (x y : Fin n) : pack n x y / n = (y : ℕ) := by
  unfold pack
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt), Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem dig_pack1 (n : ℕ) (x y : Fin n) : dig n (pack n x y) 1 = (x : ℕ) := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

theorem dig_pack2 (n : ℕ) (x y : Fin n) : dig n (pack n x y) 2 = (y : ℕ) := by
  simp [dig, pack_div, Nat.mod_eq_of_lt y.isLt]

theorem dig_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n :=
  Nat.mod_lt _ hn

theorem pack_unpack {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    pack n ⟨dig n t 1, dig_lt hn t 1⟩ ⟨dig n t 2, dig_lt hn t 2⟩ = t := by
  have hy : t / n < n := (Nat.div_lt_iff_lt_mul hn).2 (by simpa [sq] using ht)
  simp only [pack, dig, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide, pow_zero,
    pow_one, Nat.div_one]
  rw [Nat.mod_eq_of_lt hy]
  exact Nat.mod_add_div t n

theorem setDig_pack1 (n : ℕ) (x y v : Fin n) :
    setDig n (pack n x y) 1 v = pack n v y := by
  rw [setDig, dig_pack1]
  simp only [show 1 - 1 = 0 by decide, pow_zero, Nat.mul_one, pack]
  omega

theorem setDig_pack2 (n : ℕ) (x y v : Fin n) :
    setDig n (pack n x y) 2 v = pack n x v := by
  rw [setDig, dig_pack2]
  simp only [show 2 - 1 = 1 by decide, pow_one, Nat.mul_comm (y : ℕ) n,
    Nat.mul_comm (v : ℕ) n, pack]
  omega

abbrev grow (n r m : ℕ) (prv cur : List Nat) (rules : List Rule) : List Nat :=
  rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur

theorem grow_get (n r m : ℕ) (prv cur : List Nat) (rules : List Rule)
    (i : ℕ) (h : i < cur.length) : (grow n r m prv cur rules)[i]? = cur[i]? := by
  induction rules generalizing cur with
  | nil => rfl
  | cons rl rs ih =>
    change (grow n r m prv (cur ++ [evalRule n r m prv cur rl]) rs)[i]? = cur[i]?
    rw [ih _ (by simp; omega), List.getElem?_append_left h]

def Earlier (j : ℕ) : Rule → Prop
  | .and i k | .or i k => (1 ≤ i ∧ i ≤ j) ∧ (1 ≤ k ∧ k ≤ j)
  | .ex _ i | .not i => 1 ≤ i ∧ i ≤ j
  | _ => True

theorem eval_grow (n r m : ℕ) (prv cur : List Nat) (rules : List Rule)
    (rl : Rule) (h : Earlier cur.length rl) :
    evalRule n r m prv (grow n r m prv cur rules) rl = evalRule n r m prv cur rl := by
  have hget (i : ℕ) (hi : 1 ≤ i ∧ i ≤ cur.length) :
      getRel (grow n r m prv cur rules) i = getRel cur i := by
    simp only [getRel, List.getD_eq_getElem?_getD, grow_get n r m prv cur rules (i-1) (by omega)]
  cases rl <;> simp only [Earlier] at h <;> simp only [evalRule]
  · rw [hget _ h.1, hget _ h.2]
  · rw [hget _ h.1, hget _ h.2]
  · rw [hget _ h]
  · rw [hget _ h]

theorem grow_rule (n r m : ℕ) (prv cur : List Nat) (rules : List Rule)
    (j : ℕ) (rl : Rule) (h : rules[j]? = some rl) (he : Earlier (cur.length + j) rl) :
    (grow n r m prv cur rules)[cur.length + j]? =
      some (evalRule n r m prv (grow n r m prv cur rules) rl) := by
  induction rules generalizing cur j with
  | nil => simp at h
  | cons hd rs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst hd
      let cur' := cur ++ [evalRule n r m prv cur rl]
      change (grow n r m prv cur' rs)[cur.length]? =
        some (evalRule n r m prv (grow n r m prv cur' rs) rl)
      have hp : cur.length < cur'.length := by simp [cur']
      rw [grow_get n r m prv cur' rs _ hp]
      have hcur : cur'[cur.length]? = some (evalRule n r m prv cur rl) := by
        simp [cur']
      rw [hcur]
      exact congrArg some (eval_grow n r m prv cur (rl :: rs) rl he).symm
    | succ j =>
      let cur' := cur ++ [evalRule n r m prv cur hd]
      have hj : cur'.length + j = cur.length + (j + 1) := by simp [cur']; omega
      change (grow n r m prv cur' rs)[cur.length + (j+1)]? = _
      rw [← hj]
      exact ih cur' j h (hj ▸ he)

theorem roundRule (n r m : ℕ) (rules : List Rule) (prv : List Nat) (j : ℕ) (rl : Rule)
    (h : rules[j]? = some rl) (he : Earlier j rl) :
    getRel (round n r m rules prv) (j+1) = evalRule n r m prv (round n r m rules prv) rl := by
  have hw := grow_rule n r m prv [] rules j rl h (by simpa using he)
  simp only [List.length_nil, Nat.zero_add] at hw
  simp only [getRel, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
  change ((grow n r m prv [] rules)[j]?).getD 0 = _
  rw [hw]
  rfl

def holds {n : ℕ} (l : List Nat) (i : ℕ) (x y : Fin n) : Prop :=
  (getRel l i).testBit (pack n x y) = true

theorem round_prev (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.prev i)) (x y : Fin n) :
    holds (round n 2 m rules prv) (j+1) x y ↔ holds prv i x y := by
  simp only [holds, roundRule n 2 m rules prv j (.prev i) h trivial, evalRule]

theorem round_and (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i k : ℕ)
    (h : rules[j]? = some (.and i k)) (hi : 1 ≤ i ∧ i ≤ j) (hk : 1 ≤ k ∧ k ≤ j)
    (x y : Fin n) : holds (round n 2 m rules prv) (j+1) x y ↔
    holds (round n 2 m rules prv) i x y ∧ holds (round n 2 m rules prv) k x y := by
  simp only [holds, roundRule n 2 m rules prv j (.and i k) h ⟨hi,hk⟩,
    evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem round_or (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i k : ℕ)
    (h : rules[j]? = some (.or i k)) (hi : 1 ≤ i ∧ i ≤ j) (hk : 1 ≤ k ∧ k ≤ j)
    (x y : Fin n) : holds (round n 2 m rules prv) (j+1) x y ↔
    holds (round n 2 m rules prv) i x y ∨ holds (round n 2 m rules prv) k x y := by
  simp only [holds, roundRule n 2 m rules prv j (.or i k) h ⟨hi,hk⟩,
    evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem round_not (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.not i)) (hi : 1 ≤ i ∧ i ≤ j) (x y : Fin n) :
    holds (round n 2 m rules prv) (j+1) x y ↔ ¬ holds (round n 2 m rules prv) i x y := by
  simp only [holds, roundRule n 2 m rules prv j (.not i) h hi, evalRule,
    Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (pack_lt n x y)]
  cases (getRel (round n 2 m rules prv) i).testBit (pack n x y) <;> decide

theorem round_ex_digit (n m : ℕ) (rules : List Rule) (l : List Nat) (j a i : ℕ)
    (h : rules[j]? = some (.ex a i)) (hi : 1 ≤ i ∧ i ≤ j) (x y : Fin n) :
    holds (round n 2 m rules l) (j + 1) x y ↔ ∃ v : Fin n,
      Nat.testBit (getRel (round n 2 m rules l) i) (setDig n (pack n x y) a v) = true := by
  unfold holds
  rw [roundRule n 2 m rules l j (.ex a i) h hi]
  rw [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y), List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hbit⟩
    exact ⟨⟨v, List.mem_range.mp hv⟩, hbit⟩
  · rintro ⟨v, hbit⟩
    exact ⟨v, List.mem_range.mpr v.isLt, hbit⟩

theorem round_ex1 (n m : ℕ) (rules : List Rule) (l : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 1 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y : Fin n) :
    holds (round n 2 m rules l) (j + 1) x y ↔
      ∃ v : Fin n, holds (round n 2 m rules l) i v y := by
  simpa only [holds, setDig_pack1] using round_ex_digit n m rules l j 1 i h hi x y

theorem round_ex2 (n m : ℕ) (rules : List Rule) (l : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 2 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y : Fin n) :
    holds (round n 2 m rules l) (j + 1) x y ↔
      ∃ v : Fin n, holds (round n 2 m rules l) i x v := by
  simpa only [holds, setDig_pack2] using round_ex_digit n m rules l j 2 i h hi x y

theorem iter_succ_right (n r m : ℕ) (T : List Rule) (k : ℕ) (l : List Nat) :
    UniformTemplate.iter n r m T (k + 1) l =
      round n r m T (UniformTemplate.iter n r m T k l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => exact ih _

theorem not_holds_empty (n : ℕ) (T : List Rule) (i : ℕ) (x y : Fin n) :
    ¬ holds (T.map fun _ => 0) i x y := by
  unfold holds getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i-1]? <;> simp

def rules : List Rule := [.eq 1 1, .lt 2 1, .ex 2 2, .not 3, .prev 1, .eq 1 2, .prev 23, .not 7, .ex 1 8, .not 9, .and 6 7, .ex 1 11, .not 12, .and 2 13, .ex 2 14, .not 15, .or 7 16, .and 17 9, .not 1, .and 7 19, .and 18 1, .or 20 21, .or 4 22, .prev 41, .not 24, .ex 1 25, .not 26, .and 6 24, .ex 1 28, .not 29, .and 2 30, .ex 2 31, .not 32, .or 24 33, .and 34 26, .and 1 10, .not 36, .and 24 37, .and 35 36, .or 38 39, .or 4 40, .and 36 27, .and 42 5]

def tick (n a : ℕ) : ℕ := if n ≤ a then 1 else a + 1

def cA (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => tick n (cA n k)

def cB (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if n ≤ cA n k then tick n (cB n k) else max (cB n k) 1

structure Rep (n : ℕ) (l : List Nat) (k : ℕ) : Prop where
  r1 : ∀ x y : Fin n, holds l 1 x y ↔ 1 ≤ k
  r23 : ∀ x y : Fin n, holds l 23 x y ↔ (x : ℕ) < cA n k
  r41 : ∀ x y : Fin n, holds l 41 x y ↔ (x : ℕ) < cB n k

theorem ex_lt_iff {n : ℕ} (hn : 0 < n) (x : Fin n) :
    (∃ v : Fin n, (v : ℕ) < (x : ℕ)) ↔ 0 < (x : ℕ) := by
  constructor
  · rintro ⟨v, hv⟩
    omega
  · intro h
    exact ⟨⟨0, hn⟩, h⟩

theorem ex_not_lt_iff {n : ℕ} (a : ℕ) : (∃ v : Fin n, ¬ (v : ℕ) < a) ↔ a < n := by
  constructor
  · rintro ⟨v, hv⟩
    have := v.isLt
    omega
  · intro h
    exact ⟨⟨a, h⟩, Nat.lt_irrefl a⟩

theorem ex_lt_not_lt_iff {n : ℕ} (x : Fin n) (a : ℕ) :
    (∃ v : Fin n, (v : ℕ) < (x : ℕ) ∧ ¬ (v : ℕ) < a) ↔ a < (x : ℕ) := by
  constructor
  · rintro ⟨v, hv1, hv2⟩
    omega
  · intro h
    have := x.isLt
    exact ⟨⟨a, by omega⟩, h, Nat.lt_irrefl a⟩

theorem ex_eq_iff {n : ℕ} (y : Fin n) (c : ℕ) :
    (∃ v : Fin n, (v : ℕ) = (y : ℕ) ∧ (v : ℕ) < c) ↔ (y : ℕ) < c := by
  constructor
  · rintro ⟨v, h1, h2⟩
    omega
  · intro h
    exact ⟨y, rfl, h⟩

set_option maxHeartbeats 4000000 in
theorem rep_round {n m : ℕ} (hn : 0 < n) {l : List Nat} {k : ℕ} (hprev : Rep n l k) :
    Rep n (round n 2 m rules l) (k + 1) ∧
    (∀ x y : Fin n, holds (round n 2 m rules l) 43 x y ↔
      (n ≤ cA n k ∧ n ≤ cB n k ∧ 1 ≤ k)) := by
  have q1 (x y : Fin n) : holds (round n 2 m rules l) 1 x y ↔ True := by
    unfold holds
    rw [roundRule n 2 m rules l 0 (.eq 1 1) rfl trivial]
    simp [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y)]
  have q2 (x y : Fin n) : holds (round n 2 m rules l) 2 x y ↔ (y : ℕ) < (x : ℕ) := by
    unfold holds
    rw [roundRule n 2 m rules l 1 (.lt 2 1) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y), dig_pack1, dig_pack2,
      decide_eq_true_eq]
  have q3 (x y : Fin n) : holds (round n 2 m rules l) 3 x y ↔ 0 < (x : ℕ) := by
    rw [round_ex2 n m rules l 2 2 rfl (by decide) x y]
    simp only [q2]
    exact ex_lt_iff hn x
  have q4 (x y : Fin n) : holds (round n 2 m rules l) 4 x y ↔ ¬ 0 < (x : ℕ) := by
    rw [round_not n m rules l 3 3 rfl (by decide) x y]
    simp only [q3]
  have q5 (x y : Fin n) : holds (round n 2 m rules l) 5 x y ↔ 1 ≤ k :=
    (round_prev n m rules l 4 1 rfl x y).trans (hprev.r1 x y)
  have q6 (x y : Fin n) : holds (round n 2 m rules l) 6 x y ↔ (x : ℕ) = (y : ℕ) := by
    unfold holds
    rw [roundRule n 2 m rules l 5 (.eq 1 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y), dig_pack1, dig_pack2,
      beq_iff_eq]
  have q7 (x y : Fin n) : holds (round n 2 m rules l) 7 x y ↔ (x : ℕ) < cA n k :=
    (round_prev n m rules l 6 23 rfl x y).trans (hprev.r23 x y)
  have q8 (x y : Fin n) : holds (round n 2 m rules l) 8 x y ↔ ¬ (x : ℕ) < cA n k := by
    rw [round_not n m rules l 7 7 rfl (by decide) x y]
    simp only [q7]
  have q9 (x y : Fin n) : holds (round n 2 m rules l) 9 x y ↔ cA n k < n := by
    rw [round_ex1 n m rules l 8 8 rfl (by decide) x y]
    simp only [q8]
    exact ex_not_lt_iff _
  have q10 (x y : Fin n) : holds (round n 2 m rules l) 10 x y ↔ ¬ cA n k < n := by
    rw [round_not n m rules l 9 9 rfl (by decide) x y]
    simp only [q9]
  have q11 (x y : Fin n) : holds (round n 2 m rules l) 11 x y ↔
      ((x : ℕ) = (y : ℕ) ∧ (x : ℕ) < cA n k) := by
    rw [round_and n m rules l 10 6 7 rfl (by decide) (by decide) x y]
    simp only [q6, q7]
  have q12 (x y : Fin n) : holds (round n 2 m rules l) 12 x y ↔ (y : ℕ) < cA n k := by
    rw [round_ex1 n m rules l 11 11 rfl (by decide) x y]
    simp only [q11]
    exact ex_eq_iff y _
  have q13 (x y : Fin n) : holds (round n 2 m rules l) 13 x y ↔ ¬ (y : ℕ) < cA n k := by
    rw [round_not n m rules l 12 12 rfl (by decide) x y]
    simp only [q12]
  have q14 (x y : Fin n) : holds (round n 2 m rules l) 14 x y ↔
      ((y : ℕ) < (x : ℕ) ∧ ¬ (y : ℕ) < cA n k) := by
    rw [round_and n m rules l 13 2 13 rfl (by decide) (by decide) x y]
    simp only [q2, q13]
  have q15 (x y : Fin n) : holds (round n 2 m rules l) 15 x y ↔ cA n k < (x : ℕ) := by
    rw [round_ex2 n m rules l 14 14 rfl (by decide) x y]
    simp only [q14]
    exact ex_lt_not_lt_iff x _
  have q16 (x y : Fin n) : holds (round n 2 m rules l) 16 x y ↔ ¬ cA n k < (x : ℕ) := by
    rw [round_not n m rules l 15 15 rfl (by decide) x y]
    simp only [q15]
  have q17 (x y : Fin n) : holds (round n 2 m rules l) 17 x y ↔
      ((x : ℕ) < cA n k ∨ ¬ cA n k < (x : ℕ)) := by
    rw [round_or n m rules l 16 7 16 rfl (by decide) (by decide) x y]
    simp only [q7, q16]
  have q18 (x y : Fin n) : holds (round n 2 m rules l) 18 x y ↔
      (((x : ℕ) < cA n k ∨ ¬ cA n k < (x : ℕ)) ∧ cA n k < n) := by
    rw [round_and n m rules l 17 17 9 rfl (by decide) (by decide) x y]
    simp only [q17, q9]
  have q19 (x y : Fin n) : holds (round n 2 m rules l) 19 x y ↔ False := by
    rw [round_not n m rules l 18 1 rfl (by decide) x y]
    simp only [q1, not_true_eq_false]
  have q20 (x y : Fin n) : holds (round n 2 m rules l) 20 x y ↔ False := by
    rw [round_and n m rules l 19 7 19 rfl (by decide) (by decide) x y]
    simp only [q19, and_false]
  have q21 (x y : Fin n) : holds (round n 2 m rules l) 21 x y ↔
      (((x : ℕ) < cA n k ∨ ¬ cA n k < (x : ℕ)) ∧ cA n k < n) := by
    rw [round_and n m rules l 20 18 1 rfl (by decide) (by decide) x y]
    simp only [q18, q1, and_true]
  have q22 (x y : Fin n) : holds (round n 2 m rules l) 22 x y ↔
      (((x : ℕ) < cA n k ∨ ¬ cA n k < (x : ℕ)) ∧ cA n k < n) := by
    rw [round_or n m rules l 21 20 21 rfl (by decide) (by decide) x y]
    simp only [q20, q21, false_or]
  have q23 (x y : Fin n) : holds (round n 2 m rules l) 23 x y ↔ (x : ℕ) < cA n (k + 1) := by
    rw [round_or n m rules l 22 4 22 rfl (by decide) (by decide) x y]
    simp only [q4, q22, cA, tick]
    split_ifs <;> omega
  have q24 (x y : Fin n) : holds (round n 2 m rules l) 24 x y ↔ (x : ℕ) < cB n k :=
    (round_prev n m rules l 23 41 rfl x y).trans (hprev.r41 x y)
  have q25 (x y : Fin n) : holds (round n 2 m rules l) 25 x y ↔ ¬ (x : ℕ) < cB n k := by
    rw [round_not n m rules l 24 24 rfl (by decide) x y]
    simp only [q24]
  have q26 (x y : Fin n) : holds (round n 2 m rules l) 26 x y ↔ cB n k < n := by
    rw [round_ex1 n m rules l 25 25 rfl (by decide) x y]
    simp only [q25]
    exact ex_not_lt_iff _
  have q27 (x y : Fin n) : holds (round n 2 m rules l) 27 x y ↔ ¬ cB n k < n := by
    rw [round_not n m rules l 26 26 rfl (by decide) x y]
    simp only [q26]
  have q28 (x y : Fin n) : holds (round n 2 m rules l) 28 x y ↔
      ((x : ℕ) = (y : ℕ) ∧ (x : ℕ) < cB n k) := by
    rw [round_and n m rules l 27 6 24 rfl (by decide) (by decide) x y]
    simp only [q6, q24]
  have q29 (x y : Fin n) : holds (round n 2 m rules l) 29 x y ↔ (y : ℕ) < cB n k := by
    rw [round_ex1 n m rules l 28 28 rfl (by decide) x y]
    simp only [q28]
    exact ex_eq_iff y _
  have q30 (x y : Fin n) : holds (round n 2 m rules l) 30 x y ↔ ¬ (y : ℕ) < cB n k := by
    rw [round_not n m rules l 29 29 rfl (by decide) x y]
    simp only [q29]
  have q31 (x y : Fin n) : holds (round n 2 m rules l) 31 x y ↔
      ((y : ℕ) < (x : ℕ) ∧ ¬ (y : ℕ) < cB n k) := by
    rw [round_and n m rules l 30 2 30 rfl (by decide) (by decide) x y]
    simp only [q2, q30]
  have q32 (x y : Fin n) : holds (round n 2 m rules l) 32 x y ↔ cB n k < (x : ℕ) := by
    rw [round_ex2 n m rules l 31 31 rfl (by decide) x y]
    simp only [q31]
    exact ex_lt_not_lt_iff x _
  have q33 (x y : Fin n) : holds (round n 2 m rules l) 33 x y ↔ ¬ cB n k < (x : ℕ) := by
    rw [round_not n m rules l 32 32 rfl (by decide) x y]
    simp only [q32]
  have q34 (x y : Fin n) : holds (round n 2 m rules l) 34 x y ↔
      ((x : ℕ) < cB n k ∨ ¬ cB n k < (x : ℕ)) := by
    rw [round_or n m rules l 33 24 33 rfl (by decide) (by decide) x y]
    simp only [q24, q33]
  have q35 (x y : Fin n) : holds (round n 2 m rules l) 35 x y ↔
      (((x : ℕ) < cB n k ∨ ¬ cB n k < (x : ℕ)) ∧ cB n k < n) := by
    rw [round_and n m rules l 34 34 26 rfl (by decide) (by decide) x y]
    simp only [q34, q26]
  have q36 (x y : Fin n) : holds (round n 2 m rules l) 36 x y ↔ ¬ cA n k < n := by
    rw [round_and n m rules l 35 1 10 rfl (by decide) (by decide) x y]
    simp only [q1, q10, true_and]
  have q37 (x y : Fin n) : holds (round n 2 m rules l) 37 x y ↔ ¬ ¬ cA n k < n := by
    rw [round_not n m rules l 36 36 rfl (by decide) x y]
    simp only [q36]
  have q38 (x y : Fin n) : holds (round n 2 m rules l) 38 x y ↔
      ((x : ℕ) < cB n k ∧ ¬ ¬ cA n k < n) := by
    rw [round_and n m rules l 37 24 37 rfl (by decide) (by decide) x y]
    simp only [q24, q37]
  have q39 (x y : Fin n) : holds (round n 2 m rules l) 39 x y ↔
      ((((x : ℕ) < cB n k ∨ ¬ cB n k < (x : ℕ)) ∧ cB n k < n) ∧ ¬ cA n k < n) := by
    rw [round_and n m rules l 38 35 36 rfl (by decide) (by decide) x y]
    simp only [q35, q36]
  have q40 (x y : Fin n) : holds (round n 2 m rules l) 40 x y ↔
      (((x : ℕ) < cB n k ∧ ¬ ¬ cA n k < n) ∨
        ((((x : ℕ) < cB n k ∨ ¬ cB n k < (x : ℕ)) ∧ cB n k < n) ∧ ¬ cA n k < n)) := by
    rw [round_or n m rules l 39 38 39 rfl (by decide) (by decide) x y]
    simp only [q38, q39]
  have q41 (x y : Fin n) : holds (round n 2 m rules l) 41 x y ↔ (x : ℕ) < cB n (k + 1) := by
    rw [round_or n m rules l 40 4 40 rfl (by decide) (by decide) x y]
    simp only [q4, q40, cB, tick]
    split_ifs <;> omega
  have q42 (x y : Fin n) : holds (round n 2 m rules l) 42 x y ↔
      (¬ cA n k < n ∧ ¬ cB n k < n) := by
    rw [round_and n m rules l 41 36 27 rfl (by decide) (by decide) x y]
    simp only [q36, q27]
  have q43 (x y : Fin n) : holds (round n 2 m rules l) 43 x y ↔
      ((¬ cA n k < n ∧ ¬ cB n k < n) ∧ 1 ≤ k) := by
    rw [round_and n m rules l 42 42 5 rfl (by decide) (by decide) x y]
    simp only [q42, q5]
  refine ⟨⟨fun x y => ?_, q23, q41⟩, fun x y => ?_⟩
  · rw [q1]
    exact ⟨fun _ => by omega, fun _ => trivial⟩
  · rw [q43]
    omega

theorem rep_iter (n m : ℕ) (hn : 0 < n) (k : ℕ) :
    Rep n (UniformTemplate.iter n 2 m rules k (rules.map fun _ => 0)) k := by
  induction k with
  | zero =>
    change Rep n (rules.map fun _ => 0) 0
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · exact iff_of_false (not_holds_empty n rules 1 x y) (by omega)
    · exact iff_of_false (not_holds_empty n rules 23 x y) (by simp [cA])
    · exact iff_of_false (not_holds_empty n rules 41 x y) (by simp [cB])
  | succ k hk =>
    rw [iter_succ_right]
    exact (rep_round (m := m) hn hk).1

theorem step_mod {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (j % n + 1 < n ∧ (j + 1) % n = j % n + 1 ∧ (j + 1) / n = j / n) ∨
    (j % n + 1 = n ∧ (j + 1) % n = 0 ∧ (j + 1) / n = j / n + 1) := by
  have h1 := Nat.div_add_mod j n
  have h2 := Nat.mod_lt j hn
  rcases Nat.lt_or_ge (j % n + 1) n with h | h
  · left
    have he : j + 1 = (j % n + 1) + n * (j / n) := by omega
    refine ⟨h, ?_, ?_⟩
    · rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    · rw [he, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h, Nat.zero_add]
  · right
    have he1 : j % n + 1 = n := by omega
    have he : j + 1 = n * (j / n + 1) := by rw [Nat.mul_succ]; omega
    refine ⟨he1, ?_, ?_⟩
    · rw [he, Nat.mul_mod_right]
    · rw [he, Nat.mul_div_cancel_left _ hn]

theorem closed {n : ℕ} (hn : 0 < n) (j : ℕ) :
    cA n (j + 1) = j % n + 1 ∧ cB n (j + 1) = j / n % n + 1 := by
  induction j with
  | zero =>
    have h0 : ¬ n ≤ 0 := by omega
    simp [cA, cB, tick, h0]
  | succ j ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have hA : cA n (j + 1 + 1) = tick n (cA n (j + 1)) := rfl
    have hB : cB n (j + 1 + 1) =
        if n ≤ cA n (j + 1) then tick n (cB n (j + 1)) else max (cB n (j + 1)) 1 := rfl
    rw [hA, hB, ihA, ihB]
    rcases step_mod hn j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hnle : ¬ n ≤ j % n + 1 := by omega
      rw [h2, h3, ite_eq_right hnle]
      unfold tick
      rw [ite_eq_right hnle]
      omega
    · have hle : n ≤ j % n + 1 := by omega
      rw [h2, h3, ite_eq_left hle]
      unfold tick
      rw [ite_eq_left hle]
      refine ⟨rfl, ?_⟩
      rcases step_mod hn (j / n) with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
      · rw [ite_eq_right (by omega), g2]
      · rw [ite_eq_left (by omega), g2]

theorem arith_core {n r s p : ℕ} (hn : 0 < n) (hr : r < n) (hs : s < n) :
    (n ≤ r + 1 ∧ n ≤ s + 1) ↔ n ^ 2 ∣ (r + n * s + 1) + n ^ 2 * p := by
  have hnn : n * (n - 1) + n = n ^ 2 := by
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hsle : n * s ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  rw [Nat.dvd_add_left (dvd_mul_right _ _)]
  constructor
  · rintro ⟨h1, h2⟩
    have es : s = n - 1 := by omega
    have : r + n * s + 1 = n ^ 2 := by
      rw [es]
      omega
    rw [this]
  · intro hd
    have hpos : 0 < r + n * s + 1 := by omega
    have hle := Nat.le_of_dvd hpos hd
    have heq : r + n * s + 1 = n ^ 2 := by omega
    have es : s = n - 1 := by
      by_contra hne
      have hs1 : s + 1 ≤ n - 1 := by omega
      have hm := Nat.mul_le_mul_left n hs1
      rw [Nat.mul_succ] at hm
      omega
    rw [es] at heq
    omega

theorem final_arith {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (n ≤ j % n + 1 ∧ n ≤ j / n % n + 1) ↔ n ^ 2 ∣ j + 1 := by
  have h1 := Nat.div_add_mod j n
  have h2 := Nat.div_add_mod (j / n) n
  have hj : j + 1 = (j % n + n * (j / n % n) + 1) + n ^ 2 * (j / n / n) := by
    calc j + 1 = n * (j / n) + j % n + 1 := by omega
      _ = n * (n * (j / n / n) + j / n % n) + j % n + 1 := by rw [h2]
      _ = (j % n + n * (j / n % n) + 1) + n ^ 2 * (j / n / n) := by ring
  rw [hj]
  exact arith_core hn (Nat.mod_lt j hn) (Nat.mod_lt (j / n) hn)

theorem main (n m k : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : t < n ^ 2) :
    (Nat.testBit (getRel (UniformTemplate.iter n 2 m rules k (rules.map fun _ => 0)) 43) t = true
      ↔ (2 ≤ k ∧ n ^ 2 ∣ (k - 1))) := by
  have hn0 : 0 < n := hn
  cases k with
  | zero =>
    change Nat.testBit (getRel (rules.map fun _ => 0) 43) t = true ↔ _
    have h0 : getRel (rules.map fun _ => (0 : ℕ)) 43 = 0 := rfl
    rw [h0]
    simp
  | succ j =>
    rw [iter_succ_right]
    have hrep := rep_iter n m hn0 j
    have h43 := (rep_round (m := m) hn0 hrep).2
    have hp : pack n ⟨dig n t 1, dig_lt hn0 t 1⟩ ⟨dig n t 2, dig_lt hn0 t 2⟩ = t :=
      pack_unpack hn0 ht
    have hx := h43 ⟨dig n t 1, dig_lt hn0 t 1⟩ ⟨dig n t 2, dig_lt hn0 t 2⟩
    unfold holds at hx
    rw [hp] at hx
    rw [hx]
    cases j with
    | zero =>
      simp only [cA]
      omega
    | succ i =>
      obtain ⟨hA, hB⟩ := closed hn0 i
      rw [hA, hB, Nat.add_sub_cancel, ← final_arith hn0 i]
      omega

end PEqualNP.Outside.L_lib_24843_aux

theorem PEqualNP.Outside.L_lib_24843 : (
  ∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.and 6 24, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.or 24 33, PEqualNP.UniformTemplate.Rule.and 34 26, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 24 37, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.or 38 39, PEqualNP.UniformTemplate.Rule.or 4 40, PEqualNP.UniformTemplate.Rule.and 36 27, PEqualNP.UniformTemplate.Rule.and 42 5]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 43) t = true ↔ (2 ≤ k ∧ n ^ 2 ∣ (k - 1)))
  ) := by
  intro n m k hn T s t ht
  exact PEqualNP.Outside.L_lib_24843_aux.main n m k hn t ht

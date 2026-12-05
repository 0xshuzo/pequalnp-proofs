import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24875_aux

open PEqualNP.UniformTemplate

theorem testBit_foldMask (p : ℕ → Bool) (t : ℕ) (l : List ℕ) (m : ℕ) :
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
  rw [pow_two]
  unfold pack
  calc (x : ℕ) + n * (y : ℕ) < n * ((y : ℕ) + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * n := Nat.mul_le_mul_left n y.isLt

theorem pack_div (n : ℕ) (x y : Fin n) : pack n x y / n = (y : ℕ) := by
  rw [pack, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt),
    Nat.div_eq_of_lt x.isLt, Nat.zero_add]

@[simp] theorem dig_pack1 (n : ℕ) (x y : Fin n) : dig n (pack n x y) 1 = (x : ℕ) := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

@[simp] theorem dig_pack2 (n : ℕ) (x y : Fin n) : dig n (pack n x y) 2 = (y : ℕ) := by
  simp [dig, pack_div, Nat.mod_eq_of_lt y.isLt]

theorem dig_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n :=
  Nat.mod_lt _ hn

theorem pack_unpack {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 2) :
    pack n ⟨dig n t 1, dig_lt hn t 1⟩ ⟨dig n t 2, dig_lt hn t 2⟩ = t := by
  have hz : t / n < n :=
    (Nat.div_lt_iff_lt_mul hn).2 (by simpa [pow_two] using ht)
  simp only [pack, dig, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide,
    pow_zero, pow_one, Nat.div_one]
  rw [Nat.mod_eq_of_lt hz, Nat.mod_add_div]

@[simp] theorem setDig_pack1 (n : ℕ) (x y v : Fin n) :
    setDig n (pack n x y) 1 v = pack n v y := by
  rw [setDig, dig_pack1]
  simp only [show 1 - 1 = 0 by decide, pow_zero, Nat.mul_one, pack]
  omega

@[simp] theorem setDig_pack2 (n : ℕ) (x y v : Fin n) :
    setDig n (pack n x y) 2 v = pack n x v := by
  rw [setDig, dig_pack2]
  simp only [show 2 - 1 = 1 by decide, pow_one,
    Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n, pack]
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

end PEqualNP.Outside.L_lib_24875_aux

namespace PEqualNP.Outside.L_lib_24875_aux

open PEqualNP.UniformTemplate

def rules : List Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.and 24 5, PEqualNP.UniformTemplate.Rule.prev 27, PEqualNP.UniformTemplate.Rule.or 26 25, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.prev 34, PEqualNP.UniformTemplate.Rule.prev 33, PEqualNP.UniformTemplate.Rule.and 29 28, PEqualNP.UniformTemplate.Rule.and 30 27, PEqualNP.UniformTemplate.Rule.or 31 32, PEqualNP.UniformTemplate.Rule.not 33]

structure State (n : ℕ) where
  one : Fin n → Fin n → Prop
  p : Fin n → Fin n → Prop
  q : Fin n → Fin n → Prop
  a : Fin n → Fin n → Prop
  b : Fin n → Fin n → Prop

def State.empty (n : ℕ) : State n :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False⟩

def State.nq {n : ℕ} (s : State n) (x y : Fin n) : Prop :=
  s.q x y ∨ ((¬ ∃ v, ¬ s.p v y) ∧ s.one x y)

def State.step {n : ℕ} (s : State n) : State n :=
  ⟨fun _ _ => True,
   fun x y => (¬ ∃ v : Fin n, v < x) ∨
     ((s.p x y ∨ ¬ ∃ v, v < x ∧ ¬ s.p v v) ∧ ∃ v, ¬ s.p v y),
   fun x y => s.nq x y,
   fun x y => (s.b x y ∧ ¬ s.nq x y) ∨ (s.a x y ∧ s.nq x y),
   fun x y => ¬ ((s.b x y ∧ ¬ s.nq x y) ∨ (s.a x y ∧ s.nq x y))⟩

structure Rep (n : ℕ) (l : List Nat) (s : State n) : Prop where
  one : ∀ x y : Fin n, holds l 1 x y ↔ s.one x y
  p : ∀ x y : Fin n, holds l 23 x y ↔ s.p x y
  q : ∀ x y : Fin n, holds l 27 x y ↔ s.q x y
  a : ∀ x y : Fin n, holds l 33 x y ↔ s.a x y
  b : ∀ x y : Fin n, holds l 34 x y ↔ s.b x y

theorem rep_round {n m : ℕ} {l : List Nat} {s : State n} (hprev : Rep n l s) :
    Rep n (round n 2 m rules l) s.step := by
  have q1 (x y : Fin n) : holds (round n 2 m rules l) 1 x y ↔ True := by
    unfold holds
    rw [roundRule n 2 m rules l 0 (.eq 1 1) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y), beq_self_eq_true]
  have q2 (x y : Fin n) : holds (round n 2 m rules l) 2 x y ↔ y < x := by
    unfold holds
    rw [roundRule n 2 m rules l 1 (.lt 2 1) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y), dig_pack2, dig_pack1,
      decide_eq_true_eq, Fin.lt_def]
  have q3 (x y : Fin n) : holds (round n 2 m rules l) 3 x y ↔ ∃ v : Fin n, v < x := by
    rw [round_ex2 n m rules l 2 2 rfl (by decide) x y]
    simp only [q2]
  have q4 (x y : Fin n) : holds (round n 2 m rules l) 4 x y ↔ ¬ ∃ v : Fin n, v < x := by
    rw [round_not n m rules l 3 3 rfl (by decide) x y]
    simp only [q3]
  have q5 (x y : Fin n) : holds (round n 2 m rules l) 5 x y ↔ s.one x y :=
    (round_prev n m rules l 4 1 rfl x y).trans (hprev.one x y)
  have q6 (x y : Fin n) : holds (round n 2 m rules l) 6 x y ↔ x = y := by
    unfold holds
    rw [roundRule n 2 m rules l 5 (.eq 1 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y), dig_pack1, dig_pack2,
      beq_iff_eq, Fin.ext_iff]
  have q7 (x y : Fin n) : holds (round n 2 m rules l) 7 x y ↔ s.p x y :=
    (round_prev n m rules l 6 23 rfl x y).trans (hprev.p x y)
  have q8 (x y : Fin n) : holds (round n 2 m rules l) 8 x y ↔ ¬ s.p x y := by
    rw [round_not n m rules l 7 7 rfl (by decide) x y]
    simp only [q7]
  have q9 (x y : Fin n) : holds (round n 2 m rules l) 9 x y ↔ ∃ v, ¬ s.p v y := by
    rw [round_ex1 n m rules l 8 8 rfl (by decide) x y]
    simp only [q8]
  have q10 (x y : Fin n) : holds (round n 2 m rules l) 10 x y ↔ ¬ ∃ v, ¬ s.p v y := by
    rw [round_not n m rules l 9 9 rfl (by decide) x y]
    simp only [q9]
  have q11 (x y : Fin n) : holds (round n 2 m rules l) 11 x y ↔ x = y ∧ s.p x y := by
    rw [round_and n m rules l 10 6 7 rfl (by decide) (by decide) x y]
    simp only [q6, q7]
  have q12 (x y : Fin n) : holds (round n 2 m rules l) 12 x y ↔ s.p y y := by
    rw [round_ex1 n m rules l 11 11 rfl (by decide) x y]
    simp only [q11, exists_eq_left]
  have q13 (x y : Fin n) : holds (round n 2 m rules l) 13 x y ↔ ¬ s.p y y := by
    rw [round_not n m rules l 12 12 rfl (by decide) x y]
    simp only [q12]
  have q14 (x y : Fin n) : holds (round n 2 m rules l) 14 x y ↔ y < x ∧ ¬ s.p y y := by
    rw [round_and n m rules l 13 2 13 rfl (by decide) (by decide) x y]
    simp only [q2, q13]
  have q15 (x y : Fin n) : holds (round n 2 m rules l) 15 x y ↔
      ∃ v, v < x ∧ ¬ s.p v v := by
    rw [round_ex2 n m rules l 14 14 rfl (by decide) x y]
    simp only [q14]
  have q16 (x y : Fin n) : holds (round n 2 m rules l) 16 x y ↔
      ¬ ∃ v, v < x ∧ ¬ s.p v v := by
    rw [round_not n m rules l 15 15 rfl (by decide) x y]
    simp only [q15]
  have q17 (x y : Fin n) : holds (round n 2 m rules l) 17 x y ↔
      s.p x y ∨ ¬ ∃ v, v < x ∧ ¬ s.p v v := by
    rw [round_or n m rules l 16 7 16 rfl (by decide) (by decide) x y]
    simp only [q7, q16]
  have q18 (x y : Fin n) : holds (round n 2 m rules l) 18 x y ↔
      (s.p x y ∨ ¬ ∃ v, v < x ∧ ¬ s.p v v) ∧ ∃ v, ¬ s.p v y := by
    rw [round_and n m rules l 17 17 9 rfl (by decide) (by decide) x y]
    simp only [q17, q9]
  have q19 (x y : Fin n) : holds (round n 2 m rules l) 19 x y ↔ False := by
    rw [round_not n m rules l 18 1 rfl (by decide) x y]
    simp only [q1, not_true_eq_false]
  have q20 (x y : Fin n) : holds (round n 2 m rules l) 20 x y ↔ False := by
    rw [round_and n m rules l 19 7 19 rfl (by decide) (by decide) x y]
    simp only [q19, and_false]
  have q21 (x y : Fin n) : holds (round n 2 m rules l) 21 x y ↔
      (s.p x y ∨ ¬ ∃ v, v < x ∧ ¬ s.p v v) ∧ ∃ v, ¬ s.p v y := by
    rw [round_and n m rules l 20 18 1 rfl (by decide) (by decide) x y]
    simp only [q18, q1, and_true]
  have q22 (x y : Fin n) : holds (round n 2 m rules l) 22 x y ↔
      (s.p x y ∨ ¬ ∃ v, v < x ∧ ¬ s.p v v) ∧ ∃ v, ¬ s.p v y := by
    rw [round_or n m rules l 21 20 21 rfl (by decide) (by decide) x y]
    simp only [q20, q21, false_or]
  have q23 (x y : Fin n) : holds (round n 2 m rules l) 23 x y ↔ s.step.p x y := by
    rw [round_or n m rules l 22 4 22 rfl (by decide) (by decide) x y]
    simp only [q4, q22, State.step]
  have q24 (x y : Fin n) : holds (round n 2 m rules l) 24 x y ↔ ¬ ∃ v, ¬ s.p v y := by
    rw [round_and n m rules l 23 1 10 rfl (by decide) (by decide) x y]
    simp only [q1, q10, true_and]
  have q25 (x y : Fin n) : holds (round n 2 m rules l) 25 x y ↔
      (¬ ∃ v, ¬ s.p v y) ∧ s.one x y := by
    rw [round_and n m rules l 24 24 5 rfl (by decide) (by decide) x y]
    simp only [q24, q5]
  have q26 (x y : Fin n) : holds (round n 2 m rules l) 26 x y ↔ s.q x y :=
    (round_prev n m rules l 25 27 rfl x y).trans (hprev.q x y)
  have q27 (x y : Fin n) : holds (round n 2 m rules l) 27 x y ↔ s.nq x y := by
    rw [round_or n m rules l 26 26 25 rfl (by decide) (by decide) x y]
    simp only [q26, q25, State.nq]
  have q28 (x y : Fin n) : holds (round n 2 m rules l) 28 x y ↔ ¬ s.nq x y := by
    rw [round_not n m rules l 27 27 rfl (by decide) x y]
    simp only [q27]
  have q29 (x y : Fin n) : holds (round n 2 m rules l) 29 x y ↔ s.b x y :=
    (round_prev n m rules l 28 34 rfl x y).trans (hprev.b x y)
  have q30 (x y : Fin n) : holds (round n 2 m rules l) 30 x y ↔ s.a x y :=
    (round_prev n m rules l 29 33 rfl x y).trans (hprev.a x y)
  have q31 (x y : Fin n) : holds (round n 2 m rules l) 31 x y ↔ s.b x y ∧ ¬ s.nq x y := by
    rw [round_and n m rules l 30 29 28 rfl (by decide) (by decide) x y]
    simp only [q29, q28]
  have q32 (x y : Fin n) : holds (round n 2 m rules l) 32 x y ↔ s.a x y ∧ s.nq x y := by
    rw [round_and n m rules l 31 30 27 rfl (by decide) (by decide) x y]
    simp only [q30, q27]
  have q33 (x y : Fin n) : holds (round n 2 m rules l) 33 x y ↔ s.step.a x y := by
    rw [round_or n m rules l 32 31 32 rfl (by decide) (by decide) x y]
    simp only [q31, q32, State.step]
  have q34 (x y : Fin n) : holds (round n 2 m rules l) 34 x y ↔ s.step.b x y := by
    rw [round_not n m rules l 33 33 rfl (by decide) x y]
    simp only [q33, State.step]
  refine ⟨fun x y => ?_, q23, fun x y => ?_, q33, q34⟩
  · simp only [q1, State.step]
  · simp only [q27, State.step]

end PEqualNP.Outside.L_lib_24875_aux

namespace PEqualNP.Outside.L_lib_24875_aux

open PEqualNP.UniformTemplate

def Good (n k : ℕ) (s : State n) : Prop :=
  ∀ x y : Fin n, s.one x y ∧ (s.p x y ↔ (x : ℕ) < (k - 1) % n + 1) ∧ (s.q x y ↔ n < k) ∧
    (s.a x y ↔ ¬ min k n % 2 = 1) ∧ (s.b x y ↔ min k n % 2 = 1)

theorem mod_succ_cases (j n : ℕ) (hn : 0 < n) :
    ((j + 1) % n = j % n + 1 ∧ j % n + 1 < n) ∨ ((j + 1) % n = 0 ∧ j % n + 1 = n) := by
  have hlt := Nat.mod_lt j hn
  have h : (j + 1) % n = (j % n + 1) % n := by
    conv_lhs => rw [← Nat.div_add_mod j n]
    rw [Nat.add_assoc, Nat.mul_add_mod]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with h2 | h2
  · left
    exact ⟨by rw [h, Nat.mod_eq_of_lt h2], h2⟩
  · right
    refine ⟨?_, h2⟩
    rw [h, show j % n + 1 = n from h2, Nat.mod_self]

theorem good_one (n : ℕ) (hn : 1 ≤ n) : Good n 1 (State.empty n).step := by
  intro x y
  have hc : (1 - 1) % n + 1 = 1 := by simp
  have hmin : min 1 n = 1 := by omega
  rw [hc, hmin]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · simp only [State.step, State.empty]
    constructor
    · rintro (h | ⟨h, _⟩)
      · by_contra hx
        exact h ⟨⟨0, by omega⟩, by rw [Fin.lt_def]; simp; omega⟩
      · rcases h with h | h
        · exact h.elim
        · by_contra hx
          exact h ⟨⟨0, by omega⟩, by rw [Fin.lt_def]; simp; omega, fun h => h⟩
    · intro hx
      left
      rintro ⟨v, hv⟩
      rw [Fin.lt_def] at hv
      omega
  · simp [State.step, State.empty, State.nq]
    omega
  · simp [State.step, State.empty, State.nq]
  · simp [State.step, State.empty, State.nq]

theorem good_step (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (s : State n) (hs : Good n k s) :
    Good n (k + 1) s.step := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hc : j + 1 - 1 = j := by omega
  have hc2 : j + 1 + 1 - 1 = j + 1 := by omega
  have hlt := Nat.mod_lt j (show 0 < n by omega)
  intro x y
  have hP : ∀ u v : Fin n, s.p u v ↔ (u : ℕ) < j % n + 1 := by
    intro u v; have := (hs u v).2.1; rwa [hc] at this
  have hone : ∀ u v : Fin n, s.one u v := fun u v => (hs u v).1
  have hex : (∃ v : Fin n, ¬ s.p v y) ↔ j % n + 1 < n := by
    constructor
    · rintro ⟨v, hv⟩
      rw [hP] at hv
      omega
    · intro h
      exact ⟨⟨j % n + 1, h⟩, by rw [hP]; simp⟩
  have hall : (¬ ∃ v : Fin n, v < x ∧ ¬ s.p v v) ↔ (x : ℕ) ≤ j % n + 1 := by
    constructor
    · intro h
      by_contra hx
      exact h ⟨⟨j % n + 1, by omega⟩, by rw [Fin.lt_def]; simp; omega, by rw [hP]; simp⟩
    · rintro h ⟨v, hv, hv2⟩
      rw [hP] at hv2
      rw [Fin.lt_def] at hv
      omega
  have hzero : (¬ ∃ v : Fin n, v < x) ↔ (x : ℕ) = 0 := by
    constructor
    · intro h
      by_contra hx
      exact h ⟨⟨0, by omega⟩, by rw [Fin.lt_def]; simp; omega⟩
    · rintro h ⟨v, hv⟩
      rw [Fin.lt_def] at hv
      omega
  have hnq : s.nq x y ↔ n < j + 1 + 1 := by
    unfold State.nq
    rw [(hs x y).2.2.1, not_iff_not.mpr hex]
    simp only [hone x y, and_true]
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [Nat.mod_eq_of_lt hj]
      omega
    · omega
  refine ⟨trivial, ?_, hnq, ?_, ?_⟩
  · show (¬ ∃ v : Fin n, v < x) ∨
      ((s.p x y ∨ ¬ ∃ v, v < x ∧ ¬ s.p v v) ∧ ∃ v, ¬ s.p v y) ↔ _
    rw [hzero, hall, hex, hP, hc2]
    rcases mod_succ_cases j n (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; omega
    · rw [h1]; omega
  · show (s.b x y ∧ ¬ s.nq x y) ∨ (s.a x y ∧ s.nq x y) ↔ _
    rw [hnq, (hs x y).2.2.2.1, (hs x y).2.2.2.2]
    rcases Nat.lt_or_ge (j + 1) n with hj | hj
    · rw [min_eq_left (by omega : j + 1 ≤ n), min_eq_left (by omega : j + 1 + 1 ≤ n)]
      omega
    · rw [min_eq_right (by omega : n ≤ j + 1), min_eq_right (by omega : n ≤ j + 1 + 1)]
      omega
  · show ¬ ((s.b x y ∧ ¬ s.nq x y) ∨ (s.a x y ∧ s.nq x y)) ↔ _
    rw [hnq, (hs x y).2.2.2.1, (hs x y).2.2.2.2]
    rcases Nat.lt_or_ge (j + 1) n with hj | hj
    · rw [min_eq_left (by omega : j + 1 ≤ n), min_eq_left (by omega : j + 1 + 1 ≤ n)]
      omega
    · rw [min_eq_right (by omega : n ≤ j + 1), min_eq_right (by omega : n ≤ j + 1 + 1)]
      omega

def run (n : ℕ) : ℕ → State n
  | 0 => State.empty n
  | k + 1 => (run n k).step

theorem good_run (n : ℕ) (hn : 1 ≤ n) : ∀ k, 1 ≤ k → Good n k (run n k)
  | 0, h => absurd h (by decide)
  | 1, _ => good_one n hn
  | k + 2, _ => good_step n (k + 1) hn (by omega) _ (good_run n hn (k + 1) (by omega))

theorem zeros_getRel (T : List Rule) (i : ℕ) : getRel (T.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i-1]? <;> simp

theorem rep_iter (n m k : ℕ) :
    Rep n (UniformTemplate.iter n 2 m rules k (rules.map fun _ => 0)) (run n k) := by
  induction k with
  | zero =>
    change Rep n (rules.map fun _ => 0) (State.empty n)
    constructor <;> intro x y <;> rw [holds, zeros_getRel] <;> simp [State.empty]
  | succ k hk =>
    rw [iter_succ_right]
    exact rep_round hk

theorem main (n m k : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : t < n ^ 2) :
    (Nat.testBit (getRel (UniformTemplate.iter n 2 m rules k (rules.map fun _ => 0)) 34) t
      = true ↔ min k n % 2 = 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [UniformTemplate.iter, zeros_getRel]
    simp
  · have hp := pack_unpack (show 0 < n by omega) ht
    rw [← hp]
    exact ((rep_iter n m k).b _ _).trans ((good_run n hn k hk _ _).2.2.2.2)

end PEqualNP.Outside.L_lib_24875_aux

theorem PEqualNP.Outside.L_lib_24875 : (
  ∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.and 24 5, PEqualNP.UniformTemplate.Rule.prev 27, PEqualNP.UniformTemplate.Rule.or 26 25, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.prev 34, PEqualNP.UniformTemplate.Rule.prev 33, PEqualNP.UniformTemplate.Rule.and 29 28, PEqualNP.UniformTemplate.Rule.and 30 27, PEqualNP.UniformTemplate.Rule.or 31 32, PEqualNP.UniformTemplate.Rule.not 33]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 34) t = true ↔ (min k n) % 2 = 1)
  ) := by
  intro n m k hn T s t ht
  exact PEqualNP.Outside.L_lib_24875_aux.main n m k hn t ht

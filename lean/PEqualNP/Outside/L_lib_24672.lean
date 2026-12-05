import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24672_aux

open PEqualNP.UniformTemplate

/-! ## Generic template lemmas (copied from the merged proof of L-lib-7451) -/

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

def pack (n : ℕ) (x y z : Fin n) : ℕ :=
  (x : ℕ) + n * (y : ℕ) + n ^ 2 * (z : ℕ)

theorem pack_nested (n : ℕ) (x y z : Fin n) :
    pack n x y z = (x : ℕ) + n * ((y : ℕ) + n * (z : ℕ)) := by
  unfold pack
  ring

theorem digit_add_mul_lt {n d q b : ℕ} (hd : d < n) (hq : q < b) :
    d + n * q < n * b := by
  calc
    d + n * q < n * (q + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * b := Nat.mul_le_mul_left n hq

theorem pack_lt (n : ℕ) (x y z : Fin n) : pack n x y z < n ^ 3 := by
  rw [pack_nested, show n ^ 3 = n * (n * n) by ring]
  exact digit_add_mul_lt x.isLt (digit_add_mul_lt y.isLt z.isLt)

theorem pack_div (n : ℕ) (x y z : Fin n) :
    pack n x y z / n = (y : ℕ) + n * (z : ℕ) := by
  rw [pack_nested, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt),
    Nat.div_eq_of_lt x.isLt, Nat.zero_add]

@[simp] theorem dig_pack1 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 1 = (x : ℕ) := by
  simp [dig, pack_nested, Nat.mod_eq_of_lt x.isLt]

@[simp] theorem dig_pack2 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 2 = (y : ℕ) := by
  simp [dig, pack_div, Nat.mod_eq_of_lt y.isLt]

@[simp] theorem dig_pack3 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 3 = (z : ℕ) := by
  have h : pack n x y z / n ^ 2 = (z : ℕ) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul, pack_div,
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt y.isLt), Nat.div_eq_of_lt y.isLt, Nat.zero_add]
  simp [dig, h, Nat.mod_eq_of_lt z.isLt]

theorem dig_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n :=
  Nat.mod_lt _ hn

theorem pack_unpack {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    pack n ⟨dig n t 1, dig_lt hn t 1⟩ ⟨dig n t 2, dig_lt hn t 2⟩
      ⟨dig n t 3, dig_lt hn t 3⟩ = t := by
  have hz : t / n ^ 2 < n :=
    (Nat.div_lt_iff_lt_mul (pow_pos hn 2)).2 (by simpa [pow_succ, Nat.mul_comm] using ht)
  simp only [pack, dig, show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide,
    show 3 - 1 = 2 by decide, pow_zero, pow_one, Nat.div_one]
  rw [Nat.mod_eq_of_lt hz, pow_two, ← Nat.div_div_eq_div_mul]
  calc
    t % n + n * (t / n % n) + n * n * (t / n / n) =
        t % n + n * (t / n % n + n * (t / n / n)) := by ring
    _ = t := by rw [Nat.mod_add_div, Nat.mod_add_div]

@[simp] theorem setDig_pack1 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 1 v = pack n v y z := by
  rw [setDig, dig_pack1]
  simp only [show 1 - 1 = 0 by decide, pow_zero, Nat.mul_one, pack]
  omega

@[simp] theorem setDig_pack2 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 2 v = pack n x v z := by
  rw [setDig, dig_pack2]
  simp only [show 2 - 1 = 1 by decide, pow_one,
    Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n, pack]
  omega

@[simp] theorem setDig_pack3 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 3 v = pack n x y v := by
  rw [setDig, dig_pack3]
  simp only [show 3 - 1 = 2 by decide,
    Nat.mul_comm (z : ℕ) (n ^ 2), Nat.mul_comm (v : ℕ) (n ^ 2), pack,
    Nat.add_sub_cancel]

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

def holds {n : ℕ} (l : List Nat) (i : ℕ) (x y z : Fin n) : Prop :=
  (getRel l i).testBit (pack n x y z) = true

theorem round_prev (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.prev i)) (x y z : Fin n) :
    holds (round n 3 m rules prv) (j+1) x y z ↔ holds prv i x y z := by
  simp only [holds, roundRule n 3 m rules prv j (.prev i) h trivial, evalRule]

theorem round_and (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i k : ℕ)
    (h : rules[j]? = some (.and i k)) (hi : 1 ≤ i ∧ i ≤ j) (hk : 1 ≤ k ∧ k ≤ j)
    (x y z : Fin n) : holds (round n 3 m rules prv) (j+1) x y z ↔
    holds (round n 3 m rules prv) i x y z ∧ holds (round n 3 m rules prv) k x y z := by
  simp only [holds, roundRule n 3 m rules prv j (.and i k) h ⟨hi,hk⟩,
    evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem round_or (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i k : ℕ)
    (h : rules[j]? = some (.or i k)) (hi : 1 ≤ i ∧ i ≤ j) (hk : 1 ≤ k ∧ k ≤ j)
    (x y z : Fin n) : holds (round n 3 m rules prv) (j+1) x y z ↔
    holds (round n 3 m rules prv) i x y z ∨ holds (round n 3 m rules prv) k x y z := by
  simp only [holds, roundRule n 3 m rules prv j (.or i k) h ⟨hi,hk⟩,
    evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem round_not (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.not i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules prv) (j+1) x y z ↔ ¬ holds (round n 3 m rules prv) i x y z := by
  simp only [holds, roundRule n 3 m rules prv j (.not i) h hi, evalRule,
    Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (pack_lt n x y z)]
  cases (getRel (round n 3 m rules prv) i).testBit (pack n x y z) <;> decide

theorem round_ex_digit (n m : ℕ) (rules : List Rule) (l : List Nat) (j a i : ℕ)
    (h : rules[j]? = some (.ex a i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔ ∃ v : Fin n,
      Nat.testBit (getRel (round n 3 m rules l) i) (setDig n (pack n x y z) a v) = true := by
  unfold holds
  rw [roundRule n 3 m rules l j (.ex a i) h hi]
  rw [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hbit⟩
    exact ⟨⟨v, List.mem_range.mp hv⟩, hbit⟩
  · rintro ⟨v, hbit⟩
    exact ⟨v, List.mem_range.mpr v.isLt, hbit⟩

theorem round_ex1 (n m : ℕ) (rules : List Rule) (l : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 1 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules l) i v y z := by
  simpa only [holds, setDig_pack1] using round_ex_digit n m rules l j 1 i h hi x y z

theorem round_ex2 (n m : ℕ) (rules : List Rule) (l : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 2 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules l) i x v z := by
  simpa only [holds, setDig_pack2] using round_ex_digit n m rules l j 2 i h hi x y z

theorem round_ex3 (n m : ℕ) (rules : List Rule) (l : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 3 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules l) i x y v := by
  simpa only [holds, setDig_pack3] using round_ex_digit n m rules l j 3 i h hi x y z

theorem iter_succ_right (n r m : ℕ) (T : List Rule) (k : ℕ) (l : List Nat) :
    UniformTemplate.iter n r m T (k + 1) l =
      round n r m T (UniformTemplate.iter n r m T k l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => exact ih _

theorem not_holds_empty (n : ℕ) (T : List Rule) (i : ℕ) (x y z : Fin n) :
    ¬ holds (T.map fun _ => 0) i x y z := by
  unfold holds getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i-1]? <;> simp

/-! ## The 45-rule list and its semantics -/

def T45 : List Rule := [Rule.prev 26, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3,
  Rule.and 1 5, Rule.ex 1 6, Rule.not 1, Rule.E 1 2, Rule.E 1 3, Rule.not 4, Rule.not 7,
  Rule.eq 2 3, Rule.not 13, Rule.E 2 3, Rule.not 15, Rule.and 14 16, Rule.and 9 10,
  Rule.and 11 18, Rule.and 12 19, Rule.and 17 20, Rule.ex 3 21, Rule.ex 2 22, Rule.not 23,
  Rule.and 8 24, Rule.or 1 25, Rule.lt 3 2, Rule.lt 2 3, Rule.and 9 28, Rule.and 11 29,
  Rule.ex 2 30, Rule.and 10 27, Rule.and 12 32, Rule.and 31 33, Rule.ex 3 34, Rule.and 9 11,
  Rule.and 35 36, Rule.ex 2 37, Rule.prev 44, Rule.and 25 38, Rule.ex 3 40, Rule.ex 2 41,
  Rule.ex 1 42, Rule.or 39 43, Rule.not 44]

abbrev edge (n m : ℕ) (x y : Fin n) : Prop := adj m x.val y.val = true

theorem edge_symm (n m : ℕ) (x y : Fin n) (h : edge n m x y) : edge n m y x := by
  simpa [edge, adj, pairIdx, min_comm, max_comm, ne_comm, bne_comm] using h

theorem edge_irrefl (n m : ℕ) (x : Fin n) : ¬ edge n m x x := by
  simp [edge, adj]

structure St (n : ℕ) where
  rem : Fin n → Prop
  latch : Prop

def St.simpl {n : ℕ} (s : St n) (E : Fin n → Fin n → Prop) (x : Fin n) : Prop :=
  ¬ s.rem x ∧ ¬ ∃ w v, (¬ w = v ∧ ¬ E w v) ∧ (¬ s.rem v ∧ (¬ s.rem w ∧ (E x w ∧ E x v)))

def St.three {n : ℕ} (s : St n) (E : Fin n → Fin n → Prop) (x : Fin n) : Prop :=
  ∃ w, (∃ u, (∃ v, ¬ s.rem v ∧ (E x v ∧ v < u)) ∧ (¬ s.rem u ∧ (E x u ∧ u < w))) ∧
    (E x w ∧ ¬ s.rem w)

def St.step {n : ℕ} (s : St n) (E : Fin n → Fin n → Prop) : St n :=
  ⟨fun x => s.rem x ∨ s.simpl E x, s.latch ∨ ∃ x, s.simpl E x ∧ s.three E x⟩

theorem St.step_rem {n : ℕ} (s : St n) (E : Fin n → Fin n → Prop) (x : Fin n) :
    (s.step E).rem x ↔ s.rem x ∨ s.simpl E x := Iff.rfl

theorem St.step_latch {n : ℕ} (s : St n) (E : Fin n → Fin n → Prop) :
    (s.step E).latch ↔ s.latch ∨ ∃ x, s.simpl E x ∧ s.three E x := Iff.rfl

structure Rep (n : ℕ) (l : List Nat) (s : St n) : Prop where
  rem : ∀ x y z : Fin n, holds l 26 x y z ↔ s.rem x
  latch : ∀ x y z : Fin n, holds l 44 x y z ↔ s.latch

theorem rep_round {n m : ℕ} {l : List Nat} {s : St n} (hprev : Rep n l s) :
    Rep n (round n 3 m T45 l) (s.step (edge n m)) := by
  let E := edge n m
  have q1 (x y z : Fin n) : holds (round n 3 m T45 l) 1 x y z ↔ s.rem x :=
    (round_prev n m T45 l 0 26 rfl x y z).trans (hprev.rem x y z)
  have q2 (x y z : Fin n) : holds (round n 3 m T45 l) 2 x y z ↔ x = y := by
    unfold holds
    rw [roundRule n 3 m T45 l 1 (.eq 1 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack2,
      beq_iff_eq, Fin.ext_iff]
  have q3 (x y z : Fin n) : holds (round n 3 m T45 l) 3 x y z ↔ s.rem x ∧ x = y := by
    rw [round_and n m T45 l 2 1 2 rfl (by decide) (by decide) x y z]
    simp only [q1, q2]
  have q4 (x y z : Fin n) : holds (round n 3 m T45 l) 4 x y z ↔ s.rem y := by
    rw [round_ex1 n m T45 l 3 3 rfl (by decide) x y z]
    simp only [q3, exists_eq_right]
  have q5 (x y z : Fin n) : holds (round n 3 m T45 l) 5 x y z ↔ x = z := by
    unfold holds
    rw [roundRule n 3 m T45 l 4 (.eq 1 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack3,
      beq_iff_eq, Fin.ext_iff]
  have q6 (x y z : Fin n) : holds (round n 3 m T45 l) 6 x y z ↔ s.rem x ∧ x = z := by
    rw [round_and n m T45 l 5 1 5 rfl (by decide) (by decide) x y z]
    simp only [q1, q5]
  have q7 (x y z : Fin n) : holds (round n 3 m T45 l) 7 x y z ↔ s.rem z := by
    rw [round_ex1 n m T45 l 6 6 rfl (by decide) x y z]
    simp only [q6, exists_eq_right]
  have q8 (x y z : Fin n) : holds (round n 3 m T45 l) 8 x y z ↔ ¬ s.rem x := by
    rw [round_not n m T45 l 7 1 rfl (by decide) x y z]
    simp only [q1]
  have q9 (x y z : Fin n) : holds (round n 3 m T45 l) 9 x y z ↔ E x y := by
    unfold holds
    rw [roundRule n 3 m T45 l 8 (.E 1 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack2, E, edge]
  have q10 (x y z : Fin n) : holds (round n 3 m T45 l) 10 x y z ↔ E x z := by
    unfold holds
    rw [roundRule n 3 m T45 l 9 (.E 1 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack3, E, edge]
  have q11 (x y z : Fin n) : holds (round n 3 m T45 l) 11 x y z ↔ ¬ s.rem y := by
    rw [round_not n m T45 l 10 4 rfl (by decide) x y z]
    simp only [q4]
  have q12 (x y z : Fin n) : holds (round n 3 m T45 l) 12 x y z ↔ ¬ s.rem z := by
    rw [round_not n m T45 l 11 7 rfl (by decide) x y z]
    simp only [q7]
  have q13 (x y z : Fin n) : holds (round n 3 m T45 l) 13 x y z ↔ y = z := by
    unfold holds
    rw [roundRule n 3 m T45 l 12 (.eq 2 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack3,
      beq_iff_eq, Fin.ext_iff]
  have q14 (x y z : Fin n) : holds (round n 3 m T45 l) 14 x y z ↔ ¬ y = z := by
    rw [round_not n m T45 l 13 13 rfl (by decide) x y z]
    simp only [q13]
  have q15 (x y z : Fin n) : holds (round n 3 m T45 l) 15 x y z ↔ E y z := by
    unfold holds
    rw [roundRule n 3 m T45 l 14 (.E 2 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack3, E, edge]
  have q16 (x y z : Fin n) : holds (round n 3 m T45 l) 16 x y z ↔ ¬ E y z := by
    rw [round_not n m T45 l 15 15 rfl (by decide) x y z]
    simp only [q15]
  have q17 (x y z : Fin n) : holds (round n 3 m T45 l) 17 x y z ↔ (¬ y = z ∧ ¬ E y z) := by
    rw [round_and n m T45 l 16 14 16 rfl (by decide) (by decide) x y z]
    simp only [q14, q16]
  have q18 (x y z : Fin n) : holds (round n 3 m T45 l) 18 x y z ↔ (E x y ∧ E x z) := by
    rw [round_and n m T45 l 17 9 10 rfl (by decide) (by decide) x y z]
    simp only [q9, q10]
  have q19 (x y z : Fin n) : holds (round n 3 m T45 l) 19 x y z ↔ (¬ s.rem y ∧ (E x y ∧ E x z)) := by
    rw [round_and n m T45 l 18 11 18 rfl (by decide) (by decide) x y z]
    simp only [q11, q18]
  have q20 (x y z : Fin n) :
      holds (round n 3 m T45 l) 20 x y z ↔ (¬ s.rem z ∧ (¬ s.rem y ∧ (E x y ∧ E x z))) := by
    rw [round_and n m T45 l 19 12 19 rfl (by decide) (by decide) x y z]
    simp only [q12, q19]
  have q21 (x y z : Fin n) : holds (round n 3 m T45 l) 21 x y z ↔
      ((¬ y = z ∧ ¬ E y z) ∧ (¬ s.rem z ∧ (¬ s.rem y ∧ (E x y ∧ E x z)))) := by
    rw [round_and n m T45 l 20 17 20 rfl (by decide) (by decide) x y z]
    simp only [q17, q20]
  have q22 (x y z : Fin n) : holds (round n 3 m T45 l) 22 x y z ↔
      ∃ v, ((¬ y = v ∧ ¬ E y v) ∧ (¬ s.rem v ∧ (¬ s.rem y ∧ (E x y ∧ E x v)))) := by
    rw [round_ex3 n m T45 l 21 21 rfl (by decide) x y z]
    simp only [q21]
  have q23 (x y z : Fin n) : holds (round n 3 m T45 l) 23 x y z ↔
      ∃ w v, ((¬ w = v ∧ ¬ E w v) ∧ (¬ s.rem v ∧ (¬ s.rem w ∧ (E x w ∧ E x v)))) := by
    rw [round_ex2 n m T45 l 22 22 rfl (by decide) x y z]
    simp only [q22]
  have q24 (x y z : Fin n) : holds (round n 3 m T45 l) 24 x y z ↔
      ¬ ∃ w v, ((¬ w = v ∧ ¬ E w v) ∧ (¬ s.rem v ∧ (¬ s.rem w ∧ (E x w ∧ E x v)))) := by
    rw [round_not n m T45 l 23 23 rfl (by decide) x y z]
    simp only [q23]
  have q25 (x y z : Fin n) : holds (round n 3 m T45 l) 25 x y z ↔ s.simpl E x := by
    rw [round_and n m T45 l 24 8 24 rfl (by decide) (by decide) x y z]
    simp only [q8, q24, St.simpl]
  have q26 (x y z : Fin n) : holds (round n 3 m T45 l) 26 x y z ↔ (s.rem x ∨ s.simpl E x) := by
    rw [round_or n m T45 l 25 1 25 rfl (by decide) (by decide) x y z]
    simp only [q1, q25]
  have q27 (x y z : Fin n) : holds (round n 3 m T45 l) 27 x y z ↔ z < y := by
    unfold holds
    rw [roundRule n 3 m T45 l 26 (.lt 3 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack3, dig_pack2,
      decide_eq_true_eq, Fin.lt_def]
  have q28 (x y z : Fin n) : holds (round n 3 m T45 l) 28 x y z ↔ y < z := by
    unfold holds
    rw [roundRule n 3 m T45 l 27 (.lt 2 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack3,
      decide_eq_true_eq, Fin.lt_def]
  have q29 (x y z : Fin n) : holds (round n 3 m T45 l) 29 x y z ↔ (E x y ∧ y < z) := by
    rw [round_and n m T45 l 28 9 28 rfl (by decide) (by decide) x y z]
    simp only [q9, q28]
  have q30 (x y z : Fin n) : holds (round n 3 m T45 l) 30 x y z ↔ (¬ s.rem y ∧ (E x y ∧ y < z)) := by
    rw [round_and n m T45 l 29 11 29 rfl (by decide) (by decide) x y z]
    simp only [q11, q29]
  have q31 (x y z : Fin n) : holds (round n 3 m T45 l) 31 x y z ↔ ∃ v, (¬ s.rem v ∧ (E x v ∧ v < z)) := by
    rw [round_ex2 n m T45 l 30 30 rfl (by decide) x y z]
    simp only [q30]
  have q32 (x y z : Fin n) : holds (round n 3 m T45 l) 32 x y z ↔ (E x z ∧ z < y) := by
    rw [round_and n m T45 l 31 10 27 rfl (by decide) (by decide) x y z]
    simp only [q10, q27]
  have q33 (x y z : Fin n) : holds (round n 3 m T45 l) 33 x y z ↔ (¬ s.rem z ∧ (E x z ∧ z < y)) := by
    rw [round_and n m T45 l 32 12 32 rfl (by decide) (by decide) x y z]
    simp only [q12, q32]
  have q34 (x y z : Fin n) : holds (round n 3 m T45 l) 34 x y z ↔
      ((∃ v, (¬ s.rem v ∧ (E x v ∧ v < z))) ∧ (¬ s.rem z ∧ (E x z ∧ z < y))) := by
    rw [round_and n m T45 l 33 31 33 rfl (by decide) (by decide) x y z]
    simp only [q31, q33]
  have q35 (x y z : Fin n) : holds (round n 3 m T45 l) 35 x y z ↔
      ∃ u, ((∃ v, (¬ s.rem v ∧ (E x v ∧ v < u))) ∧ (¬ s.rem u ∧ (E x u ∧ u < y))) := by
    rw [round_ex3 n m T45 l 34 34 rfl (by decide) x y z]
    simp only [q34]
  have q36 (x y z : Fin n) : holds (round n 3 m T45 l) 36 x y z ↔ (E x y ∧ ¬ s.rem y) := by
    rw [round_and n m T45 l 35 9 11 rfl (by decide) (by decide) x y z]
    simp only [q9, q11]
  have q37 (x y z : Fin n) : holds (round n 3 m T45 l) 37 x y z ↔
      ((∃ u, ((∃ v, (¬ s.rem v ∧ (E x v ∧ v < u))) ∧ (¬ s.rem u ∧ (E x u ∧ u < y)))) ∧
        (E x y ∧ ¬ s.rem y)) := by
    rw [round_and n m T45 l 36 35 36 rfl (by decide) (by decide) x y z]
    simp only [q35, q36]
  have q38 (x y z : Fin n) : holds (round n 3 m T45 l) 38 x y z ↔ s.three E x := by
    rw [round_ex2 n m T45 l 37 37 rfl (by decide) x y z]
    simp only [q37, St.three]
  have q39 (x y z : Fin n) : holds (round n 3 m T45 l) 39 x y z ↔ s.latch :=
    (round_prev n m T45 l 38 44 rfl x y z).trans (hprev.latch x y z)
  have q40 (x y z : Fin n) : holds (round n 3 m T45 l) 40 x y z ↔ (s.simpl E x ∧ s.three E x) := by
    rw [round_and n m T45 l 39 25 38 rfl (by decide) (by decide) x y z]
    simp only [q25, q38]
  have q41 (x y z : Fin n) : holds (round n 3 m T45 l) 41 x y z ↔ (s.simpl E x ∧ s.three E x) := by
    rw [round_ex3 n m T45 l 40 40 rfl (by decide) x y z]
    constructor
    · rintro ⟨v, hv⟩
      exact (q40 x y v).mp hv
    · intro h
      exact ⟨z, (q40 x y z).mpr h⟩
  have q42 (x y z : Fin n) : holds (round n 3 m T45 l) 42 x y z ↔ (s.simpl E x ∧ s.three E x) := by
    rw [round_ex2 n m T45 l 41 41 rfl (by decide) x y z]
    constructor
    · rintro ⟨v, hv⟩
      exact (q41 x v z).mp hv
    · intro h
      exact ⟨y, (q41 x y z).mpr h⟩
  have q43 (x y z : Fin n) : holds (round n 3 m T45 l) 43 x y z ↔ ∃ v, (s.simpl E v ∧ s.three E v) := by
    rw [round_ex1 n m T45 l 42 42 rfl (by decide) x y z]
    simp only [q42]
  have q44 (x y z : Fin n) : holds (round n 3 m T45 l) 44 x y z ↔
      (s.latch ∨ ∃ v, (s.simpl E v ∧ s.three E v)) := by
    rw [round_or n m T45 l 43 39 43 rfl (by decide) (by decide) x y z]
    simp only [q39, q43]
  exact ⟨q26, q44⟩

/-! ## The run of the abstract state -/

def run {n : ℕ} (E : Fin n → Fin n → Prop) : ℕ → St n
  | 0 => ⟨fun _ => False, False⟩
  | k + 1 => (run E k).step E

theorem run_succ {n : ℕ} (E : Fin n → Fin n → Prop) (k : ℕ) :
    run E (k + 1) = (run E k).step E := rfl

theorem rep_iter (n m k : ℕ) :
    Rep n (UniformTemplate.iter n 3 m T45 k (T45.map fun _ => 0)) (run (edge n m) k) := by
  induction k with
  | zero =>
    constructor <;> intro x y z <;> simp only [run, iff_false] <;>
      exact not_holds_empty n T45 _ x y z
  | succ k hk =>
    rw [iter_succ_right, run_succ]
    exact rep_round hk

theorem sort3 {α : Type} [LinearOrder α] (Q : α → Prop) (y z w : α) (hy : Q y) (hz : Q z)
    (hw : Q w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ a b c, Q a ∧ Q b ∧ Q c ∧ a < b ∧ b < c := by
  rcases lt_or_gt_of_ne hyz with h1 | h1 <;> rcases lt_or_gt_of_ne hyw with h2 | h2 <;>
    rcases lt_or_gt_of_ne hzw with h3 | h3
  · exact ⟨y, z, w, hy, hz, hw, h1, h3⟩
  · exact ⟨y, w, z, hy, hw, hz, h2, h3⟩
  · exact absurd (lt_trans (lt_trans h1 h3) h2) (lt_irrefl _)
  · exact ⟨w, y, z, hw, hy, hz, h2, h1⟩
  · exact ⟨z, y, w, hz, hy, hw, h1, h2⟩
  · exact absurd (lt_trans (lt_trans h1 h2) h3) (lt_irrefl _)
  · exact ⟨z, w, y, hz, hw, hy, h3, h2⟩
  · exact ⟨w, z, y, hw, hz, hy, h3, h1⟩

theorem latch_mono {n : ℕ} (E : Fin n → Fin n → Prop) {j k : ℕ} (h : j ≤ k)
    (hl : (run E j).latch) : (run E k).latch := by
  induction k, h using Nat.le_induction with
  | base => exact hl
  | succ k _ ih =>
    rw [run_succ, St.step_latch]
    exact Or.inl ih

def rank {n : ℕ} (p : Fin n → ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u => p u < p v).card

theorem rank_lt {n : ℕ} (p : Fin n → ℕ) (v : Fin n) : rank p v < n := by
  unfold rank
  have hs : (Finset.univ.filter fun u => p u < p v) ⊂ Finset.univ :=
    Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ v, lt_irrefl (p v)⟩
  have h := Finset.card_lt_card hs
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem rank_lt_rank {n : ℕ} (p : Fin n → ℕ) {w v : Fin n} (h : p w < p v) :
    rank p w < rank p v := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨w, by simp [h], by simp⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    omega

theorem removed {n : ℕ} (E : Fin n → Fin n → Prop) (hirr : ∀ x, ¬ E x x)
    (p : Fin n → ℕ) (hinj : ∀ u v, u ≠ v → p u ≠ p v)
    (hpeo : ∀ v u w, u ≠ w → E v u → E v w → p v < p u → p v < p w → E u w) :
    ∀ j v, rank p v < j → (run E j).rem v := by
  intro j
  induction j with
  | zero => intro v hv; omega
  | succ j ih =>
    intro v hv
    rw [run_succ, St.step_rem]
    by_cases hr : (run E j).rem v
    · exact Or.inl hr
    · have hj : rank p v = j := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
        · exact absurd (ih v h) hr
        · exact h
      refine Or.inr ⟨hr, ?_⟩
      rintro ⟨w, u, ⟨hwu, hEwu⟩, hru, hrw, hEvw, hEvu⟩
      have big : ∀ y, E v y → ¬ (run E j).rem y → p v < p y := by
        intro y hEy hry
        rcases lt_trichotomy (p v) (p y) with h | h | h
        · exact h
        · exact absurd h (hinj v y (by rintro rfl; exact hirr v hEy))
        · exact absurd (ih y (by have := rank_lt_rank p h; omega)) hry
      exact hEwu (hpeo v w u hwu hEvw hEvu (big w hEvw hrw) (big u hEvu hru))

theorem key {n : ℕ} (E : Fin n → Fin n → Prop) (hirr : ∀ x, ¬ E x x) (s : St n)
    {x y z w : Fin n}
    (hxy : E x y) (hxz : E x z) (hxw : E x w) (hyz : E y z) (hyw : E y w) (hzw : E z w)
    (rx : ¬ s.rem x) (ry : ¬ s.rem y) (rz : ¬ s.rem z) (rw : ¬ s.rem w)
    (h : (s.step E).rem x) : (s.step E).latch := by
  rw [St.step_rem] at h
  have hs : s.simpl E x := h.resolve_left rx
  have ne : ∀ a b, E a b → a ≠ b := fun a b hab heq => by subst heq; exact hirr a hab
  obtain ⟨a, b, c, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, hab, hbc⟩ :=
    sort3 (fun v => E x v ∧ ¬ s.rem v) y z w ⟨hxy, ry⟩ ⟨hxz, rz⟩ ⟨hxw, rw⟩
      (ne _ _ hyz) (ne _ _ hyw) (ne _ _ hzw)
  rw [St.step_latch]
  exact Or.inr ⟨x, hs, c, ⟨b, ⟨a, ha2, ha1, hab⟩, hb2, hb1, hbc⟩, hc1, hc2⟩

theorem latch_on {n : ℕ} (E : Fin n → Fin n → Prop) (hsym : ∀ x y, E x y → E y x)
    (hirr : ∀ x, ¬ E x x) (p : Fin n → ℕ) (hinj : ∀ u v, u ≠ v → p u ≠ p v)
    (hpeo : ∀ v u w, u ≠ w → E v u → E v w → p v < p u → p v < p w → E u w)
    (a b c d : Fin n) (hab : E a b) (hac : E a c) (had : E a d) (hbc : E b c) (hbd : E b d)
    (hcd : E c d) : ∀ k, n ≤ k → (run E k).latch := by
  classical
  have hall : ∀ v, (run E n).rem v := fun v => removed E hirr p hinj hpeo n v (rank_lt p v)
  have hP : ∃ j, (run E j).rem a ∨ (run E j).rem b ∨ (run E j).rem c ∨ (run E j).rem d :=
    ⟨n, Or.inl (hall a)⟩
  obtain ⟨i, hi, hmin⟩ : ∃ i, ((run E i).rem a ∨ (run E i).rem b ∨ (run E i).rem c ∨
      (run E i).rem d) ∧ ∀ j < i, ¬ ((run E j).rem a ∨ (run E j).rem b ∨ (run E j).rem c ∨
      (run E j).rem d) :=
    ⟨Nat.find hP, Nat.find_spec hP, fun j hj => Nat.find_min hP hj⟩
  have hle : i ≤ n := by
    by_contra hc
    exact hmin n (by omega) (Or.inl (hall a))
  intro k hk
  cases i with
  | zero =>
    simp only [run] at hi
    rcases hi with h | h | h | h <;> exact h.elim
  | succ i =>
    have h0 := hmin i (Nat.lt_succ_self i)
    simp only [not_or] at h0
    obtain ⟨na, nb, nc, nd⟩ := h0
    apply latch_mono E (show i + 1 ≤ k by omega)
    rw [run_succ] at hi ⊢
    rcases hi with h | h | h | h
    · exact key E hirr _ hab hac had hbc hbd hcd na nb nc nd h
    · exact key E hirr _ (hsym _ _ hab) hbc hbd hac had hcd nb na nc nd h
    · exact key E hirr _ (hsym _ _ hac) (hsym _ _ hbc) hcd hab had hbd nc na nb nd h
    · exact key E hirr _ (hsym _ _ had) (hsym _ _ hbd) (hsym _ _ hcd) hab hac hbc nd na nb nc h

/-! ## From the latch to the bitmasks -/

theorem bound44 (n m : ℕ) : ∀ k t, n ^ 3 ≤ t →
    (getRel (UniformTemplate.iter n 3 m T45 k (T45.map fun _ => 0)) 44).testBit t = false := by
  intro k
  induction k with
  | zero =>
    intro t _
    have h0 : getRel (T45.map fun _ => 0) 44 = 0 := rfl
    change (getRel (T45.map fun _ => 0) 44).testBit t = false
    rw [h0, Nat.zero_testBit]
  | succ k ih =>
    intro t ht
    rw [iter_succ_right]
    rw [roundRule n 3 m T45 _ 43 (.or 39 43) rfl ⟨⟨by norm_num, by norm_num⟩, by norm_num,
      by norm_num⟩]
    simp only [evalRule]
    rw [Nat.testBit_or, roundRule n 3 m T45 _ 38 (.prev 44) rfl trivial,
      roundRule n 3 m T45 _ 42 (.ex 1 42) rfl ⟨by norm_num, by norm_num⟩]
    simp only [evalRule, testBit_maskOf]
    rw [ih t ht]
    have : ¬ t < n ^ 3 := by omega
    simp [this]

theorem eq_full {n : ℕ} (hn : 0 < n) (w : ℕ)
    (hin : ∀ x y z : Fin n, w.testBit (pack n x y z) = true)
    (hout : ∀ t, n ^ 3 ≤ t → w.testBit t = false) : w = 2 ^ (n ^ 3) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_two_pow_sub_one]
  by_cases ht : t < n ^ 3
  · rw [decide_eq_true ht, ← pack_unpack hn ht]
    exact hin _ _ _
  · rw [decide_eq_false ht]
    exact hout t (by omega)

theorem main (n m k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k)
    (hp : ∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
      ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
        adj m v u = true → adj m v w = true → p v < p u → p v < p w → adj m u w = true)
    (hK : ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ adj m a b = true ∧
      adj m a c = true ∧ adj m a d = true ∧ adj m b c = true ∧ adj m b d = true ∧
      adj m c d = true) :
    getRel (UniformTemplate.iter n 3 m T45 k (T45.map fun _ => 0)) 44 = 2 ^ (n ^ 3) - 1 ∧
      answer n 3 m T45 = false := by
  have hn0 : 0 < n := hn
  have full : ∀ k, n ≤ k →
      getRel (UniformTemplate.iter n 3 m T45 k (T45.map fun _ => 0)) 44 = 2 ^ (n ^ 3) - 1 := by
    intro k hk
    obtain ⟨p, hinj, hpeo⟩ := hp
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ := hK
    have hl : (run (edge n m) k).latch :=
      latch_on (edge n m) (edge_symm n m) (edge_irrefl n m) (fun v => p v.val)
        (fun u v h => hinj u v u.isLt v.isLt (fun e => h (Fin.ext e)))
        (fun v u w h h1 h2 h3 h4 =>
          hpeo v u w v.isLt u.isLt w.isLt (fun e => h (Fin.ext e)) h1 h2 h3 h4)
        ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hab hac had hbc hbd hcd k hk
    have hr := rep_iter n m k
    apply eq_full hn0
    · intro x y z
      exact (hr.latch x y z).mpr hl
    · exact bound44 n m k
  refine ⟨full k hk, ?_⟩
  have hl : T45.length = 45 := rfl
  have hn3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  obtain ⟨k', hk'⟩ : ∃ k', 45 * n ^ 3 = k' + 1 := ⟨45 * n ^ 3 - 1, by omega⟩
  have hfull := full (45 * n ^ 3) (by omega)
  rw [hk', iter_succ_right] at hfull
  unfold answer
  simp only [hl]
  rw [hk', iter_succ_right]
  rw [roundRule n 3 m T45 _ 44 (.not 44) rfl ⟨by norm_num, by norm_num⟩]
  simp only [evalRule]
  rw [hfull, Nat.xor_self]
  have h1 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn0
  have h2 : 2 ^ 1 ≤ 2 ^ (n ^ 3) := Nat.pow_le_pow_right (by norm_num) h1
  rw [beq_eq_false_iff_ne]
  omega

end PEqualNP.Outside.L_lib_24672_aux

theorem PEqualNP.Outside.L_lib_24672 : ∀ n m k : ℕ, 1 ≤ n → n ≤ k →
  (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
    ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
      PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w → PEqualNP.UniformTemplate.adj m u w = true) →
  (∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧ PEqualNP.UniformTemplate.adj m c d = true) →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 26, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 14 16, PEqualNP.UniformTemplate.Rule.and 9 10, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 12 19, PEqualNP.UniformTemplate.Rule.and 17 20, PEqualNP.UniformTemplate.Rule.ex 3 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.or 1 25, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 9 28, PEqualNP.UniformTemplate.Rule.and 11 29, PEqualNP.UniformTemplate.Rule.ex 2 30, PEqualNP.UniformTemplate.Rule.and 10 27, PEqualNP.UniformTemplate.Rule.and 12 32, PEqualNP.UniformTemplate.Rule.and 31 33, PEqualNP.UniformTemplate.Rule.ex 3 34, PEqualNP.UniformTemplate.Rule.and 9 11, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.ex 2 37, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.and 25 38, PEqualNP.UniformTemplate.Rule.ex 3 40, PEqualNP.UniformTemplate.Rule.ex 2 41, PEqualNP.UniformTemplate.Rule.ex 1 42, PEqualNP.UniformTemplate.Rule.or 39 43, PEqualNP.UniformTemplate.Rule.not 44]
  PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)) 44 = 2 ^ (n ^ 3) - 1 ∧
  PEqualNP.UniformTemplate.answer n 3 m T = false := by
  intro n m k hn hk hp hK
  exact PEqualNP.Outside.L_lib_24672_aux.main n m k hn hk hp hK

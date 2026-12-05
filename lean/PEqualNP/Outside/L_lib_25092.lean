import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25092_aux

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

theorem setDig_lt {n t a v : ℕ} (hn : 0 < n) (ht : t < n ^ 3)
    (ha₁ : 1 ≤ a) (ha₃ : a ≤ 3) (hv : v < n) : setDig n t a v < n ^ 3 := by
  rw [← pack_unpack hn ht]
  let w : Fin n := ⟨v, hv⟩
  change setDig n _ a (w : ℕ) < n ^ 3
  interval_cases a <;> simp only [setDig_pack1, setDig_pack2, setDig_pack3] <;> exact pack_lt n _ _ _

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

def rules : List Rule := [Rule.prev 12, Rule.eq 2 3, Rule.and 1 2, Rule.ex 2 3, Rule.E 3 2,
  Rule.eq 3 2, Rule.or 5 6, Rule.not 7, Rule.and 4 8, Rule.ex 3 9, Rule.eq 1 2, Rule.or 11 10,
  Rule.not 12, Rule.ex 1 13, Rule.ex 2 14]

theorem rules_length : rules.length = 15 := rfl

theorem rules_wf : WellFormed 3 false rules = true := by decide

def NA {n : ℕ} (m : ℕ) (w y : Fin n) : Prop := ¬ (adj m w y = true ∨ w = y)

def step {n : ℕ} (m : ℕ) (s : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  x = y ∨ ∃ w, s x w ∧ NA m w y

def Rep (n : ℕ) (l : List Nat) (s : Fin n → Fin n → Prop) : Prop :=
  ∀ x y z : Fin n, holds l 12 x y z ↔ s x y

theorem rep_round {n m : ℕ} {l : List Nat} {s : Fin n → Fin n → Prop} (hprev : Rep n l s) :
    Rep n (round n 3 m rules l) (step m s) ∧
    ∀ x y z : Fin n, holds (round n 3 m rules l) 15 x y z ↔ ∃ u v, ¬ step m s v u := by
  have q1 (x y z : Fin n) : holds (round n 3 m rules l) 1 x y z ↔ s x y :=
    (round_prev n m rules l 0 12 rfl x y z).trans (hprev x y z)
  have q2 (x y z : Fin n) : holds (round n 3 m rules l) 2 x y z ↔ y = z := by
    unfold holds
    rw [roundRule n 3 m rules l 1 (.eq 2 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack3,
      beq_iff_eq, Fin.ext_iff]
  have q3 (x y z : Fin n) : holds (round n 3 m rules l) 3 x y z ↔ s x y ∧ y = z := by
    rw [round_and n m rules l 2 1 2 rfl (by decide) (by decide) x y z]
    simp only [q1, q2]
  have q4 (x y z : Fin n) : holds (round n 3 m rules l) 4 x y z ↔ s x z := by
    rw [round_ex2 n m rules l 3 3 rfl (by decide) x y z]
    simp only [q3, exists_eq_right]
  have q5 (x y z : Fin n) : holds (round n 3 m rules l) 5 x y z ↔ adj m z y = true := by
    unfold holds
    rw [roundRule n 3 m rules l 4 (.E 3 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack3]
  have q6 (x y z : Fin n) : holds (round n 3 m rules l) 6 x y z ↔ z = y := by
    unfold holds
    rw [roundRule n 3 m rules l 5 (.eq 3 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack3,
      beq_iff_eq, Fin.ext_iff]
  have q7 (x y z : Fin n) : holds (round n 3 m rules l) 7 x y z ↔
      (adj m z y = true ∨ z = y) := by
    rw [round_or n m rules l 6 5 6 rfl (by decide) (by decide) x y z]
    simp only [q5, q6]
  have q8 (x y z : Fin n) : holds (round n 3 m rules l) 8 x y z ↔ NA m z y := by
    rw [round_not n m rules l 7 7 rfl (by decide) x y z]
    simp only [q7, NA]
  have q9 (x y z : Fin n) : holds (round n 3 m rules l) 9 x y z ↔ s x z ∧ NA m z y := by
    rw [round_and n m rules l 8 4 8 rfl (by decide) (by decide) x y z]
    simp only [q4, q8]
  have q10 (x y z : Fin n) : holds (round n 3 m rules l) 10 x y z ↔
      ∃ w, s x w ∧ NA m w y := by
    rw [round_ex3 n m rules l 9 9 rfl (by decide) x y z]
    simp only [q9]
  have q11 (x y z : Fin n) : holds (round n 3 m rules l) 11 x y z ↔ x = y := by
    unfold holds
    rw [roundRule n 3 m rules l 10 (.eq 1 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack2,
      beq_iff_eq, Fin.ext_iff]
  have q12 (x y z : Fin n) : holds (round n 3 m rules l) 12 x y z ↔ step m s x y := by
    rw [round_or n m rules l 11 11 10 rfl (by decide) (by decide) x y z]
    simp only [q11, q10, step]
  have q13 (x y z : Fin n) : holds (round n 3 m rules l) 13 x y z ↔ ¬ step m s x y := by
    rw [round_not n m rules l 12 12 rfl (by decide) x y z]
    simp only [q12]
  have q14 (x y z : Fin n) : holds (round n 3 m rules l) 14 x y z ↔
      ∃ v, ¬ step m s v y := by
    rw [round_ex1 n m rules l 13 13 rfl (by decide) x y z]
    simp only [q13]
  have q15 (x y z : Fin n) : holds (round n 3 m rules l) 15 x y z ↔
      ∃ u v, ¬ step m s v u := by
    rw [round_ex2 n m rules l 14 14 rfl (by decide) x y z]
    simp only [q14]
  exact ⟨q12, q15⟩

def run (n m : ℕ) : ℕ → Fin n → Fin n → Prop
  | 0 => fun _ _ => False
  | k + 1 => step m (run n m k)

theorem rep_iter (n m k : ℕ) :
    Rep n (UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) (run n m k) := by
  induction k with
  | zero =>
    intro x y z
    simp only [run, iff_false]
    exact not_holds_empty n rules _ x y z
  | succ k hk =>
    rw [iter_succ_right]
    exact (rep_round hk).1

end PEqualNP.Outside.L_lib_25092_aux

namespace PEqualNP.Outside.L_lib_25092_aux

open PEqualNP.UniformTemplate

theorem step_mono {n m : ℕ} {s t : Fin n → Fin n → Prop} (h : ∀ x y, s x y → t x y)
    (x y : Fin n) : step m s x y → step m t x y := by
  rintro (h1 | ⟨w, hw, hn⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨w, h x w hw, hn⟩

theorem run_mono (n m : ℕ) : ∀ k, ∀ x y, run n m k x y → run n m (k + 1) x y
  | 0 => fun _ _ h => h.elim
  | k + 1 => fun x y h => step_mono (run_mono n m k) x y h

theorem run_mono' (n m : ℕ) {j i : ℕ} (hji : j ≤ i) (x y : Fin n) :
    run n m j x y → run n m i x y := by
  induction i, hji using Nat.le_induction with
  | base => exact id
  | succ i _ ih => exact fun h => run_mono n m i x y (ih h)

abbrev Star {n : ℕ} (m : ℕ) : Fin n → Fin n → Prop := Relation.ReflTransGen (NA m)

theorem run_star (n m : ℕ) : ∀ k, ∀ x y, run n m k x y → Star m x y
  | 0 => fun _ _ h => h.elim
  | k + 1 => by
    rintro x y (h | ⟨w, hw, hn⟩)
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (run_star n m k x w hw) hn

theorem star_run_of_fixed (n m j : ℕ) (hfix : ∀ x y, run n m (j + 1) x y → run n m j x y)
    (x y : Fin n) (h : Star m x y) : run n m j x y := by
  induction h with
  | refl => exact hfix _ _ (Or.inl rfl)
  | tail _ hn ih => exact hfix _ _ (Or.inr ⟨_, ih, hn⟩)

open Classical in
noncomputable def cnt (n m k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => run n m k p.1 p.2)).card

theorem cnt_le (n m k : ℕ) : cnt n m k ≤ n ^ 2 := by
  classical
  unfold cnt
  calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n ^ 2 := by simp [pow_two]

theorem fixed_or (n m : ℕ) : ∀ k, (∃ j ≤ k, ∀ x y, run n m (j + 1) x y → run n m j x y) ∨
    k ≤ cnt n m k
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    classical
    rcases fixed_or n m k with ⟨j, hj, hf⟩ | hk
    · exact Or.inl ⟨j, by omega, hf⟩
    · by_cases hf : ∀ x y, run n m (k + 1) x y → run n m k x y
      · exact Or.inl ⟨k, by omega, hf⟩
      · right
        push Not at hf
        obtain ⟨x, y, h1, h2⟩ := hf
        have hss : (Finset.univ.filter (fun p : Fin n × Fin n => run n m k p.1 p.2)) ⊂
            (Finset.univ.filter (fun p : Fin n × Fin n => run n m (k + 1) p.1 p.2)) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨(x, y), by simp [h1], by simp [h2]⟩
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact run_mono n m k _ _ hp
        have := Finset.card_lt_card hss
        unfold cnt
        convert Nat.succ_le_of_lt (lt_of_le_of_lt hk this) using 1

theorem run_eq_star (n m k : ℕ) (hk : n ^ 2 + 1 ≤ k) (x y : Fin n) :
    run n m k x y ↔ Star m x y := by
  refine ⟨run_star n m k x y, fun h => ?_⟩
  rcases fixed_or n m (n ^ 2 + 1) with ⟨j, hj, hf⟩ | hc
  · exact run_mono' n m (by omega) x y (star_run_of_fixed n m j hf x y h)
  · have := cnt_le n m (n ^ 2 + 1)
    omega

end PEqualNP.Outside.L_lib_25092_aux

namespace PEqualNP.Outside.L_lib_25092_aux

open PEqualNP.UniformTemplate

def Cut (n m : ℕ) : Prop := ∃ u v : Fin n, ¬ Star m v u

noncomputable def cutB (n m : ℕ) : Bool := by
  classical
  exact decide (Cut n m)

theorem cutB_eq (n m : ℕ) : cutB n m = true ↔ Cut n m := by
  classical
  unfold cutB
  simp only [decide_eq_true_iff]

theorem key (n m k : ℕ) (hn : 1 ≤ n) (hk : n ^ 2 + 1 ≤ k) :
    (getRel (UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) 15 == 2 ^ (n ^ 3) - 1)
      = cutB n m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_succ_right]
  have hn' : 0 < n := by omega
  have hr := rep_round (m := m) (rep_iter n m j)
  have hbig : ∀ t, n ^ 3 ≤ t → Nat.testBit (getRel (round n 3 m rules
      (UniformTemplate.iter n 3 m rules j (rules.map fun _ => 0))) 15) t = false := by
    intro t ht
    rw [roundRule n 3 m rules _ 14 (.ex 2 14) rfl (show 1 ≤ 14 ∧ 14 ≤ 14 by omega)]
    simp only [evalRule, testBit_maskOf]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, cutB_eq]
  constructor
  · intro h
    let x0 : Fin n := ⟨0, hn'⟩
    have hb : holds (round n 3 m rules
        (UniformTemplate.iter n 3 m rules j (rules.map fun _ => 0))) 15 x0 x0 x0 := by
      unfold holds
      rw [h, Nat.testBit_two_pow_sub_one]
      simp [pack_lt]
    obtain ⟨u, v, hv⟩ := (hr.2 x0 x0 x0).mp hb
    exact ⟨u, v, fun hs => hv ((run_eq_star n m (j + 1) hk v u).mpr hs)⟩
  · rintro ⟨u, v, h⟩
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ 3
    · have hb := (hr.2 ⟨dig n t 1, dig_lt hn' t 1⟩ ⟨dig n t 2, dig_lt hn' t 2⟩
        ⟨dig n t 3, dig_lt hn' t 3⟩).mpr
          ⟨u, v, fun hs => h ((run_eq_star n m (j + 1) hk v u).mp hs)⟩
      unfold holds at hb
      rw [pack_unpack hn' ht] at hb
      rw [hb]
      simp [ht]
    · rw [hbig t (by omega)]
      simp [ht]

theorem cut_iff (n m : ℕ) : (∃ u v : Fin n, ¬ Star m v u) ↔
    (∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧
        ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → adj m u v = true) := by
  classical
  constructor
  · rintro ⟨u, v, h⟩
    let s : ℕ → Bool := fun i => decide (∃ hi : i < n, Star m v ⟨i, hi⟩)
    refine ⟨s, ⟨v, v.isLt, ?_⟩, ⟨u, u.isLt, ?_⟩, ?_⟩
    · simp only [s, decide_eq_true_eq]
      exact ⟨v.isLt, Relation.ReflTransGen.refl⟩
    · simp only [s, decide_eq_false_iff_not]
      rintro ⟨hi, hs⟩
      exact h hs
    · intro a b ha hb hsa hsb
      simp only [s, decide_eq_true_eq] at hsa
      obtain ⟨_, hsa⟩ := hsa
      simp only [s, decide_eq_false_iff_not] at hsb
      by_contra hadj
      apply hsb ⟨hb, Relation.ReflTransGen.tail hsa ?_⟩
      rintro (h1 | h1)
      · exact hadj h1
      · simp only [Fin.mk.injEq] at h1
        subst h1
        exact hsb ⟨ha, hsa⟩
  · rintro ⟨s, ⟨u, hu, hsu⟩, ⟨v, hv, hsv⟩, hcut⟩
    refine ⟨⟨v, hv⟩, ⟨u, hu⟩, fun hst => ?_⟩
    have hcl : ∀ y : Fin n, Star m ⟨u, hu⟩ y → s y = true := by
      intro y hy
      induction hy with
      | refl => exact hsu
      | @tail w y _ hn ih =>
        by_contra hy
        rw [Bool.not_eq_true] at hy
        exact hn (Or.inl (hcut w y w.isLt y.isLt ih hy))
    have := hcl _ hst
    rw [hsv] at this
    exact Bool.false_ne_true this

end PEqualNP.Outside.L_lib_25092_aux

theorem PEqualNP.Outside.L_lib_25092 : (
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ rules.length ≤ 20 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
      (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
      (∃ s : ℕ → Bool, (∃ u : ℕ, u < n ∧ s u = true) ∧ (∃ v : ℕ, v < n ∧ s v = false) ∧
        ∀ u v : ℕ, u < n → v < n → s u = true → s v = false → PEqualNP.UniformTemplate.adj m u v = true))
  ) := by
  open PEqualNP.Outside.L_lib_25092_aux in
  refine ⟨rules, rules_wf, by rw [rules_length]; decide, fun n m hn => ?_⟩
  have hK : n ^ 2 + 1 ≤ rules.length * n ^ 3 := by
    rw [rules_length]
    have h1 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
    have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega
  have hans : PEqualNP.UniformTemplate.answer n 3 m rules =
      cutB n m := key n m _ hn hK
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hans, rules_length]
    exact key n m k hn (le_trans hK hk)
  · rw [hans, cutB_eq]
    exact cut_iff n m

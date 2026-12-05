import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24666_aux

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

theorem iter_succ' (n r m : ℕ) (T : List Rule) (k : ℕ) (s : List ℕ) :
    iter n r m T (k + 1) s = round n r m T (iter n r m T k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    show iter n r m T (k + 1) (round n r m T s) = round n r m T (iter n r m T k (round n r m T s))
    exact ih _

theorem adj_comm (m u v : ℕ) : adj m u v = adj m v u := by
  simp only [adj, pairIdx, min_comm u v, max_comm u v, bne_comm]

/-- the complement graph on the vertices below n -/
def G (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ adj m u.val v.val = false
  symm := ⟨fun u v h => ⟨fun e => h.1 e.symm, by rw [adj_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

def rules17 : List Rule := [Rule.prev 13, Rule.eq 2 3, Rule.and 1 2, Rule.ex 2 3,
  Rule.eq 1 2, Rule.eq 3 2, Rule.not 6, Rule.E 3 2, Rule.not 8, Rule.and 7 9,
  Rule.and 4 10, Rule.ex 3 11, Rule.or 5 12, Rule.lt 2 1, Rule.and 13 14,
  Rule.ex 2 15, Rule.not 16]

def F (n m : ℕ) (Q : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  x = y ∨ ∃ v, Q x v ∧ (G n m).Adj v y

theorem round_main (n m : ℕ) (prv : List ℕ) (Q : Fin n → Fin n → Prop)
    (hQ : ∀ x y z : Fin n, holds prv 13 x y z ↔ Q x y) :
    ∀ x y z : Fin n,
    (holds (round n 3 m rules17 prv) 13 x y z ↔ F n m Q x y) ∧
    (holds (round n 3 m rules17 prv) 17 x y z ↔ ¬ ∃ v, F n m Q x v ∧ v < x) := by
  have q1 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 1 x y z ↔ Q x y :=
    (round_prev n m rules17 prv 0 13 rfl x y z).trans (hQ x y z)
  have q2 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 2 x y z ↔ y = z := by
    unfold holds
    rw [roundRule n 3 m rules17 prv 1 (.eq 2 3) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack3,
      beq_iff_eq, Fin.ext_iff]
  have q3 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 3 x y z ↔ Q x y ∧ y = z := by
    rw [round_and n m rules17 prv 2 1 2 rfl (by decide) (by decide) x y z]
    simp only [q1, q2]
  have q4 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 4 x y z ↔ Q x z := by
    rw [round_ex2 n m rules17 prv 3 3 rfl (by decide) x y z]
    simp only [q3, exists_eq_right]
  have q5 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 5 x y z ↔ x = y := by
    unfold holds
    rw [roundRule n 3 m rules17 prv 4 (.eq 1 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack1, dig_pack2,
      beq_iff_eq, Fin.ext_iff]
  have q6 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 6 x y z ↔ z = y := by
    unfold holds
    rw [roundRule n 3 m rules17 prv 5 (.eq 3 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack3, dig_pack2,
      beq_iff_eq, Fin.ext_iff]
  have q7 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 7 x y z ↔ ¬ z = y := by
    rw [round_not n m rules17 prv 6 6 rfl (by decide) x y z]
    simp only [q6]
  have q8 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 8 x y z ↔ adj m z.val y.val = true := by
    unfold holds
    rw [roundRule n 3 m rules17 prv 7 (.E 3 2) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack3, dig_pack2]
  have q9 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 9 x y z ↔ ¬ adj m z.val y.val = true := by
    rw [round_not n m rules17 prv 8 8 rfl (by decide) x y z]
    simp only [q8]
  have q10 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 10 x y z ↔ (G n m).Adj z y := by
    rw [round_and n m rules17 prv 9 7 9 rfl (by decide) (by decide) x y z]
    simp only [q7, q9, G, Bool.not_eq_true, ne_eq]
  have q11 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 11 x y z ↔ Q x z ∧ (G n m).Adj z y := by
    rw [round_and n m rules17 prv 10 4 10 rfl (by decide) (by decide) x y z]
    simp only [q4, q10]
  have q12 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 12 x y z ↔ ∃ v, Q x v ∧ (G n m).Adj v y := by
    rw [round_ex3 n m rules17 prv 11 11 rfl (by decide) x y z]
    simp only [q11]
  have q13 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 13 x y z ↔ F n m Q x y := by
    rw [round_or n m rules17 prv 12 5 12 rfl (by decide) (by decide) x y z]
    simp only [q5, q12, F]
  have q14 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 14 x y z ↔ y < x := by
    unfold holds
    rw [roundRule n 3 m rules17 prv 13 (.lt 2 1) rfl trivial]
    simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), dig_pack2, dig_pack1,
      decide_eq_true_eq, Fin.lt_def]
  have q15 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 15 x y z ↔ F n m Q x y ∧ y < x := by
    rw [round_and n m rules17 prv 14 13 14 rfl (by decide) (by decide) x y z]
    simp only [q13, q14]
  have q16 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 16 x y z ↔ ∃ v, F n m Q x v ∧ v < x := by
    rw [round_ex2 n m rules17 prv 15 15 rfl (by decide) x y z]
    simp only [q15]
  have q17 (x y z : Fin n) :
      holds (round n 3 m rules17 prv) 17 x y z ↔ ¬ ∃ v, F n m Q x v ∧ v < x := by
    rw [round_not n m rules17 prv 16 16 rfl (by decide) x y z]
    simp only [q16]
  intro x y z
  exact ⟨q13 x y z, q17 x y z⟩

/-- the closure relation after j rounds -/
def R (n m : ℕ) : ℕ → Fin n → Fin n → Prop
  | 0 => fun _ _ => False
  | j + 1 => F n m (R n m j)

theorem inv13 (n m : ℕ) : ∀ j : ℕ, ∀ x y z : Fin n,
    holds (iter n 3 m rules17 j (rules17.map fun _ => 0)) 13 x y z ↔ R n m j x y := by
  intro j
  induction j with
  | zero =>
    intro x y z
    have h0 : getRel (iter n 3 m rules17 0 (rules17.map fun _ => 0)) 13 = 0 := rfl
    simp only [holds, h0, Nat.zero_testBit, R]
    simp
  | succ j ih =>
    intro x y z
    rw [iter_succ']
    exact (round_main n m _ (R n m j) ih x y z).1

theorem R_walk (n m : ℕ) : ∀ j : ℕ, ∀ a b : Fin n,
    R n m j a b ↔ ∃ p : (G n m).Walk b a, p.length + 1 ≤ j := by
  intro j
  induction j with
  | zero =>
    intro a b
    simp only [R, false_iff, not_exists]
    intro p h
    omega
  | succ j ih =>
    intro a b
    show F n m (R n m j) a b ↔ _
    constructor
    · rintro (h | ⟨v, hv, hadj⟩)
      · subst h
        exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · obtain ⟨p, hp⟩ := (ih a v).1 hv
        refine ⟨SimpleGraph.Walk.cons hadj.symm p, ?_⟩
        simp only [SimpleGraph.Walk.length_cons]
        omega
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | cons h q =>
        right
        refine ⟨_, (ih a _).2 ⟨q, ?_⟩, h.symm⟩
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega

theorem R_reach (n m k : ℕ) (hk : n ≤ k) (a b : Fin n) :
    R n m k a b ↔ (G n m).Reachable b a := by
  rw [R_walk]
  constructor
  · rintro ⟨p, _⟩
    exact ⟨p⟩
  · rintro ⟨p⟩
    refine ⟨p.bypass, ?_⟩
    have h := (SimpleGraph.Walk.bypass_isPath p).length_lt
    simp only [Fintype.card_fin] at h
    omega

theorem conn_iff (n m u x : ℕ) (hu : u < n) (hx : x < n) :
    (∀ S : ℕ → Bool, S u = true →
      (∀ a b : ℕ, a < n → b < n → S a = true → a ≠ b → adj m a b = false → S b = true) →
        S x = true) ↔ (G n m).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
  constructor
  · intro h
    let S : ℕ → Bool := fun y =>
      @decide (∃ hy : y < n, (G n m).Reachable ⟨u, hu⟩ ⟨y, hy⟩) (Classical.dec _)
    have hS : S x = true := by
      apply h S
      · simp only [S, decide_eq_true_eq]
        exact ⟨hu, SimpleGraph.Reachable.refl _⟩
      · intro a b ha hb hSa hab hadj
        simp only [S, decide_eq_true_eq] at hSa ⊢
        obtain ⟨_, hr⟩ := hSa
        refine ⟨hb, hr.trans ?_⟩
        apply SimpleGraph.Adj.reachable
        refine ⟨fun e => hab (congrArg Fin.val e), hadj⟩
    simp only [S, decide_eq_true_eq] at hS
    exact hS.2
  · rintro ⟨p⟩ S hSu hcl
    have key : ∀ (a b : Fin n) (q : (G n m).Walk a b), S a.val = true → S b.val = true := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj q ih =>
        intro hSa
        apply ih
        exact hcl _ _ (Fin.isLt _) (Fin.isLt _) hSa (fun e => hadj.1 (Fin.ext e)) hadj.2
    exact key _ _ p hSu

theorem main (n m k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k) (t : ℕ) (ht : t < n ^ 3) :
    Nat.testBit (getRel (iter n 3 m rules17 k (rules17.map fun _ => 0)) 17) t = true ↔
      ∀ u : ℕ, u < dig n t 1 → ¬ (∀ S : ℕ → Bool, S u = true →
        (∀ a b : ℕ, a < n → b < n → S a = true → a ≠ b → adj m a b = false → S b = true) →
          S (dig n t 1) = true) := by
  have hn0 : 0 < n := hn
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let x : Fin n := ⟨dig n t 1, dig_lt hn0 t 1⟩
  let y : Fin n := ⟨dig n t 2, dig_lt hn0 t 2⟩
  let z : Fin n := ⟨dig n t 3, dig_lt hn0 t 3⟩
  have hp : pack n x y z = t := pack_unpack hn0 ht
  have h17 := (round_main n m (iter n 3 m rules17 k' (rules17.map fun _ => 0)) (R n m k')
    (inv13 n m k') x y z).2
  rw [← iter_succ'] at h17
  have hrw : Nat.testBit (getRel (iter n 3 m rules17 (k' + 1) (rules17.map fun _ => 0)) 17) t
      = true ↔ holds (iter n 3 m rules17 (k' + 1) (rules17.map fun _ => 0)) 17 x y z := by
    unfold holds
    rw [hp]
  rw [hrw, h17]
  have hF : ∀ v, F n m (R n m k') x v ↔ (G n m).Reachable v x := fun v =>
    R_reach n m (k' + 1) hnk x v
  simp only [hF]
  constructor
  · intro hno u hu hc
    have hux : u < n := lt_trans hu x.isLt
    have hr := (conn_iff n m u (dig n t 1) hux x.isLt).1 hc
    exact hno ⟨⟨u, hux⟩, hr, hu⟩
  · rintro hall ⟨v, hv, hvx⟩
    exact hall v.val hvx ((conn_iff n m v.val (dig n t 1) v.isLt x.isLt).2 hv)

end PEqualNP.Outside.L_lib_24666_aux

theorem PEqualNP.Outside.L_lib_24666 : ∀ n m k : ℕ, 1 ≤ n → n ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 13, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 2 3, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.and 4 10, PEqualNP.UniformTemplate.Rule.ex 3 11, PEqualNP.UniformTemplate.Rule.or 5 12, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 13 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.not 16]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let conn : ℕ → ℕ → Prop := fun x y => ∀ S : ℕ → Bool, S x = true →
    (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → PEqualNP.UniformTemplate.adj m u v = false → S v = true) → S y = true
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 17) t = true ↔
      ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → ¬ conn u (PEqualNP.UniformTemplate.dig n t 1)) := by
  intro n m k hn hnk T s conn t ht
  exact PEqualNP.Outside.L_lib_24666_aux.main n m k hn hnk t ht

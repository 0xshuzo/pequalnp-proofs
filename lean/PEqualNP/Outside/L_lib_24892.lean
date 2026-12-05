import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24892_aux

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

def pack (n : ℕ) (x y z : Fin n) : ℕ :=
  (x : ℕ) + n * (y : ℕ) + n ^ 2 * (z : ℕ)

private theorem pack_nested (n : ℕ) (x y z : Fin n) :
    pack n x y z = (x : ℕ) + n * ((y : ℕ) + n * (z : ℕ)) := by
  unfold pack
  ring

private theorem digit_add_mul_lt {n d q b : ℕ} (hd : d < n) (hq : q < b) :
    d + n * q < n * b := by
  calc
    d + n * q < n * (q + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * b := Nat.mul_le_mul_left n hq

theorem pack_lt (n : ℕ) (x y z : Fin n) : pack n x y z < n ^ 3 := by
  rw [pack_nested, show n ^ 3 = n * (n * n) by ring]
  exact digit_add_mul_lt x.isLt (digit_add_mul_lt y.isLt z.isLt)

private theorem pack_div (n : ℕ) (x y z : Fin n) :
    pack n x y z / n = (y : ℕ) + n * (z : ℕ) := by
  rw [pack_nested, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt),
    Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem dig_pack1 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 1 = (x : ℕ) := by
  simp [dig, pack_nested, Nat.mod_eq_of_lt x.isLt]

theorem dig_pack2 (n : ℕ) (x y z : Fin n) :
    dig n (pack n x y z) 2 = (y : ℕ) := by
  simp [dig, pack_div, Nat.mod_eq_of_lt y.isLt]

theorem dig_pack3 (n : ℕ) (x y z : Fin n) :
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

theorem setDig_pack1 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 1 v = pack n v y z := by
  rw [setDig, dig_pack1]
  simp only [show 1 - 1 = 0 by decide, pow_zero, Nat.mul_one, pack]
  omega

theorem setDig_pack2 (n : ℕ) (x y z v : Fin n) :
    setDig n (pack n x y z) 2 v = pack n x v z := by
  rw [setDig, dig_pack2]
  simp only [show 2 - 1 = 1 by decide, pow_one,
    Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n, pack]
  omega

theorem setDig_pack3 (n : ℕ) (x y z v : Fin n) :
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

theorem round_eq (n m : ℕ) (rules : List Rule) (l : List Nat) (j a b : ℕ)
    (h : rules[j]? = some (.eq a b)) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔
      dig n (pack n x y z) a = dig n (pack n x y z) b := by
  unfold holds
  rw [roundRule n 3 m rules l j (.eq a b) h trivial]
  simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), beq_iff_eq]

theorem round_lt (n m : ℕ) (rules : List Rule) (l : List Nat) (j a b : ℕ)
    (h : rules[j]? = some (.lt a b)) (x y z : Fin n) :
    holds (round n 3 m rules l) (j + 1) x y z ↔
      dig n (pack n x y z) a < dig n (pack n x y z) b := by
  unfold holds
  rw [roundRule n 3 m rules l j (.lt a b) h trivial]
  simp only [evalRule, testBit_maskOf_of_lt _ (pack_lt n x y z), decide_eq_true_eq]

def rules : List Rule :=
  [Rule.prev 1, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.lt 3 2, Rule.lt 1 3,
   Rule.and 5 6, Rule.lt 1 2, Rule.ex 3 7, Rule.not 9, Rule.and 8 10, Rule.and 4 11,
   Rule.ex 2 12]

theorem main (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool)
    (hprv : ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (getRel prv 1) t = true ↔ p (dig n t 1) = true))
    (x y z : Fin n) :
    holds (round n 3 m rules prv) 13 x y z ↔ ((x : ℕ) + 1 < n ∧ p ((x : ℕ) + 1) = true) := by
  have q1 (x y z : Fin n) : holds (round n 3 m rules prv) 1 x y z ↔ p x = true := by
    rw [round_prev n m rules prv 0 1 rfl x y z]
    unfold holds
    rw [hprv _ (pack_lt n x y z), dig_pack1]
  have q2 (x y z : Fin n) : holds (round n 3 m rules prv) 2 x y z ↔ x = y := by
    rw [round_eq n m rules prv 1 1 2 rfl x y z, dig_pack1, dig_pack2, Fin.val_inj]
  have q3 (x y z : Fin n) :
      holds (round n 3 m rules prv) 3 x y z ↔ p x = true ∧ x = y := by
    rw [round_and n m rules prv 2 1 2 rfl (by norm_num) (by norm_num), q1, q2]
  have q4 (x y z : Fin n) : holds (round n 3 m rules prv) 4 x y z ↔ p y = true := by
    rw [round_ex1 n m rules prv 3 3 rfl (by norm_num)]
    simp only [q3]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hy
      exact ⟨y, hy, rfl⟩
  have q5 (x y z : Fin n) : holds (round n 3 m rules prv) 5 x y z ↔ (z : ℕ) < y := by
    rw [round_lt n m rules prv 4 3 2 rfl x y z, dig_pack2, dig_pack3]
  have q6 (x y z : Fin n) : holds (round n 3 m rules prv) 6 x y z ↔ (x : ℕ) < z := by
    rw [round_lt n m rules prv 5 1 3 rfl x y z, dig_pack1, dig_pack3]
  have q7 (x y z : Fin n) :
      holds (round n 3 m rules prv) 7 x y z ↔ (z : ℕ) < y ∧ (x : ℕ) < z := by
    rw [round_and n m rules prv 6 5 6 rfl (by norm_num) (by norm_num), q5, q6]
  have q8 (x y z : Fin n) : holds (round n 3 m rules prv) 8 x y z ↔ (x : ℕ) < y := by
    rw [round_lt n m rules prv 7 1 2 rfl x y z, dig_pack1, dig_pack2]
  have q9 (x y z : Fin n) : holds (round n 3 m rules prv) 9 x y z ↔
      ∃ v : Fin n, (v : ℕ) < y ∧ (x : ℕ) < v := by
    rw [round_ex3 n m rules prv 8 7 rfl (by norm_num)]
    simp only [q7]
  have q10 (x y z : Fin n) : holds (round n 3 m rules prv) 10 x y z ↔
      ¬ ∃ v : Fin n, (v : ℕ) < y ∧ (x : ℕ) < v := by
    rw [round_not n m rules prv 9 9 rfl (by norm_num), q9]
  have q11 (x y z : Fin n) : holds (round n 3 m rules prv) 11 x y z ↔
      (x : ℕ) < y ∧ ¬ ∃ v : Fin n, (v : ℕ) < y ∧ (x : ℕ) < v := by
    rw [round_and n m rules prv 10 8 10 rfl (by norm_num) (by norm_num), q8, q10]
  have q12 (x y z : Fin n) : holds (round n 3 m rules prv) 12 x y z ↔
      p y = true ∧ ((x : ℕ) < y ∧ ¬ ∃ v : Fin n, (v : ℕ) < y ∧ (x : ℕ) < v) := by
    rw [round_and n m rules prv 11 4 11 rfl (by norm_num) (by norm_num), q4, q11]
  rw [round_ex2 n m rules prv 12 12 rfl (by norm_num)]
  simp only [q12]
  constructor
  · rintro ⟨w, hpw, hxw, hno⟩
    have hw : (w : ℕ) = (x : ℕ) + 1 := by
      by_contra hne
      exact hno ⟨⟨(x : ℕ) + 1, by omega⟩, by simp only; omega, by simp only; omega⟩
    refine ⟨by omega, ?_⟩
    rw [← hw]
    exact hpw
  · rintro ⟨hlt, hp⟩
    refine ⟨⟨(x : ℕ) + 1, hlt⟩, hp, by simp only; omega, ?_⟩
    rintro ⟨v, hv1, hv2⟩
    simp only at hv1
    omega

theorem final (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool) (hn : 1 ≤ n)
    (hprv : ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (getRel prv 1) t = true ↔ p (dig n t 1) = true))
    (t : ℕ) (ht : t < n ^ 3) :
    (Nat.testBit (getRel (round n 3 m rules prv) 13) t = true ↔
      (dig n t 1 + 1 < n ∧ p (dig n t 1 + 1) = true)) := by
  have hn0 : 0 < n := hn
  have h := main n m prv p hprv ⟨dig n t 1, dig_lt hn0 t 1⟩ ⟨dig n t 2, dig_lt hn0 t 2⟩
    ⟨dig n t 3, dig_lt hn0 t 3⟩
  unfold holds at h
  rw [pack_unpack hn0 ht] at h
  exact h

end PEqualNP.Outside.L_lib_24892_aux

theorem PEqualNP.Outside.L_lib_24892 : (
  ∀ (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.lt 1 3, PEqualNP.UniformTemplate.Rule.and 5 6, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.ex 3 7, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 8 10, PEqualNP.UniformTemplate.Rule.and 4 11, PEqualNP.UniformTemplate.Rule.ex 2 12]
    let c : List ℕ := PEqualNP.UniformTemplate.round n 3 m T prv
    (∀ t : ℕ, t < n ^ 3 → (Nat.testBit (PEqualNP.UniformTemplate.getRel prv 1) t = true ↔ p (PEqualNP.UniformTemplate.dig n t 1) = true)) →
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel c 13) t = true ↔ (PEqualNP.UniformTemplate.dig n t 1 + 1 < n ∧ p (PEqualNP.UniformTemplate.dig n t 1 + 1) = true))
  ) := by
  intro n m prv p hn T c hprv t ht
  exact PEqualNP.Outside.L_lib_24892_aux.final n m prv p hn hprv t ht

import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_25061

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

theorem dig_setDig_same {n t a v : ℕ} (hn : 0 < n) (ht : t < n ^ 3)
    (ha₁ : 1 ≤ a) (ha₃ : a ≤ 3) (hv : v < n) : dig n (setDig n t a v) a = v := by
  rw [← pack_unpack hn ht]
  let w : Fin n := ⟨v, hv⟩
  change dig n (setDig n _ a (w : ℕ)) a = (w : ℕ)
  interval_cases a <;> simp only [setDig_pack1, setDig_pack2, setDig_pack3, dig_pack1, dig_pack2, dig_pack3]

theorem dig_setDig_other {n t a b v : ℕ} (hn : 0 < n) (ht : t < n ^ 3)
    (ha₁ : 1 ≤ a) (ha₃ : a ≤ 3) (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) (hab : a ≠ b)
    (hv : v < n) : dig n (setDig n t a v) b = dig n t b := by
  rw [← pack_unpack hn ht]
  let w : Fin n := ⟨v, hv⟩
  change dig n (setDig n _ a (w : ℕ)) b = _
  interval_cases a <;> interval_cases b <;>
    simp_all only [setDig_pack1, setDig_pack2, setDig_pack3, dig_pack1, dig_pack2, dig_pack3, ne_eq]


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

theorem round_lt (n m : ℕ) (rules : List Rule) (prv : List Nat) (j a b : ℕ)
    (h : rules[j]? = some (.lt a b)) (x y z : Fin n) :
    holds (round n 3 m rules prv) (j+1) x y z ↔
      dig n (pack n x y z) a < dig n (pack n x y z) b := by
  simp only [holds, roundRule n 3 m rules prv j (.lt a b) h trivial, evalRule,
    testBit_maskOf_of_lt _ (pack_lt n x y z), decide_eq_true_eq]

theorem round_ex1 (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 1 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules prv) (j+1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules prv) i v y z := by
  simp only [holds, roundRule n 3 m rules prv j (.ex 1 i) h hi, evalRule,
    testBit_maskOf_of_lt _ (pack_lt n x y z), List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hb⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [← setDig_pack1 n x y z ⟨v, hv⟩]
    exact hb
  · rintro ⟨v, hb⟩
    refine ⟨v, v.isLt, ?_⟩
    rw [setDig_pack1 n x y z v]
    exact hb

theorem round_ex2 (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 2 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules prv) (j+1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules prv) i x v z := by
  simp only [holds, roundRule n 3 m rules prv j (.ex 2 i) h hi, evalRule,
    testBit_maskOf_of_lt _ (pack_lt n x y z), List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hb⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [← setDig_pack2 n x y z ⟨v, hv⟩]
    exact hb
  · rintro ⟨v, hb⟩
    refine ⟨v, v.isLt, ?_⟩
    rw [setDig_pack2 n x y z v]
    exact hb

theorem round_ex3 (n m : ℕ) (rules : List Rule) (prv : List Nat) (j i : ℕ)
    (h : rules[j]? = some (.ex 3 i)) (hi : 1 ≤ i ∧ i ≤ j) (x y z : Fin n) :
    holds (round n 3 m rules prv) (j+1) x y z ↔
      ∃ v : Fin n, holds (round n 3 m rules prv) i x y v := by
  simp only [holds, roundRule n 3 m rules prv j (.ex 3 i) h hi, evalRule,
    testBit_maskOf_of_lt _ (pack_lt n x y z), List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hb⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [← setDig_pack3 n x y z ⟨v, hv⟩]
    exact hb
  · rintro ⟨v, hb⟩
    refine ⟨v, v.isLt, ?_⟩
    rw [setDig_pack3 n x y z v]
    exact hb

theorem iter_round (n r m : ℕ) (rules : List Rule) (k : ℕ) :
    ∀ s : List Nat, ∃ p : List Nat, iter n r m rules (k + 1) s = round n r m rules p := by
  induction k with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ k ih => intro s; exact ih (round n r m rules s)

theorem succ_iff {n : ℕ} (a b : Fin n) :
    ((a : ℕ) < b ∧ ¬ ∃ v : Fin n, (a : ℕ) < v ∧ (v : ℕ) < b) ↔ (b : ℕ) = a + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨⟨a + 1, by omega⟩, by simp, by simp; omega⟩
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨v, h1, h2⟩
    omega

def rules : List Rule := [Rule.lt 2 1, Rule.lt 2 3, Rule.lt 3 1, Rule.and 2 3, Rule.ex 3 4, Rule.not 5, Rule.and 1 6, Rule.lt 3 2, Rule.lt 1 2, Rule.and 3 9, Rule.ex 1 10, Rule.not 11, Rule.and 8 12, Rule.and 7 13, Rule.ex 2 14, Rule.lt 1 3, Rule.and 1 16, Rule.ex 1 17, Rule.not 18, Rule.and 2 19, Rule.and 15 20, Rule.ex 3 21]

theorem final (n m : ℕ) (p : List Nat) (x y z : Fin n) :
    holds (round n 3 m rules p) 22 x y z ↔ (x : ℕ) = y + 3 := by
  have h1 : ∀ x y z : Fin n, holds (round n 3 m rules p) 1 x y z ↔ (y : ℕ) < x := fun x y z => by
    rw [round_lt n m rules p 0 2 1 rfl, dig_pack1, dig_pack2]
  have h2 : ∀ x y z : Fin n, holds (round n 3 m rules p) 2 x y z ↔ (y : ℕ) < z := fun x y z => by
    rw [round_lt n m rules p 1 2 3 rfl, dig_pack3, dig_pack2]
  have h3 : ∀ x y z : Fin n, holds (round n 3 m rules p) 3 x y z ↔ (z : ℕ) < x := fun x y z => by
    rw [round_lt n m rules p 2 3 1 rfl, dig_pack3, dig_pack1]
  have h8 : ∀ x y z : Fin n, holds (round n 3 m rules p) 8 x y z ↔ (z : ℕ) < y := fun x y z => by
    rw [round_lt n m rules p 7 3 2 rfl, dig_pack3, dig_pack2]
  have h9 : ∀ x y z : Fin n, holds (round n 3 m rules p) 9 x y z ↔ (x : ℕ) < y := fun x y z => by
    rw [round_lt n m rules p 8 1 2 rfl, dig_pack1, dig_pack2]
  have h16 : ∀ x y z : Fin n, holds (round n 3 m rules p) 16 x y z ↔ (x : ℕ) < z := fun x y z => by
    rw [round_lt n m rules p 15 1 3 rfl, dig_pack1, dig_pack3]
  have h7 : ∀ x y z : Fin n, holds (round n 3 m rules p) 7 x y z ↔ (x : ℕ) = y + 1 := fun x y z => by
    rw [round_and n m rules p 6 1 6 rfl (by omega) (by omega), h1,
      round_not n m rules p 5 5 rfl (by omega), round_ex3 n m rules p 4 4 rfl (by omega),
      ← succ_iff y x]
    simp only [round_and n m rules p 3 2 3 rfl (by omega) (by omega), h2, h3]
  have h13 : ∀ x y z : Fin n, holds (round n 3 m rules p) 13 x y z ↔ (y : ℕ) = z + 1 := fun x y z => by
    rw [round_and n m rules p 12 8 12 rfl (by omega) (by omega), h8,
      round_not n m rules p 11 11 rfl (by omega), round_ex1 n m rules p 10 10 rfl (by omega),
      ← succ_iff z y]
    simp only [round_and n m rules p 9 3 9 rfl (by omega) (by omega), h3, h9]
  have h20 : ∀ x y z : Fin n, holds (round n 3 m rules p) 20 x y z ↔ (z : ℕ) = y + 1 := fun x y z => by
    rw [round_and n m rules p 19 2 19 rfl (by omega) (by omega), h2,
      round_not n m rules p 18 18 rfl (by omega), round_ex1 n m rules p 17 17 rfl (by omega),
      ← succ_iff y z]
    simp only [round_and n m rules p 16 1 16 rfl (by omega) (by omega), h1, h16]
  have h15 : ∀ x y z : Fin n, holds (round n 3 m rules p) 15 x y z ↔ (x : ℕ) = z + 2 := fun x y z => by
    rw [round_ex2 n m rules p 14 14 rfl (by omega)]
    simp only [round_and n m rules p 13 7 13 rfl (by omega) (by omega), h7, h13]
    constructor
    · rintro ⟨v, h1, h2⟩
      omega
    · intro h
      exact ⟨⟨z + 1, by omega⟩, by simp; omega, by simp⟩
  rw [round_ex3 n m rules p 21 21 rfl (by omega)]
  simp only [round_and n m rules p 20 15 20 rfl (by omega) (by omega), h15, h20]
  constructor
  · rintro ⟨v, h1, h2⟩
    omega
  · intro h
    exact ⟨⟨y + 1, by omega⟩, by simp; omega, by simp⟩

end PEqualNP.Outside.L_lib_25061

theorem PEqualNP.Outside.L_lib_25061 : ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.ex 3 4, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 1 6, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 3 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 8 12, PEqualNP.UniformTemplate.Rule.and 7 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.lt 1 3, PEqualNP.UniformTemplate.Rule.and 1 16, PEqualNP.UniformTemplate.Rule.ex 1 17, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.and 2 19, PEqualNP.UniformTemplate.Rule.and 15 20, PEqualNP.UniformTemplate.Rule.ex 3 21]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 22) t = true ↔
      (PEqualNP.UniformTemplate.dig n t 1) = (PEqualNP.UniformTemplate.dig n t 2) + 3) := by
  intro n m k hn hk T s t ht
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, hp⟩ := PEqualNP.Outside.L_lib_25061.iter_round n 3 m T k' (T.map fun _ => 0)
  have hs : s = PEqualNP.UniformTemplate.round n 3 m PEqualNP.Outside.L_lib_25061.rules p := hp
  have hn' : 0 < n := hn
  have hf := PEqualNP.Outside.L_lib_25061.final n m p
    ⟨PEqualNP.UniformTemplate.dig n t 1, PEqualNP.Outside.L_lib_25061.dig_lt hn' t 1⟩
    ⟨PEqualNP.UniformTemplate.dig n t 2, PEqualNP.Outside.L_lib_25061.dig_lt hn' t 2⟩
    ⟨PEqualNP.UniformTemplate.dig n t 3, PEqualNP.Outside.L_lib_25061.dig_lt hn' t 3⟩
  unfold PEqualNP.Outside.L_lib_25061.holds at hf
  rw [PEqualNP.Outside.L_lib_25061.pack_unpack hn' ht, ← hs] at hf
  exact hf

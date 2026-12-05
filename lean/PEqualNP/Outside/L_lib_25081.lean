import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25081_aux

open PEqualNP.UniformTemplate

/-! ### bits of `maskOf` -/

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

/-! ### digits -/

theorem dig_lt {n : ℕ} (hn : 0 < n) (t a : ℕ) : dig n t a < n := Nat.mod_lt _ hn

theorem setDig_split {n t a v : ℕ} :
    setDig n t a v = (n * (t / n ^ (a - 1) / n) + v) * n ^ (a - 1) + t % n ^ (a - 1) := by
  have h1 := Nat.div_add_mod t (n ^ (a - 1))
  have h2 := Nat.div_add_mod (t / n ^ (a - 1)) n
  unfold setDig dig
  generalize n ^ (a - 1) = p at *
  generalize t / p = q at *
  generalize t % p = R at *
  generalize q / n = A at *
  generalize q % n = d at *
  subst h1
  subst h2
  have e : p * (n * A + d) + R = (n * A * p + R) + d * p := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem setDig_div {n t a v : ℕ} (hn : 0 < n) :
    setDig n t a v / n ^ (a - 1) = n * (t / n ^ (a - 1) / n) + v := by
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  rw [setDig_split, Nat.add_comm, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]

theorem setDig_mod {n t a v : ℕ} :
    setDig n t a v % n ^ (a - 1) = t % n ^ (a - 1) := by
  rw [setDig_split, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem dig_setDig_same {n t a v : ℕ} (hn : 0 < n) (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  unfold dig
  rw [setDig_div hn, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

theorem dig_setDig_lt {n t a v b : ℕ} (hb : 1 ≤ b) (hba : b < a) :
    dig n (setDig n t a v) b = dig n t b := by
  unfold dig
  have hd : n ^ (b - 1) * n ∣ n ^ (a - 1) := by
    rw [← pow_succ]
    exact pow_dvd_pow n (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self t,
    ← Nat.mod_mod_of_dvd (setDig n t a v) hd, setDig_mod, Nat.mod_mod_of_dvd t hd]

theorem setDig_lt_pow {n t a v r : ℕ} (hn : 0 < n) (hv : v < n) (ha : 1 ≤ a) (har : a ≤ r)
    (ht : t < n ^ r) : setDig n t a v < n ^ r := by
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have he : n ^ r = n ^ (a - 1) * (n * n ^ (r - a)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hq : t / n ^ (a - 1) / n < n ^ (r - a) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hn)]
    calc t < n ^ r := ht
      _ = n ^ (r - a) * (n ^ (a - 1) * n) := by rw [he]; ring
  have hR : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  rw [setDig_split, he]
  generalize t / n ^ (a - 1) / n = A at *
  generalize t % n ^ (a - 1) = R at *
  generalize n ^ (a - 1) = p at *
  generalize n ^ (r - a) = K at *
  have h1 : n * A + v + 1 ≤ n * K := by
    have : n * (A + 1) ≤ n * K := Nat.mul_le_mul_left n hq
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  calc (n * A + v) * p + R < (n * A + v) * p + p := by omega
    _ = (n * A + v + 1) * p := by ring
    _ ≤ (n * K) * p := Nat.mul_le_mul_right p h1
    _ = p * (n * K) := by ring

/-! ### one round, rule by rule (as in L_lib_7451) -/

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

theorem rr (n r m : ℕ) (rules : List Rule) (prv : List Nat) (J : ℕ) (rl : Rule)
    (hJ : 1 ≤ J) (h : rules[J - 1]? = some rl) (he : Earlier (J - 1) rl) :
    getRel (round n r m rules prv) J = evalRule n r m prv (round n r m rules prv) rl := by
  have := roundRule n r m rules prv (J - 1) rl h he
  rwa [Nat.sub_add_cancel hJ] at this

theorem rr_lt (n r m : ℕ) (rules : List Rule) (prv : List Nat) (J a b t : ℕ)
    (hJ : 1 ≤ J) (h : rules[J - 1]? = some (.lt a b)) (ht : t < n ^ r) :
    (getRel (round n r m rules prv) J).testBit t = decide (dig n t a < dig n t b) := by
  rw [rr n r m rules prv J _ hJ h trivial]
  exact testBit_maskOf_of_lt _ ht

theorem rr_and (n r m : ℕ) (rules : List Rule) (prv : List Nat) (J i k t : ℕ)
    (hJ : 1 ≤ J) (h : rules[J - 1]? = some (.and i k)) (hi : 1 ≤ i ∧ i ≤ J - 1)
    (hk : 1 ≤ k ∧ k ≤ J - 1) :
    (getRel (round n r m rules prv) J).testBit t =
      ((getRel (round n r m rules prv) i).testBit t &&
        (getRel (round n r m rules prv) k).testBit t) := by
  rw [rr n r m rules prv J _ hJ h ⟨hi, hk⟩]
  exact Nat.testBit_and _ _ _

theorem rr_not (n r m : ℕ) (rules : List Rule) (prv : List Nat) (J i t : ℕ)
    (hJ : 1 ≤ J) (h : rules[J - 1]? = some (.not i)) (hi : 1 ≤ i ∧ i ≤ J - 1)
    (ht : t < n ^ r) :
    (getRel (round n r m rules prv) J).testBit t =
      !((getRel (round n r m rules prv) i).testBit t) := by
  rw [rr n r m rules prv J _ hJ h hi]
  simp only [evalRule]
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [ht]

theorem rr_ex (n r m : ℕ) (rules : List Rule) (prv : List Nat) (J a i t : ℕ)
    (hJ : 1 ≤ J) (h : rules[J - 1]? = some (.ex a i)) (hi : 1 ≤ i ∧ i ≤ J - 1)
    (ht : t < n ^ r) :
    (getRel (round n r m rules prv) J).testBit t =
      (List.range n).any (fun v => (getRel (round n r m rules prv) i).testBit (setDig n t a v)) := by
  rw [rr n r m rules prv J _ hJ h hi]
  exact testBit_maskOf_of_lt _ ht

theorem iter_succ' (n r m : ℕ) (R : List Rule) :
    ∀ k s, iter n r m R (k + 1) s = round n r m R (iter n r m R k s)
  | 0, _ => rfl
  | k + 1, s => iter_succ' n r m R k (round n r m R s)


/-- replacing digit four of a four-digit tuple -/
theorem d4 {n t v : ℕ} (hn : 0 < n) (hv : v < n) (ht : t < n ^ 4) :
    setDig n t 4 v < n ^ 4 ∧ dig n (setDig n t 4 v) 4 = v ∧
      dig n (setDig n t 4 v) 1 = dig n t 1 ∧ dig n (setDig n t 4 v) 2 = dig n t 2 ∧
      dig n (setDig n t 4 v) 3 = dig n t 3 :=
  ⟨setDig_lt_pow hn hv (by norm_num) le_rfl ht, dig_setDig_same hn hv,
    dig_setDig_lt (by norm_num) (by norm_num), dig_setDig_lt (by norm_num) (by norm_num),
    dig_setDig_lt (by norm_num) (by norm_num)⟩

theorem rr_E (n r m : ℕ) (rules : List Rule) (prv : List Nat) (J a b t : ℕ)
    (hJ : 1 ≤ J) (h : rules[J - 1]? = some (.E a b)) (ht : t < n ^ r) :
    (getRel (round n r m rules prv) J).testBit t = adj m (dig n t a) (dig n t b) := by
  rw [rr n r m rules prv J _ hJ h trivial]
  exact testBit_maskOf_of_lt _ ht

theorem rr_eq (n r m : ℕ) (rules : List Rule) (prv : List Nat) (J a b t : ℕ)
    (hJ : 1 ≤ J) (h : rules[J - 1]? = some (.eq a b)) (ht : t < n ^ r) :
    (getRel (round n r m rules prv) J).testBit t = (dig n t a == dig n t b) := by
  rw [rr n r m rules prv J _ hJ h trivial]
  exact testBit_maskOf_of_lt _ ht

theorem rr_or (n r m : ℕ) (rules : List Rule) (prv : List Nat) (J i k t : ℕ)
    (hJ : 1 ≤ J) (h : rules[J - 1]? = some (.or i k)) (hi : 1 ≤ i ∧ i ≤ J - 1)
    (hk : 1 ≤ k ∧ k ≤ J - 1) :
    (getRel (round n r m rules prv) J).testBit t =
      ((getRel (round n r m rules prv) i).testBit t ||
        (getRel (round n r m rules prv) k).testBit t) := by
  rw [rr n r m rules prv J _ hJ h ⟨hi, hk⟩]
  exact Nat.testBit_or _ _ _

def TT : List Rule := [Rule.E 1 2, Rule.E 1 3, Rule.E 2 3, Rule.eq 4 1, Rule.eq 4 2,
  Rule.eq 4 3, Rule.E 4 1, Rule.E 4 2, Rule.E 4 3, Rule.or 4 5, Rule.or 6 10, Rule.or 7 11,
  Rule.or 8 12, Rule.or 9 13, Rule.not 14, Rule.ex 4 15, Rule.not 16, Rule.and 1 2,
  Rule.and 3 18, Rule.and 17 19]

theorem w15 (m : ℕ) (prv : List ℕ) (n t : ℕ) (ht : t < n ^ 4) :
    ((getRel (round n 4 m TT prv) 15).testBit t = true ↔
      ¬ (dig n t 4 = dig n t 1 ∨ dig n t 4 = dig n t 2 ∨ dig n t 4 = dig n t 3 ∨
        adj m (dig n t 4) (dig n t 1) = true ∨ adj m (dig n t 4) (dig n t 2) = true ∨
        adj m (dig n t 4) (dig n t 3) = true)) := by
  rw [rr_not n 4 m TT prv 15 14 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht,
    rr_or n 4 m TT prv 14 9 13 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩,
    rr_or n 4 m TT prv 13 8 12 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩,
    rr_or n 4 m TT prv 12 7 11 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩,
    rr_or n 4 m TT prv 11 6 10 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩,
    rr_or n 4 m TT prv 10 4 5 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩,
    rr_E n 4 m TT prv 9 4 3 t (by norm_num) rfl ht,
    rr_E n 4 m TT prv 8 4 2 t (by norm_num) rfl ht,
    rr_E n 4 m TT prv 7 4 1 t (by norm_num) rfl ht,
    rr_eq n 4 m TT prv 6 4 3 t (by norm_num) rfl ht,
    rr_eq n 4 m TT prv 5 4 2 t (by norm_num) rfl ht,
    rr_eq n 4 m TT prv 4 4 1 t (by norm_num) rfl ht]
  generalize dig n t 4 = x4
  generalize dig n t 1 = x1
  generalize dig n t 2 = x2
  generalize dig n t 3 = x3
  generalize adj m x4 x1 = b1
  generalize adj m x4 x2 = b2
  generalize adj m x4 x3 = b3
  rw [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
    Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne,
    beq_eq_false_iff_ne]
  cases b1 <;> cases b2 <;> cases b3 <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    or_false, true_and, false_and, and_false, or_true, not_true, ne_eq]
  all_goals tauto

theorem w16 {n : ℕ} (hn : 0 < n) (m : ℕ) (prv : List ℕ) (t : ℕ) (ht : t < n ^ 4) :
    ((getRel (round n 4 m TT prv) 16).testBit t = true ↔
      ∃ v, v < n ∧ ¬ (v = dig n t 1 ∨ v = dig n t 2 ∨ v = dig n t 3 ∨
          adj m v (dig n t 1) = true ∨ adj m v (dig n t 2) = true ∨
          adj m v (dig n t 3) = true)) := by
  rw [rr_ex n 4 m TT prv 16 4 15 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht]
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hb⟩
    obtain ⟨hs, e4, e1, e2, e3⟩ := d4 hn hv ht
    rw [w15 m prv n _ hs, e4, e1, e2, e3] at hb
    exact ⟨v, hv, hb⟩
  · rintro ⟨v, hv, hb⟩
    obtain ⟨hs, e4, e1, e2, e3⟩ := d4 hn hv ht
    refine ⟨v, hv, ?_⟩
    rw [w15 m prv n _ hs, e4, e1, e2, e3]
    exact hb

theorem round_main {n : ℕ} (hn : 0 < n) (m : ℕ) (prv : List ℕ) (t : ℕ) (ht : t < n ^ 4) :
    (getRel (round n 4 m TT prv) 20).testBit t = true ↔
      (adj m (dig n t 1) (dig n t 2) = true ∧ adj m (dig n t 1) (dig n t 3) = true ∧
        adj m (dig n t 2) (dig n t 3) = true ∧
        ∀ w : ℕ, w < n → w ≠ dig n t 1 → w ≠ dig n t 2 → w ≠ dig n t 3 →
          (adj m w (dig n t 1) = true ∨ adj m w (dig n t 2) = true ∨
            adj m w (dig n t 3) = true)) := by
  have h17 : ((getRel (round n 4 m TT prv) 17).testBit t = true ↔
      ¬ (getRel (round n 4 m TT prv) 16).testBit t = true) := by
    rw [rr_not n 4 m TT prv 17 16 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht]
    simp
  have h1 : ((getRel (round n 4 m TT prv) 1).testBit t = true ↔
      adj m (dig n t 1) (dig n t 2) = true) := by
    rw [rr_E n 4 m TT prv 1 1 2 t (by norm_num) rfl ht]
  have h2 : ((getRel (round n 4 m TT prv) 2).testBit t = true ↔
      adj m (dig n t 1) (dig n t 3) = true) := by
    rw [rr_E n 4 m TT prv 2 1 3 t (by norm_num) rfl ht]
  have h3 : ((getRel (round n 4 m TT prv) 3).testBit t = true ↔
      adj m (dig n t 2) (dig n t 3) = true) := by
    rw [rr_E n 4 m TT prv 3 2 3 t (by norm_num) rfl ht]
  have h18 : ((getRel (round n 4 m TT prv) 18).testBit t = true ↔
      (getRel (round n 4 m TT prv) 1).testBit t = true ∧
        (getRel (round n 4 m TT prv) 2).testBit t = true) := by
    rw [rr_and n 4 m TT prv 18 1 2 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩, Bool.and_eq_true]
  have h19 : ((getRel (round n 4 m TT prv) 19).testBit t = true ↔
      (getRel (round n 4 m TT prv) 3).testBit t = true ∧
        (getRel (round n 4 m TT prv) 18).testBit t = true) := by
    rw [rr_and n 4 m TT prv 19 3 18 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩, Bool.and_eq_true]
  have h20 : ((getRel (round n 4 m TT prv) 20).testBit t = true ↔
      (getRel (round n 4 m TT prv) 17).testBit t = true ∧
        (getRel (round n 4 m TT prv) 19).testBit t = true) := by
    rw [rr_and n 4 m TT prv 20 17 19 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩, Bool.and_eq_true]
  rw [h20, h17, h19, h18, w16 hn m prv t ht, h1, h2, h3]
  generalize dig n t 1 = x1
  generalize dig n t 2 = x2
  generalize dig n t 3 = x3
  constructor
  · rintro ⟨hN, h23, h12, h13⟩
    refine ⟨h12, h13, h23, fun w hw hw1 hw2 hw3 => ?_⟩
    by_contra hc
    refine hN ⟨w, hw, fun h => ?_⟩
    rcases h with h | h | h | h | h | h
    · exact hw1 h
    · exact hw2 h
    · exact hw3 h
    · exact hc (Or.inl h)
    · exact hc (Or.inr (Or.inl h))
    · exact hc (Or.inr (Or.inr h))
  · rintro ⟨h12, h13, h23, hall⟩
    refine ⟨?_, h23, h12, h13⟩
    rintro ⟨v, hv, hP⟩
    apply hP
    by_cases e1 : v = x1
    · exact Or.inl e1
    by_cases e2 : v = x2
    · exact Or.inr (Or.inl e2)
    by_cases e3 : v = x3
    · exact Or.inr (Or.inr (Or.inl e3))
    exact Or.inr (Or.inr (Or.inr (hall v hv e1 e2 e3)))

end PEqualNP.Outside.L_lib_25081_aux

theorem PEqualNP.Outside.L_lib_25081 : ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.eq 4 1, PEqualNP.UniformTemplate.Rule.eq 4 2, PEqualNP.UniformTemplate.Rule.eq 4 3, PEqualNP.UniformTemplate.Rule.E 4 1, PEqualNP.UniformTemplate.Rule.E 4 2, PEqualNP.UniformTemplate.Rule.E 4 3, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 6 10, PEqualNP.UniformTemplate.Rule.or 7 11, PEqualNP.UniformTemplate.Rule.or 8 12, PEqualNP.UniformTemplate.Rule.or 9 13, PEqualNP.UniformTemplate.Rule.not 14, PEqualNP.UniformTemplate.Rule.ex 4 15, PEqualNP.UniformTemplate.Rule.not 16, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.and 3 18, PEqualNP.UniformTemplate.Rule.and 17 19]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 4 m T k (T.map fun _ => 0)
  let dt : ℕ → ℕ → ℕ → Prop := fun x y z => PEqualNP.UniformTemplate.adj m x y = true ∧ PEqualNP.UniformTemplate.adj m x z = true ∧ PEqualNP.UniformTemplate.adj m y z = true ∧
    ∀ w : ℕ, w < n → w ≠ x → w ≠ y → w ≠ z →
      (PEqualNP.UniformTemplate.adj m w x = true ∨ PEqualNP.UniformTemplate.adj m w y = true ∨ PEqualNP.UniformTemplate.adj m w z = true)
  ∀ t : ℕ, t < n ^ 4 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 20) t = true ↔
      dt (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 2) (PEqualNP.UniformTemplate.dig n t 3)) := by
  intro n m k hn hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro T s dt t ht
  show (PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.iter n 4 m PEqualNP.Outside.L_lib_25081_aux.TT (k' + 1)
        (PEqualNP.Outside.L_lib_25081_aux.TT.map fun _ => 0)) 20).testBit t = true ↔ _
  rw [PEqualNP.Outside.L_lib_25081_aux.iter_succ']
  exact PEqualNP.Outside.L_lib_25081_aux.round_main (by omega) m _ t ht

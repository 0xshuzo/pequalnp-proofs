import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24880_aux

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

/-- replacing digit five of a five-digit tuple -/
theorem d5 {n t v : ℕ} (hn : 0 < n) (hv : v < n) (ht : t < n ^ 5) :
    setDig n t 5 v < n ^ 5 ∧ dig n (setDig n t 5 v) 5 = v ∧
      dig n (setDig n t 5 v) 1 = dig n t 1 ∧ dig n (setDig n t 5 v) 2 = dig n t 2 ∧
      dig n (setDig n t 5 v) 3 = dig n t 3 ∧ dig n (setDig n t 5 v) 4 = dig n t 4 :=
  ⟨setDig_lt_pow hn hv (by norm_num) le_rfl ht, dig_setDig_same hn hv,
    dig_setDig_lt (by norm_num) (by norm_num), dig_setDig_lt (by norm_num) (by norm_num),
    dig_setDig_lt (by norm_num) (by norm_num), dig_setDig_lt (by norm_num) (by norm_num)⟩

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

def TT : List Rule := [Rule.lt 5 1, Rule.lt 3 5, Rule.and 1 2, Rule.lt 3 1, Rule.ex 5 3,
  Rule.not 5, Rule.and 4 6, Rule.lt 5 2, Rule.ex 5 8, Rule.not 9, Rule.lt 4 5, Rule.ex 5 11,
  Rule.not 12, Rule.and 7 10, Rule.and 14 13]

theorem round_main {n : ℕ} (hn : 0 < n) (m : ℕ) (prv : List ℕ) (t : ℕ) (ht : t < n ^ 5) :
    (getRel (round n 5 m TT prv) 15).testBit t = true ↔
      (dig n t 1 = dig n t 3 + 1 ∧ dig n t 2 = 0 ∧ dig n t 4 = n - 1) := by
  have h1 : ∀ t, t < n ^ 5 →
      ((getRel (round n 5 m TT prv) 1).testBit t = true ↔ dig n t 5 < dig n t 1) := by
    intro t ht
    rw [rr_lt n 5 m TT prv 1 5 1 t (by norm_num) rfl ht]
    simp
  have h2 : ∀ t, t < n ^ 5 →
      ((getRel (round n 5 m TT prv) 2).testBit t = true ↔ dig n t 3 < dig n t 5) := by
    intro t ht
    rw [rr_lt n 5 m TT prv 2 3 5 t (by norm_num) rfl ht]
    simp
  have h3 : ∀ t, t < n ^ 5 →
      ((getRel (round n 5 m TT prv) 3).testBit t = true ↔
        dig n t 5 < dig n t 1 ∧ dig n t 3 < dig n t 5) := by
    intro t ht
    rw [rr_and n 5 m TT prv 3 1 2 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩, Bool.and_eq_true, h1 t ht, h2 t ht]
  have h4 : ((getRel (round n 5 m TT prv) 4).testBit t = true ↔ dig n t 3 < dig n t 1) := by
    rw [rr_lt n 5 m TT prv 4 3 1 t (by norm_num) rfl ht]
    simp
  have h5 : ((getRel (round n 5 m TT prv) 5).testBit t = true ↔
      ∃ v, v < n ∧ v < dig n t 1 ∧ dig n t 3 < v) := by
    rw [rr_ex n 5 m TT prv 5 5 3 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht]
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨hs, e5, e1, _, e3, _⟩ := d5 hn hv ht
      rw [h3 _ hs, e5, e1, e3] at hb
      exact ⟨v, hv, hb⟩
    · rintro ⟨v, hv, hb⟩
      obtain ⟨hs, e5, e1, _, e3, _⟩ := d5 hn hv ht
      refine ⟨v, hv, ?_⟩
      rw [h3 _ hs, e5, e1, e3]
      exact hb
  have h6 : ((getRel (round n 5 m TT prv) 6).testBit t = true ↔
      ¬ (getRel (round n 5 m TT prv) 5).testBit t = true) := by
    rw [rr_not n 5 m TT prv 6 5 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht]
    simp
  have h7 : ((getRel (round n 5 m TT prv) 7).testBit t = true ↔
      (getRel (round n 5 m TT prv) 4).testBit t = true ∧
        (getRel (round n 5 m TT prv) 6).testBit t = true) := by
    rw [rr_and n 5 m TT prv 7 4 6 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩, Bool.and_eq_true]
  have h8 : ∀ t, t < n ^ 5 →
      ((getRel (round n 5 m TT prv) 8).testBit t = true ↔ dig n t 5 < dig n t 2) := by
    intro t ht
    rw [rr_lt n 5 m TT prv 8 5 2 t (by norm_num) rfl ht]
    simp
  have h9 : ((getRel (round n 5 m TT prv) 9).testBit t = true ↔
      ∃ v, v < n ∧ v < dig n t 2) := by
    rw [rr_ex n 5 m TT prv 9 5 8 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht]
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨hs, e5, _, e2, _, _⟩ := d5 hn hv ht
      rw [h8 _ hs, e5, e2] at hb
      exact ⟨v, hv, hb⟩
    · rintro ⟨v, hv, hb⟩
      obtain ⟨hs, e5, _, e2, _, _⟩ := d5 hn hv ht
      refine ⟨v, hv, ?_⟩
      rw [h8 _ hs, e5, e2]
      exact hb
  have h10 : ((getRel (round n 5 m TT prv) 10).testBit t = true ↔
      ¬ (getRel (round n 5 m TT prv) 9).testBit t = true) := by
    rw [rr_not n 5 m TT prv 10 9 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht]
    simp
  have h11 : ∀ t, t < n ^ 5 →
      ((getRel (round n 5 m TT prv) 11).testBit t = true ↔ dig n t 4 < dig n t 5) := by
    intro t ht
    rw [rr_lt n 5 m TT prv 11 4 5 t (by norm_num) rfl ht]
    simp
  have h12 : ((getRel (round n 5 m TT prv) 12).testBit t = true ↔
      ∃ v, v < n ∧ dig n t 4 < v) := by
    rw [rr_ex n 5 m TT prv 12 5 11 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht]
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨hs, e5, _, _, _, e4⟩ := d5 hn hv ht
      rw [h11 _ hs, e5, e4] at hb
      exact ⟨v, hv, hb⟩
    · rintro ⟨v, hv, hb⟩
      obtain ⟨hs, e5, _, _, _, e4⟩ := d5 hn hv ht
      refine ⟨v, hv, ?_⟩
      rw [h11 _ hs, e5, e4]
      exact hb
  have h13 : ((getRel (round n 5 m TT prv) 13).testBit t = true ↔
      ¬ (getRel (round n 5 m TT prv) 12).testBit t = true) := by
    rw [rr_not n 5 m TT prv 13 12 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩ ht]
    simp
  have h14 : ((getRel (round n 5 m TT prv) 14).testBit t = true ↔
      (getRel (round n 5 m TT prv) 7).testBit t = true ∧
        (getRel (round n 5 m TT prv) 10).testBit t = true) := by
    rw [rr_and n 5 m TT prv 14 7 10 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩, Bool.and_eq_true]
  have h15 : ((getRel (round n 5 m TT prv) 15).testBit t = true ↔
      (getRel (round n 5 m TT prv) 14).testBit t = true ∧
        (getRel (round n 5 m TT prv) 13).testBit t = true) := by
    rw [rr_and n 5 m TT prv 15 14 13 t (by norm_num) rfl ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩, Bool.and_eq_true]
  rw [h15, h14, h13, h12, h7, h10, h9, h4, h6, h5]
  have b1 := dig_lt hn t 1
  have b2 := dig_lt hn t 2
  have b3 := dig_lt hn t 3
  have b4 := dig_lt hn t 4
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      exact hb ⟨dig n t 3 + 1, by omega, by omega, by omega⟩
    · by_contra hne
      exact hc ⟨0, by omega, by omega⟩
    · by_contra hne
      exact hd ⟨n - 1, by omega, by omega⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨v, hv, h1, h2⟩
      omega
    · rintro ⟨v, hv, h1⟩
      omega
    · rintro ⟨v, hv, h1⟩
      omega

end PEqualNP.Outside.L_lib_24880_aux

theorem PEqualNP.Outside.L_lib_24880 : ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 5 1, PEqualNP.UniformTemplate.Rule.lt 3 5, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.ex 5 3, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 4 6, PEqualNP.UniformTemplate.Rule.lt 5 2, PEqualNP.UniformTemplate.Rule.ex 5 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.lt 4 5, PEqualNP.UniformTemplate.Rule.ex 5 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 7 10, PEqualNP.UniformTemplate.Rule.and 14 13]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 5 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 5 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 15) t = true ↔ (PEqualNP.UniformTemplate.dig n t 1 = PEqualNP.UniformTemplate.dig n t 3 + 1 ∧ PEqualNP.UniformTemplate.dig n t 2 = 0 ∧ PEqualNP.UniformTemplate.dig n t 4 = n - 1)) := by
  intro n m k hn hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro T s t ht
  show (PEqualNP.UniformTemplate.getRel
      (PEqualNP.UniformTemplate.iter n 5 m PEqualNP.Outside.L_lib_24880_aux.TT (k' + 1)
        (PEqualNP.Outside.L_lib_24880_aux.TT.map fun _ => 0)) 15).testBit t = true ↔ _
  rw [PEqualNP.Outside.L_lib_24880_aux.iter_succ']
  exact PEqualNP.Outside.L_lib_24880_aux.round_main (by omega) m _ t ht

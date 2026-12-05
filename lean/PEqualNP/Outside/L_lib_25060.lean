import Mathlib.Data.List.GetD
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25060_aux

open PEqualNP.UniformTemplate

abbrev Pred := Nat → Nat → Nat → Prop

def propGet (l : List Pred) (i : Nat) : Pred := l.getD (i - 1) (fun _ _ _ => False)

def slot (a x y z : Nat) : Nat := if a = 1 then x else if a = 2 then y else z

def upd (a v : Nat) (p : Pred) (x y z : Nat) : Prop :=
  if a = 1 then p v y z else if a = 2 then p x v z else p x y v

def propEval (n m : Nat) (cur : List Pred) : Rule → Pred
  | .E a b => fun x y z => adj m (slot a x y z) (slot b x y z) = true
  | .eq a b => fun x y z => slot a x y z = slot b x y z
  | .lt a b => fun x y z => slot a x y z < slot b x y z
  | .and i j => fun x y z => propGet cur i x y z ∧ propGet cur j x y z
  | .or i j => fun x y z => propGet cur i x y z ∨ propGet cur j x y z
  | .not i => fun x y z => ¬ propGet cur i x y z
  | .ex a i => fun x y z => ∃ v : Nat, v < n ∧ upd a v (propGet cur i) x y z
  | .prev _ => fun _ _ _ => False

def propRound (n m : Nat) (rules : List Rule) : List Pred :=
  rules.foldl (fun cur rule => cur ++ [propEval n m cur rule]) []

def rules25060 : List Rule :=
  [.lt 1 3, .E 2 1, .and 1 2, .ex 1 3, .lt 3 1, .E 2 3, .and 5 6, .and 4 7,
   .ex 3 8, .and 2 9, .ex 1 10, .lt 2 3, .E 1 2, .and 12 13, .ex 2 14,
   .lt 3 2, .E 1 3, .and 16 17, .and 15 18, .ex 3 19, .and 13 20, .ex 2 21,
   .lt 2 1, .and 11 23, .ex 2 24, .and 22 25, .lt 1 2, .and 26 27,
   .ex 1 28, .and 11 29, .and 23 30, .ex 2 31, .and 22 32, .ex 1 33, .not 34]

def big (n m x : Nat) : Prop :=
  ∃ a b c : Nat, c < b ∧ b < a ∧ a < n ∧
    adj m x a = true ∧ adj m x b = true ∧ adj m x c = true

theorem template25060_round_independent {n r m : Nat} {rules : List Rule}
    (hprev : ∀ i, Rule.prev i ∉ rules) (p q : List Nat) :
    PEqualNP.UniformTemplate.round n r m rules p = PEqualNP.UniformTemplate.round n r m rules q := by
  unfold PEqualNP.UniformTemplate.round
  suffices ∀ (acc : List Nat),
      rules.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) acc =
      rules.foldl (fun cur rl => cur ++ [evalRule n r m q cur rl]) acc from this []
  intro acc
  induction rules generalizing acc with
  | nil => rfl
  | cons rl rest ih =>
      simp only [List.foldl_cons]
      have heval : evalRule n r m p acc rl = evalRule n r m q acc rl := by
        cases rl with
        | prev i => exact (hprev i (by simp)).elim
        | _ => rfl
      rw [heval]
      exact ih (fun i hi => hprev i (List.mem_cons_of_mem _ hi)) _

theorem template25060_iter_positive {n r m : Nat} {rules : List Rule}
    (hprev : ∀ i, Rule.prev i ∉ rules) {k : Nat} (hk : 0 < k) (init : List Nat) :
    iter n r m rules k init = PEqualNP.UniformTemplate.round n r m rules [] := by
  induction k generalizing init with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k ih =>
      rw [iter]
      by_cases h : k = 0
      · subst k
        exact template25060_round_independent hprev init []
      · exact ih (Nat.pos_of_ne_zero h) _

theorem template25060_mask_testBit (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  have foldBits (l : List Nat) (z : Nat) :
      (l.foldl (fun a u => if p u then a ||| (1 <<< u) else a) z).testBit t =
        (z.testBit t || l.any (fun u => p u && decide (u = t))) := by
    induction l generalizing z with
    | nil => simp
    | cons u l ih =>
        simp only [List.foldl_cons, ih, List.any_cons]
        cases p u <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
  unfold maskOf
  rw [foldBits, Nat.zero_testBit, Bool.false_or, Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨u, hu, hp, rfl⟩
    exact ⟨hu, hp⟩
  · rintro ⟨ht, hp⟩
    exact ⟨t, ht, hp, rfl⟩

theorem template25060_getRel_highBit {t : Nat} {rels : List Nat}
    (h : ∀ x ∈ rels, x.testBit t = false) (j : Nat) :
    (getRel rels j).testBit t = false := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases e : rels[j - 1]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? e)

theorem template25060_round_highBit {n r m t : Nat}
    (ht : n ^ r ≤ t) (rules : List Rule) :
    ∀ x ∈ PEqualNP.UniformTemplate.round n r m rules [], x.testBit t = false := by
  unfold PEqualNP.UniformTemplate.round
  suffices ∀ (cur : List Nat), (∀ x ∈ cur, Nat.testBit x t = false) →
      ∀ x ∈ rules.foldl (fun rels rl => rels ++ [evalRule n r m [] rels rl]) cur,
        Nat.testBit x t = false from this [] (by simp)
  intro cur hcur
  induction rules generalizing cur with
  | nil => exact hcur
  | cons rl rules ih =>
      simp only [List.foldl_cons]
      apply ih
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hcur _ hx
      · have he : x = evalRule n r m [] cur rl := List.mem_singleton.mp hx
        subst x
        have hget := template25060_getRel_highBit hcur
        cases rl <;> simp [evalRule, template25060_mask_testBit, Nat.not_lt.mpr ht, hget]
        all_goals simp [getRel]

theorem template25060_answer_iff_bits {n r m : Nat} {rules : List Rule}
    (hn : 0 < n) (hr : rules ≠ []) (hprev : ∀ i, Rule.prev i ∉ rules) :
    answer n r m rules = true ↔
      ∀ t < n ^ r, (getRel (PEqualNP.UniformTemplate.round n r m rules []) rules.length).testBit t = true := by
  have hk : 0 < rules.length * n ^ r := Nat.mul_pos (List.length_pos_iff.mpr hr) (Nat.pow_pos hn)
  simp only [answer, template25060_iter_positive hprev hk, beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one, decide_eq_true ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n ^ r
    · rw [h t ht, decide_eq_true ht]
    · rw [decide_eq_false ht]
      exact template25060_getRel_highBit (template25060_round_highBit (Nat.le_of_not_gt ht) rules)
        rules.length

def pack (n x y z : Nat) : Nat := x + n * (y + n * z)

private theorem packPair_lt {n x k b : Nat} (hx : x < n) (hk : k < b) :
    x + n * k < n * b := calc
  x + n * k < n + n * k := Nat.add_lt_add_right hx _
  _ = n * (k + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  _ ≤ n * b := Nat.mul_le_mul_left n hk

theorem pack_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    pack n x y z < n ^ 3 := by
  simpa [pack, Nat.pow_succ, Nat.mul_assoc] using packPair_lt hx (packPair_lt hy hz)

theorem dig_pack {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n)
    {a : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) : dig n (pack n x y z) a = slot a x y z := by
  have hn : 0 < n := Nat.zero_lt_of_lt hx
  have hdiv : pack n x y z / n = y + n * z := by
    rw [pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hdiv₂ : pack n x y z / (n * n) = z := by
    rw [← Nat.div_div_eq_div_mul, hdiv, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hy, Nat.zero_add]
  rcases ha with rfl | rfl | rfl
  · simp [dig, slot, pack, Nat.mod_eq_of_lt hx]
  · simp [dig, slot, hdiv, Nat.mod_eq_of_lt hy]
  · simp [dig, slot, Nat.pow_succ, hdiv₂, Nat.mod_eq_of_lt hz]

theorem setDig_pack_one {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n)
    (v : Nat) : setDig n (pack n x y z) 1 v = pack n v y z := by
  have hd : dig n (pack n x y z) 1 = x := by
    simpa [slot] using dig_pack hx hy hz (a := 1) (Or.inl rfl)
  rw [setDig, hd]
  simp only [Nat.reduceSub, Nat.pow_zero, Nat.mul_one, pack]
  omega

theorem setDig_pack_two {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n)
    (v : Nat) : setDig n (pack n x y z) 2 v = pack n x v z := by
  have hd : dig n (pack n x y z) 2 = y := by
    simpa [slot] using dig_pack hx hy hz (a := 2) (Or.inr (Or.inl rfl))
  rw [setDig, hd]
  simp only [Nat.reduceSub, Nat.pow_one, pack, Nat.mul_add]
  rw [Nat.mul_comm y n, Nat.mul_comm v n]
  omega

theorem setDig_pack_three {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n)
    (v : Nat) : setDig n (pack n x y z) 3 v = pack n x y v := by
  have hd : dig n (pack n x y z) 3 = z := by
    simpa [slot] using dig_pack hx hy hz (a := 3) (Or.inr (Or.inr rfl))
  have hmul (w : Nat) : w * n ^ (3 - 1) = n * (n * w) := by
    simp [Nat.pow_succ, Nat.mul_comm w, Nat.mul_assoc]
  rw [setDig, hd]
  simp only [hmul, pack, Nat.mul_add]
  omega

theorem pack_of_digits {n t : Nat} (ht : t < n ^ 3) :
    pack n (dig n t 1) (dig n t 2) (dig n t 3) = t := by
  have hn : 0 < n := by
    cases n with
    | zero => simp at ht
    | succ n => exact Nat.succ_pos n
  have hn₂ : 0 < n * n := Nat.mul_pos hn hn
  have hdiv : t / (n * n) < n :=
    (Nat.div_lt_iff_lt_mul hn₂).2 (by simpa [Nat.pow_succ, Nat.mul_assoc] using ht)
  calc
    pack n (dig n t 1) (dig n t 2) (dig n t 3) =
        t % n + n * ((t / n) % n + n * (t / n / n)) := by
      simp [pack, dig, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt hdiv]
    _ = t := by rw [Nat.mod_add_div, Nat.mod_add_div]

def validSlot (a : Nat) : Prop := a = 1 ∨ a = 2 ∨ a = 3

def supported : Rule → Prop
  | .E a b | .eq a b | .lt a b => validSlot a ∧ validSlot b
  | .ex a _ => validSlot a
  | .prev _ => False
  | _ => True

def agreement (n : Nat) (rels : List Nat) (preds : List Pred) : Prop :=
  rels.length = preds.length ∧
    ∀ i x y z : Nat, x < n → y < n → z < n →
      ((getRel rels i).testBit (pack n x y z) = true ↔ propGet preds i x y z)

theorem agreement_append {n w : Nat} {rels : List Nat} {preds : List Pred} {p : Pred}
    (agree : agreement n rels preds)
    (hnew : ∀ x y z : Nat, x < n → y < n → z < n →
      (w.testBit (pack n x y z) = true ↔ p x y z)) :
    agreement n (rels ++ [w]) (preds ++ [p]) := by
  obtain ⟨hlen, hg⟩ := agree
  refine ⟨by simp [hlen], ?_⟩
  intro i x y z hx hy hz
  by_cases hi : i - 1 < rels.length
  · have hi' : i - 1 < preds.length := by rwa [← hlen]
    rw [getRel, propGet, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi']
    exact hg i x y z hx hy hz
  · have hi' : preds.length ≤ i - 1 := by
      rw [← hlen]
      exact Nat.le_of_not_gt hi
    rw [getRel, propGet, List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hi),
      List.getD_append_right _ _ _ _ hi', hlen]
    cases hindex : i - 1 - preds.length with
    | zero => simpa using hnew x y z hx hy hz
    | succ j => simp [List.getD]

theorem eval_agree {n m : Nat} {rels : List Nat} {preds : List Pred}
    (agree : agreement n rels preds) {rule : Rule} (hr : supported rule)
    {x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    (evalRule n 3 m [] rels rule).testBit (pack n x y z) = true ↔
      propEval n m preds rule x y z := by
  have hp : pack n x y z < n ^ 3 := pack_lt hx hy hz
  cases rule with
  | E a b =>
      simp only [evalRule, propEval, template25060_mask_testBit, decide_eq_true hp,
        Bool.true_and, dig_pack hx hy hz hr.1, dig_pack hx hy hz hr.2]
  | eq a b =>
      simp only [evalRule, propEval, template25060_mask_testBit, decide_eq_true hp,
        Bool.true_and, dig_pack hx hy hz hr.1, dig_pack hx hy hz hr.2, beq_iff_eq]
  | lt a b =>
      simp only [evalRule, propEval, template25060_mask_testBit, decide_eq_true hp,
        Bool.true_and, dig_pack hx hy hz hr.1, dig_pack hx hy hz hr.2, decide_eq_true_eq]
  | and i j =>
      simp [evalRule, propEval, agree.2 i x y z hx hy hz, agree.2 j x y z hx hy hz]
  | or i j =>
      simp [evalRule, propEval, agree.2 i x y z hx hy hz, agree.2 j x y z hx hy hz]
  | not i =>
      have hi := agree.2 i x y z hx hy hz
      simp [evalRule, propEval, hp, ← hi]
  | ex a i =>
      simp only [evalRule, propEval, template25060_mask_testBit, decide_eq_true hp,
        Bool.true_and, List.any_eq_true, List.mem_range]
      refine exists_congr (fun v => and_congr_right fun hv => ?_)
      rcases hr with rfl | rfl | rfl
      · rw [setDig_pack_one hx hy hz v]
        exact agree.2 i v y z hv hy hz
      · rw [setDig_pack_two hx hy hz v]
        exact agree.2 i x v z hx hv hz
      · rw [setDig_pack_three hx hy hz v]
        exact agree.2 i x y v hx hy hv
  | prev i => exact False.elim hr

theorem fold_agree {n m : Nat} (rules : List Rule)
    (hs : ∀ rule ∈ rules, supported rule)
    {rels : List Nat} {preds : List Pred} (h : agreement n rels preds) :
    agreement n
      (rules.foldl (fun cur rule => cur ++ [evalRule n 3 m [] cur rule]) rels)
      (rules.foldl (fun cur rule => cur ++ [propEval n m cur rule]) preds) := by
  induction rules generalizing rels preds with
  | nil => exact h
  | cons rule rules ih =>
      simp only [List.foldl_cons]
      apply ih
      · intro r hr
        exact hs r (List.mem_cons_of_mem _ hr)
      · refine agreement_append h ?_
        intro x y z hx hy hz
        exact eval_agree h (hs rule (List.mem_cons_self)) hx hy hz

theorem round_agree (n m : Nat) :
    agreement n (PEqualNP.UniformTemplate.round n 3 m rules25060 []) (propRound n m rules25060) := by
  unfold PEqualNP.UniformTemplate.round propRound
  apply fold_agree
  · simp [rules25060, supported, validSlot]
  · exact ⟨rfl, by intros; simp [getRel, propGet]⟩

private theorem threeNeighbors_normalize (n : Nat) (edge : Nat → Prop) :
    (∃ a < n, edge a ∧ ∃ b < n, (∃ c < n, c < b ∧ edge c) ∧ b < a ∧ edge b) ↔
      ∃ a b c : Nat, c < b ∧ b < a ∧ a < n ∧ edge a ∧ edge b ∧ edge c := by
  constructor
  · rintro ⟨a, ha, hea, b, _, ⟨c, _, hcb, hec⟩, hba, heb⟩
    exact ⟨a, b, c, hcb, hba, ha, hea, heb, hec⟩
  · rintro ⟨a, b, c, hcb, hba, ha, hea, heb, hec⟩
    have hb := Nat.lt_trans hba ha
    exact ⟨a, ha, hea, b, hb, ⟨c, Nat.lt_trans hcb hb, hcb, hec⟩, hba, heb⟩

theorem propRule11_iff_big (n m x y z : Nat) :
    propGet (propRound n m rules25060) 11 x y z ↔ big n m y := by
  conv =>
    lhs
    cbv
  change
    (∃ a < n, adj m y a = true ∧
      ∃ b < n, (∃ c < n, c < b ∧ adj m y c = true) ∧ b < a ∧ adj m y b = true) ↔
      big n m y
  exact threeNeighbors_normalize n (fun v => adj m y v = true)

theorem propRule22_iff_big (n m x y z : Nat) :
    propGet (propRound n m rules25060) 22 x y z ↔ big n m x := by
  conv =>
    lhs
    cbv
  change
    (∃ a < n, adj m x a = true ∧
      ∃ b < n, (∃ c < n, c < b ∧ adj m x c = true) ∧ b < a ∧ adj m x b = true) ↔
      big n m x
  exact threeNeighbors_normalize n (fun v => adj m x v = true)

private def propFold (n m : Nat) (rules : List Rule) (cur : List Pred) : List Pred :=
  rules.foldl (fun cur rule => cur ++ [propEval n m cur rule]) cur

private theorem propFold_length (n m : Nat) (rules : List Rule) (cur : List Pred) :
    (propFold n m rules cur).length = cur.length + rules.length := by
  induction rules generalizing cur with
  | nil => simp [propFold]
  | cons rule rest ih =>
    change (propFold n m rest (cur ++ [propEval n m cur rule])).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem propGet_append_left (left right : List Pred) (i : Nat) (hi : i - 1 < left.length) :
    propGet (left ++ right) i = propGet left i := by
  simp only [propGet, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem propFold_get (n m : Nat) (rules : List Rule) (cur : List Pred) (i : Nat)
    (hi : i - 1 < cur.length) : propGet (propFold n m rules cur) i = propGet cur i := by
  induction rules generalizing cur with
  | nil => rfl
  | cons rule rest ih =>
    change propGet (propFold n m rest (cur ++ [propEval n m cur rule])) i = _
    rw [ih _ (by simp only [List.length_append, List.length_singleton]; omega)]
    exact propGet_append_left _ _ _ hi

private theorem propRound_get_take (n m : Nat) (rules : List Rule) (j i : Nat)
    (hi : i - 1 < min j rules.length) :
    propGet (propRound n m rules) i = propGet (propRound n m (rules.take j)) i := by
  change propGet (propFold n m rules []) i = propGet (propFold n m (rules.take j) []) i
  conv =>
    lhs
    rw [← List.take_append_drop j rules]
    unfold propFold
    rw [List.foldl_append]
  change propGet (propFold n m (rules.drop j) (propFold n m (rules.take j) [])) i = _
  apply propFold_get
  simpa only [propFold_length, List.length_nil, Nat.zero_add, List.length_take] using hi

private theorem propRound_lookup (n m : Nat) (rules : List Rule) (i : Nat) (hi : i < rules.length) :
    propGet (propRound n m rules) (i + 1) =
      propEval n m (propRound n m (rules.take i)) rules[i] := by
  let cur := propFold n m (rules.take i) []
  have hlen : cur.length = i := by
    simp only [cur, propFold_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi)]
  change propGet (propFold n m rules []) (i + 1) = propEval n m cur rules[i]
  conv =>
    lhs
    rw [← List.take_append_drop i rules]
    unfold propFold
    rw [List.foldl_append, List.drop_eq_getElem_cons hi, List.foldl_cons]
  change propGet (propFold n m (rules.drop (i + 1)) (cur ++ [propEval n m cur rules[i]]))
    (i + 1) = _
  have hindex : (i + 1) - 1 < (cur ++ [propEval n m cur rules[i]]).length := by
    simp only [Nat.add_sub_cancel, List.length_append, List.length_singleton, hlen]
    exact Nat.lt_succ_self i
  rw [propFold_get n m (rules.drop (i + 1)) _ (i + 1) hindex]
  simp only [propGet, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem propRound_lt {n m : Nat} {rules : List Rule} {j a b : Nat}
    (hj : j < rules.length) (hr : rules[j] = .lt a b) :
    propGet (propRound n m rules) (j + 1) = fun x y z => slot a x y z < slot b x y z := by
  rw [propRound_lookup n m rules j hj, hr]
  rfl

private theorem propRound_and {n m : Nat} {rules : List Rule} {j a b : Nat}
    (hj : j < rules.length) (hr : rules[j] = .and a b)
    (ha : a - 1 < min j rules.length) (hb : b - 1 < min j rules.length) :
    propGet (propRound n m rules) (j + 1) = fun x y z =>
      propGet (propRound n m rules) a x y z ∧ propGet (propRound n m rules) b x y z := by
  rw [propRound_lookup n m rules j hj, hr]
  change (fun x y z => propGet (propRound n m (rules.take j)) a x y z ∧
    propGet (propRound n m (rules.take j)) b x y z) = _
  rw [← propRound_get_take n m rules j a ha, ← propRound_get_take n m rules j b hb]

private theorem propRound_ex {n m : Nat} {rules : List Rule} {j a i : Nat}
    (hj : j < rules.length) (hr : rules[j] = .ex a i) (hi : i - 1 < min j rules.length) :
    propGet (propRound n m rules) (j + 1) = fun x y z =>
      ∃ v : Nat, v < n ∧ upd a v (propGet (propRound n m rules) i) x y z := by
  rw [propRound_lookup n m rules j hj, hr]
  change (fun x y z => ∃ v : Nat, v < n ∧ upd a v
    (propGet (propRound n m (rules.take j)) i) x y z) = _
  rw [← propRound_get_take n m rules j i hi]

private theorem propRound_not {n m : Nat} {rules : List Rule} {j i : Nat}
    (hj : j < rules.length) (hr : rules[j] = .not i) (hi : i - 1 < min j rules.length) :
    propGet (propRound n m rules) (j + 1) = fun x y z => ¬ propGet (propRound n m rules) i x y z := by
  rw [propRound_lookup n m rules j hj, hr]
  change (fun x y z => ¬ propGet (propRound n m (rules.take j)) i x y z) = _
  rw [← propRound_get_take n m rules j i hi]

private theorem fourBig_iff (n : Nat) (big : Nat → Prop) :
    (∃ a : Nat, a < n ∧ big a ∧
      (∃ b : Nat, b < n ∧ b < a ∧ big b ∧
        (∃ c : Nat, c < n ∧ (big c ∧ (∃ d : Nat, d < n ∧ big d ∧ d < c)) ∧ c < b))) ↔
    (∃ a b c d : Nat, d < c ∧ c < b ∧ b < a ∧ a < n ∧ big a ∧ big b ∧ big c ∧ big d) := by
  constructor
  · intro h
    obtain ⟨a, ha, hba, b, _, hba_lt, hbb, c, _, ⟨hbc, d, _, hbd, hdc⟩, hcb⟩ := h
    exact ⟨a, b, c, d, hdc, hcb, hba_lt, ha, hba, hbb, hbc, hbd⟩
  · intro h
    obtain ⟨a, b, c, d, hdc, hcb, hba_lt, ha, hba, hbb, hbc, hbd⟩ := h
    have hb := Nat.lt_trans hba_lt ha
    have hc := Nat.lt_trans hcb hb
    have hd := Nat.lt_trans hdc hc
    exact ⟨a, ha, hba, b, hb, hba_lt, hbb, c, hc, ⟨hbc, d, hd, hbd, hdc⟩, hcb⟩


theorem propRule35_iff_no_four_big (n m x y z : Nat)
    (h11 : ∀ a b c, propGet (propRound n m rules25060) 11 a b c ↔ big n m b)
    (h22 : ∀ a b c, propGet (propRound n m rules25060) 22 a b c ↔ big n m a) :
    propGet (propRound n m rules25060) 35 x y z ↔
      ¬ ∃ a b c d : Nat, d < c ∧ c < b ∧ b < a ∧ a < n ∧
        big n m a ∧ big n m b ∧ big n m c ∧ big n m d := by
  let W : Nat → Pred := propGet (propRound n m rules25060)
  have h11' (a b c : Nat) : W 11 a b c ↔ big n m b := h11 a b c
  have h22' (a b c : Nat) : W 22 a b c ↔ big n m a := h22 a b c
  have h23 : W 23 = fun a b _ => b < a :=
    propRound_lt (rules := rules25060) (j := 22) (a := 2) (b := 1) (by decide) rfl
  have h24 : W 24 = fun x y z => W 11 x y z ∧ W 23 x y z :=
    propRound_and (rules := rules25060) (j := 23) (a := 11) (b := 23) (by decide) rfl (by decide) (by decide)
  have h25 : W 25 = fun x y z => ∃ v : Nat, v < n ∧ W 24 x v z :=
    propRound_ex (rules := rules25060) (j := 24) (a := 2) (i := 24) (by decide) rfl (by decide)
  have h26 : W 26 = fun x y z => W 22 x y z ∧ W 25 x y z :=
    propRound_and (rules := rules25060) (j := 25) (a := 22) (b := 25) (by decide) rfl (by decide) (by decide)
  have h27 : W 27 = fun a b _ => a < b :=
    propRound_lt (rules := rules25060) (j := 26) (a := 1) (b := 2) (by decide) rfl
  have h28 : W 28 = fun x y z => W 26 x y z ∧ W 27 x y z :=
    propRound_and (rules := rules25060) (j := 27) (a := 26) (b := 27) (by decide) rfl (by decide) (by decide)
  have h29 : W 29 = fun x y z => ∃ v : Nat, v < n ∧ W 28 v y z :=
    propRound_ex (rules := rules25060) (j := 28) (a := 1) (i := 28) (by decide) rfl (by decide)
  have h30 : W 30 = fun x y z => W 11 x y z ∧ W 29 x y z :=
    propRound_and (rules := rules25060) (j := 29) (a := 11) (b := 29) (by decide) rfl (by decide) (by decide)
  have h31 : W 31 = fun x y z => W 23 x y z ∧ W 30 x y z :=
    propRound_and (rules := rules25060) (j := 30) (a := 23) (b := 30) (by decide) rfl (by decide) (by decide)
  have h32 : W 32 = fun x y z => ∃ v : Nat, v < n ∧ W 31 x v z :=
    propRound_ex (rules := rules25060) (j := 31) (a := 2) (i := 31) (by decide) rfl (by decide)
  have h33 : W 33 = fun x y z => W 22 x y z ∧ W 32 x y z :=
    propRound_and (rules := rules25060) (j := 32) (a := 22) (b := 32) (by decide) rfl (by decide) (by decide)
  have h34 : W 34 = fun x y z => ∃ v : Nat, v < n ∧ W 33 v y z :=
    propRound_ex (rules := rules25060) (j := 33) (a := 1) (i := 33) (by decide) rfl (by decide)
  have h35 : W 35 = fun x y z => ¬ W 34 x y z :=
    propRound_not (rules := rules25060) (j := 34) (i := 34) (by decide) rfl (by decide)
  change W 35 x y z ↔ _
  simp only [h35, h34, h33, h32, h31, h30, h29, h28, h27, h26, h25, h24, h23, h22', h11']
  exact not_congr (fourBig_iff n (big n m))

theorem correct_of_rule35 (n m : Nat) (hn : 1 ≤ n)
    (h35 : ∀ x y z : Nat, propGet (propRound n m rules25060) 35 x y z ↔
      ¬ ∃ a b c d : Nat, d < c ∧ c < b ∧ b < a ∧ a < n ∧
        big n m a ∧ big n m b ∧ big n m c ∧ big n m d) :
    WellFormed 3 true rules25060 = true ∧
      (answer n 3 m rules25060 = true ↔
        ¬ ∃ a b c d : Nat, d < c ∧ c < b ∧ b < a ∧ a < n ∧
          big n m a ∧ big n m b ∧ big n m c ∧ big n m d) := by
  have hnpos : 0 < n := hn
  have hprev (i : Nat) : Rule.prev i ∉ rules25060 := by simp [rules25060]
  refine ⟨by decide, ?_⟩
  rw [template25060_answer_iff_bits hnpos (by simp [rules25060]) hprev]
  change (∀ t < n ^ 3, (getRel (PEqualNP.UniformTemplate.round n 3 m rules25060 []) 35).testBit t = true) ↔ _
  have hPacked (x y z : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
      (getRel (PEqualNP.UniformTemplate.round n 3 m rules25060 []) 35).testBit (pack n x y z) = true ↔
        ¬ ∃ a b c d : Nat, d < c ∧ c < b ∧ b < a ∧ a < n ∧
          big n m a ∧ big n m b ∧ big n m c ∧ big n m d :=
    ((round_agree n m).2 35 x y z hx hy hz).trans (h35 x y z)
  constructor
  · intro h
    exact (hPacked 0 0 0 hnpos hnpos hnpos).mp (h _ (pack_lt hnpos hnpos hnpos))
  · intro h t ht
    have hx : dig n t 1 < n := Nat.mod_lt _ hnpos
    have hy : dig n t 2 < n := Nat.mod_lt _ hnpos
    have hz : dig n t 3 < n := Nat.mod_lt _ hnpos
    have hbit := (hPacked (dig n t 1) (dig n t 2) (dig n t 3) hx hy hz).mpr h
    simpa only [pack_of_digits ht] using hbit

end PEqualNP.Outside.L_lib_25060_aux

theorem PEqualNP.Outside.L_lib_25060 : (∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 3, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 6, PEqualNP.UniformTemplate.Rule.and 4 7, PEqualNP.UniformTemplate.Rule.ex 3 8, PEqualNP.UniformTemplate.Rule.and 2 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 12 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.and 16 17, PEqualNP.UniformTemplate.Rule.and 15 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 13 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 11 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 22 25, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 26 27, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.and 11 29, PEqualNP.UniformTemplate.Rule.and 23 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.and 22 32, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 34]
  let big : ℕ → Prop := fun x => ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
    PEqualNP.UniformTemplate.adj m x a = true ∧ PEqualNP.UniformTemplate.adj m x b = true ∧ PEqualNP.UniformTemplate.adj m x c = true
  PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
    ¬ ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ big a ∧ big b ∧ big c ∧ big d)) := by
  intro n m hn
  exact PEqualNP.Outside.L_lib_25060_aux.correct_of_rule35 n m hn
    (fun x y z => PEqualNP.Outside.L_lib_25060_aux.propRule35_iff_no_four_big n m x y z
      (PEqualNP.Outside.L_lib_25060_aux.propRule11_iff_big n m) (PEqualNP.Outside.L_lib_25060_aux.propRule22_iff_big n m))

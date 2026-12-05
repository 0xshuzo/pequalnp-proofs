import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24642_aux

open PEqualNP.UniformTemplate

/-! ### bits of `maskOf` (as in L_lib_7451) -/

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

theorem testBit_maskOf_of_ge {N t : ℕ} (p : ℕ → Bool) (ht : N ≤ t) :
    Nat.testBit (maskOf N p) t = false := by
  have : ¬ t < N := by omega
  simp [testBit_maskOf, this]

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

theorem dig_setDig_gt {n t a v b : ℕ} (hn : 0 < n) (hv : v < n) (ha : 1 ≤ a) (hab : a < b) :
    dig n (setDig n t a v) b = dig n t b := by
  unfold dig
  have he : n ^ (b - 1) = n ^ (a - 1) * (n * n ^ (b - 1 - a)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have key : setDig n t a v / n ^ (a - 1) / n = t / n ^ (a - 1) / n := by
    rw [setDig_div hn, Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv,
      Nat.zero_add]
  have hx : ∀ x, x / n ^ (b - 1) = x / n ^ (a - 1) / n / n ^ (b - 1 - a) := by
    intro x
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, he]
  rw [hx (setDig n t a v), hx t, key]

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

/-- build, digit by digit, a tuple at size `n'` with the first `j` digits of `t` -/
theorem realize {n n' t : ℕ} (hn' : 0 < n') (r : ℕ)
    (hdig : ∀ a, 1 ≤ a → a ≤ r → dig n t a < n') :
    ∀ j, j ≤ r → ∃ T, T < n' ^ r ∧ ∀ a, 1 ≤ a → a ≤ j → dig n' T a = dig n t a := by
  intro j
  induction j with
  | zero => intro _; exact ⟨0, pow_pos hn' r, fun a h1 h2 => absurd h2 (by omega)⟩
  | succ j ih =>
    intro hj
    obtain ⟨T, hT, hTd⟩ := ih (by omega)
    have hv := hdig (j + 1) (by omega) hj
    refine ⟨setDig n' T (j + 1) (dig n t (j + 1)), setDig_lt_pow hn' hv (by omega) hj hT, ?_⟩
    intro a h1 h2
    rcases Nat.lt_or_ge a (j + 1) with h | h
    · rw [dig_setDig_lt h1 h, hTd a h1 (by omega)]
    · obtain rfl : a = j + 1 := by omega
      exact dig_setDig_same hn' hv

/-! ### same equality pattern -/

def SP (r n n' t t' : ℕ) : Prop :=
  t < n ^ r ∧ t' < n' ^ r ∧ ∀ a b, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    (dig n t a = dig n t b ↔ dig n' t' a = dig n' t' b)

theorem sp_symm {r n n' t t' : ℕ} (h : SP r n n' t t') : SP r n' n t' t :=
  ⟨h.2.1, h.1, fun a b ha1 ha2 hb1 hb2 => (h.2.2 a b ha1 ha2 hb1 hb2).symm⟩

theorem fresh {r n' : ℕ} (hn' : r ≤ n') (t' a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ r) :
    ∃ v', v' < n' ∧ ∀ b, 1 ≤ b → b ≤ r → b ≠ a → dig n' t' b ≠ v' := by
  classical
  have hs : (((Finset.Icc 1 r).erase a).image (fun b => dig n' t' b)).card <
      (Finset.range n').card := by
    calc (((Finset.Icc 1 r).erase a).image (fun b => dig n' t' b)).card
        ≤ ((Finset.Icc 1 r).erase a).card := Finset.card_image_le
      _ = r + 1 - 1 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨ha1, ha2⟩), Nat.card_Icc]
      _ < n' := by omega
      _ = (Finset.range n').card := (Finset.card_range n').symm
  obtain ⟨v', hv1, hv2⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  refine ⟨v', Finset.mem_range.mp hv1, ?_⟩
  intro b hb1 hb2 hba heq
  apply hv2
  exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_Icc.mpr ⟨hb1, hb2⟩⟩, heq⟩

theorem dig_setDig {n t a v c : ℕ} (hn : 0 < n) (hv : v < n) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    dig n (setDig n t a v) c = if c = a then v else dig n t c := by
  split_ifs with hca
  · subst hca; exact dig_setDig_same hn hv
  · rcases Nat.lt_or_gt_of_ne hca with h | h
    · exact dig_setDig_lt hc h
    · exact dig_setDig_gt hn hv ha h

theorem ex_transfer {r n n' t t' a v : ℕ} (hn : 0 < n) (hn' : 0 < n') (hrn' : r ≤ n')
    (h : SP r n n' t t') (ha1 : 1 ≤ a) (ha2 : a ≤ r) (hv : v < n) :
    ∃ v', v' < n' ∧ SP r n n' (setDig n t a v) (setDig n' t' a v') := by
  obtain ⟨ht, ht', hp⟩ := h
  have key : ∀ v', v' < n' →
      (∀ b, 1 ≤ b → b ≤ r → b ≠ a → (dig n t b = v ↔ dig n' t' b = v')) →
      SP r n n' (setDig n t a v) (setDig n' t' a v') := by
    intro v' hv' hb
    refine ⟨setDig_lt_pow hn hv ha1 ha2 ht, setDig_lt_pow hn' hv' ha1 ha2 ht', ?_⟩
    intro c d hc1 hc2 hd1 hd2
    rw [dig_setDig hn hv ha1 hc1, dig_setDig hn hv ha1 hd1, dig_setDig hn' hv' ha1 hc1,
      dig_setDig hn' hv' ha1 hd1]
    by_cases hca : c = a <;> by_cases hda : d = a <;> simp only [hca, hda, ite_true, ite_false]
    · exact ⟨fun h => ((hb d hd1 hd2 hda).mp h.symm).symm,
        fun h => ((hb d hd1 hd2 hda).mpr h.symm).symm⟩
    · exact hb c hc1 hc2 hca
    · exact hp c d hc1 hc2 hd1 hd2
  by_cases hex : ∃ b, 1 ≤ b ∧ b ≤ r ∧ b ≠ a ∧ dig n t b = v
  · obtain ⟨b, hb1, hb2, hba, hbv⟩ := hex
    refine ⟨dig n' t' b, dig_lt hn' _ _, key _ (dig_lt hn' _ _) ?_⟩
    intro c hc1 hc2 _
    rw [← hbv]
    exact hp c b hc1 hc2 hb1 hb2
  · obtain ⟨v', hv', hfr⟩ := fresh hrn' t' a ha1 ha2
    refine ⟨v', hv', key v' hv' ?_⟩
    intro c hc1 hc2 hca
    constructor
    · intro h; exact absurd ⟨c, hc1, hc2, hca, h⟩ hex
    · intro h; exact absurd h (hfr c hc1 hc2 hca)

/-! ### runs at two sizes agree on tuples with the same pattern -/

def Agree (r n n' : ℕ) (L L' : List ℕ) : Prop :=
  ∀ i t t', SP r n n' t t' → (getRel L i).testBit t = (getRel L' i).testBit t'

def Bdd (N : ℕ) (L : List ℕ) : Prop := ∀ i t, N ≤ t → (getRel L i).testBit t = false

def RuleOK (r : ℕ) : Rule → Prop
  | .E _ _ => True
  | .eq a b => (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  | .lt _ _ => False
  | .and _ _ => True
  | .or _ _ => True
  | .ex a _ => 1 ≤ a ∧ a ≤ r
  | .not _ => True
  | .prev _ => True

theorem wfAux_ok (r d : ℕ) : ∀ (L : List Rule) (j : ℕ), wfAux r d false j L = true →
    ∀ rl ∈ L, RuleOK r rl := by
  intro L
  induction L with
  | nil => simp
  | cons rl rest ih =>
    intro j h x hx
    have h2 : wfAux r d false (j + 1) rest = true := by
      cases rl <;> simp only [wfAux, Bool.and_eq_true] at h <;> exact h.2
    have h1 : RuleOK r rl := by
      cases rl with
      | E a b => trivial
      | eq a b =>
        simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
      | lt a b => simp [wfAux] at h
      | and i k => trivial
      | or i k => trivial
      | ex a i =>
        simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1
      | not i => trivial
      | prev i => trivial
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact ih (j + 1) h2 x hx

theorem getRel_append (L : List ℕ) (x i : ℕ) :
    getRel (L ++ [x]) i = if i - 1 < L.length then getRel L i
      else if i - 1 = L.length then x else 0 := by
  simp only [getRel, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega), h2, Nat.sub_self]
    rfl
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton]
    split_ifs with h3
    · omega
    · rfl

theorem agree_append {r n n' : ℕ} {cur cur' : List ℕ} {x x' : ℕ} (hc : Agree r n n' cur cur')
    (hl : cur.length = cur'.length)
    (hx : ∀ t t', SP r n n' t t' → x.testBit t = x'.testBit t') :
    Agree r n n' (cur ++ [x]) (cur' ++ [x']) := by
  intro i t t' h
  rw [getRel_append, getRel_append, ← hl]
  split_ifs
  · exact hc i t t' h
  · exact hx t t' h
  · rw [Nat.zero_testBit, Nat.zero_testBit]

theorem bdd_append {N : ℕ} {cur : List ℕ} {x : ℕ} (hc : Bdd N cur)
    (hx : ∀ t, N ≤ t → x.testBit t = false) : Bdd N (cur ++ [x]) := by
  intro i t ht
  rw [getRel_append]
  split_ifs
  · exact hc i t ht
  · exact hx t ht
  · exact Nat.zero_testBit t

theorem eval_agree {r n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (hrn : r ≤ n) (hrn' : r ≤ n')
    {prv prv' cur cur' : List ℕ} (hp : Agree r n n' prv prv') (hc : Agree r n n' cur cur')
    (rl : Rule) (hok : RuleOK r rl) (t t' : ℕ) (h : SP r n n' t t') :
    (evalRule n r 0 prv cur rl).testBit t = (evalRule n' r 0 prv' cur' rl).testBit t' := by
  have ht := h.1
  have ht' := h.2.1
  cases rl with
  | E a b => simp [evalRule, testBit_maskOf, adj]
  | eq a b =>
    dsimp only [evalRule]
    rw [testBit_maskOf_of_lt _ ht, testBit_maskOf_of_lt _ ht', Bool.eq_iff_iff, beq_iff_eq,
      beq_iff_eq]
    exact h.2.2 a b hok.1.1 hok.1.2 hok.2.1 hok.2.2
  | lt a b => exact hok.elim
  | and i k =>
    dsimp only [evalRule]
    rw [Nat.testBit_and, Nat.testBit_and, hc i t t' h, hc k t t' h]
  | or i k =>
    dsimp only [evalRule]
    rw [Nat.testBit_or, Nat.testBit_or, hc i t t' h, hc k t t' h]
  | not i =>
    dsimp only [evalRule]
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, hc i t t' h]
    simp [ht, ht']
  | ex a i =>
    dsimp only [evalRule]
    rw [testBit_maskOf_of_lt _ ht, testBit_maskOf_of_lt _ ht', Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨v', hv', h2⟩ := ex_transfer hn hn' hrn' h hok.1 hok.2 hv
      exact ⟨v', hv', by rw [← hc i _ _ h2]; exact hb⟩
    · rintro ⟨v', hv', hb⟩
      obtain ⟨v, hv, h2⟩ := ex_transfer hn' hn hrn (sp_symm h) hok.1 hok.2 hv'
      exact ⟨v, hv, by rw [hc i _ _ (sp_symm h2)]; exact hb⟩
  | prev i => exact hp i t t' h

theorem eval_bdd {r n : ℕ} {prv cur : List ℕ} (hp : Bdd (n ^ r) prv) (hc : Bdd (n ^ r) cur)
    (rl : Rule) (t : ℕ) (ht : n ^ r ≤ t) : (evalRule n r 0 prv cur rl).testBit t = false := by
  have ht2 : ¬ t < n ^ r := by omega
  cases rl with
  | E a b => exact testBit_maskOf_of_ge _ ht
  | eq a b => exact testBit_maskOf_of_ge _ ht
  | lt a b => exact testBit_maskOf_of_ge _ ht
  | and i k =>
    dsimp only [evalRule]
    rw [Nat.testBit_and, hc i t ht, Bool.false_and]
  | or i k =>
    dsimp only [evalRule]
    rw [Nat.testBit_or, hc i t ht, hc k t ht, Bool.or_false]
  | not i =>
    dsimp only [evalRule]
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hc i t ht]
    simp [ht2]
  | ex a i => exact testBit_maskOf_of_ge _ ht
  | prev i => exact hp i t ht

theorem agree_fold {r n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (hrn : r ≤ n) (hrn' : r ≤ n')
    {prv prv' : List ℕ} (hp : Agree r n n' prv prv') :
    ∀ (rules : List Rule) (cur cur' : List ℕ), (∀ rl ∈ rules, RuleOK r rl) →
      cur.length = cur'.length → Agree r n n' cur cur' →
      Agree r n n' (rules.foldl (fun c rl => c ++ [evalRule n r 0 prv c rl]) cur)
        (rules.foldl (fun c rl => c ++ [evalRule n' r 0 prv' c rl]) cur') := by
  intro rules
  induction rules with
  | nil => intro cur cur' _ _ hc; exact hc
  | cons rl rest ih =>
    intro cur cur' hok hl hc
    simp only [List.foldl_cons]
    apply ih
    · intro x hx
      exact hok x (List.mem_cons_of_mem _ hx)
    · simp [hl]
    · exact agree_append hc hl
        (eval_agree hn hn' hrn hrn' hp hc rl (hok rl (by simp)))

theorem bdd_fold {r n : ℕ} {prv : List ℕ} (hp : Bdd (n ^ r) prv) :
    ∀ (rules : List Rule) (cur : List ℕ), Bdd (n ^ r) cur →
      Bdd (n ^ r) (rules.foldl (fun c rl => c ++ [evalRule n r 0 prv c rl]) cur) := by
  intro rules
  induction rules with
  | nil => intro cur hc; exact hc
  | cons rl rest ih =>
    intro cur hc
    simp only [List.foldl_cons]
    exact ih _ (bdd_append hc (eval_bdd hp hc rl))

theorem agree_nil {r n n' : ℕ} : Agree r n n' [] [] := by
  intro i t t' _
  simp [getRel]

theorem bdd_nil {N : ℕ} : Bdd N [] := by
  intro i t _
  simp [getRel]

theorem iter_agree {r n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') (hrn : r ≤ n) (hrn' : r ≤ n')
    (S : List Rule) (hok : ∀ rl ∈ S, RuleOK r rl) :
    ∀ k s s', Agree r n n' s s' → Agree r n n' (iter n r 0 S k s) (iter n' r 0 S k s') := by
  intro k
  induction k with
  | zero => intro s s' h; exact h
  | succ k ih =>
    intro s s' h
    show Agree r n n' (iter n r 0 S k (round n r 0 S s)) (iter n' r 0 S k (round n' r 0 S s'))
    exact ih _ _ (agree_fold hn hn' hrn hrn' h S [] [] hok rfl agree_nil)

theorem bdd_iter {r n : ℕ} (S : List Rule) :
    ∀ k s, Bdd (n ^ r) s → Bdd (n ^ r) (iter n r 0 S k s) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    show Bdd (n ^ r) (iter n r 0 S k (round n r 0 S s))
    exact ih _ (bdd_fold h S [] bdd_nil)

theorem getRel_zeros (S : List Rule) (i : ℕ) : getRel (S.map fun _ => 0) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases S[i - 1]? <;> rfl

theorem agree_zeros {r n n' : ℕ} (S : List Rule) :
    Agree r n n' (S.map fun _ => 0) (S.map fun _ => 0) := by
  intro i t t' _
  rw [getRel_zeros, Nat.zero_testBit, Nat.zero_testBit]

theorem bdd_zeros {N : ℕ} (S : List Rule) : Bdd N (S.map fun _ => 0) := by
  intro i t _
  rw [getRel_zeros]
  exact Nat.zero_testBit t

/-! ### the three-rule odd-size template (as in L_lib_7435) -/

def oddT : List Rule := [.prev 3, .not 1, .and 2 2]

theorem roundLast (n m : ℕ) (s : List Nat) :
    getRel (PEqualNP.UniformTemplate.round n 1 m oddT s) 3 = (2^n-1) ^^^ getRel s 3 := by
  simp [oddT, PEqualNP.UniformTemplate.round, evalRule, getRel]

theorem iterLast (n m k : ℕ) (s : List Nat) :
    getRel (iter n 1 m oddT k s) 3 =
      if k % 2 = 0 then getRel s 3 else (2^n-1) ^^^ getRel s 3 := by
  induction k generalizing s with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter, ih, roundLast]
    by_cases h : k % 2 = 0
    · have h' : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h, h']

theorem odd_answer (n m : ℕ) (hn : 1 ≤ n) :
    PEqualNP.UniformTemplate.answer n 1 m
      [PEqualNP.UniformTemplate.Rule.prev 3, PEqualNP.UniformTemplate.Rule.not 1,
        PEqualNP.UniformTemplate.Rule.and 2 2] = true ↔ n % 2 = 1 := by
  have hp : (2 : ℕ) ^ n - 1 ≠ 0 := by
    have h : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ (1 : ℕ) := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hn
    omega
  change answer n 1 m oddT = true ↔ _
  unfold answer
  change (getRel (iter n 1 m oddT (3 * n^1) [0,0,0]) 3 == 2^(n^1)-1) = true ↔ _
  rw [iterLast]
  simp only [pow_one]
  change ((if (3*n) % 2 = 0 then 0 else (2^n-1) ^^^ 0) == 2^n-1) = true ↔ _
  by_cases h : n % 2 = 1
  · have h' : (3*n) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (3*n) % 2 = 0 := by omega
    simp [h, h', Ne.symm hp]

end PEqualNP.Outside.L_lib_24642_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24642_aux in
theorem PEqualNP.Outside.L_lib_24642 : ∀ (r : ℕ) (S : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r false S = true →
  ¬ (∀ n : ℕ, 1 ≤ n →
      (∀ k : ℕ, S.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r 0 S k (S.map fun _ => 0)) S.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r 0 S) ∧
      PEqualNP.UniformTemplate.answer n r 0 S = PEqualNP.UniformTemplate.answer n 1 0 [PEqualNP.UniformTemplate.Rule.prev 3, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 2 2]) := by
  intro r S hwf H
  have hok : ∀ rl ∈ S, RuleOK r rl := by
    simp only [WellFormed, Bool.and_eq_true] at hwf
    exact wfAux_ok r S.length S 0 hwf.2
  have hn0 : 0 < 2 * (r + 1) := by omega
  have hn1 : 0 < 2 * (r + 1) + 1 := by omega
  have hr0 : r ≤ 2 * (r + 1) := by omega
  have hr1 : r ≤ 2 * (r + 1) + 1 := by omega
  obtain ⟨hs0, ha0⟩ := H (2 * (r + 1)) (by omega)
  obtain ⟨hs1, ha1⟩ := H (2 * (r + 1) + 1) (by omega)
  have odd0 : answer (2 * (r + 1)) 1 0 [Rule.prev 3, Rule.not 1, Rule.and 2 2] = false := by
    cases h : answer (2 * (r + 1)) 1 0 [Rule.prev 3, Rule.not 1, Rule.and 2 2]
    · rfl
    · have := (odd_answer (2 * (r + 1)) 0 (by omega)).mp h
      omega
  have odd1 : answer (2 * (r + 1) + 1) 1 0 [Rule.prev 3, Rule.not 1, Rule.and 2 2] = true :=
    (odd_answer _ 0 (by omega)).mpr (by omega)
  have hK0 : S.length * (2 * (r + 1)) ^ r ≤ S.length * (2 * (r + 1) + 1) ^ r :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) r)
  have e0 := hs0 _ hK0
  have e1 := hs1 _ le_rfl
  rw [ha0, odd0] at e0
  rw [ha1, odd1] at e1
  have hA := iter_agree hn0 hn1 hr0 hr1 S hok (S.length * (2 * (r + 1) + 1) ^ r)
    (S.map fun _ => 0) (S.map fun _ => 0) (agree_zeros S)
  have hB := bdd_iter (r := r) (n := 2 * (r + 1)) S (S.length * (2 * (r + 1) + 1) ^ r)
    (S.map fun _ => 0) (bdd_zeros S)
  have full1 := beq_iff_eq.mp e1
  have full0 : getRel (iter (2 * (r + 1)) r 0 S (S.length * (2 * (r + 1) + 1) ^ r)
      (S.map fun _ => 0)) S.length = 2 ^ ((2 * (r + 1)) ^ r) - 1 := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < (2 * (r + 1)) ^ r
    · obtain ⟨t', ht', hd⟩ := realize (n := 2 * (r + 1)) (t := t) hn1 r
        (fun a _ _ => lt_trans (dig_lt hn0 t a) (by omega)) r le_rfl
      have hsp : SP r (2 * (r + 1)) (2 * (r + 1) + 1) t t' :=
        ⟨ht, ht', fun a b ha1 ha2 hb1 hb2 => by rw [hd a ha1 ha2, hd b hb1 hb2]⟩
      rw [hA S.length t t' hsp, full1, Nat.testBit_two_pow_sub_one]
      simp [ht, ht']
    · rw [hB S.length t (by omega)]
      simp [ht]
  rw [full0] at e0
  simp at e0

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24647

open PEqualNP.UniformTemplate

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have h : maskOf (N+1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    rw [h]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases ht : t = N
      · subst ht
        simp [hp]
      · have h1 : decide (N = t) = false := by simp; omega
        have h2 : decide (t < N + 1) = decide (t < N) := by
          rw [decide_eq_decide]; omega
        rw [h1, h2, Bool.or_false]
    · rw [if_neg hp, ih]
      by_cases ht : t = N
      · subst ht
        simp [hp]
      · have h2 : decide (t < N + 1) = decide (t < N) := by
          rw [decide_eq_decide]; omega
        rw [h2]

def Bdd (N x : ℕ) : Prop := ∀ t, N ≤ t → Nat.testBit x t = false

lemma bdd_zero (N : ℕ) : Bdd N 0 := fun t _ => Nat.zero_testBit t

lemma bdd_maskOf (N : ℕ) (p : ℕ → Bool) : Bdd N (maskOf N p) := by
  intro t ht
  rw [testBit_maskOf]
  have : decide (t < N) = false := by simp; omega
  simp [this]

lemma bdd_getRel (N : ℕ) (l : List ℕ) (h : ∀ x ∈ l, Bdd N x) (i : ℕ) : Bdd N (getRel l i) := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i-1]? with
  | none => exact bdd_zero N
  | some x => exact h x (List.mem_of_getElem? hx)

lemma bdd_evalRule (n r m : ℕ) (prv cur : List ℕ)
    (hp : ∀ x ∈ prv, Bdd (n^r) x) (hc : ∀ x ∈ cur, Bdd (n^r) x) (rl : Rule) :
    Bdd (n^r) (evalRule n r m prv cur rl) := by
  cases rl with
  | E a b => exact bdd_maskOf _ _
  | eq a b => exact bdd_maskOf _ _
  | lt a b => exact bdd_maskOf _ _
  | and i k =>
    intro t ht
    simp only [evalRule]
    rw [Nat.testBit_and, bdd_getRel _ _ hc i t ht]
    simp
  | or i k =>
    intro t ht
    simp only [evalRule]
    rw [Nat.testBit_or, bdd_getRel _ _ hc i t ht, bdd_getRel _ _ hc k t ht]
    rfl
  | not i =>
    intro t ht
    simp only [evalRule]
    rw [Nat.testBit_xor, bdd_getRel _ _ hc i t ht, Nat.testBit_two_pow_sub_one]
    have : decide (t < n^r) = false := by simp; omega
    simp [this]
  | ex a i => exact bdd_maskOf _ _
  | prev i => exact bdd_getRel _ _ hp i

lemma round_snoc (n r m : ℕ) (C : List Rule) (x : Rule) (prv : List ℕ) :
    round n r m (C ++ [x]) prv = round n r m C prv ++ [evalRule n r m prv (round n r m C prv) x] := by
  simp [PEqualNP.UniformTemplate.round, List.foldl_append]

lemma round_length (n r m : ℕ) (C : List Rule) (prv : List ℕ) :
    (round n r m C prv).length = C.length := by
  induction C using List.reverseRecOn with
  | nil => simp [PEqualNP.UniformTemplate.round]
  | append_singleton C x ih => rw [round_snoc]; simp [ih]

lemma round_get (n r m : ℕ) (C : List Rule) (prv : List ℕ) (q : ℕ) (rl : Rule) (h : C[q]? = some rl) :
    (round n r m C prv)[q]? = some (evalRule n r m prv ((round n r m C prv).take q) rl) := by
  induction C using List.reverseRecOn with
  | nil => simp at h
  | append_singleton C x ih =>
    have hl := round_length n r m C prv
    rw [round_snoc]
    by_cases hq : q < C.length
    · rw [List.getElem?_append_left hq] at h
      rw [List.getElem?_append_left (by omega), List.take_append_of_le_length (by omega)]
      exact ih h
    · have hq' : q = C.length := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simp at this
        omega
      subst hq'
      rw [List.getElem?_append_right (le_refl _)] at h
      simp at h
      subst h
      rw [List.getElem?_append_right (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
      simp [hl]

lemma bdd_round (n r m : ℕ) (C : List Rule) (prv : List ℕ) (hp : ∀ x ∈ prv, Bdd (n^r) x) :
    ∀ x ∈ round n r m C prv, Bdd (n^r) x := by
  induction C using List.reverseRecOn with
  | nil => simp [PEqualNP.UniformTemplate.round]
  | append_singleton C y ih =>
    rw [round_snoc]
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ih x h
    · simp at h
      subst h
      exact bdd_evalRule n r m _ _ hp ih y

def st (n r m : ℕ) (C : List Rule) (k : ℕ) : List ℕ := iter n r m C k (C.map fun _ => 0)

lemma iter_succ' (n r m : ℕ) (C : List Rule) (k : ℕ) (s : List ℕ) :
    iter n r m C (k+1) s = round n r m C (iter n r m C k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    show iter n r m C (k+1) (round n r m C s) = _
    rw [ih]
    rfl

lemma st_succ (n r m : ℕ) (C : List Rule) (k : ℕ) :
    st n r m C (k+1) = round n r m C (st n r m C k) := iter_succ' _ _ _ _ _ _

lemma bdd_st (n r m : ℕ) (C : List Rule) (k : ℕ) : ∀ x ∈ st n r m C k, Bdd (n^r) x := by
  induction k with
  | zero =>
    intro x hx
    simp [st, iter] at hx
    rw [hx.2]
    exact bdd_zero _
  | succ k ih =>
    rw [st_succ]
    exact bdd_round _ _ _ _ _ ih

def val (n r m : ℕ) (C : List Rule) (k i t : ℕ) : Bool := Nat.testBit (getRel (st n r m C k) i) t

lemma val_zero (n r m : ℕ) (C : List Rule) (i t : ℕ) : val n r m C 0 i t = false := by
  have h : getRel (st n r m C 0) i = 0 := by
    unfold getRel st iter
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases C[i-1]? <;> rfl
  unfold val
  rw [h]
  exact Nat.zero_testBit t

def okr (w d j : ℕ) (o : Bool) : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ w) && decide (1 ≤ b ∧ b ≤ w)
  | .eq a b => decide (1 ≤ a ∧ a ≤ w) && decide (1 ≤ b ∧ b ≤ w)
  | .lt a b => o && decide (1 ≤ a ∧ a ≤ w) && decide (1 ≤ b ∧ b ≤ w)
  | .and i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .or i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | .ex a i => decide (1 ≤ a ∧ a ≤ w) && decide (1 ≤ i ∧ i ≤ j)
  | .prev i => decide (1 ≤ i ∧ i ≤ d)

def WF (w d : ℕ) (o : Bool) (j : ℕ) (X : List Rule) : Prop :=
  ∀ q rl, X[q]? = some rl → okr w d (j+q) o rl = true

lemma wfAux_iff (w d : ℕ) (o : Bool) (j : ℕ) (X : List Rule) :
    wfAux w d o j X = true ↔ WF w d o j X := by
  induction X generalizing j with
  | nil => simp [wfAux, WF]
  | cons x X ih =>
    have h : wfAux w d o j (x :: X) = (okr w d j o x && wfAux w d o (j+1) X) := by
      cases x <;> rfl
    rw [h, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ q rl hq
      cases q with
      | zero =>
        simp at hq
        subst hq
        exact h1
      | succ q =>
        simp at hq
        have := h2 q rl hq
        rwa [show j + 1 + q = j + (q+1) by omega] at this
    · intro h
      refine ⟨h 0 x (by simp), fun q rl hq => ?_⟩
      have := h (q+1) rl (by simpa using hq)
      rwa [show j + 1 + q = j + (q+1) by omega]

lemma WF_append (w d : ℕ) (o : Bool) (j : ℕ) (X Y : List Rule)
    (hX : WF w d o j X) (hY : WF w d o (j + X.length) Y) : WF w d o j (X ++ Y) := by
  intro q rl hq
  by_cases h : q < X.length
  · rw [List.getElem?_append_left h] at hq
    exact hX q rl hq
  · rw [List.getElem?_append_right (by omega)] at hq
    have := hY _ rl hq
    rwa [show j + X.length + (q - X.length) = j + q by omega] at this

def sem (n m : ℕ) (cur prv : ℕ → ℕ → Bool) (t : ℕ) : Rule → Bool
  | .E a b => adj m (dig n t a) (dig n t b)
  | .eq a b => dig n t a == dig n t b
  | .lt a b => decide (dig n t a < dig n t b)
  | .and i k => cur i t && cur k t
  | .or i k => cur i t || cur k t
  | .not i => !(cur i t)
  | .ex a i => (List.range n).any fun v => cur i (setDig n t a v)
  | .prev i => prv i t

lemma getRel_take (l : List ℕ) (q i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ q) : getRel (l.take q) i = getRel l i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

lemma val_step (n w m d : ℕ) (o : Bool) (C : List Rule) (hw : WF w d o 0 C) (k q : ℕ) (rl : Rule)
    (h : C[q]? = some rl) (t : ℕ) (ht : t < n^w) :
    val n w m C (k+1) (q+1) t = sem n m (val n w m C (k+1)) (val n w m C k) t rl := by
  have hok := hw q rl h
  rw [Nat.zero_add] at hok
  have hg := round_get n w m C (st n w m C k) q rl h
  rw [← st_succ] at hg
  have hv : getRel (st n w m C (k+1)) (q+1)
      = evalRule n w m (st n w m C k) ((st n w m C (k+1)).take q) rl := by
    unfold getRel
    rw [List.getD_eq_getElem?_getD, Nat.add_sub_cancel, hg]
    rfl
  have htd : decide (t < n^w) = true := by simpa using ht
  unfold val
  rw [hv]
  cases rl with
  | E a b => simp only [evalRule, sem]; rw [testBit_maskOf, htd, Bool.true_and]
  | eq a b => simp only [evalRule, sem]; rw [testBit_maskOf, htd, Bool.true_and]
  | lt a b => simp only [evalRule, sem]; rw [testBit_maskOf, htd, Bool.true_and]
  | and i j =>
    simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [evalRule, sem]
    rw [Nat.testBit_and, getRel_take _ _ _ hok.1.1 hok.1.2, getRel_take _ _ _ hok.2.1 hok.2.2]
  | or i j =>
    simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [evalRule, sem]
    rw [Nat.testBit_or, getRel_take _ _ _ hok.1.1 hok.1.2, getRel_take _ _ _ hok.2.1 hok.2.2]
  | not i =>
    simp only [okr, decide_eq_true_eq] at hok
    simp only [evalRule, sem]
    rw [Nat.testBit_xor, getRel_take _ _ _ hok.1 hok.2, Nat.testBit_two_pow_sub_one, htd, Bool.true_xor]
  | ex a i =>
    simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [evalRule, sem]
    rw [testBit_maskOf, htd, Bool.true_and, getRel_take _ _ _ hok.2.1 hok.2.2]
  | prev i => simp only [evalRule, sem]

lemma full_iff (N x : ℕ) (h : Bdd N x) : (x == 2^N - 1) = true ↔ ∀ t < N, Nat.testBit x t = true := by
  rw [beq_iff_eq]
  constructor
  · intro hx t ht
    rw [hx, Nat.testBit_two_pow_sub_one]
    simpa using ht
  · intro hx
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · rw [hx i hi]; simp [hi]
    · rw [h i (by omega)]; simp [hi]

lemma setDig_eq (n t a v : ℕ) :
    setDig n t a v = t % n^(a-1) + n^(a-1) * (v + n * (t / n^(a-1) / n)) := by
  unfold setDig dig
  have h1 := Nat.mod_add_div t (n^(a-1))
  have h2 := Nat.mod_add_div (t / n^(a-1)) n
  generalize t % n^(a-1) = l at *
  generalize n^(a-1) = P at *
  generalize t / P = Q at *
  generalize Q % n = d at *
  generalize Q / n = h at *
  have h3 : t = (l + P * (n * h)) + d * P := by rw [← h1, ← h2]; ring
  have h4 : t - d * P = l + P * (n * h) := by omega
  rw [h4]; ring

lemma pow_pred (n a : ℕ) (ha : 1 ≤ a) : n^a = n^(a-1) * n := by
  rw [← pow_succ]; congr 1; omega

lemma setDig_div (n t a v : ℕ) (hn : 1 ≤ n) :
    setDig n t a v / n^(a-1) = v + n * (t / n^(a-1) / n) := by
  have hP : 0 < n^(a-1) := Nat.pow_pos hn
  rw [setDig_eq, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (Nat.mod_lt _ hP), Nat.zero_add]

lemma dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ hn

lemma dig_setDig_same (n t a v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t a v) a = v := by
  unfold dig
  rw [setDig_div n t a v hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

lemma setDig_div_high (n t a v : ℕ) (hn : 1 ≤ n) (hv : v < n) (ha : 1 ≤ a) :
    setDig n t a v / n^a = t / n^a := by
  rw [pow_pred n a ha, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, setDig_div n t a v hn,
    Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hv, Nat.zero_add]

lemma dig_setDig_ne (n t a b v : ℕ) (hn : 1 ≤ n) (hv : v < n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    dig n (setDig n t a v) b = dig n t b := by
  unfold dig
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have e : n^(b-1) = n^a * n^(b-1-a) := by
      rw [← pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, setDig_div_high n t a v hn hv ha]
  · have e : n^(a-1) = n^(b-1) * (n * n^(a-1-b)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hQ : 0 < n^(b-1) := Nat.pow_pos hn
    have key : ∀ y, (t % n^(a-1) + n^(a-1) * y) / n^(b-1) % n = t / n^(b-1) % n → True := fun _ _ => trivial
    have gen : ∀ y, (t % n^(a-1) + n^(a-1) * y) / n^(b-1) % n = (t % n^(a-1)) / n^(b-1) % n := by
      intro y
      have : n^(a-1) * y = n^(b-1) * (n * (n^(a-1-b) * y)) := by rw [e]; ring
      rw [this, Nat.add_mul_div_left _ _ hQ, Nat.add_mul_mod_self_left]
    have ht : t % n^(a-1) + n^(a-1) * (t / n^(a-1)) = t := Nat.mod_add_div _ _
    have h1 := gen (t / n^(a-1))
    rw [ht] at h1
    rw [setDig_eq, gen, h1]

lemma setDig_lt (n t a v w : ℕ) (hn : 1 ≤ n) (hv : v < n) (ha : 1 ≤ a) (haw : a ≤ w) (ht : t < n^w) :
    setDig n t a v < n^w := by
  have e : n^w = n^a * n^(w-a) := by rw [← pow_add]; congr 1; omega
  have hA : 0 < n^a := Nat.pow_pos hn
  have h1 : t / n^a < n^(w-a) := by
    apply Nat.div_lt_of_lt_mul
    rwa [← e]
  have h2 : setDig n t a v / n^a < n^(w-a) := by rwa [setDig_div_high n t a v hn hv ha]
  rw [e]
  have := (Nat.div_lt_iff_lt_mul hA).mp h2
  rwa [Nat.mul_comm]

lemma dig_mod (n t a r : ℕ) (ha : 1 ≤ a) (har : a ≤ r) : dig n (t % n^r) a = dig n t a := by
  unfold dig
  have e : n^r = n^(a-1) * (n * n^(r-a)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

lemma setDig_mod (n t a v r : ℕ) (hn : 1 ≤ n) (hv : v < n) (ha : 1 ≤ a) (har : a ≤ r) :
    setDig n t a v % n^r = setDig n (t % n^r) a v := by
  have hlt : setDig n (t % n^r) a v < n^r :=
    setDig_lt n _ a v r hn hv ha har (Nat.mod_lt _ (Nat.pow_pos hn))
  have key : setDig n t a v = setDig n (t % n^r) a v + n^r * (t / n^r) := by
    have hd := dig_mod n t a r ha har
    unfold setDig
    rw [hd]
    have h1 := Nat.mod_add_div t (n^r)
    have h2 : dig n t a * n^(a-1) ≤ t % n^r := by
      rw [← hd]
      unfold dig
      exact le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self _ _)
    omega
  rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma carry_iff (n k j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    n^j ∣ k+1 ↔ n^(j-1) ∣ k+1 ∧ dig n k j + 1 = n := by
  unfold dig
  rw [pow_pred n j hj]
  have hP : 0 < n^(j-1) := Nat.pow_pos hn
  generalize n^(j-1) = P at *
  have key : P ∣ k+1 → (P * n ∣ k+1 ↔ k / P % n + 1 = n) := by
    intro h
    have hs : (k+1)/P = k/P + 1 := by rw [Nat.succ_div, if_pos h]
    have hk : k + 1 = P * (k/P + 1) := by rw [← hs, Nat.mul_div_cancel' h]
    rw [hk, Nat.mul_dvd_mul_iff_left hP, Nat.dvd_iff_mod_eq_zero]
    have hlt : k / P % n < n := Nat.mod_lt _ hn
    have e : (k/P + 1) % n = (k/P % n + 1) % n := by rw [Nat.mod_add_mod]
    rw [e]
    constructor
    · intro h0
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at h0
      omega
    · intro h0
      rw [h0, Nat.mod_self]
  constructor
  · intro h
    have h' : P ∣ k+1 := dvd_trans (dvd_mul_right P n) h
    exact ⟨h', (key h').mp h⟩
  · rintro ⟨h1, h2⟩
    exact (key h1).mpr h2

lemma dig_tick (n k j : ℕ) (hn : 1 ≤ n) :
    dig n (k+1) j = if n^(j-1) ∣ k+1 then (if dig n k j + 1 = n then 0 else dig n k j + 1)
      else dig n k j := by
  unfold dig
  rw [Nat.succ_div]
  by_cases h : n^(j-1) ∣ k+1
  · rw [if_pos h, if_pos h, ← Nat.mod_add_mod]
    have hlt : k / n^(j-1) % n < n := Nat.mod_lt _ hn
    split
    · rename_i h0
      rw [h0, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h, if_neg h, Nat.add_zero]

def At (C : List Rule) (p : ℕ) (blk : List Rule) : Prop :=
  ∀ q rl, blk[q]? = some rl → C[p+q]? = some rl

lemma At_self (X : List Rule) : At X 0 X := by
  intro q rl h; rwa [Nat.zero_add]

lemma At_left (X Y b : List Rule) (p : ℕ) (h : At X p b) : At (X ++ Y) p b := by
  intro q rl hq
  have h1 := h q rl hq
  have h2 := (List.getElem?_eq_some_iff.mp h1).1
  rw [List.getElem?_append_left h2]
  exact h1

lemma At_right (X Y b : List Rule) (p p' : ℕ) (h : At Y p b) (e : p' = X.length + p) :
    At (X ++ Y) p' b := by
  intro q rl hq
  have h1 := h q rl hq
  rw [List.getElem?_append_right (by omega)]
  rwa [show p' + q - X.length = p + q by omega]

lemma At_trans (C X b : List Rule) (p p' : ℕ) (h1 : At C p X) (h2 : At X p' b) : At C (p+p') b := by
  intro q rl hq
  have := h1 _ _ (h2 q rl hq)
  rwa [Nat.add_assoc]

lemma flat_length (f : ℕ → List Rule) (c : ℕ) (hf : ∀ j, (f j).length = c) (r : ℕ) :
    ((List.range r).flatMap f).length = c * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf, Nat.mul_succ]

lemma At_flat (f : ℕ → List Rule) (c : ℕ) (hf : ∀ j, (f j).length = c) (r j : ℕ) (h : j < r) :
    At ((List.range r).flatMap f) (c*j) (f j) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hj : j < r
    · exact At_left _ _ _ _ (ih hj)
    · have : j = r := by omega
      subst this
      refine At_right _ _ _ 0 _ ?_ (by rw [flat_length f c hf]; omega)
      simpa using At_self (f j)

lemma WF_flat (w d : ℕ) (o : Bool) (f : ℕ → List Rule) (c : ℕ) (hf : ∀ j, (f j).length = c) (p r : ℕ)
    (h : ∀ j < r, WF w d o (p + c*j) (f j)) : WF w d o p ((List.range r).flatMap f) := by
  induction r with
  | zero => intro q rl hq; simp at hq
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append]
    apply WF_append
    · exact ih (fun j hj => h j (by omega))
    · rw [flat_length f c hf]
      simpa using h r (by omega)

lemma WF_cons (w d : ℕ) (o : Bool) (j : ℕ) (x : Rule) (X : List Rule)
    (h1 : okr w d j o x = true) (h2 : WF w d o (j+1) X) : WF w d o j (x :: X) := by
  have := WF_append w d o j [x] X (by
    intro q rl hq
    cases q with
    | zero => simp at hq; subst hq; exact h1
    | succ q => simp at hq) h2
  exact this

lemma WF_nil (w d : ℕ) (o : Bool) (j : ℕ) : WF w d o j [] := by
  intro q rl hq; simp at hq

def digit (p j k c : ℕ) : List Rule :=
  [.prev (p+22), .not (p+1), .eq k j, .and (p+3) (p+1), .ex j (p+4), .not (p+5), .lt k j,
   .and (p+7) (p+6), .ex k (p+8), .not (p+9), .lt j k, .ex k (p+11), .and (p+12) (p+2),
   .ex j (p+13), .not (p+14), .and c (p+15), .not c, .and (p+17) (p+1), .not (p+15),
   .and c (p+19), .and (p+20) (p+10), .or (p+18) (p+21)]

def spare (j : ℕ) : ℕ := if j = 1 then 2 else 1

def cidx (j : ℕ) : ℕ := if j = 0 then 1 else 2 + 22*(j-1) + 16

def digitB (j : ℕ) : List Rule := digit (2 + 22*j) (j+1) (spare (j+1)) (cidx j)

def stage (p0 π i : ℕ) : List Rule :=
  [if i = 0 then .eq 1 1 else .prev (p0 + 4*i), .and π (p0+4*i+1), .prev (p0+4*i+4),
   .or (p0+4*i+3) (p0+4*i+2)]

def shift (p : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i k => .and (p+i) (p+k)
  | .or i k => .or (p+i) (p+k)
  | .not i => .not (p+i)
  | .ex a i => .ex a (p+i)
  | .prev i => .prev (p+i)

def allB (q w src : ℕ) : List Rule :=
  [.not src] ++ ((List.range w).flatMap fun j => [.ex (j+1) (q+j+1)]) ++ [.not (q+w+1)]

def latch (q s : ℕ) : List Rule :=
  [.prev s, .not (q+1), .and s (q+2), .and (q+3) q, .prev (q+6), .or (q+5) (q+4)]

def tmpl (p w s : ℕ) (X : List Rule) : List Rule :=
  X.map (shift p) ++ allB (p + X.length) w (p + X.length) ++ latch (p + X.length + w + 2) s

lemma allB_length (q w src : ℕ) : (allB q w src).length = w + 2 := by
  unfold allB
  rw [List.length_append, List.length_append, flat_length _ 1 (fun _ => rfl)]
  simp; omega

lemma tmpl_length (p w s : ℕ) (X : List Rule) : (tmpl p w s X).length = X.length + w + 8 := by
  unfold tmpl
  rw [List.length_append, List.length_append, List.length_map, allB_length]
  simp [latch]; omega

def fin (p x y z : ℕ) : List Rule :=
  [.and x y, .not x, .and (p+2) z, .or (p+1) (p+3)]

lemma WF_digit (w d j k c p : ℕ) (hj : 1 ≤ j ∧ j ≤ w) (hk : 1 ≤ k ∧ k ≤ w) (hc : 1 ≤ c ∧ c ≤ p)
    (hd : p + 22 ≤ d) : WF w d true p (digit p j k c) := by
  refine (wfAux_iff _ _ _ _ _).mp ?_
  simp only [digit, wfAux, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and, and_true]
  repeat' apply And.intro
  all_goals omega

lemma WF_stage (w d p0 π i : ℕ) (hw : 1 ≤ w) (hπ : 1 ≤ π ∧ π ≤ p0) (hp : 1 ≤ p0)
    (hd : p0 + 4*i + 4 ≤ d) : WF w d true (p0 + 4*i) (stage p0 π i) := by
  refine (wfAux_iff _ _ _ _ _).mp ?_
  unfold stage
  split
  all_goals simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq, and_true]
  all_goals repeat' apply And.intro
  all_goals omega

lemma WF_tmpl (w r d p s : ℕ) (o : Bool) (X : List Rule) (hX : WF r X.length o 0 X)
    (hr : r ≤ w) (hne : 1 ≤ X.length) (hs : 1 ≤ s ∧ s ≤ p)
    (hd : p + X.length + w + 8 ≤ d) : WF w d true p (tmpl p w s X) := by
  unfold tmpl
  apply WF_append
  apply WF_append
  · intro q rl hq
    rw [List.getElem?_map] at hq
    cases hx : X[q]? with
    | none => rw [hx] at hq; simp at hq
    | some y =>
      rw [hx] at hq
      simp at hq
      subst hq
      have h := hX q y hx
      have hql := (List.getElem?_eq_some_iff.mp hx).1
      cases y <;> simp only [shift, okr, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and,
        Nat.zero_add] at h ⊢ <;> omega
  · rw [List.length_map]
    unfold allB
    apply WF_append
    apply WF_append
    · apply WF_cons
      · simp only [okr, decide_eq_true_eq]; omega
      · apply WF_nil
    · apply WF_flat w d true _ 1 (fun _ => rfl)
      intro j hj
      apply WF_cons
      · simp only [okr, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil]
        omega
      · apply WF_nil
    · rw [List.length_append, flat_length _ 1 (fun _ => rfl)]
      apply WF_cons
      · simp only [okr, decide_eq_true_eq, List.length_cons, List.length_nil]; omega
      · apply WF_nil
  · rw [List.length_append, List.length_map, allB_length]
    refine (wfAux_iff _ _ _ _ _).mp ?_
    simp only [latch, wfAux, Bool.and_eq_true, decide_eq_true_eq, and_true]
    repeat' apply And.intro
    all_goals omega

lemma any_range (n : ℕ) (f : ℕ → Bool) : (List.range n).any f = true ↔ ∃ v < n, f v = true := by
  simp [List.any_eq_true]

lemma digit_sem (n w m d : ℕ) (hn : 1 ≤ n) (C : List Rule) (hw : WF w d true 0 C) (p j k' c : ℕ)
    (hj : 1 ≤ j ∧ j ≤ w) (hk : 1 ≤ k' ∧ k' ≤ w) (hjk : j ≠ k')
    (hat : At C p (digit p j k' c))
    (hc : ∀ k t, t < n^w → val n w m C (k+1) c t = decide (n^(j-1) ∣ k+1)) :
    ∀ k t, t < n^w → val n w m C (k+1) (p+16) t = decide (n^j ∣ k+1) := by
  have R : ∀ k q rl, (digit p j k' c)[q]? = some rl → ∀ t, t < n^w →
      val n w m C (k+1) (p+q+1) t = sem n m (val n w m C (k+1)) (val n w m C k) t rl :=
    fun k q rl h t ht => val_step n w m d true C hw k (p+q) rl (hat q rl h) t ht
  have sl : ∀ a, 1 ≤ a ∧ a ≤ w → ∀ t v, t < n^w → v < n → setDig n t a v < n^w :=
    fun a ha t v ht hv => setDig_lt n t a v w hn hv ha.1 ha.2 ht
  have main : ∀ k, (∀ t, t < n^w → val n w m C k (p+22) t = decide (dig n t j < dig n k j)) →
      (∀ t, t < n^w → val n w m C (k+1) (p+22) t = decide (dig n t j < dig n (k+1) j)) ∧
      (∀ t, t < n^w → val n w m C (k+1) (p+16) t = decide (n^j ∣ k+1)) := by
    intro k ih
    have hdn : dig n k j < n := dig_lt n k j hn
    have e1 : ∀ t, t < n^w → val n w m C (k+1) (p+1) t = decide (dig n t j < dig n k j) := by
      intro t ht
      have h := R k 0 _ rfl t ht
      simp only [sem, Nat.add_zero] at h
      rw [h, ih t ht]
    have e2 : ∀ t, t < n^w → val n w m C (k+1) (p+2) t = !decide (dig n t j < dig n k j) := by
      intro t ht
      have h := R k 1 _ rfl t ht
      simp only [sem] at h
      rw [show p+2 = p+1+1 by omega, h, e1 t ht]
    have e3 : ∀ t, t < n^w → val n w m C (k+1) (p+3) t = (dig n t k' == dig n t j) := by
      intro t ht
      exact R k 2 _ rfl t ht
    have e4 : ∀ t, t < n^w → val n w m C (k+1) (p+4) t =
        ((dig n t k' == dig n t j) && decide (dig n t j < dig n k j)) := by
      intro t ht
      have h := R k 3 _ rfl t ht
      simp only [sem] at h
      rw [show p+4 = p+3+1 by omega, h, e3 t ht, e1 t ht]
    have e5 : ∀ t, t < n^w → val n w m C (k+1) (p+5) t = decide (dig n t k' < dig n k j) := by
      intro t ht
      have h := R k 4 _ rfl t ht
      simp only [sem] at h
      rw [show p+5 = p+4+1 by omega, h, Bool.eq_iff_iff, any_range, decide_eq_true_eq]
      have key : ∀ v < n, val n w m C (k+1) (p+4) (setDig n t j v) =
          ((dig n t k' == v) && decide (v < dig n k j)) := by
        intro v hv
        rw [e4 _ (sl j hj t v ht hv), dig_setDig_same n t j v hn hv,
          dig_setDig_ne n t j k' v hn hv hj.1 hk.1 hjk]
      constructor
      · rintro ⟨v, hv, h⟩
        rw [key v hv] at h
        simp at h
        omega
      · intro h
        refine ⟨dig n t k', dig_lt n t k' hn, ?_⟩
        rw [key _ (dig_lt n t k' hn)]
        simp [h]
    have e6 : ∀ t, t < n^w → val n w m C (k+1) (p+6) t = !decide (dig n t k' < dig n k j) := by
      intro t ht
      have h := R k 5 _ rfl t ht
      simp only [sem] at h
      rw [show p+6 = p+5+1 by omega, h, e5 t ht]
    have e7 : ∀ t, t < n^w → val n w m C (k+1) (p+7) t = decide (dig n t k' < dig n t j) := by
      intro t ht
      exact R k 6 _ rfl t ht
    have e8 : ∀ t, t < n^w → val n w m C (k+1) (p+8) t =
        (decide (dig n t k' < dig n t j) && !decide (dig n t k' < dig n k j)) := by
      intro t ht
      have h := R k 7 _ rfl t ht
      simp only [sem] at h
      rw [show p+8 = p+7+1 by omega, h, e7 t ht, e6 t ht]
    have e9 : ∀ t, t < n^w → val n w m C (k+1) (p+9) t = decide (dig n k j < dig n t j) := by
      intro t ht
      have h := R k 8 _ rfl t ht
      simp only [sem] at h
      rw [show p+9 = p+8+1 by omega, h, Bool.eq_iff_iff, any_range, decide_eq_true_eq]
      have key : ∀ v < n, val n w m C (k+1) (p+8) (setDig n t k' v) =
          (decide (v < dig n t j) && !decide (v < dig n k j)) := by
        intro v hv
        rw [e8 _ (sl k' hk t v ht hv), dig_setDig_same n t k' v hn hv,
          dig_setDig_ne n t k' j v hn hv hk.1 hj.1 hjk.symm]
      constructor
      · rintro ⟨v, hv, h⟩
        rw [key v hv] at h
        simp at h
        omega
      · intro h
        refine ⟨dig n k j, hdn, ?_⟩
        rw [key _ hdn]
        simp [h]
    have e10 : ∀ t, t < n^w → val n w m C (k+1) (p+10) t = !decide (dig n k j < dig n t j) := by
      intro t ht
      have h := R k 9 _ rfl t ht
      simp only [sem] at h
      rw [show p+10 = p+9+1 by omega, h, e9 t ht]
    have e11 : ∀ t, t < n^w → val n w m C (k+1) (p+11) t = decide (dig n t j < dig n t k') := by
      intro t ht
      exact R k 10 _ rfl t ht
    have e12 : ∀ t, t < n^w → val n w m C (k+1) (p+12) t = decide (dig n t j + 1 < n) := by
      intro t ht
      have h := R k 11 _ rfl t ht
      simp only [sem] at h
      rw [show p+12 = p+11+1 by omega, h, Bool.eq_iff_iff, any_range, decide_eq_true_eq]
      have key : ∀ v < n, val n w m C (k+1) (p+11) (setDig n t k' v) = decide (dig n t j < v) := by
        intro v hv
        rw [e11 _ (sl k' hk t v ht hv), dig_setDig_same n t k' v hn hv,
          dig_setDig_ne n t k' j v hn hv hk.1 hj.1 hjk.symm]
      constructor
      · rintro ⟨v, hv, h⟩
        rw [key v hv] at h
        simp at h
        omega
      · intro h
        refine ⟨dig n t j + 1, h, ?_⟩
        rw [key _ h]
        simp
    have e13 : ∀ t, t < n^w → val n w m C (k+1) (p+13) t =
        (decide (dig n t j + 1 < n) && !decide (dig n t j < dig n k j)) := by
      intro t ht
      have h := R k 12 _ rfl t ht
      simp only [sem] at h
      rw [show p+13 = p+12+1 by omega, h, e12 t ht, e2 t ht]
    have e14 : ∀ t, t < n^w → val n w m C (k+1) (p+14) t = decide (dig n k j + 1 < n) := by
      intro t ht
      have h := R k 13 _ rfl t ht
      simp only [sem] at h
      rw [show p+14 = p+13+1 by omega, h, Bool.eq_iff_iff, any_range, decide_eq_true_eq]
      have key : ∀ v < n, val n w m C (k+1) (p+13) (setDig n t j v) =
          (decide (v + 1 < n) && !decide (v < dig n k j)) := by
        intro v hv
        rw [e13 _ (sl j hj t v ht hv), dig_setDig_same n t j v hn hv]
      constructor
      · rintro ⟨v, hv, h⟩
        rw [key v hv] at h
        simp at h
        omega
      · intro h
        refine ⟨dig n k j, hdn, ?_⟩
        rw [key _ hdn]
        simp [h]
    have e15 : ∀ t, t < n^w → val n w m C (k+1) (p+15) t = !decide (dig n k j + 1 < n) := by
      intro t ht
      have h := R k 14 _ rfl t ht
      simp only [sem] at h
      rw [show p+15 = p+14+1 by omega, h, e14 t ht]
    have e16 : ∀ t, t < n^w → val n w m C (k+1) (p+16) t = decide (n^j ∣ k+1) := by
      intro t ht
      have h := R k 15 _ rfl t ht
      simp only [sem] at h
      rw [show p+16 = p+15+1 by omega, h, e15 t ht, hc k t ht, Bool.eq_iff_iff]
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, carry_iff n k j hn hj.1]
      have : (!decide (dig n k j + 1 < n)) = true ↔ dig n k j + 1 = n := by
        simp; omega
      rw [this]
    refine ⟨?_, e16⟩
    intro t ht
    have e17 : val n w m C (k+1) (p+17) t = !decide (n^(j-1) ∣ k+1) := by
      have h := R k 16 _ rfl t ht
      simp only [sem] at h
      rw [show p+17 = p+16+1 by omega, h, hc k t ht]
    have e18 : val n w m C (k+1) (p+18) t =
        (!decide (n^(j-1) ∣ k+1) && decide (dig n t j < dig n k j)) := by
      have h := R k 17 _ rfl t ht
      simp only [sem] at h
      rw [show p+18 = p+17+1 by omega, h, e17, e1 t ht]
    have e19 : val n w m C (k+1) (p+19) t = !!decide (dig n k j + 1 < n) := by
      have h := R k 18 _ rfl t ht
      simp only [sem] at h
      rw [show p+19 = p+18+1 by omega, h, e15 t ht]
    have e20 : val n w m C (k+1) (p+20) t =
        (decide (n^(j-1) ∣ k+1) && decide (dig n k j + 1 < n)) := by
      have h := R k 19 _ rfl t ht
      simp only [sem] at h
      rw [show p+20 = p+19+1 by omega, h, hc k t ht, e19, Bool.not_not]
    have e21 : val n w m C (k+1) (p+21) t =
        ((decide (n^(j-1) ∣ k+1) && decide (dig n k j + 1 < n)) &&
          !decide (dig n k j < dig n t j)) := by
      have h := R k 20 _ rfl t ht
      simp only [sem] at h
      rw [show p+21 = p+20+1 by omega, h, e20, e10 t ht]
    have h := R k 21 _ rfl t ht
    simp only [sem] at h
    rw [show p+22 = p+21+1 by omega, h, e18, e21, dig_tick n k j hn]
    by_cases hP : n^(j-1) ∣ k+1
    · rw [if_pos hP]
      by_cases hm : dig n k j + 1 = n
      · rw [if_pos hm]
        have : ¬ (dig n k j + 1 < n) := by omega
        simp [hP, this]
      · rw [if_neg hm]
        have : dig n k j + 1 < n := by omega
        rw [Bool.eq_iff_iff]
        simp [hP, this]
    · rw [if_neg hP]
      simp [hP]
  have inv : ∀ k t, t < n^w → val n w m C k (p+22) t = decide (dig n t j < dig n k j) := by
    intro k
    induction k with
    | zero =>
      intro t _
      rw [val_zero]
      have : dig n 0 j = 0 := by simp [dig]
      simp [this]
    | succ k ih => exact (main k ih).1
  exact fun k => (main k (inv k)).2

lemma stage_sem (n w m d r : ℕ) (hn : 1 ≤ n) (hw1 : 1 ≤ w) (C : List Rule) (hw : WF w d true 0 C)
    (p0 π L : ℕ) (hat : ∀ i < L, At C (p0 + 4*i) (stage p0 π i))
    (hπ : ∀ k t, t < n^w → val n w m C (k+1) π t = decide (n^r ∣ k+1)) :
    ∀ i < L, ∀ k t, t < n^w → val n w m C k (p0 + 4*i + 4) t = decide ((i+1) * n^r ≤ k) := by
  have hQ : 0 < n^r := Nat.pow_pos hn
  intro i
  induction i with
  | zero =>
    intro hi k
    have R : ∀ k q rl, (stage p0 π 0)[q]? = some rl → ∀ t, t < n^w →
        val n w m C (k+1) (p0+4*0+q+1) t = sem n m (val n w m C (k+1)) (val n w m C k) t rl :=
      fun k q rl h t ht => val_step n w m d true C hw k _ rl (hat 0 hi q rl h) t ht
    induction k with
    | zero =>
      intro t _
      rw [val_zero]
      symm
      rw [decide_eq_false_iff_not]
      omega
    | succ k ih =>
      intro t ht
      have e1 : val n w m C (k+1) (p0+4*0+1) t = true := by
        have h := R k 0 (.eq 1 1) rfl t ht
        simp only [sem, Nat.add_zero] at h
        rw [h]; simp
      have e2 : val n w m C (k+1) (p0+4*0+2) t = decide (n^r ∣ k+1) := by
        have h := R k 1 _ rfl t ht
        simp only [sem] at h
        rw [show p0+4*0+2 = p0+4*0+1+1 by omega, h, e1, hπ k t ht, Bool.and_true]
      have e3 : val n w m C (k+1) (p0+4*0+3) t = decide ((0+1) * n^r ≤ k) := by
        have h := R k 2 _ rfl t ht
        simp only [sem] at h
        rw [show p0+4*0+3 = p0+4*0+2+1 by omega, h, ih t ht]
      have h := R k 3 _ rfl t ht
      simp only [sem] at h
      rw [show p0+4*0+4 = p0+4*0+3+1 by omega, h, e3, e2, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.zero_add, Nat.one_mul]
      constructor
      · rintro (h | h)
        · omega
        · exact Nat.le_of_dvd (by omega) h
      · intro h
        by_cases h' : n^r ≤ k
        · exact Or.inl h'
        · right
          have : k + 1 = n^r := by omega
          rw [this]
  | succ i IH =>
    intro hi k
    have R : ∀ k q rl, (stage p0 π (i+1))[q]? = some rl → ∀ t, t < n^w →
        val n w m C (k+1) (p0+4*(i+1)+q+1) t = sem n m (val n w m C (k+1)) (val n w m C k) t rl :=
      fun k q rl h t ht => val_step n w m d true C hw k _ rl (hat (i+1) hi q rl h) t ht
    have IH' := IH (by omega)
    induction k with
    | zero =>
      intro t _
      rw [val_zero]
      symm
      rw [decide_eq_false_iff_not]
      have : 0 < (i+1+1) * n^r := Nat.mul_pos (by omega) hQ
      omega
    | succ k ih =>
      intro t ht
      have e1 : val n w m C (k+1) (p0+4*(i+1)+1) t = decide ((i+1) * n^r ≤ k) := by
        have h := R k 0 (.prev (p0 + 4*(i+1))) rfl t ht
        simp only [sem, Nat.add_zero] at h
        rw [h, show p0+4*(i+1) = p0+4*i+4 by omega, IH' k t ht]
      have e2 : val n w m C (k+1) (p0+4*(i+1)+2) t =
          (decide (n^r ∣ k+1) && decide ((i+1) * n^r ≤ k)) := by
        have h := R k 1 _ rfl t ht
        simp only [sem] at h
        rw [show p0+4*(i+1)+2 = p0+4*(i+1)+1+1 by omega, h, e1, hπ k t ht]
      have e3 : val n w m C (k+1) (p0+4*(i+1)+3) t = decide ((i+1+1) * n^r ≤ k) := by
        have h := R k 2 _ rfl t ht
        simp only [sem] at h
        rw [show p0+4*(i+1)+3 = p0+4*(i+1)+2+1 by omega, h, ih t ht]
      have h := R k 3 _ rfl t ht
      simp only [sem] at h
      rw [show p0+4*(i+1)+4 = p0+4*(i+1)+3+1 by omega, h, e3, e2, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have es : (i+1+1) * n^r = (i+1) * n^r + n^r := by ring
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · omega
        · have h3 : n^r ∣ k + 1 - (i+1) * n^r := Nat.dvd_sub h1 (dvd_mul_left _ _)
          have h4 := Nat.le_of_dvd (by omega) h3
          omega
      · intro h
        by_cases h' : (i+1+1) * n^r ≤ k
        · exact Or.inl h'
        · right
          have : k + 1 = (i+1+1) * n^r := by omega
          refine ⟨?_, by omega⟩
          rw [this]
          exact dvd_mul_left _ _

lemma sim (n r w m d : ℕ) (o : Bool) (hn : 1 ≤ n) (hrw : r ≤ w) (C X : List Rule) (hw : WF w d true 0 C)
    (hX : WF r X.length o 0 X) (p : ℕ) (hat : At C p (X.map (shift p))) :
    ∀ k q, q < X.length → ∀ t, t < n^w →
      val n w m C k (p+q+1) t = val n r m X k (q+1) (t % n^r) := by
  intro k
  induction k with
  | zero => intro q _ t _; rw [val_zero, val_zero]
  | succ k ih =>
    intro q
    induction q using Nat.strong_induction_on with
    | _ q IH =>
      intro hq t ht
      have hx : X[q]? = some X[q] := List.getElem?_eq_getElem hq
      have hC : C[p+q]? = some (shift p X[q]) := hat q _ (by rw [List.getElem?_map, hx]; rfl)
      have htr : t % n^r < n^r := Nat.mod_lt _ (Nat.pow_pos hn)
      rw [val_step n w m d true C hw k _ _ hC t ht, val_step n r m _ o X hX k q _ hx _ htr]
      have hok := hX q _ hx
      rw [Nat.zero_add] at hok
      have cur : ∀ i, 1 ≤ i ∧ i ≤ q → ∀ u, u < n^w →
          val n w m C (k+1) (p+i) u = val n r m X (k+1) i (u % n^r) := by
        intro i hi u hu
        have := IH (i-1) (by omega) (by omega) u hu
        rwa [show p+(i-1)+1 = p+i by omega, show i-1+1 = i by omega] at this
      generalize X[q] = rl at hok ⊢
      cases rl with
      | E a b =>
        simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [shift, sem]
        rw [dig_mod n t a r hok.1.1 hok.1.2, dig_mod n t b r hok.2.1 hok.2.2]
      | eq a b =>
        simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [shift, sem]
        rw [dig_mod n t a r hok.1.1 hok.1.2, dig_mod n t b r hok.2.1 hok.2.2]
      | lt a b =>
        simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [shift, sem]
        rw [dig_mod n t a r hok.1.2.1 hok.1.2.2, dig_mod n t b r hok.2.1 hok.2.2]
      | and i j =>
        simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [shift, sem]
        rw [cur i hok.1 t ht, cur j hok.2 t ht]
      | or i j =>
        simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [shift, sem]
        rw [cur i hok.1 t ht, cur j hok.2 t ht]
      | not i =>
        simp only [okr, decide_eq_true_eq] at hok
        simp only [shift, sem]
        rw [cur i hok t ht]
      | ex a i =>
        simp only [okr, Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [shift, sem]
        have key : ∀ v < n, val n w m C (k+1) (p+i) (setDig n t a v)
            = val n r m X (k+1) i (setDig n (t % n^r) a v) := by
          intro v hv
          rw [cur i hok.2 _ (setDig_lt n t a v w hn hv hok.1.1 (le_trans hok.1.2 hrw) ht),
            setDig_mod n t a v r hn hv hok.1.1 hok.1.2]
        rw [Bool.eq_iff_iff, any_range, any_range]
        constructor
        · rintro ⟨v, hv, h⟩
          exact ⟨v, hv, by rwa [← key v hv]⟩
        · rintro ⟨v, hv, h⟩
          exact ⟨v, hv, by rwa [key v hv]⟩
      | prev i =>
        simp only [okr, decide_eq_true_eq] at hok
        simp only [shift, sem]
        have := ih (i-1) (by omega) t ht
        rwa [show p+(i-1)+1 = p+i by omega, show i-1+1 = i by omega] at this

lemma all_sem (n w m d : ℕ) (hn : 1 ≤ n) (C : List Rule) (hw : WF w d true 0 C) (q src : ℕ)
    (hat : At C q (allB q w src)) (k : ℕ) :
    ∀ t, t < n^w → (val n w m C (k+1) (q+w+2) t = true ↔ ∀ u < n^w, val n w m C (k+1) src u = true) := by
  have hat1 : At C q [.not src] := by
    have h : At (allB q w src) 0 [.not src] := by
      unfold allB
      exact At_left _ _ _ _ (At_left _ _ _ _ (At_self _))
    simpa using At_trans _ _ _ _ _ hat h
  have hat2 : ∀ j < w, At C (q+1+j) [.ex (j+1) (q+j+1)] := by
    intro j hj
    have h : At (allB q w src) (1+j) [.ex (j+1) (q+j+1)] := by
      unfold allB
      apply At_left
      refine At_right _ _ _ j _ ?_ rfl
      have := At_flat (fun j => [Rule.ex (j+1) (q+j+1)]) 1 (fun _ => rfl) w j hj
      rwa [Nat.one_mul] at this
    have := At_trans _ _ _ _ _ hat h
    rwa [← Nat.add_assoc] at this
  have hat3 : At C (q+(w+1)) [.not (q+w+1)] := by
    have h : At (allB q w src) (w+1) [.not (q+w+1)] := by
      unfold allB
      refine At_right _ _ _ 0 _ (At_self _) ?_
      rw [List.length_append, flat_length _ 1 (fun _ => rfl)]
      simp; omega
    exact At_trans _ _ _ _ _ hat h
  have G : ∀ j, j ≤ w → ∀ t, t < n^w → (val n w m C (k+1) (q+j+1) t = true ↔
      ∃ u < n^w, u / n^j = t / n^j ∧ val n w m C (k+1) src u = false) := by
    intro j
    induction j with
    | zero =>
      intro _ t ht
      have h := val_step n w m d true C hw k q _ (hat1 0 _ rfl) t ht
      simp only [sem] at h
      rw [show q+0+1 = q+1 by omega, h]
      simp only [pow_zero, Nat.div_one]
      constructor
      · intro h
        exact ⟨t, ht, rfl, by simpa using h⟩
      · rintro ⟨u, _, hut, hf⟩
        rw [hut] at hf
        simp [hf]
    | succ j ih =>
      intro hj t ht
      have h := val_step n w m d true C hw k (q+1+j) _ (hat2 j (by omega) 0 _ rfl) t ht
      simp only [sem] at h
      rw [show q+(j+1)+1 = q+1+j+1 by omega, h, any_range]
      have hs : ∀ v < n, setDig n t (j+1) v < n^w := fun v hv =>
        setDig_lt n t (j+1) v w hn hv (by omega) hj ht
      have hdiv : ∀ v, setDig n t (j+1) v / n^j = v + n * (t / n^j / n) := by
        intro v
        have := setDig_div n t (j+1) v hn
        simpa using this
      have hsucc : ∀ x, x / n^(j+1) = x / n^j / n := by
        intro x
        rw [pow_succ, Nat.div_div_eq_div_mul]
      constructor
      · rintro ⟨v, hv, h⟩
        obtain ⟨u, hu, he, hf⟩ := (ih (by omega) _ (hs v hv)).mp h
        refine ⟨u, hu, ?_, hf⟩
        rw [hsucc, hsucc, he, hdiv, Nat.add_mul_div_left _ _ (by omega : 0 < n),
          Nat.div_eq_of_lt hv, Nat.zero_add]
      · rintro ⟨u, hu, he, hf⟩
        have hv : u / n^j % n < n := Nat.mod_lt _ hn
        refine ⟨_, hv, (ih (by omega) _ (hs _ hv)).mpr ⟨u, hu, ?_, hf⟩⟩
        rw [hsucc, hsucc] at he
        rw [hdiv, ← he, Nat.mod_add_div]
  intro t ht
  have h := val_step n w m d true C hw k (q+(w+1)) _ (hat3 0 _ rfl) t ht
  simp only [sem] at h
  rw [show q+w+2 = q+(w+1)+1 by omega, h, Bool.not_eq_true', ← Bool.not_eq_true, G w (le_refl _) t ht]
  constructor
  · intro hne u hu
    by_contra hf
    apply hne
    refine ⟨u, hu, ?_, by simpa using hf⟩
    rw [Nat.div_eq_of_lt hu, Nat.div_eq_of_lt ht]
  · rintro hall ⟨u, hu, _, hf⟩
    rw [hall u hu] at hf
    exact Bool.noConfusion hf

lemma tmpl_sem (n r w m d : ℕ) (o : Bool) (hn : 1 ≤ n) (hrw : r ≤ w) (C X : List Rule)
    (hw : WF w d true 0 C) (hX : WF r X.length o 0 X) (hne : 1 ≤ X.length) (p s : ℕ)
    (hat : At C p (tmpl p w s X))
    (hs : ∀ k t, t < n^w → val n w m C k s t = decide (X.length * n^r ≤ k)) :
    ∀ k, X.length * n^r ≤ k → ∀ t, t < n^w →
      val n w m C k (p + X.length + w + 8) t = answer n r m X := by
  have hat1 : At C p (X.map (shift p)) := by
    have h : At (tmpl p w s X) 0 (X.map (shift p)) := by
      unfold tmpl
      exact At_left _ _ _ _ (At_left _ _ _ _ (At_self _))
    simpa using At_trans _ _ _ _ _ hat h
  have hat2 : At C (p+X.length) (allB (p + X.length) w (p + X.length)) := by
    have h : At (tmpl p w s X) X.length (allB (p + X.length) w (p + X.length)) := by
      unfold tmpl
      apply At_left
      exact At_right _ _ _ 0 _ (At_self _) (by simp)
    exact At_trans _ _ _ _ _ hat h
  have hat3 : At C (p+X.length+w+2) (latch (p + X.length + w + 2) s) := by
    have h : At (tmpl p w s X) (X.length+w+2) (latch (p + X.length + w + 2) s) := by
      unfold tmpl
      refine At_right _ _ _ 0 _ (At_self _) ?_
      rw [List.length_append, List.length_map, allB_length]
      omega
    have := At_trans _ _ _ _ _ hat h
    rwa [show p + (X.length+w+2) = p+X.length+w+2 by omega] at this
  have hQ : 0 < n^r := Nat.pow_pos hn
  have hle : n^r ≤ n^w := Nat.pow_le_pow_right hn hrw
  have hT : 0 < X.length * n^r := Nat.mul_pos (by omega) hQ
  have hall : ∀ k t, t < n^w →
      val n w m C (k+1) (p+X.length+w+2) t = (getRel (st n r m X (k+1)) X.length == 2^(n^r) - 1) := by
    intro k t ht
    rw [Bool.eq_iff_iff, all_sem n w m d hn C hw (p+X.length) (p+X.length) hat2 k t ht,
      full_iff _ _ (bdd_getRel _ _ (bdd_st n r m X (k+1)) _)]
    have key : ∀ u < n^w, val n w m C (k+1) (p+X.length) u = val n r m X (k+1) X.length (u % n^r) := by
      intro u hu
      have := sim n r w m d o hn hrw C X hw hX p hat1 (k+1) (X.length-1) (by omega) u hu
      rwa [show p+(X.length-1)+1 = p+X.length by omega, show X.length-1+1 = X.length by omega] at this
    constructor
    · intro h u hu
      have hu' : u < n^w := lt_of_lt_of_le hu hle
      have := h u hu'
      rw [key u hu', Nat.mod_eq_of_lt hu] at this
      exact this
    · intro h u hu
      rw [key u hu]
      exact h _ (Nat.mod_lt _ hQ)
  have hans : answer n r m X = (getRel (st n r m X (X.length * n^r)) X.length == 2^(n^r) - 1) := rfl
  have R : ∀ k q rl, (latch (p+X.length+w+2) s)[q]? = some rl → ∀ t, t < n^w →
      val n w m C (k+1) (p+X.length+w+2+q+1) t = sem n m (val n w m C (k+1)) (val n w m C k) t rl :=
    fun k q rl h t ht => val_step n w m d true C hw k _ rl (hat3 q rl h) t ht
  have inv : ∀ k t, t < n^w → val n w m C k (p+X.length+w+2+6) t =
      (decide (X.length * n^r ≤ k) && answer n r m X) := by
    intro k
    induction k with
    | zero =>
      intro t _
      rw [val_zero]
      have : ¬ (X.length * n^r ≤ 0) := by omega
      rw [decide_eq_false this, Bool.false_and]
    | succ k ih =>
      intro t ht
      have hq := hall k t ht
      generalize hQe : p+X.length+w+2 = Q at R ih hq ⊢
      have e1 : val n w m C (k+1) (Q+1) t = decide (X.length * n^r ≤ k) := by
        have h := R k 0 (.prev s) rfl t ht
        simp only [sem, Nat.add_zero] at h
        rw [h, hs k t ht]
      have e2 : val n w m C (k+1) (Q+2) t = !decide (X.length * n^r ≤ k) := by
        have h := R k 1 _ rfl t ht
        simp only [sem] at h
        rw [show Q+2 = Q+1+1 by omega, h, e1]
      have e3 : val n w m C (k+1) (Q+3) t =
          (decide (X.length * n^r ≤ k+1) && !decide (X.length * n^r ≤ k)) := by
        have h := R k 2 _ rfl t ht
        simp only [sem] at h
        rw [show Q+3 = Q+2+1 by omega, h, e2, hs (k+1) t ht]
      have e4 : val n w m C (k+1) (Q+4) t =
          ((decide (X.length * n^r ≤ k+1) && !decide (X.length * n^r ≤ k))
            && (getRel (st n r m X (k+1)) X.length == 2^(n^r) - 1)) := by
        have h := R k 3 _ rfl t ht
        simp only [sem] at h
        rw [show Q+4 = Q+3+1 by omega, h, e3, hq]
      have e5 : val n w m C (k+1) (Q+5) t = (decide (X.length * n^r ≤ k) && answer n r m X) := by
        have h := R k 4 _ rfl t ht
        simp only [sem] at h
        rw [show Q+5 = Q+4+1 by omega, h, ih t ht]
      have h := R k 5 _ rfl t ht
      simp only [sem] at h
      rw [show Q+6 = Q+5+1 by omega, h, e5, e4]
      by_cases h1 : X.length * n^r ≤ k
      · have h2 : X.length * n^r ≤ k+1 := by omega
        simp [h1, h2]
      · by_cases h2 : X.length * n^r ≤ k+1
        · have h3 : k+1 = X.length * n^r := by omega
          have e : answer n r m X = (getRel (st n r m X (k+1)) X.length == 2^(n^r) - 1) := by
            rw [h3, hans]
          rw [← e, decide_eq_false h1, decide_eq_true h2]
          simp
        · rw [decide_eq_false h1, decide_eq_false h2]
          simp
  intro k hk t ht
  rw [show p + X.length + w + 8 = p+X.length+w+2+6 by omega, inv k t ht, decide_eq_true hk,
    Bool.true_and]

end PEqualNP.Outside.L_lib_24647

open PEqualNP.Outside.L_lib_24647 in
set_option maxHeartbeats 1000000 in

theorem PEqualNP.Outside.L_lib_24647 : (∀ (r : ℕ) (o : Bool) (A B D : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o A = true → PEqualNP.UniformTemplate.WellFormed r o B = true → PEqualNP.UniformTemplate.WellFormed r o D = true →
  let steady : ℕ → ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun w n m X =>
  ∀ k : ℕ, X.length * n ^ w ≤ k →
    (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n w m X k (X.map fun _ => 0)) X.length == 2 ^ (n ^ w) - 1) = PEqualNP.UniformTemplate.answer n w m X;
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (max r 2) true C = true ∧
    C.length ≤ 9 * (A.length + B.length + D.length) + 55 * r + 32 ∧
    ∀ n m : ℕ, 1 ≤ n → steady (max r 2) n m C ∧
      PEqualNP.UniformTemplate.answer n (max r 2) m C =
        ((PEqualNP.UniformTemplate.answer n r m D && PEqualNP.UniformTemplate.answer n r m A) || (!(PEqualNP.UniformTemplate.answer n r m D) && PEqualNP.UniformTemplate.answer n r m B))) := by
  intro r o A B D hA hB hD steady
  have split : ∀ X : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o X = true →
      1 ≤ X.length ∧ WF r X.length o 0 X := by
    intro X hX
    unfold PEqualNP.UniformTemplate.WellFormed at hX
    rw [Bool.and_eq_true] at hX
    refine ⟨?_, (wfAux_iff _ _ _ _ _).mp hX.2⟩
    cases X with
    | nil => simp at hX
    | cons x X => simp
  obtain ⟨hAl, hAw⟩ := split A hA
  obtain ⟨hBl, hBw⟩ := split B hB
  obtain ⟨hDl, hDw⟩ := split D hD
  obtain ⟨w, hwdef⟩ : ∃ w, w = max r 2 := ⟨_, rfl⟩
  rw [← hwdef]
  have hrw : r ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have hwr : w ≤ r + 2 := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = A.length + B.length + D.length := ⟨_, rfl⟩
  obtain ⟨p0, hp0⟩ : ∃ p, p = 2 + 22 * r := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ p, p = p0 + 4 * L := ⟨_, rfl⟩
  obtain ⟨pA, hpA⟩ : ∃ p, p = pD + (D.length + w + 8) := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, p = pA + (A.length + w + 8) := ⟨_, rfl⟩
  obtain ⟨pF, hpF⟩ : ∃ p, p = pB + (B.length + w + 8) := ⟨_, rfl⟩
  obtain ⟨sidx, hsidx⟩ : ∃ f : ℕ → ℕ, f = fun l => p0 + 4 * (l-1) + 4 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b : List PEqualNP.UniformTemplate.Rule, b = [.eq 1 1, .not 1] := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b, b = (List.range r).flatMap digitB := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b, b = (List.range L).flatMap (stage p0 (cidx r)) := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ b, b = tmpl pD w (sidx D.length) D := ⟨_, rfl⟩
  obtain ⟨b4, hb4⟩ : ∃ b, b = tmpl pA w (sidx A.length) A := ⟨_, rfl⟩
  obtain ⟨b5, hb5⟩ : ∃ b, b = tmpl pB w (sidx B.length) B := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ b, b = fin pF (pD + D.length + w + 8) (pA + A.length + w + 8) (pB + B.length + w + 8) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 := ⟨_, rfl⟩
  have l0 : b0.length = 2 := by rw [hb0]; rfl
  have l1 : b1.length = 22 * r := by rw [hb1]; exact flat_length digitB 22 (fun _ => rfl) r
  have l2 : b2.length = 4 * L := by rw [hb2]; exact flat_length _ 4 (fun _ => rfl) L
  have l3 : b3.length = D.length + w + 8 := by rw [hb3, tmpl_length]
  have l4 : b4.length = A.length + w + 8 := by rw [hb4, tmpl_length]
  have l5 : b5.length = B.length + w + 8 := by rw [hb5, tmpl_length]
  have l6 : b6.length = 4 := by rw [hb6]; rfl
  have m1 : (b0 ++ b1).length = p0 := by rw [List.length_append]; omega
  have m2 : (b0 ++ b1 ++ b2).length = pD := by rw [List.length_append]; omega
  have m3 : (b0 ++ b1 ++ b2 ++ b3).length = pA := by rw [List.length_append]; omega
  have m4 : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = pB := by rw [List.length_append]; omega
  have m5 : (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5).length = pF := by rw [List.length_append]; omega
  have hlen : C.length = pF + 4 := by rw [hC, List.length_append]; omega
  have hcidx : ∀ j, j ≤ r → 1 ≤ cidx j ∧ cidx j ≤ 2 + 22 * j := by
    intro j _
    unfold cidx
    split <;> omega

  have W : WF w C.length true 0 C := by
    have w0 : WF w C.length true 0 b0 := by
      refine (wfAux_iff _ _ _ _ _).mp ?_
      simp only [hb0, PEqualNP.UniformTemplate.wfAux,Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' apply And.intro
      all_goals omega
    have w1 : WF w C.length true b0.length b1 := by
      rw [hb1, l0]
      apply WF_flat w _ true digitB 22 (fun _ => rfl)
      intro j hj
      unfold digitB
      have hc := hcidx j (by omega)
      apply WF_digit
      · omega
      · unfold spare; split <;> omega
      · exact hc
      · omega
    have w2 : WF w C.length true p0 b2 := by
      rw [hb2]
      apply WF_flat w _ true _ 4 (fun _ => rfl)
      intro i hi
      have hc := hcidx r (le_refl _)
      apply WF_stage
      · omega
      · omega
      · omega
      · omega
    have hs : ∀ l, 1 ≤ l → l ≤ L → 1 ≤ sidx l ∧ sidx l ≤ pD := by
      intro l h1 h2
      rw [hsidx]
      dsimp only
      omega
    have w3 : WF w C.length true pD b3 := by
      rw [hb3]
      exact WF_tmpl w r _ pD _ o D hDw hrw hDl (hs _ hDl (by omega)) (by omega)
    have w4 : WF w C.length true pA b4 := by
      rw [hb4]
      have h := hs _ hAl (by omega)
      exact WF_tmpl w r _ pA _ o A hAw hrw hAl ⟨h.1, by omega⟩ (by omega)
    have w5 : WF w C.length true pB b5 := by
      rw [hb5]
      have h := hs _ hBl (by omega)
      exact WF_tmpl w r _ pB _ o B hBw hrw hBl ⟨h.1, by omega⟩ (by omega)
    have w6 : WF w C.length true pF b6 := by
      refine (wfAux_iff _ _ _ _ _).mp ?_
      simp only [hb6, fin, PEqualNP.UniformTemplate.wfAux,Bool.and_eq_true, decide_eq_true_eq, and_true]
      repeat' apply And.intro
      all_goals omega
    have : WF w C.length true 0 (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6) := by
      refine WF_append _ _ _ _ _ _ (WF_append _ _ _ _ _ _ (WF_append _ _ _ _ _ _
        (WF_append _ _ _ _ _ _ (WF_append _ _ _ _ _ _ (WF_append _ _ _ _ _ _ w0 ?_) ?_) ?_) ?_) ?_) ?_
      · rw [Nat.zero_add]; exact w1
      · rw [Nat.zero_add, m1]; exact w2
      · rw [Nat.zero_add, m2]; exact w3
      · rw [Nat.zero_add, m3]; exact w4
      · rw [Nat.zero_add, m4]; exact w5
      · rw [Nat.zero_add, m5]; exact w6
    rwa [← hC] at this

  have a0 : At C 0 b0 := by
    rw [hC]
    exact At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _
      (At_left _ _ _ _ (At_self _))))))
  have a1 : At C 2 b1 := by
    rw [hC]
    exact At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _
      (At_right _ _ _ 0 _ (At_self _) (by omega))))))
  have a2 : At C p0 b2 := by
    rw [hC]
    exact At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _
      (At_right _ _ _ 0 _ (At_self _) (by omega)))))
  have a3 : At C pD b3 := by
    rw [hC]
    exact At_left _ _ _ _ (At_left _ _ _ _ (At_left _ _ _ _
      (At_right _ _ _ 0 _ (At_self _) (by omega))))
  have a4 : At C pA b4 := by
    rw [hC]
    exact At_left _ _ _ _ (At_left _ _ _ _ (At_right _ _ _ 0 _ (At_self _) (by omega)))
  have a5 : At C pB b5 := by
    rw [hC]
    exact At_left _ _ _ _ (At_right _ _ _ 0 _ (At_self _) (by omega))
  have a6 : At C pF b6 := by
    rw [hC]
    exact At_right _ _ _ 0 _ (At_self _) (by omega)
  refine ⟨C, ?_, ?_, ?_⟩
  · unfold PEqualNP.UniformTemplate.WellFormed
    rw [Bool.and_eq_true]
    refine ⟨?_, (wfAux_iff _ _ _ _ _).mpr W⟩
    cases hCc : C with
    | nil => rw [hCc] at hlen; simp at hlen
    | cons x X => rfl
  · omega
  intro n m hn
  have hcar : ∀ j, j ≤ r → ∀ k t, t < n^w → val n w m C (k+1) (cidx j) t = decide (n^j ∣ k+1) := by
    intro j
    induction j with
    | zero =>
      intro _ k t ht
      have h := val_step n w m _ true C W k 0 (.eq 1 1) (a0 0 _ (by rw [hb0]; rfl)) t ht
      simp only [sem] at h
      have : cidx 0 = 0 + 1 := rfl
      rw [this, h]
      simp
    | succ j ih =>
      intro hj k t ht
      have hat : At C (2 + 22 * j) (digit (2+22*j) (j+1) (spare (j+1)) (cidx j)) := by
        have h : At b1 (22*j) (digitB j) := by
          rw [hb1]
          exact At_flat digitB 22 (fun _ => rfl) r j (by omega)
        exact At_trans _ _ _ _ _ a1 h
      have e : cidx (j+1) = 2 + 22 * j + 16 := by
        unfold cidx
        rw [if_neg (by omega)]
        omega
      rw [e]
      refine digit_sem n w m _ hn C W (2+22*j) (j+1) (spare (j+1)) (cidx j) ⟨by omega, by omega⟩ ?_ ?_ hat ?_ k t ht
      · unfold spare; split <;> omega
      · unfold spare; split <;> omega
      · intro k t ht
        rw [Nat.add_sub_cancel]
        exact ih (by omega) k t ht
  have hst := stage_sem n w m _ r hn (by omega) C W p0 (cidx r) L (by
    intro i hi
    have h : At b2 (4*i) (stage p0 (cidx r) i) := by
      rw [hb2]
      exact At_flat _ 4 (fun _ => rfl) L i hi
    exact At_trans _ _ _ _ _ a2 h) (hcar r (le_refl _))
  have hs : ∀ l, 1 ≤ l → l ≤ L → ∀ k t, t < n^w → val n w m C k (sidx l) t = decide (l * n^r ≤ k) := by
    intro l h1 h2 k t ht
    have := hst (l-1) (by omega) k t ht
    rw [show l - 1 + 1 = l by omega] at this
    rw [hsidx]
    exact this
  have sD := tmpl_sem n r w m _ o hn hrw C D W hDw hDl pD (sidx D.length) (hb3 ▸ a3) (hs _ hDl (by omega))
  have sA := tmpl_sem n r w m _ o hn hrw C A W hAw hAl pA (sidx A.length) (hb4 ▸ a4) (hs _ hAl (by omega))
  have sB := tmpl_sem n r w m _ o hn hrw C B W hBw hBl pB (sidx B.length) (hb5 ▸ a5) (hs _ hBl (by omega))
  obtain ⟨res, hres⟩ : ∃ b : Bool, b = ((PEqualNP.UniformTemplate.answer n r m D && PEqualNP.UniformTemplate.answer n r m A) || (!(PEqualNP.UniformTemplate.answer n r m D) && PEqualNP.UniformTemplate.answer n r m B)) := ⟨_, rfl⟩
  rw [← hres]
  have hQ : 0 < n^r := Nat.pow_pos hn
  have hQw : 0 < n^w := Nat.pow_pos hn
  have hle : n^r ≤ n^w := Nat.pow_le_pow_right hn hrw
  have hLC : L ≤ C.length := by omega
  have main : ∀ k, C.length * n^w ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n w m C k (C.map fun _ => 0)) C.length == 2 ^ (n ^ w) - 1) = res := by
    intro k hk
    have hLk : L * n^r ≤ k := le_trans (Nat.mul_le_mul hLC hle) hk
    have hk1 : 1 ≤ k := by
      have : 0 < C.length * n^w := Nat.mul_pos (by omega) hQw
      omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hv : ∀ t, t < n^w → val n w m C (k'+1) C.length t = res := by
      intro t ht
      have R : ∀ q rl, b6[q]? = some rl →
          val n w m C (k'+1) (pF+q+1) t = sem n m (val n w m C (k'+1)) (val n w m C k') t rl :=
        fun q rl h => val_step n w m _ true C W k' _ rl (a6 q rl h) t ht
      have vD := sD (k'+1) (le_trans (Nat.mul_le_mul_right _ (by omega)) hLk) t ht
      have vA := sA (k'+1) (le_trans (Nat.mul_le_mul_right _ (by omega)) hLk) t ht
      have vB := sB (k'+1) (le_trans (Nat.mul_le_mul_right _ (by omega)) hLk) t ht
      have e1 : val n w m C (k'+1) (pF+1) t =
          (PEqualNP.UniformTemplate.answer n r m D && PEqualNP.UniformTemplate.answer n r m A) := by
        have h := R 0 (.and (pD + D.length + w + 8) (pA + A.length + w + 8)) (by rw [hb6]; rfl)
        simp only [sem, Nat.add_zero] at h
        rw [h, vD, vA]
      have e2 : val n w m C (k'+1) (pF+2) t = !(PEqualNP.UniformTemplate.answer n r m D) := by
        have h := R 1 (.not (pD + D.length + w + 8)) (by rw [hb6]; rfl)
        simp only [sem] at h
        rw [show pF+2 = pF+1+1 by omega, h, vD]
      have e3 : val n w m C (k'+1) (pF+3) t =
          (!(PEqualNP.UniformTemplate.answer n r m D) && PEqualNP.UniformTemplate.answer n r m B) := by
        have h := R 2 (.and (pF+2) (pB + B.length + w + 8)) (by rw [hb6]; rfl)
        simp only [sem] at h
        rw [show pF+3 = pF+2+1 by omega, h, e2, vB]
      have h := R 3 (.or (pF+1) (pF+3)) (by rw [hb6]; rfl)
      simp only [sem] at h
      rw [hlen, show pF+4 = pF+3+1 by omega, h, e1, e3, hres]
    have hb := bdd_getRel _ _ (bdd_st n w m C (k'+1)) C.length
    show (PEqualNP.UniformTemplate.getRel (st n w m C (k'+1)) C.length == 2 ^ (n ^ w) - 1) = res
    rw [Bool.eq_iff_iff, full_iff _ _ hb]
    constructor
    · intro h
      have h0 := h 0 hQw
      have h1 := hv 0 hQw
      unfold val at h1
      rw [← h1]
      exact h0
    · intro h t ht
      have h1 := hv t ht
      unfold val at h1
      rw [h1, h]
  have hans : PEqualNP.UniformTemplate.answer n w m C = res := main _ (le_refl _)
  refine ⟨?_, hans⟩
  intro k hk
  rw [hans]
  exact main k hk

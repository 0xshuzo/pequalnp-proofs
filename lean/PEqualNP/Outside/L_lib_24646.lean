import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24646
open PEqualNP.UniformTemplate

def ruleOk (r d : ℕ) (o : Bool) (j : ℕ) : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .eq a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .lt a b => o && decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .and i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .or i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | .ex a i => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ i ∧ i ≤ j)
  | .prev i => decide (1 ≤ i ∧ i ≤ d)

lemma wfAux_cons (r d : ℕ) (o : Bool) (j : ℕ) (rl : Rule) (rest : List Rule) :
    wfAux r d o j (rl :: rest) = (ruleOk r d o j rl && wfAux r d o (j+1) rest) := by
  cases rl <;> rfl

lemma wfAux_nil (r d : ℕ) (o : Bool) (j : ℕ) : wfAux r d o j [] = true := rfl

lemma wfAux_append (r d : ℕ) (o : Bool) (X Y : List Rule) : ∀ j,
    wfAux r d o j (X ++ Y) = (wfAux r d o j X && wfAux r d o (j + X.length) Y) := by
  induction X with
  | nil => intro j; simp [wfAux_nil]
  | cons x X ih =>
    intro j
    rw [List.cons_append, wfAux_cons, wfAux_cons, ih, Bool.and_assoc]
    rw [List.length_cons, show j + (X.length + 1) = j + 1 + X.length by omega]

lemma wfAux_get (r d : ℕ) (o : Bool) (X : List Rule) : ∀ j, wfAux r d o j X = true →
    ∀ i rl, X[i]? = some rl → ruleOk r d o (j+i) rl = true := by
  induction X with
  | nil => intro j _ i rl h; simp at h
  | cons x X ih =>
    intro j hw i rl h
    rw [wfAux_cons, Bool.and_eq_true] at hw
    cases i with
    | zero => simp at h; subst h; simpa using hw.1
    | succ i =>
      simp at h
      have := ih (j+1) hw.2 i rl h
      rwa [show j + (i+1) = j+1+i by omega]

def shift (o : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i k => .and (i+o) (k+o)
  | .or i k => .or (i+o) (k+o)
  | .not i => .not (i+o)
  | .ex a i => .ex a (i+o)
  | .prev i => .prev (i+o)

lemma shift_zero (X : List Rule) : X.map (shift 0) = X := by
  have : shift 0 = id := by
    funext rl; cases rl <;> rfl
  rw [this, List.map_id]

lemma wfAux_shift (r w d d' off : ℕ) (o : Bool) (hrw : r ≤ w) (hd : d + off ≤ d') (X : List Rule) :
    ∀ j, wfAux r d o j X = true → wfAux w d' true (j+off) (X.map (shift off)) = true := by
  induction X with
  | nil => intro j _; rfl
  | cons x X ih =>
    intro j h
    rw [wfAux_cons, Bool.and_eq_true] at h
    rw [List.map_cons, wfAux_cons, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have h1 := h.1
      cases x <;> simp only [ruleOk, shift, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and] at h1 ⊢ <;> omega
    · have := ih (j+1) h.2
      rwa [show j + off + 1 = j+1+off by omega]

def Sat (n w m : ℕ) (prv l : List ℕ) (o : ℕ) (X : List Rule) : Prop :=
  ∀ j rl, X[j]? = some rl → getRel l (o+j+1) = evalRule n w m prv l rl

lemma Sat_append {n w m : ℕ} {prv l : List ℕ} {o : ℕ} {X Y : List Rule}
    (h : Sat n w m prv l o (X ++ Y)) : Sat n w m prv l o X ∧ Sat n w m prv l (o + X.length) Y := by
  constructor
  · intro j rl hj
    apply h j rl
    have : j < X.length := by
      rw [List.getElem?_eq_some_iff] at hj; exact hj.1
    rw [List.getElem?_append_left this]; exact hj
  · intro j rl hj
    have := h (X.length + j) rl (by
      rw [List.getElem?_append_right (by omega)]
      simpa using hj)
    rwa [show o + X.length + j + 1 = o + (X.length + j) + 1 by omega]

lemma Sat_cons {n w m : ℕ} {prv l : List ℕ} {o : ℕ} {x : Rule} {Y : List Rule}
    (h : Sat n w m prv l o (x :: Y)) :
    getRel l (o+1) = evalRule n w m prv l x ∧ Sat n w m prv l (o+1) Y := by
  constructor
  · exact h 0 x (by simp)
  · intro j rl hj
    have := h (j+1) rl (by simpa using hj)
    rwa [show o + 1 + j + 1 = o + (j+1) + 1 by omega]

lemma getRel_append (cur suf : List ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ cur.length) :
    getRel (cur ++ suf) i = getRel cur i := by
  unfold getRel
  rw [List.getD_append _ _ _ _ (by omega)]

lemma round_aux (n w m d : ℕ) (prv : List ℕ) (rest : List Rule) : ∀ cur : List ℕ,
    wfAux w d true cur.length rest = true →
    let l := rest.foldl (fun cur rl => cur ++ [evalRule n w m prv cur rl]) cur
    (∃ suf, l = cur ++ suf) ∧ Sat n w m prv l cur.length rest := by
  induction rest with
  | nil =>
    intro cur _
    refine ⟨⟨[], by simp⟩, ?_⟩
    intro j rl h; simp at h
  | cons x rest ih =>
    intro cur hw
    rw [wfAux_cons, Bool.and_eq_true] at hw
    have := ih (cur ++ [evalRule n w m prv cur x]) (by simpa using hw.2)
    simp only [List.foldl_cons]
    obtain ⟨⟨suf, hs⟩, hsat⟩ := this
    refine ⟨⟨evalRule n w m prv cur x :: suf, by rw [hs]; simp⟩, ?_⟩
    intro j rl hj
    cases j with
    | zero =>
      simp at hj; subst hj
      rw [hs]
      have e1 : getRel (cur ++ [evalRule n w m prv cur x] ++ suf) (cur.length + 0 + 1)
          = evalRule n w m prv cur x := by
        unfold getRel
        simp
      rw [e1, List.append_assoc]
      have key : ∀ i, 1 ≤ i → i ≤ cur.length → ∀ s : List ℕ, getRel (cur ++ s) i = getRel cur i :=
        fun i a b s => getRel_append cur s i a b
      have h1 := hw.1
      cases x <;> simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at h1 <;>
        simp only [evalRule]
      · rw [key _ h1.1.1 h1.1.2, key _ h1.2.1 h1.2.2]
      · rw [key _ h1.1.1 h1.1.2, key _ h1.2.1 h1.2.2]
      · rw [key _ h1.2.1 h1.2.2]
      · rw [key _ h1.1 h1.2]
    | succ j =>
      simp at hj
      have := hsat j rl (by simpa using hj)
      rw [show cur.length + (j+1) + 1 = (cur ++ [evalRule n w m prv cur x]).length + j + 1 by
        simp; omega]
      exact this

lemma round_sat (n w m : ℕ) (prv : List ℕ) (C : List Rule) (d : ℕ) (h : wfAux w d true 0 C = true) :
    Sat n w m prv (round n w m C prv) 0 C := by
  have := round_aux n w m d prv C [] (by simpa using h)
  exact this.2

lemma iter_succ (n w m : ℕ) (C : List Rule) : ∀ k s,
    iter n w m C (k+1) s = round n w m C (iter n w m C k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n w m C (k+1) (round n w m C s) = _
    rw [ih]
    rfl

def st (n w m : ℕ) (C : List Rule) (k : ℕ) : List ℕ := iter n w m C k (C.map fun _ => 0)

lemma st_zero (n w m : ℕ) (C : List Rule) (i : ℕ) : getRel (st n w m C 0) i = 0 := by
  unfold st getRel
  simp only [iter, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases C[i-1]? <;> rfl

lemma st_sat (n w m : ℕ) (C : List Rule) (d : ℕ) (h : wfAux w d true 0 C = true) (k : ℕ) :
    Sat n w m (st n w m C k) (st n w m C (k+1)) 0 C := by
  have : st n w m C (k+1) = round n w m C (st n w m C k) := iter_succ _ _ _ _ _ _
  rw [this]
  exact round_sat _ _ _ _ _ d h

def Is (N R : ℕ) (p : ℕ → Prop) : Prop := ∀ t, R.testBit t = true ↔ t < N ∧ p t

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = true ↔ t < N ∧ p t = true := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · rw [if_pos hp, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨by omega, h2⟩
        · subst h; exact ⟨by omega, hp⟩
      · rintro ⟨h1, h2⟩
        by_cases h : t < N
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr (by omega)
    · rw [if_neg hp, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        have : t ≠ N := by rintro rfl; exact hp h2
        exact ⟨by omega, h2⟩

lemma Is_congr {N R : ℕ} {p q : ℕ → Prop} (h : Is N R p) (e : ∀ t, t < N → (p t ↔ q t)) : Is N R q := by
  intro t
  rw [h t]
  exact and_congr_right (e t)

lemma Is_zero (N : ℕ) (p : ℕ → Prop) (h : ∀ t, ¬ p t) : Is N 0 p := by
  intro t; simp [h t]

lemma Is_and {N X Y : ℕ} {p q : ℕ → Prop} (h : Is N X p) (g : Is N Y q) :
    Is N (X &&& Y) (fun t => p t ∧ q t) := by
  intro t
  rw [Nat.testBit_and, Bool.and_eq_true, h t, g t]
  tauto

lemma Is_or {N X Y : ℕ} {p q : ℕ → Prop} (h : Is N X p) (g : Is N Y q) :
    Is N (X ||| Y) (fun t => p t ∨ q t) := by
  intro t
  rw [Nat.testBit_or, Bool.or_eq_true, h t, g t]
  tauto

lemma Is_not {N X : ℕ} {p : ℕ → Prop} (h : Is N X p) :
    Is N ((2^N - 1) ^^^ X) (fun t => ¬ p t) := by
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have := h t
  by_cases ht : t < N
  · simp only [ht, decide_true, true_and] at this ⊢
    rw [← this]
    cases X.testBit t <;> simp
  · simp only [ht, false_and] at this ⊢
    simp at this
    simp [this]

lemma t_decomp (n t a : ℕ) (ha : 1 ≤ a) :
    t = t % n^(a-1) + n^(a-1) * (dig n t a + n * (t / n^a)) := by
  have hp : n^a = n^(a-1) * n := by
    rw [← pow_succ]; congr 1; omega
  have h2 : t / n^a = t / n^(a-1) / n := by
    rw [hp, Nat.div_div_eq_div_mul]
  unfold dig
  rw [h2, Nat.mod_add_div, Nat.mod_add_div]

lemma setDig_decomp (n t a v : ℕ) (ha : 1 ≤ a) :
    setDig n t a v = t % n^(a-1) + n^(a-1) * (v + n * (t / n^a)) := by
  have h := t_decomp n t a ha
  unfold setDig
  have : t = (t % n^(a-1) + n^(a-1) * (n * (t / n^a))) + dig n t a * n^(a-1) := by
    conv_lhs => rw [h]
    ring
  have e : t - dig n t a * n^(a-1) = t % n^(a-1) + n^(a-1) * (n * (t / n^a)) :=
    Nat.sub_eq_of_eq_add this
  rw [e]; ring

lemma setDig_div (n t a v : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    setDig n t a v / n^(a-1) = v + n * (t / n^a) := by
  have hq : 0 < n^(a-1) := Nat.pow_pos hn
  rw [setDig_decomp n t a v ha, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq),
    Nat.zero_add]

lemma setDig_div_high (n t a v : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hv : v < n) :
    setDig n t a v / n^a = t / n^a := by
  have hp : n^a = n^(a-1) * n := by
    rw [← pow_succ]; congr 1; omega
  conv_lhs => rw [hp]
  rw [← Nat.div_div_eq_div_mul, setDig_div n t a v hn ha,
    Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hv, Nat.zero_add]

lemma dig_setDig_same (n t a v : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  unfold dig
  rw [setDig_div n t a v hn ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

lemma dig_mod (n t a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) : dig n (t % n^a) b = dig n t b := by
  have hp : n^b = n^(b-1) * n := by
    rw [← pow_succ]; congr 1; omega
  have key : ∀ x, dig n x b = x % n^b / n^(b-1) := by
    intro x
    unfold dig
    rw [hp, Nat.mod_mul_right_div_self]
  rw [key, key, Nat.mod_mod_of_dvd _ (pow_dvd_pow n hab)]

lemma dig_setDig_ne (n t a b v : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have key : ∀ x, dig n x b = (x / n^a / n^(b-1-a)) % n := by
      intro x
      unfold dig
      rw [Nat.div_div_eq_div_mul, ← pow_add, show a + (b-1-a) = b-1 by omega]
    rw [key, key, setDig_div_high n t a v hn ha hv]
  · have e : setDig n t a v % n^(a-1) = t % n^(a-1) := by
      rw [setDig_decomp n t a v ha, Nat.add_mul_mod_self_left, Nat.mod_mod]
    rw [← dig_mod n (setDig n t a v) (a-1) b hb (by omega), e, dig_mod n t (a-1) b hb (by omega)]

lemma setDig_lt (n t a v w : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (haw : a ≤ w) (hv : v < n)
    (ht : t < n^w) : setDig n t a v < n^w := by
  have hw : n^w = n^a * n^(w-a) := by
    rw [← pow_add]; congr 1; omega
  have h1 : setDig n t a v / n^a < n^(w-a) := by
    rw [setDig_div_high n t a v hn ha hv]
    apply Nat.div_lt_of_lt_mul
    rwa [← hw]
  rw [hw]
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hn)] at h1
  rwa [Nat.mul_comm]

lemma setDig_mod (n t a v r : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    setDig n t a v % n^r = setDig n (t % n^r) a v := by
  have hlt : setDig n (t % n^r) a v < n^r :=
    setDig_lt n _ a v r hn ha har hv (Nat.mod_lt _ (Nat.pow_pos hn))
  have hd : dig n (t % n^r) a = dig n t a := dig_mod n t r a ha har
  have e : setDig n t a v = setDig n (t % n^r) a v + n^r * (t / n^r) := by
    unfold setDig
    rw [hd]
    have h1 : dig n t a * n^(a-1) ≤ t % n^r := by
      have := t_decomp n (t % n^r) a ha
      rw [hd] at this
      rw [this, Nat.mul_comm]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    have h2 := Nat.mod_add_div t (n^r)
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma Is_eq (n w m a b : ℕ) (prv cur : List ℕ) :
    Is (n^w) (evalRule n w m prv cur (.eq a b)) (fun t => dig n t a = dig n t b) := by
  intro t
  simp only [evalRule]
  rw [testBit_maskOf]
  simp

lemma Is_lt (n w m a b : ℕ) (prv cur : List ℕ) :
    Is (n^w) (evalRule n w m prv cur (.lt a b)) (fun t => dig n t a < dig n t b) := by
  intro t
  simp only [evalRule]
  rw [testBit_maskOf]
  simp

lemma Is_ex (n w m a i : ℕ) (prv cur : List ℕ) {p : ℕ → Prop} (hn : 1 ≤ n) (ha : 1 ≤ a) (haw : a ≤ w)
    (h : Is (n^w) (getRel cur i) p) :
    Is (n^w) (evalRule n w m prv cur (.ex a i)) (fun t => ∃ v, v < n ∧ p (setDig n t a v)) := by
  intro t
  simp only [evalRule]
  rw [testBit_maskOf]
  apply and_congr_right
  intro ht
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hb⟩
    rw [List.mem_range] at hv
    exact ⟨v, hv, ((h _).1 hb).2⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨v, List.mem_range.2 hv, (h _).2 ⟨setDig_lt n t a v w hn ha haw hv ht, hp⟩⟩

def Lift (n r w R R' : ℕ) : Prop := Is (n^w) R' (fun t => R.testBit (t % n^r) = true)

lemma lift_eval (n r w m d off j : ℕ) (hn : 1 ≤ n) (hrw : r ≤ w) (prv cur prv' cur' : List ℕ)
    (rl : Rule) (hok : ruleOk r d true j rl = true)
    (hcur : ∀ i, 1 ≤ i → i ≤ j → Lift n r w (getRel cur i) (getRel cur' (off+i)))
    (hprv : ∀ i, 1 ≤ i → i ≤ d → Lift n r w (getRel prv i) (getRel prv' (off+i))) :
    Lift n r w (evalRule n r m prv cur rl) (evalRule n w m prv' cur' (shift off rl)) := by
  have hmod : ∀ t, t % n^r < n^r := fun t => Nat.mod_lt _ (Nat.pow_pos hn)
  unfold Lift
  intro t
  cases rl with
  | E a b =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [evalRule, shift]
    rw [testBit_maskOf, testBit_maskOf, dig_mod n t r a hok.1.1 hok.1.2,
      dig_mod n t r b hok.2.1 hok.2.2]
    simp [hmod t]
  | eq a b =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [evalRule, shift]
    rw [testBit_maskOf, testBit_maskOf, dig_mod n t r a hok.1.1 hok.1.2,
      dig_mod n t r b hok.2.1 hok.2.2]
    simp [hmod t]
  | lt a b =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [evalRule, shift]
    rw [testBit_maskOf, testBit_maskOf, dig_mod n t r a hok.1.2.1 hok.1.2.2,
      dig_mod n t r b hok.2.1 hok.2.2]
    simp [hmod t]
  | and i k =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [evalRule, shift]
    rw [Nat.add_comm i, Nat.add_comm k, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true,
      Bool.and_eq_true, hcur i hok.1.1 hok.1.2 t, hcur k hok.2.1 hok.2.2 t]
    tauto
  | or i k =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [evalRule, shift]
    rw [Nat.add_comm i, Nat.add_comm k, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true,
      Bool.or_eq_true, hcur i hok.1.1 hok.1.2 t, hcur k hok.2.1 hok.2.2 t]
    tauto
  | not i =>
    simp only [ruleOk, decide_eq_true_eq] at hok
    simp only [evalRule, shift]
    rw [Nat.add_comm i]
    have h1 := Is_not (hcur i hok.1 hok.2) t
    rw [h1]
    apply and_congr_right
    intro _
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp [hmod t]
  | ex a i =>
    simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨ha, har⟩, hi1, hi2⟩ := hok
    simp only [shift]
    rw [Nat.add_comm i]
    have h1 := Is_ex n w m a (off+i) prv' cur' hn ha (le_trans har hrw) (hcur i hi1 hi2) t
    rw [h1]
    apply and_congr_right
    intro _
    simp only [evalRule]
    rw [testBit_maskOf, List.any_eq_true]
    simp only [hmod t, true_and, List.mem_range]
    apply exists_congr
    intro v
    apply and_congr_right
    intro hv
    rw [setDig_mod n t a v r hn ha har hv]
  | prev i =>
    simp only [ruleOk, decide_eq_true_eq] at hok
    simp only [evalRule, shift]
    rw [Nat.add_comm i]
    exact hprv i hok.1 hok.2 t

lemma sim (n r w m off : ℕ) (hn : 1 ≤ n) (hrw : r ≤ w) (X : List Rule)
    (hX : wfAux r X.length true 0 X = true) (s : ℕ → List ℕ)
    (h0 : ∀ i, getRel (s 0) i = 0)
    (hs : ∀ k, Sat n w m (s k) (s (k+1)) off (X.map (shift off))) :
    ∀ k i, 1 ≤ i → i ≤ X.length → Lift n r w (getRel (st n r m X k) i) (getRel (s k) (off+i)) := by
  intro k
  induction k with
  | zero =>
    intro i _ _
    rw [st_zero, h0]
    intro t; simp
  | succ k ih =>
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ihi =>
      intro hi1 hi2
      obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
      have hj : j < X.length := by omega
      have hget : X[j]? = some X[j] := List.getElem?_eq_getElem hj
      have e1 := st_sat n r m X _ hX k j X[j] hget
      rw [Nat.zero_add] at e1
      have e2 := hs k j (shift off X[j]) (by rw [List.getElem?_map, hget]; rfl)
      rw [e1, show off + (j+1) = off + j + 1 by omega, e2]
      have hok := wfAux_get r X.length true X 0 hX j X[j] hget
      rw [Nat.zero_add] at hok
      exact lift_eval n r w m X.length off j hn hrw _ _ _ _ _ hok
        (fun i a b => ihi i (by omega) a (by omega)) ih

def digitBlock (o a b : ℕ) : List Rule :=
  [.prev (o+15), .eq a b, .and (o+2) (o+1), .ex a (o+3), .not (o+4), .lt b a, .and (o+6) (o+5),
   .ex b (o+7), .not (o+8), .ex a (o+8), .and o (o+10), .and (o+11) (o+9), .not o,
   .and (o+13) (o+1), .or (o+12) (o+14), .not (o+10), .and o (o+16)]

def digits (base : ℕ) : ℕ → List Rule
  | 0 => []
  | a+1 => digits base a ++ digitBlock (base + 17*a) (a+1) (if a = 0 then 2 else 1)

lemma digits_length (base r : ℕ) : (digits base r).length = 17 * r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [digits, ih, digitBlock]; omega

lemma digits_wf (base w d : ℕ) (hb : 1 ≤ base) (hw : 2 ≤ w) : ∀ r, r ≤ w → base + 17 * r ≤ d →
    wfAux w d true base (digits base r) = true := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro hr hd
    rw [digits, wfAux_append, ih (by omega) (by omega), digits_length, Bool.true_and]
    have hbb : 1 ≤ (if r = 0 then 2 else 1) ∧ (if r = 0 then 2 else 1) ≤ w := by
      split <;> omega
    generalize (if r = 0 then 2 else 1) = b at hbb ⊢
    simp only [digitBlock, wfAux_cons, wfAux_nil, ruleOk, Bool.and_eq_true, decide_eq_true_eq,
      Bool.true_and, and_true]
    omega

lemma digit_step (n w m a b o k : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (haw : a ≤ w) (hb : 1 ≤ b)
    (hbw : b ≤ w) (hab : a ≠ b) (prv l : List ℕ)
    (h : Sat n w m prv l o (digitBlock o a b))
    (hP : Is (n^w) (getRel prv (o+15)) (fun t => dig n t a < dig n k a))
    (hc : Is (n^w) (getRel l o) (fun _ => n^(a-1) ∣ k+1)) :
    Is (n^w) (getRel l (o+15)) (fun t => dig n t a < dig n (k+1) a) ∧
    Is (n^w) (getRel l (o+17)) (fun _ => n^a ∣ k+1) := by
  unfold digitBlock at h
  obtain ⟨e1, h⟩ := Sat_cons h
  obtain ⟨e2, h⟩ := Sat_cons h
  obtain ⟨e3, h⟩ := Sat_cons h
  obtain ⟨e4, h⟩ := Sat_cons h
  obtain ⟨e5, h⟩ := Sat_cons h
  obtain ⟨e6, h⟩ := Sat_cons h
  obtain ⟨e7, h⟩ := Sat_cons h
  obtain ⟨e8, h⟩ := Sat_cons h
  obtain ⟨e9, h⟩ := Sat_cons h
  obtain ⟨e10, h⟩ := Sat_cons h
  obtain ⟨e11, h⟩ := Sat_cons h
  obtain ⟨e12, h⟩ := Sat_cons h
  obtain ⟨e13, h⟩ := Sat_cons h
  obtain ⟨e14, h⟩ := Sat_cons h
  obtain ⟨e15, h⟩ := Sat_cons h
  obtain ⟨e16, h⟩ := Sat_cons h
  obtain ⟨e17, _⟩ := Sat_cons h
  simp only [Nat.add_assoc, Nat.reduceAdd] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  set d := dig n k a with hd
  have hdn : d < n := Nat.mod_lt _ (by omega)
  have hdig : ∀ t c, dig n t c < n := fun t c => Nat.mod_lt _ (by omega)
  have h1 : Is (n^w) (getRel l (o+1)) (fun t => dig n t a < d) := by
    rw [e1]; exact hP
  have h2 : Is (n^w) (getRel l (o+2)) (fun t => dig n t a = dig n t b) := by
    rw [e2]; exact Is_eq _ _ _ _ _ _ _
  have h3 : Is (n^w) (getRel l (o+3)) (fun t => dig n t a = dig n t b ∧ dig n t a < d) := by
    rw [e3]; exact Is_and h2 h1
  have h4 : Is (n^w) (getRel l (o+4)) (fun t => dig n t b < d) := by
    rw [e4]
    refine Is_congr (Is_ex n w m a _ prv l hn ha haw h3) (fun t _ => ?_)
    constructor
    · rintro ⟨v, hv, h5, h6⟩
      rw [dig_setDig_same n t a v hn ha hv] at h5 h6
      rw [dig_setDig_ne n t a b v hn ha hb hab hv] at h5
      omega
    · intro h
      refine ⟨dig n t b, hdig _ _, ?_⟩
      rw [dig_setDig_same n t a _ hn ha (hdig _ _),
        dig_setDig_ne n t a b _ hn ha hb hab (hdig _ _)]
      exact ⟨rfl, h⟩
  have h5 : Is (n^w) (getRel l (o+5)) (fun t => ¬ dig n t b < d) := by
    rw [e5]; exact Is_not h4
  have h6 : Is (n^w) (getRel l (o+6)) (fun t => dig n t b < dig n t a) := by
    rw [e6]; exact Is_lt _ _ _ _ _ _ _
  have h7 : Is (n^w) (getRel l (o+7)) (fun t => dig n t b < dig n t a ∧ ¬ dig n t b < d) := by
    rw [e7]; exact Is_and h6 h5
  have h8 : Is (n^w) (getRel l (o+8)) (fun t => d < dig n t a) := by
    rw [e8]
    refine Is_congr (Is_ex n w m b _ prv l hn hb hbw h7) (fun t _ => ?_)
    constructor
    · rintro ⟨v, hv, h5, h6⟩
      rw [dig_setDig_same n t b v hn hb hv] at h5 h6
      rw [dig_setDig_ne n t b a v hn hb ha hab.symm hv] at h5
      omega
    · intro h
      refine ⟨d, hdn, ?_⟩
      rw [dig_setDig_same n t b _ hn hb hdn, dig_setDig_ne n t b a _ hn hb ha hab.symm hdn]
      exact ⟨h, lt_irrefl _⟩
  have h9 : Is (n^w) (getRel l (o+9)) (fun t => ¬ d < dig n t a) := by
    rw [e9]; exact Is_not h8
  have h10 : Is (n^w) (getRel l (o+10)) (fun _ => d + 1 < n) := by
    rw [e10]
    refine Is_congr (Is_ex n w m a _ prv l hn ha haw h8) (fun t _ => ?_)
    constructor
    · rintro ⟨v, hv, h5⟩
      rw [dig_setDig_same n t a v hn ha hv] at h5
      omega
    · intro h
      refine ⟨d+1, h, ?_⟩
      rw [dig_setDig_same n t a _ hn ha h]
      omega
  have h11 : Is (n^w) (getRel l (o+11)) (fun _ => n^(a-1) ∣ k+1 ∧ d+1 < n) := by
    rw [e11]; exact Is_and hc h10
  have h12 : Is (n^w) (getRel l (o+12)) (fun t => (n^(a-1) ∣ k+1 ∧ d+1 < n) ∧ ¬ d < dig n t a) := by
    rw [e12]; exact Is_and h11 h9
  have h13 : Is (n^w) (getRel l (o+13)) (fun _ => ¬ n^(a-1) ∣ k+1) := by
    rw [e13]; exact Is_not hc
  have h14 : Is (n^w) (getRel l (o+14)) (fun t => ¬ n^(a-1) ∣ k+1 ∧ dig n t a < d) := by
    rw [e14]; exact Is_and h13 h1
  have h15 : Is (n^w) (getRel l (o+15)) (fun t =>
      ((n^(a-1) ∣ k+1 ∧ d+1 < n) ∧ ¬ d < dig n t a) ∨ (¬ n^(a-1) ∣ k+1 ∧ dig n t a < d)) := by
    rw [e15]; exact Is_or h12 h14
  have h16 : Is (n^w) (getRel l (o+16)) (fun _ => ¬ d+1 < n) := by
    rw [e16]; exact Is_not h10
  have h17 : Is (n^w) (getRel l (o+17)) (fun _ => n^(a-1) ∣ k+1 ∧ ¬ d+1 < n) := by
    rw [e17]; exact Is_and hc h16
  have hnext : dig n (k+1) a = if n^(a-1) ∣ k+1 then (if d+1 < n then d+1 else 0) else d := by
    have : dig n (k+1) a = (k / n^(a-1) + if n^(a-1) ∣ k+1 then 1 else 0) % n := by
      unfold dig; rw [Nat.succ_div]
    rw [this]
    have hd' : d = (k / n^(a-1)) % n := hd
    by_cases hq : n^(a-1) ∣ k+1
    · rw [if_pos hq, if_pos hq, Nat.add_mod, ← hd']
      by_cases h : d+1 < n
      · rw [if_pos h, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt h]
      · rw [if_neg h]
        have : d + 1 = n := by omega
        by_cases hn1 : n = 1
        · subst hn1; simp [Nat.mod_one]
        · rw [Nat.mod_eq_of_lt (by omega : 1 < n), this, Nat.mod_self]
    · rw [if_neg hq, if_neg hq, Nat.add_zero, ← hd']
  have hcarry : n^a ∣ k+1 ↔ n^(a-1) ∣ k+1 ∧ ¬ d+1 < n := by
    have hp : n^a = n^(a-1) * n := by
      rw [← pow_succ]; congr 1; omega
    have hq0 : 0 < n^(a-1) := Nat.pow_pos hn
    have key : n^(a-1) ∣ k+1 → (n^a ∣ k+1 ↔ ¬ d+1 < n) := by
      intro hq
      have h1 : (k+1) / n^(a-1) = k / n^(a-1) + 1 := by
        rw [Nat.succ_div, if_pos hq]
      have h2 : n^a ∣ k+1 ↔ n ∣ (k+1) / n^(a-1) := by
        rw [hp]; exact (Nat.dvd_div_iff_mul_dvd hq).symm
      rw [h2, h1, Nat.dvd_iff_mod_eq_zero]
      have : dig n (k+1) a = (k / n^(a-1) + 1) % n := by
        unfold dig; rw [h1]
      rw [← this, hnext, if_pos hq]
      split <;> omega
    constructor
    · intro h
      have hq : n^(a-1) ∣ k+1 := dvd_trans (pow_dvd_pow n (by omega)) h
      exact ⟨hq, (key hq).1 h⟩
    · rintro ⟨hq, h⟩
      exact (key hq).2 h
  refine ⟨Is_congr h15 (fun t _ => ?_), Is_congr h17 (fun _ _ => hcarry.symm)⟩
  rw [hnext]
  by_cases hq : n^(a-1) ∣ k+1
  · by_cases h : d+1 < n
    · simp only [hq, h, if_true, true_and, not_true, false_and, or_false]
      omega
    · simp [hq, h]
  · simp [hq]

lemma digits_sem (n w m base k : ℕ) (hn : 1 ≤ n) (hw : 2 ≤ w) (prv l : List ℕ)
    (hc : Is (n^w) (getRel l base) (fun _ => True)) : ∀ r, r ≤ w →
    Sat n w m prv l base (digits base r) →
    (∀ a, a < r → Is (n^w) (getRel prv (base + 17*a + 15)) (fun t => dig n t (a+1) < dig n k (a+1))) →
    (∀ a, a < r → Is (n^w) (getRel l (base + 17*a + 15)) (fun t => dig n t (a+1) < dig n (k+1) (a+1))) ∧
    Is (n^w) (getRel l (base + 17*r)) (fun _ => n^r ∣ k+1) := by
  intro r
  induction r with
  | zero =>
    intro _ _ _
    refine ⟨fun a h => by omega, ?_⟩
    simpa using hc
  | succ r ih =>
    intro hr hs hP
    rw [digits] at hs
    obtain ⟨hs1, hs2⟩ := Sat_append hs
    rw [digits_length] at hs2
    obtain ⟨h1, h2⟩ := ih (by omega) hs1 (fun a ha => hP a (by omega))
    have hbb : 1 ≤ (if r = 0 then 2 else 1) ∧ (if r = 0 then 2 else 1) ≤ w ∧
        r+1 ≠ (if r = 0 then 2 else 1) := by
      split <;> omega
    have := digit_step n w m (r+1) _ (base + 17*r) k hn (by omega) hr hbb.1 hbb.2.1 hbb.2.2 prv l hs2
      (hP r (by omega)) (by simpa using h2)
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | h
      · exact h1 a h
      · subst h; exact this.1
    · rw [show base + 17 * (r+1) = base + 17*r + 17 by omega]
      exact this.2

def stages (W : ℕ) : ℕ → List Rule
  | 0 => []
  | 1 => [.prev (W+2), .or (W+1) W]
  | j+2 => stages W (j+1) ++
      [.prev (W+4*j+2), .prev (W+4*j+6), .and (W+4*j+3) W, .or (W+4*j+4) (W+4*j+5)]

lemma stages_length (W : ℕ) : ∀ j, (stages W (j+1)).length = 4*j+2 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp [stages, ih]; omega

lemma stages_wf (W w d : ℕ) (hW : 1 ≤ W) : ∀ j, W + 4*j+2 ≤ d →
    wfAux w d true W (stages W (j+1)) = true := by
  intro j
  induction j with
  | zero =>
    intro h
    simp only [stages, wfAux_cons, wfAux_nil, ruleOk, Bool.and_eq_true, decide_eq_true_eq,
      and_true]
    omega
  | succ j ih =>
    intro h
    rw [stages, wfAux_append, ih (by omega), stages_length, Bool.true_and]
    simp only [wfAux_cons, wfAux_nil, ruleOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
    omega

lemma stages_sem (n r w m W k : ℕ) (hn : 1 ≤ n) (prv l : List ℕ)
    (hW : Is (n^w) (getRel l W) (fun _ => n^r ∣ k+1)) : ∀ N,
    Sat n w m prv l W (stages W (N+1)) →
    (∀ j, j < N+1 → Is (n^w) (getRel prv (W+4*j+2)) (fun _ => (j+1) * n^r ≤ k)) →
    (∀ j, j < N+1 → Is (n^w) (getRel l (W+4*j+2)) (fun _ => (j+1) * n^r ≤ k+1)) := by
  have hq : 0 < n^r := Nat.pow_pos hn
  intro N
  induction N with
  | zero =>
    intro hs hP j hj
    obtain rfl : j = 0 := by omega
    unfold stages at hs
    obtain ⟨e1, hs⟩ := Sat_cons hs
    obtain ⟨e2, _⟩ := Sat_cons hs
    have h1 : Is (n^w) (getRel l (W+1)) (fun _ => (0+1) * n^r ≤ k) := by
      rw [e1]; exact hP 0 (by omega)
    rw [show W + 4*0 + 2 = W+1+1 by omega, e2]
    refine Is_congr (Is_or h1 hW) (fun _ _ => ?_)
    simp only [Nat.zero_add, Nat.one_mul]
    constructor
    · rintro (h | h)
      · omega
      · exact Nat.le_of_dvd (by omega) h
    · intro h
      rcases Nat.lt_or_ge k (n^r) with h' | h'
      · right
        have : k+1 = n^r := by omega
        rw [this]
      · exact Or.inl h'
  | succ N ih =>
    intro hs hP j hj
    rw [stages] at hs
    obtain ⟨hs1, hs2⟩ := Sat_append hs
    rw [stages_length] at hs2
    have h1 := ih hs1 (fun j hj => hP j (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact h1 j h
    · subst h
      obtain ⟨e1, hs2⟩ := Sat_cons hs2
      obtain ⟨e2, hs2⟩ := Sat_cons hs2
      obtain ⟨e3, hs2⟩ := Sat_cons hs2
      obtain ⟨e4, _⟩ := Sat_cons hs2
      have a1 : Is (n^w) (getRel l (W+(4*N+2)+1)) (fun _ => (N+1) * n^r ≤ k) := by
        rw [e1]; exact hP N (by omega)
      have a2 : Is (n^w) (getRel l (W+(4*N+2)+1+1)) (fun _ => (N+1+1) * n^r ≤ k) := by
        rw [e2]
        have := hP (N+1) (by omega)
        rwa [show W + 4*(N+1) + 2 = W+4*N+6 by omega] at this
      have a3 : Is (n^w) (getRel l (W+(4*N+2)+1+1+1)) (fun _ => (N+1) * n^r ≤ k ∧ n^r ∣ k+1) := by
        rw [e3]
        refine Is_and ?_ hW
        rwa [show W+4*N+3 = W+(4*N+2)+1 by omega]
      rw [show W + 4*(N+1) + 2 = W+(4*N+2)+1+1+1+1 by omega, e4]
      have b2 : Is (n^w) (getRel l (W+4*N+4)) (fun _ => (N+1+1) * n^r ≤ k) := by
        rwa [show W+4*N+4 = W+(4*N+2)+1+1 by omega]
      have b3 : Is (n^w) (getRel l (W+4*N+5)) (fun _ => (N+1) * n^r ≤ k ∧ n^r ∣ k+1) := by
        rwa [show W+4*N+5 = W+(4*N+2)+1+1+1 by omega]
      refine Is_congr (Is_or b2 b3) (fun _ _ => ?_)
      have hsucc : (N+1+1) * n^r = (N+1) * n^r + n^r := by ring
      constructor
      · rintro (h | ⟨h, ⟨c, hc⟩⟩)
        · omega
        · have : N+1 < c := by
            by_contra hcon
            have : n^r * c ≤ (N+1) * n^r := by
              rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
            omega
          rw [hc, Nat.mul_comm (n^r)]
          exact Nat.mul_le_mul_right _ (by omega)
      · intro h
        rcases Nat.lt_or_ge k ((N+1+1) * n^r) with h' | h'
        · right
          have e : k+1 = (N+1+1) * n^r := by omega
          exact ⟨by omega, e ▸ Nat.dvd_mul_left _ _⟩
        · exact Or.inl h'

def latch (r o e s : ℕ) : List Rule :=
  [.not e] ++ (List.range r).map (fun i => .ex (i+1) (o+1+i)) ++
  [.not (o+r+1), .prev s, .not (o+r+3), .and s (o+r+4), .and (o+r+5) (o+r+2), .prev (o+r+8),
   .or (o+r+7) (o+r+6)]

lemma latch_length (r o e s : ℕ) : (latch r o e s).length = r + 8 := by
  simp [latch]

lemma exs_wf (w d o : ℕ) : ∀ r, r ≤ w →
    wfAux w d true (o+1) ((List.range r).map (fun i => Rule.ex (i+1) (o+1+i))) = true := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    rw [List.range_succ, List.map_append, wfAux_append, ih (by omega), Bool.true_and]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, wfAux_cons,
      wfAux_nil, ruleOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
    omega

lemma latch_wf (r w d o e s : ℕ) (hrw : r ≤ w) (he : 1 ≤ e) (heo : e ≤ o) (hs : 1 ≤ s) (hso : s ≤ o)
    (hd : o + r + 8 ≤ d) : wfAux w d true o (latch r o e s) = true := by
  unfold latch
  rw [wfAux_append, wfAux_append]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range, Nat.zero_add, exs_wf w d o r hrw, Bool.and_true]
  simp only [wfAux_cons, wfAux_nil, ruleOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  omega

lemma exs_sem (n r w m o : ℕ) (hn : 1 ≤ n) (hrw : r ≤ w) (prv l : List ℕ) (R : ℕ)
    (h0 : Is (n^w) (getRel l (o+1)) (fun t => ¬ R.testBit (t % n^r) = true))
    (hs : Sat n w m prv l (o+1) ((List.range r).map (fun i => Rule.ex (i+1) (o+1+i)))) :
    ∀ i, i ≤ r → Is (n^w) (getRel l (o+1+i))
      (fun t => ∃ u, u < n^r ∧ u / n^i = (t % n^r) / n^i ∧ ¬ R.testBit u = true) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine Is_congr h0 (fun t _ => ?_)
    simp only [pow_zero, Nat.div_one]
    constructor
    · intro h
      exact ⟨_, Nat.mod_lt _ (Nat.pow_pos hn), rfl, h⟩
    · rintro ⟨u, _, rfl, h⟩
      exact h
  | succ i ih =>
    intro hi
    have e := hs i (.ex (i+1) (o+1+i)) (by
      rw [List.getElem?_map, List.getElem?_range (by omega : i < r)]; rfl)
    rw [show o+1+(i+1) = o+1+i+1 by omega, e]
    refine Is_congr (Is_ex n w m (i+1) _ prv l hn (by omega) (by omega) (ih (by omega)))
      (fun t _ => ?_)
    have key : ∀ v, v < n → setDig n t (i+1) v % n^r / n^i = v + n * ((t % n^r) / n^(i+1)) := by
      intro v hv
      rw [setDig_mod n t (i+1) v r hn (by omega) hi hv]
      have := setDig_div n (t % n^r) (i+1) v hn (by omega)
      simpa using this
    have hdd : ∀ u : ℕ, u / n^(i+1) = u / n^i / n := by
      intro u; rw [pow_succ, Nat.div_div_eq_div_mul]
    constructor
    · rintro ⟨v, hv, u, hu, h1, h2⟩
      refine ⟨u, hu, ?_, h2⟩
      rw [hdd u, h1, key v hv, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hv,
        Nat.zero_add]
    · rintro ⟨u, hu, h1, h2⟩
      have hv : u / n^i % n < n := Nat.mod_lt _ (by omega)
      refine ⟨_, hv, u, hu, ?_, h2⟩
      rw [key _ hv, ← h1, hdd u, Nat.mod_add_div]

lemma full_iff (N R : ℕ) (hb : ∀ t, R.testBit t = true → t < N) :
    (R == 2^N - 1) = true ↔ ∀ u, u < N → R.testBit u = true := by
  rw [beq_iff_eq]
  constructor
  · intro h u hu
    rw [h, Nat.testBit_two_pow_sub_one]
    simpa using hu
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨hb i, h i⟩

lemma latch_sem (n r w m o e sg : ℕ) (hn : 1 ≤ n) (hrw : r ≤ w) (X : List Rule)
    (hX : wfAux r X.length true 0 X = true) (hX1 : 1 ≤ X.length)
    (s : ℕ → List ℕ) (h0 : ∀ i, getRel (s 0) i = 0)
    (hs : ∀ k, Sat n w m (s k) (s (k+1)) o (latch r o e sg))
    (hL : ∀ k, Lift n r w (getRel (st n r m X k) X.length) (getRel (s k) e))
    (hS : ∀ k, Is (n^w) (getRel (s k) sg) (fun _ => X.length * n^r ≤ k)) :
    ∀ k, Is (n^w) (getRel (s k) (o+r+8))
      (fun _ => X.length * n^r ≤ k ∧ answer n r m X = true) := by
  have hq : 0 < n^r := Nat.pow_pos hn
  have hpos : 0 < X.length * n^r := Nat.mul_pos hX1 hq
  intro k
  induction k with
  | zero =>
    rw [h0]
    exact Is_zero _ _ (fun _ h => by omega)
  | succ k ih =>
    have h := hs k
    unfold latch at h
    obtain ⟨h12, h3⟩ := Sat_append h
    obtain ⟨h1, h2⟩ := Sat_append h12
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, Nat.zero_add] at h2 h3
    obtain ⟨e0, _⟩ := Sat_cons h1
    rw [show o + (1 + r) = o+r+1 by omega] at h3
    obtain ⟨e2, h3⟩ := Sat_cons h3
    obtain ⟨e3, h3⟩ := Sat_cons h3
    obtain ⟨e4, h3⟩ := Sat_cons h3
    obtain ⟨e5, h3⟩ := Sat_cons h3
    obtain ⟨e6, h3⟩ := Sat_cons h3
    obtain ⟨e7, h3⟩ := Sat_cons h3
    obtain ⟨e8, _⟩ := Sat_cons h3
    simp only [Nat.add_assoc, Nat.reduceAdd] at e2 e3 e4 e5 e6 e7 e8
    set R := getRel (st n r m X (k+1)) X.length with hR
    have a0 : Is (n^w) (getRel (s (k+1)) (o+1)) (fun t => ¬ R.testBit (t % n^r) = true) := by
      rw [e0]; exact Is_not (hL (k+1))
    have a1 := exs_sem n r w m o hn hrw (s k) (s (k+1)) R a0 h2 r (le_refl _)
    have a1' : Is (n^w) (getRel (s (k+1)) (o+(r+1))) (fun _ => ∃ u, u < n^r ∧ ¬ R.testBit u = true) := by
      rw [show o+(r+1) = o+1+r by omega]
      refine Is_congr a1 (fun t _ => ?_)
      apply exists_congr
      intro u
      apply and_congr_right
      intro hu
      rw [Nat.div_eq_of_lt hu, Nat.div_eq_of_lt (Nat.mod_lt _ hq)]
      simp
    have a2 : Is (n^w) (getRel (s (k+1)) (o+(r+2))) (fun _ => ¬ ∃ u, u < n^r ∧ ¬ R.testBit u = true) := by
      rw [e2]; exact Is_not a1'
    have a3 : Is (n^w) (getRel (s (k+1)) (o+(r+3))) (fun _ => X.length * n^r ≤ k) := by
      rw [e3]; exact hS k
    have a4 : Is (n^w) (getRel (s (k+1)) (o+(r+4))) (fun _ => ¬ X.length * n^r ≤ k) := by
      rw [e4]; exact Is_not a3
    have a5 : Is (n^w) (getRel (s (k+1)) (o+(r+5)))
        (fun _ => X.length * n^r ≤ k+1 ∧ ¬ X.length * n^r ≤ k) := by
      rw [e5]; exact Is_and (hS (k+1)) a4
    have a6 : Is (n^w) (getRel (s (k+1)) (o+(r+6)))
        (fun _ => (X.length * n^r ≤ k+1 ∧ ¬ X.length * n^r ≤ k) ∧
          ¬ ∃ u, u < n^r ∧ ¬ R.testBit u = true) := by
      rw [e6]; exact Is_and a5 a2
    have a7 : Is (n^w) (getRel (s (k+1)) (o+(r+7)))
        (fun _ => X.length * n^r ≤ k ∧ answer n r m X = true) := by
      rw [e7]; exact ih
    have a8 := Is_or a7 a6
    rw [show o+r+8 = o+(r+8) by omega, e8]
    refine Is_congr a8 (fun _ _ => ?_)
    have hfull : k+1 = X.length * n^r →
        (answer n r m X = true ↔ ¬ ∃ u, u < n^r ∧ ¬ R.testBit u = true) := by
      intro hk
      have hbound : ∀ t, R.testBit t = true → t < n^r := by
        have := sim n r r m 0 hn (le_refl _) X hX (st n r m X) (st_zero n r m X)
          (fun k => by rw [shift_zero]; exact st_sat n r m X _ hX k) (k+1) X.length hX1 (le_refl _)
        rw [Nat.zero_add] at this
        intro t ht
        exact ((this t).1 ht).1
      have : answer n r m X = (R == 2^(n^r) - 1) := by
        rw [hR, hk]; rfl
      rw [this, full_iff _ _ hbound]
      constructor
      · rintro h ⟨u, hu, hn'⟩
        exact hn' (h u hu)
      · intro h u hu
        by_contra hc
        exact h ⟨u, hu, hc⟩
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h1, (hfull (by omega)).2 h3⟩
    · rintro ⟨h1, h2⟩
      by_cases h : X.length * n^r ≤ k
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨⟨h1, h⟩, (hfull (by omega)).1 h2⟩

def core (r N : ℕ) (A B : List Rule) : List Rule :=
  A ++ B.map (shift A.length) ++ [.eq 1 1] ++ digits (A.length + B.length + 1) r ++
    stages (A.length + B.length + 1 + 17 * r) (N+1)

lemma core_length (r N : ℕ) (A B : List Rule) :
    (core r N A B).length = A.length + B.length + 1 + 17 * r + (4*N+2) := by
  simp only [core, List.length_append, List.length_map, List.length_cons, List.length_nil,
    digits_length, stages_length]

lemma core_wf (r w N d : ℕ) (A B : List Rule) (hrw : r ≤ w) (hw : 2 ≤ w)
    (hA : wfAux r A.length true 0 A = true) (hB : wfAux r B.length true 0 B = true)
    (hd : (core r N A B).length ≤ d) : wfAux w d true 0 (core r N A B) = true := by
  rw [core_length] at hd
  unfold core
  simp only [wfAux_append, Bool.and_eq_true, List.length_append, List.length_map, List.length_cons,
    List.length_nil, digits_length, Nat.zero_add]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have := wfAux_shift r w A.length d 0 true hrw (by omega) A 0 hA
    rwa [shift_zero] at this
  · have := wfAux_shift r w B.length d A.length true hrw (by omega) B 0 hB
    rwa [Nat.zero_add] at this
  · simp only [wfAux_cons, wfAux_nil, ruleOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
    omega
  · exact digits_wf _ w d (by omega) hw r hrw (by omega)
  · exact stages_wf _ w d (by omega) N (by omega)

lemma core_sem (n r w m N : ℕ) (A B : List Rule) (hn : 1 ≤ n) (hrw : r ≤ w) (hw : 2 ≤ w)
    (hA : wfAux r A.length true 0 A = true) (hB : wfAux r B.length true 0 B = true)
    (s : ℕ → List ℕ) (h0 : ∀ i, getRel (s 0) i = 0)
    (hs : ∀ k, Sat n w m (s k) (s (k+1)) 0 (core r N A B)) :
    (∀ k i, 1 ≤ i → i ≤ A.length → Lift n r w (getRel (st n r m A k) i) (getRel (s k) i)) ∧
    (∀ k i, 1 ≤ i → i ≤ B.length → Lift n r w (getRel (st n r m B k) i) (getRel (s k) (A.length + i))) ∧
    (∀ k j, 1 ≤ j → j ≤ N+1 → Is (n^w)
      (getRel (s k) (A.length + B.length + 1 + 17 * r + 4*j - 2)) (fun _ => j * n^r ≤ k)) := by
  have split : ∀ k, Sat n w m (s k) (s (k+1)) 0 (A.map (shift 0)) ∧
      Sat n w m (s k) (s (k+1)) A.length (B.map (shift A.length)) ∧
      Sat n w m (s k) (s (k+1)) (A.length + B.length) [.eq 1 1] ∧
      Sat n w m (s k) (s (k+1)) (A.length + B.length + 1) (digits (A.length + B.length + 1) r) ∧
      Sat n w m (s k) (s (k+1)) (A.length + B.length + 1 + 17 * r)
        (stages (A.length + B.length + 1 + 17 * r) (N+1)) := by
    intro k
    have h := hs k
    unfold core at h
    obtain ⟨h, h5⟩ := Sat_append h
    obtain ⟨h, h4⟩ := Sat_append h
    obtain ⟨h, h3⟩ := Sat_append h
    obtain ⟨h1, h2⟩ := Sat_append h
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
      digits_length, Nat.zero_add] at h2 h3 h4 h5
    rw [shift_zero]
    exact ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k i h1 h2
    have := sim n r w m 0 hn hrw A hA s h0 (fun k => (split k).1) k i h1 h2
    rwa [Nat.zero_add] at this
  · exact sim n r w m A.length hn hrw B hB s h0 (fun k => (split k).2.1)
  · set base := A.length + B.length + 1 with hbase
    have hcarry : ∀ k, Is (n^w) (getRel (s (k+1)) base) (fun _ => True) := by
      intro k
      obtain ⟨e, _⟩ := Sat_cons (split k).2.2.1
      rw [hbase, e]
      exact Is_congr (Is_eq _ _ _ _ _ _ _) (fun _ _ => by simp)
    have hcount : ∀ k a, a < r → Is (n^w) (getRel (s k) (base + 17*a + 15))
        (fun t => dig n t (a+1) < dig n k (a+1)) := by
      intro k
      induction k with
      | zero =>
        intro a _
        rw [h0]
        exact Is_zero _ _ (fun t => by simp [dig])
      | succ k ih =>
        exact (digits_sem n w m base k hn hw _ _ (hcarry k) r hrw (split k).2.2.2.1 ih).1
    have hwrap : ∀ k, Is (n^w) (getRel (s (k+1)) (base + 17*r)) (fun _ => n^r ∣ k+1) := fun k =>
      (digits_sem n w m base k hn hw _ _ (hcarry k) r hrw (split k).2.2.2.1 (hcount k)).2
    have hst : ∀ k j, j < N+1 → Is (n^w) (getRel (s k) (base + 17*r + 4*j + 2))
        (fun _ => (j+1) * n^r ≤ k) := by
      intro k
      induction k with
      | zero =>
        intro j _
        rw [h0]
        refine Is_zero _ _ (fun _ h => ?_)
        have : 0 < (j+1) * n^r := Nat.mul_pos (by omega) (Nat.pow_pos hn)
        omega
      | succ k ih =>
        exact stages_sem n r w m _ k hn _ _ (hwrap k) N (split k).2.2.2.2 ih
    intro k j h1 h2
    obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
    have := hst k j' (by omega)
    rwa [show base + 17 * r + 4 * (j'+1) - 2 = base + 17*r + 4*j' + 2 by omega]

lemma readout (N R : ℕ) (b : Bool) (hN : 0 < N) (h : Is N R (fun _ => b = true)) :
    (R == 2^N - 1) = b := by
  have hb : ∀ t, R.testBit t = true → t < N := fun t ht => ((h t).1 ht).1
  rw [Bool.eq_iff_iff, full_iff N R hb]
  constructor
  · intro g
    exact ((h 0).1 (g 0 hN)).2
  · intro g u hu
    exact (h u).2 ⟨hu, g⟩

lemma finish (n w m : ℕ) (C : List Rule) (b : Bool) (hn : 1 ≤ n) (hC : 1 ≤ C.length)
    (T : ℕ) (hT : T ≤ C.length * n^w)
    (h : ∀ k, T ≤ k+1 → Is (n^w) (getRel (st n w m C (k+1)) C.length) (fun _ => b = true)) :
    (∀ k : ℕ, C.length * n ^ w ≤ k →
      (getRel (iter n w m C k (C.map fun _ => 0)) C.length == 2 ^ (n ^ w) - 1) = answer n w m C) ∧
    answer n w m C = b := by
  have hq : 0 < n^w := Nat.pow_pos hn
  have hpos : 0 < C.length * n^w := Nat.mul_pos hC hq
  have key : ∀ k, C.length * n^w ≤ k →
      (getRel (st n w m C k) C.length == 2 ^ (n ^ w) - 1) = b := by
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    exact readout _ _ _ hq (h k' (by omega))
  have ha : answer n w m C = b := key _ (le_refl _)
  exact ⟨fun k hk => (key k hk).trans ha.symm, ha⟩

lemma wf_of (r : ℕ) (o : Bool) (A : List Rule) (h : WellFormed r o A = true) :
    wfAux r A.length true 0 A = true ∧ 1 ≤ A.length := by
  unfold WellFormed at h
  rw [Bool.and_eq_true] at h
  constructor
  · have := wfAux_shift r r A.length A.length 0 o (le_refl _) (by omega) A 0 h.2
    rwa [shift_zero] at this
  · cases A with
    | nil => simp at h
    | cons x A => simp

def two (r : ℕ) (A B : List Rule) (op : ℕ → ℕ → Rule) : List Rule :=
  let N := max A.length B.length - 1
  let L := (core r N A B).length
  let W := A.length + B.length + 1 + 17 * r
  core r N A B ++ latch r L A.length (W + 4 * A.length - 2) ++
    latch r (L + r + 8) (A.length + B.length) (W + 4 * B.length - 2) ++
    [op (L + r + 8) (L + r + 8 + r + 8)]

lemma two_spec (r : ℕ) (A B : List Rule) (op : ℕ → ℕ → Rule) (f : Bool → Bool → Bool)
    (g : ℕ → ℕ → ℕ) (P : Prop → Prop → Prop)
    (hA : wfAux r A.length true 0 A = true) (hA1 : 1 ≤ A.length)
    (hB : wfAux r B.length true 0 B = true) (hB1 : 1 ≤ B.length)
    (hop : ∀ d i k j, 1 ≤ i → i ≤ j → 1 ≤ k → k ≤ j → ruleOk (max r 2) d true j (op i k) = true)
    (hev : ∀ n w m prv cur i k, evalRule n w m prv cur (op i k) = g (getRel cur i) (getRel cur k))
    (hg : ∀ N X Y p q, Is N X p → Is N Y q → Is N (g X Y) (fun t => P (p t) (q t)))
    (hP : ∀ a b : Bool, P (a = true) (b = true) ↔ f a b = true) :
    ∃ C : List Rule, WellFormed (max r 2) true C = true ∧
      C.length ≤ 9 * (A.length + B.length) + 37 * r + 21 ∧
      ∀ n m : ℕ, 1 ≤ n → (∀ k : ℕ, C.length * n ^ (max r 2) ≤ k →
        (getRel (iter n (max r 2) m C k (C.map fun _ => 0)) C.length == 2 ^ (n ^ (max r 2)) - 1)
          = answer n (max r 2) m C) ∧
        answer n (max r 2) m C = f (answer n r m A) (answer n r m B) := by
  have hrw : r ≤ max r 2 := le_max_left _ _
  have hw : 2 ≤ max r 2 := le_max_right _ _
  set w := max r 2 with hwdef
  set N := max A.length B.length - 1 with hN
  set L := (core r N A B).length with hL
  set W := A.length + B.length + 1 + 17 * r with hW
  have hLv : L = W + (4*N+2) := core_length r N A B
  have hNA : A.length ≤ N+1 := by omega
  have hNB : B.length ≤ N+1 := by omega
  set C := two r A B op with hCdef
  have hC : C = core r N A B ++ latch r L A.length (W + 4 * A.length - 2) ++
    latch r (L + r + 8) (A.length + B.length) (W + 4 * B.length - 2) ++
    [op (L + r + 8) (L + r + 8 + r + 8)] := rfl
  have hlen : C.length = L + r + 8 + r + 8 + 1 := by
    rw [hC]
    simp only [List.length_append, latch_length, List.length_cons, List.length_nil, ← hL]
    omega
  have hwf : wfAux w C.length true 0 C = true := by
    generalize hd : C.length = d
    rw [hC]
    simp only [wfAux_append, Bool.and_eq_true, List.length_append, latch_length, Nat.zero_add, ← hL]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact core_wf r w N d A B hrw hw hA hB (by omega)
    · exact latch_wf r w d L _ _ hrw hA1 (by omega) (by omega) (by omega) (by omega)
    · rw [show L + (r+8) = L+r+8 by omega]
      exact latch_wf r w d (L+r+8) _ _ hrw (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [wfAux_cons, wfAux_nil, Bool.and_true]
      exact hop _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine ⟨C, ?_, ?_, ?_⟩
  · unfold WellFormed
    rw [Bool.and_eq_true]
    refine ⟨?_, hwf⟩
    have : C ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    simpa using this
  · omega
  · intro n m hn
    have hsat := st_sat n w m C _ hwf
    have split : ∀ k, Sat n w m (st n w m C k) (st n w m C (k+1)) 0 (core r N A B) ∧
        Sat n w m (st n w m C k) (st n w m C (k+1)) L (latch r L A.length (W + 4 * A.length - 2)) ∧
        Sat n w m (st n w m C k) (st n w m C (k+1)) (L+r+8)
          (latch r (L + r + 8) (A.length + B.length) (W + 4 * B.length - 2)) ∧
        Sat n w m (st n w m C k) (st n w m C (k+1)) (L+r+8+r+8)
          [op (L + r + 8) (L + r + 8 + r + 8)] := by
      intro k
      have h : Sat n w m (st n w m C k) (st n w m C (k+1)) 0
          (core r N A B ++ latch r L A.length (W + 4 * A.length - 2) ++
            latch r (L + r + 8) (A.length + B.length) (W + 4 * B.length - 2) ++
            [op (L + r + 8) (L + r + 8 + r + 8)]) := by
        rw [← hC]; exact hsat k
      obtain ⟨h, h4⟩ := Sat_append h
      obtain ⟨h, h3⟩ := Sat_append h
      obtain ⟨h1, h2⟩ := Sat_append h
      simp only [List.length_append, latch_length, Nat.zero_add, ← hL] at h2 h3 h4
      rw [show L + (r+8) = L+r+8 by omega] at h3
      rw [show L + (r+8) + (r+8) = L+r+8+r+8 by omega] at h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨cA, cB, cS⟩ := core_sem n r w m N A B hn hrw hw hA hB (st n w m C) (st_zero n w m C)
      (fun k => (split k).1)
    have lA := latch_sem n r w m L A.length (W + 4 * A.length - 2) hn hrw A hA hA1 (st n w m C)
      (st_zero n w m C) (fun k => (split k).2.1) (fun k => cA k _ hA1 (le_refl _))
      (fun k => cS k _ hA1 hNA)
    have lB := latch_sem n r w m (L+r+8) (A.length + B.length) (W + 4 * B.length - 2) hn hrw B hB hB1
      (st n w m C) (st_zero n w m C) (fun k => (split k).2.2.1) (fun k => cB k _ hB1 (le_refl _))
      (fun k => cS k _ hB1 hNB)
    have hpow : n^r ≤ n^w := Nat.pow_le_pow_right hn hrw
    have hTA : A.length * n^r ≤ C.length * n^w := Nat.mul_le_mul (by omega) hpow
    have hTB : B.length * n^r ≤ C.length * n^w := Nat.mul_le_mul (by omega) hpow
    refine finish n w m C _ hn (by omega) (max (A.length * n^r) (B.length * n^r))
      (max_le hTA hTB) (fun k hk => ?_)
    obtain ⟨e, _⟩ := Sat_cons (split k).2.2.2
    rw [hlen, show L + r + 8 + r + 8 + 1 = (L+r+8+r+8)+1 by omega, e, hev]
    refine Is_congr (hg _ _ _ _ _ (lA (k+1)) (lB (k+1))) (fun _ _ => ?_)
    have a : A.length * n^r ≤ k+1 := le_trans (le_max_left _ _) hk
    have b : B.length * n^r ≤ k+1 := le_trans (le_max_right _ _) hk
    simp only [a, b, true_and]
    exact hP _ _

def one (r : ℕ) (A : List Rule) : List Rule :=
  let N := A.length - 1
  let L := (core r N A []).length
  let W := A.length + 0 + 1 + 17 * r
  core r N A [] ++ latch r L A.length (W + 4 * A.length - 2) ++ [.not (L + r + 8)]

lemma one_spec (r : ℕ) (A : List Rule)
    (hA : wfAux r A.length true 0 A = true) (hA1 : 1 ≤ A.length) :
    ∃ C : List Rule, WellFormed (max r 2) true C = true ∧
      C.length ≤ 9 * A.length + 19 * r + 11 ∧
      ∀ n m : ℕ, 1 ≤ n → (∀ k : ℕ, C.length * n ^ (max r 2) ≤ k →
        (getRel (iter n (max r 2) m C k (C.map fun _ => 0)) C.length == 2 ^ (n ^ (max r 2)) - 1)
          = answer n (max r 2) m C) ∧
        answer n (max r 2) m C = !(answer n r m A) := by
  have hrw : r ≤ max r 2 := le_max_left _ _
  have hw : 2 ≤ max r 2 := le_max_right _ _
  set w := max r 2 with hwdef
  set N := A.length - 1 with hN
  set L := (core r N A []).length with hL
  set W := A.length + 0 + 1 + 17 * r with hW
  have hLv : L = W + (4*N+2) := by
    rw [hL, core_length]; rfl
  have hNA : A.length ≤ N+1 := by omega
  have hB : wfAux r ([] : List Rule).length true 0 [] = true := rfl
  set C := one r A with hCdef
  have hC : C = core r N A [] ++ latch r L A.length (W + 4 * A.length - 2) ++ [.not (L + r + 8)] := rfl
  have hlen : C.length = L + r + 8 + 1 := by
    rw [hC]
    simp only [List.length_append, latch_length, List.length_cons, List.length_nil, ← hL]
    omega
  have hwf : wfAux w C.length true 0 C = true := by
    generalize hd : C.length = d
    rw [hC]
    simp only [wfAux_append, Bool.and_eq_true, List.length_append, latch_length, Nat.zero_add, ← hL]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact core_wf r w N d A [] hrw hw hA hB (by omega)
    · exact latch_wf r w d L _ _ hrw hA1 (by omega) (by omega) (by omega) (by omega)
    · rw [wfAux_cons, wfAux_nil, Bool.and_true]
      simp only [ruleOk, decide_eq_true_eq]
      omega
  refine ⟨C, ?_, ?_, ?_⟩
  · unfold WellFormed
    rw [Bool.and_eq_true]
    refine ⟨?_, hwf⟩
    have : C ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    simpa using this
  · omega
  · intro n m hn
    have hsat := st_sat n w m C _ hwf
    have split : ∀ k, Sat n w m (st n w m C k) (st n w m C (k+1)) 0 (core r N A []) ∧
        Sat n w m (st n w m C k) (st n w m C (k+1)) L (latch r L A.length (W + 4 * A.length - 2)) ∧
        Sat n w m (st n w m C k) (st n w m C (k+1)) (L+r+8) [.not (L + r + 8)] := by
      intro k
      have h : Sat n w m (st n w m C k) (st n w m C (k+1)) 0
          (core r N A [] ++ latch r L A.length (W + 4 * A.length - 2) ++ [.not (L + r + 8)]) := by
        rw [← hC]; exact hsat k
      obtain ⟨h, h3⟩ := Sat_append h
      obtain ⟨h1, h2⟩ := Sat_append h
      simp only [List.length_append, latch_length, Nat.zero_add, ← hL] at h2 h3
      rw [show L + (r+8) = L+r+8 by omega] at h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨cA, _, cS⟩ := core_sem n r w m N A [] hn hrw hw hA hB (st n w m C) (st_zero n w m C)
      (fun k => (split k).1)
    have lA := latch_sem n r w m L A.length (W + 4 * A.length - 2) hn hrw A hA hA1 (st n w m C)
      (st_zero n w m C) (fun k => (split k).2.1) (fun k => cA k _ hA1 (le_refl _))
      (fun k => cS k _ hA1 hNA)
    have hpow : n^r ≤ n^w := Nat.pow_le_pow_right hn hrw
    have hTA : A.length * n^r ≤ C.length * n^w := Nat.mul_le_mul (by omega) hpow
    refine finish n w m C _ hn (by omega) (A.length * n^r) hTA (fun k hk => ?_)
    obtain ⟨e, _⟩ := Sat_cons (split k).2.2
    rw [hlen, e]
    simp only [evalRule]
    refine Is_congr (Is_not (lA (k+1))) (fun _ _ => ?_)
    simp only [hk, true_and]
    try simp

end PEqualNP.Outside.L_lib_24646

theorem PEqualNP.Outside.L_lib_24646 : (∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r o A = true → PEqualNP.UniformTemplate.WellFormed r o B = true →
  let steady : ℕ → ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun w n m X =>
  ∀ k : ℕ, X.length * n ^ w ≤ k →
    (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n w m X k (X.map fun _ => 0)) X.length == 2 ^ (n ^ w) - 1) = PEqualNP.UniformTemplate.answer n w m X;
  (∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (max r 2) true C = true ∧ C.length ≤ 9 * (A.length + B.length) + 37 * r + 21 ∧
    ∀ n m : ℕ, 1 ≤ n → steady (max r 2) n m C ∧ PEqualNP.UniformTemplate.answer n (max r 2) m C = (PEqualNP.UniformTemplate.answer n r m A && PEqualNP.UniformTemplate.answer n r m B)) ∧
  (∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (max r 2) true C = true ∧ C.length ≤ 9 * (A.length + B.length) + 37 * r + 21 ∧
    ∀ n m : ℕ, 1 ≤ n → steady (max r 2) n m C ∧ PEqualNP.UniformTemplate.answer n (max r 2) m C = (PEqualNP.UniformTemplate.answer n r m A || PEqualNP.UniformTemplate.answer n r m B)) ∧
  (∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed (max r 2) true C = true ∧ C.length ≤ 9 * A.length + 19 * r + 11 ∧
    ∀ n m : ℕ, 1 ≤ n → steady (max r 2) n m C ∧ PEqualNP.UniformTemplate.answer n (max r 2) m C = (!(PEqualNP.UniformTemplate.answer n r m A)))) := by
  intro r o A B hA hB steady
  obtain ⟨wA, lA⟩ := PEqualNP.Outside.L_lib_24646.wf_of r o A hA
  obtain ⟨wB, lB⟩ := PEqualNP.Outside.L_lib_24646.wf_of r o B hB
  refine ⟨?_, ?_, ?_⟩
  · refine PEqualNP.Outside.L_lib_24646.two_spec r A B .and (· && ·) (· &&& ·) (· ∧ ·) wA lA wB lB ?_ ?_ ?_ ?_
    · intro d i k j h1 h2 h3 h4
      simp only [PEqualNP.Outside.L_lib_24646.ruleOk, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · intro n w m prv cur i k; rfl
    · intro N X Y p q h g; exact PEqualNP.Outside.L_lib_24646.Is_and h g
    · intro a b; simp
  · refine PEqualNP.Outside.L_lib_24646.two_spec r A B .or (· || ·) (· ||| ·) (· ∨ ·) wA lA wB lB ?_ ?_ ?_ ?_
    · intro d i k j h1 h2 h3 h4
      simp only [PEqualNP.Outside.L_lib_24646.ruleOk, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · intro n w m prv cur i k; rfl
    · intro N X Y p q h g; exact PEqualNP.Outside.L_lib_24646.Is_or h g
    · intro a b; simp
  · exact PEqualNP.Outside.L_lib_24646.one_spec r A wA lA

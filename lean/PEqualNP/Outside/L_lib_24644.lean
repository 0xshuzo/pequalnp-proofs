import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24644
open PEqualNP.UniformTemplate

def ruleOk (r d : ℕ) (o : Bool) (j : ℕ) (rl : Rule) : Bool :=
  let v (a : Nat) := decide (1 ≤ a ∧ a ≤ r)
  let e (i : Nat) := decide (1 ≤ i ∧ i ≤ j)
  match rl with
  | .E a b => v a && v b
  | .eq a b => v a && v b
  | .lt a b => o && v a && v b
  | .and i k => e i && e k
  | .or i k => e i && e k
  | .not i => e i
  | .ex a i => v a && e i
  | .prev i => decide (1 ≤ i ∧ i ≤ d)

lemma wfAux_iff (r d : ℕ) (o : Bool) (l : List Rule) : ∀ j, wfAux r d o j l = true ↔
    ∀ k (h : k < l.length), ruleOk r d o (j + k) l[k] = true := by
  induction l with
  | nil => intro j; simp [wfAux]
  | cons a t ih =>
    intro j
    have e : wfAux r d o j (a :: t) = (ruleOk r d o j a && wfAux r d o (j+1) t) := by
      cases a <;> rfl
    rw [e, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | zero => simpa using h1
      | succ k =>
        have := h2 k (by simpa using hk)
        rw [show j + (k+1) = j + 1 + k by omega]
        simpa using this
    · intro h
      refine ⟨h 0 (Nat.succ_pos _), fun k hk => ?_⟩
      have := h (k+1) (by simpa using hk)
      rw [show j + (k+1) = j + 1 + k by omega] at this
      simpa using this

lemma WF_iff (r : ℕ) (o : Bool) (l : List Rule) : WellFormed r o l = true ↔
    l ≠ [] ∧ ∀ k (h : k < l.length), ruleOk r l.length o k l[k] = true := by
  unfold WellFormed
  rw [Bool.and_eq_true, wfAux_iff]
  simp

lemma ruleOk_mono (r d d' : ℕ) (o : Bool) (j : ℕ) (rl : Rule) (hd : d ≤ d')
    (h : ruleOk r d o j rl = true) : ruleOk r d' o j rl = true := by
  cases rl <;> simp [ruleOk] at h ⊢ <;> omega

def step (n r m : ℕ) (prv : List ℕ) (cur : List ℕ) (rl : Rule) : List ℕ :=
  cur ++ [evalRule n r m prv cur rl]

lemma round_def (n r m : ℕ) (l : List Rule) (prv : List ℕ) :
    round n r m l prv = l.foldl (step n r m prv) [] := rfl

lemma fold_prefix (n r m : ℕ) (prv : List ℕ) (l : List Rule) : ∀ cur,
    ∃ t, l.foldl (step n r m prv) cur = cur ++ t ∧ t.length = l.length := by
  induction l with
  | nil => intro cur; exact ⟨[], by simp, rfl⟩
  | cons a l ih =>
    intro cur
    obtain ⟨t, h1, h2⟩ := ih (step n r m prv cur a)
    refine ⟨evalRule n r m prv cur a :: t, ?_, by simp [h2]⟩
    rw [List.foldl_cons, h1]
    simp [step]

lemma round_length (n r m : ℕ) (l : List Rule) (prv : List ℕ) :
    (round n r m l prv).length = l.length := by
  obtain ⟨t, h1, h2⟩ := fold_prefix n r m prv l []
  rw [round_def, h1]; simpa using h2

lemma round_append (n r m : ℕ) (l l' : List Rule) (prv : List ℕ) :
    ∃ t, round n r m (l ++ l') prv = round n r m l prv ++ t := by
  rw [round_def, List.foldl_append]
  obtain ⟨t, h1, _⟩ := fold_prefix n r m prv l' (l.foldl (step n r m prv) [])
  exact ⟨t, h1⟩

lemma getRel_append (a t : List ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ a.length) :
    getRel (a ++ t) i = getRel a i := by
  unfold getRel
  rw [List.getD_append]
  omega

lemma round_eq (n r m d : ℕ) (o : Bool) (l : List Rule) (prv : List ℕ) (k : ℕ) (hk : k < l.length)
    (hok : ruleOk r d o k l[k] = true) :
    getRel (round n r m l prv) (k+1) = evalRule n r m prv (round n r m l prv) l[k] := by
  have hsplit : l = (l.take k ++ [l[k]]) ++ l.drop (k+1) := by
    rw [List.take_append_getElem, List.take_append_drop]
  obtain ⟨t, ht⟩ := round_append n r m (l.take k ++ [l[k]]) (l.drop (k+1)) prv
  rw [← hsplit] at ht
  have hone : round n r m (l.take k ++ [l[k]]) prv =
      round n r m (l.take k) prv ++ [evalRule n r m prv (round n r m (l.take k) prv) l[k]] := by
    rw [round_def, List.foldl_append]; rfl
  rw [hone] at ht
  have hlen : (round n r m (l.take k) prv).length = k := by
    rw [round_length, List.length_take]; omega
  generalize round n r m (l.take k) prv = P at ht hlen
  have hget : getRel (round n r m l prv) (k+1)
      = evalRule n r m prv P l[k] := by
    rw [ht]; unfold getRel
    simp [List.getD_eq_getElem?_getD, hlen]
  rw [hget]
  have hag : ∀ i, 1 ≤ i → i ≤ k → getRel (round n r m l prv) i = getRel P i := by
    intro i h1 h2
    rw [ht, List.append_assoc, getRel_append _ _ _ h1 (by omega)]
  generalize l[k] = rl at hok ⊢
  cases rl <;> simp [ruleOk] at hok <;> simp only [evalRule]
  · rw [hag _ hok.1.1 hok.1.2, hag _ hok.2.1 hok.2.2]
  · rw [hag _ hok.1.1 hok.1.2, hag _ hok.2.1 hok.2.2]
  · rw [hag _ hok.2.1 hok.2.2]
  · rw [hag _ hok.1 hok.2]

lemma iter_eq (n r m : ℕ) (l : List Rule) (k : ℕ) : ∀ s,
    iter n r m l k s = (round n r m l)^[k] s := by
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [iter, ih, Function.iterate_succ_apply]

def st (n r m : ℕ) (l : List Rule) (t : ℕ) : List ℕ :=
  (round n r m l)^[t] (l.map fun _ => 0)

lemma st_succ (n r m : ℕ) (l : List Rule) (t : ℕ) :
    st n r m l (t+1) = round n r m l (st n r m l t) := by
  unfold st; rw [Function.iterate_succ_apply']

lemma st_zero (n r m : ℕ) (l : List Rule) (i : ℕ) : getRel (st n r m l 0) i = 0 := by
  unfold st getRel
  simp [List.getD_eq_getElem?_getD]

lemma answer_eq (n r m : ℕ) (l : List Rule) :
    answer n r m l = (getRel (st n r m l (l.length * n ^ r)) l.length == 2 ^ (n ^ r) - 1) := by
  unfold answer st
  simp only [iter_eq]

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    Nat.testBit (maskOf N p) i = (decide (i < N) && p i) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have e : maskOf (N+1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    rw [e]
    by_cases hi : i = N
    · subst hi
      split
      · rename_i h
        simp [Nat.testBit_or, Nat.one_shiftLeft, h]
      · rename_i h
        rw [ih]; simp [h]
    · have hd : decide (i < N+1) = decide (i < N) := by
        apply decide_eq_decide.mpr; omega
      rw [hd]
      split
      · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (Ne.symm hi)]
        simp
      · exact ih

lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  have : ¬ i < N := by omega
  simp [this]

lemma getRel_lt (N : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ N) (i : ℕ) : getRel l i < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i-1]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? e)

lemma evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (h1 : ∀ x ∈ prv, x < 2 ^ (n^r))
    (h2 : ∀ x ∈ cur, x < 2 ^ (n^r)) (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n^r) := by
  cases rl <;> simp only [evalRule]
  · exact maskOf_lt _ _
  · exact maskOf_lt _ _
  · exact maskOf_lt _ _
  · exact Nat.and_lt_two_pow _ (getRel_lt _ _ h2 _)
  · exact Nat.or_lt_two_pow (getRel_lt _ _ h2 _) (getRel_lt _ _ h2 _)
  · exact maskOf_lt _ _
  · refine Nat.xor_lt_two_pow ?_ (getRel_lt _ _ h2 _)
    have := Nat.two_pow_pos (n^r)
    omega
  · exact getRel_lt _ _ h1 _

lemma round_lt (n r m : ℕ) (l : List Rule) (prv : List ℕ) (h1 : ∀ x ∈ prv, x < 2 ^ (n^r)) :
    ∀ x ∈ round n r m l prv, x < 2 ^ (n^r) := by
  have key : ∀ (l : List Rule) (cur : List ℕ), (∀ x ∈ cur, x < 2 ^ (n^r)) →
      ∀ x ∈ l.foldl (step n r m prv) cur, x < 2 ^ (n^r) := by
    intro l
    induction l with
    | nil => intro cur h; simpa using h
    | cons a l ih =>
      intro cur h
      rw [List.foldl_cons]
      apply ih
      intro x hx
      simp only [step, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact h x hx
      · rw [hx]; exact evalRule_lt n r m prv cur h1 h a
  exact key l [] (by simp)

lemma st_lt (n r m : ℕ) (l : List Rule) (t i : ℕ) : getRel (st n r m l t) i < 2 ^ (n^r) := by
  apply getRel_lt
  induction t with
  | zero =>
    intro x hx
    simp [st] at hx
    rw [hx.2]; exact Nat.two_pow_pos _
  | succ t ih => rw [st_succ]; exact round_lt _ _ _ _ _ ih

lemma round_take (n r m : ℕ) (o : Bool) (B : List Rule)
    (hB : ∀ k (h : k < B.length), ruleOk r B.length o k B[k] = true) (prv : List ℕ) :
    round n r m B prv = round n r m B (prv.take B.length) := by
  have hag : ∀ i, 1 ≤ i → i ≤ B.length → getRel (prv.take B.length) i = getRel prv i := by
    intro i h1 h2
    unfold getRel
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  have key : ∀ rl ∈ B, ∀ cur, evalRule n r m prv cur rl
      = evalRule n r m (prv.take B.length) cur rl := by
    intro rl hrl cur
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrl
    have := hB k hk
    generalize B[k] = rl at this
    cases rl <;> simp only [evalRule]
    simp [ruleOk] at this
    rw [hag _ this.1 this.2]
  rw [round_def, round_def]
  apply List.foldl_ext
  intro cur rl hrl
  unfold step
  rw [key rl hrl]

lemma st_take (n r m : ℕ) (o : Bool) (B T : List Rule)
    (hB : ∀ k (h : k < B.length), ruleOk r B.length o k B[k] = true) (t : ℕ) :
    (st n r m (B ++ T) t).take B.length = st n r m B t := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    rw [st_succ, st_succ, ← ih, ← round_take n r m o B hB]
    obtain ⟨u, hu⟩ := round_append n r m B T (st n r m (B++T) t)
    rw [hu, List.take_left' (round_length _ _ _ _ _)]

def tail (r L : ℕ) : List Rule := .not L :: (List.range r).map (fun a => .ex (a+1) (L+1+a))

lemma setDig_div (n t a v : ℕ) (hv : v < n) :
    setDig n t (a+1) v / n ^ a = v + n * (t / n ^ (a+1)) := by
  have hn : 0 < n := by omega
  have hp : 0 < n ^ a := pow_pos hn _
  unfold setDig dig
  rw [Nat.add_sub_cancel, pow_succ, ← Nat.div_div_eq_div_mul]
  have h1 := Nat.mod_add_div t (n^a)
  have h2 := Nat.mod_add_div (t / n^a) n
  have key : t - t / n ^ a % n * n ^ a + v * n ^ a
      = t % n^a + n^a * (v + n * (t / n^a / n)) := by
    have : t = t % n^a + n^a * (t / n^a / n * n) + t / n ^ a % n * n ^ a := by
      conv_lhs => rw [← h1, ← h2]
      rw [h2]
      conv_lhs => arg 2; arg 2; rw [← h2]
      ring
    have e2 : t - t / n ^ a % n * n ^ a = t % n^a + n^a * (t / n^a / n * n) := Nat.sub_eq_of_eq_add this
    rw [e2]; ring
  rw [key, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]

lemma exists_chain (n r w : ℕ) (hw : w < 2 ^ (n^r)) (E : ℕ → ℕ) (h0 : E 0 = w)
    (hs : ∀ a < r, E (a+1) = maskOf (n^r) fun t =>
      (List.range n).any fun v => Nat.testBit (E a) (setDig n t (a+1) v)) :
    ∀ a ≤ r, ∀ t, Nat.testBit (E a) t = true ↔
      t < n^r ∧ ∃ s < n^r, Nat.testBit w s = true ∧ s / n^a = t / n^a := by
  intro a
  induction a with
  | zero =>
    intro _ t
    rw [h0]
    simp only [pow_zero, Nat.div_one]
    constructor
    · intro h
      have : t < n^r := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
        exact Bool.noConfusion h
      exact ⟨this, t, this, h, rfl⟩
    · rintro ⟨_, s, _, h, rfl⟩; exact h
  | succ a ih =>
    intro ha t
    have ha' : a < r := by omega
    rw [hs a ha', testBit_maskOf, Bool.and_eq_true, decide_eq_true_iff, List.any_eq_true]
    apply and_congr_right
    intro ht
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h, zero_pow (by omega)] at ht; omega
      · exact h
    constructor
    · rintro ⟨v, hv, h⟩
      rw [List.mem_range] at hv
      obtain ⟨_, s, hs1, hs2, hs3⟩ := (ih (by omega) _).mp h
      refine ⟨s, hs1, hs2, ?_⟩
      rw [setDig_div n t a v hv] at hs3
      rw [pow_succ n a, ← Nat.div_div_eq_div_mul s, hs3, Nat.add_mul_div_left _ _ hn,
        Nat.div_eq_of_lt hv, Nat.zero_add, pow_succ]
    · rintro ⟨s, hs1, hs2, hs3⟩
      have hv : s / n^a % n < n := Nat.mod_lt _ hn
      refine ⟨s / n^a % n, List.mem_range.mpr hv, (ih (by omega) _).mpr ?_⟩
      have heq : s / n^a = setDig n t (a+1) (s / n^a % n) / n^a := by
        rw [setDig_div n t a _ hv, ← hs3, pow_succ, ← Nat.div_div_eq_div_mul,
          Nat.mod_add_div]
      refine ⟨?_, s, hs1, hs2, heq⟩
      have hp : 0 < n^a := pow_pos hn _
      have hr : n^r = n^(r-a) * n^a := by rw [← pow_add]; congr 1; omega
      have : s / n^a < n^(r-a) := by
        rw [Nat.div_lt_iff_lt_mul hp, ← hr]; exact hs1
      rw [heq, Nat.div_lt_iff_lt_mul hp, ← hr] at this
      exact this

lemma tail_answer (n r m : ℕ) (hn : 1 ≤ n) (o : Bool) (B : List Rule) (hBne : B ≠ [])
    (hB : ∀ k (h : k < B.length), ruleOk r B.length o k B[k] = true)
    (hC : WellFormed r o (B ++ tail r B.length) = true) :
    answer n r m (B ++ tail r B.length) =
      !(getRel (st n r m B ((B.length + 1 + r) * n^r)) B.length == 2 ^ (n^r) - 1) := by
  have hL : 1 ≤ B.length := List.length_pos_iff.mpr hBne
  have hlen : (B ++ tail r B.length).length = B.length + 1 + r := by
    simp [tail]; omega
  rw [answer_eq, hlen]
  have hNpos : 0 < n^r := pow_pos (by omega) _
  obtain ⟨u, hu⟩ : ∃ u, (B.length + 1 + r) * n^r = u + 1 := by
    have : 0 < (B.length + 1 + r) * n^r := Nat.mul_pos (by omega) hNpos
    exact ⟨(B.length + 1 + r) * n^r - 1, by omega⟩
  rw [hu]
  have hok := ((WF_iff _ _ _).mp hC).2
  have hRlt : ∀ i, getRel (st n r m (B ++ tail r B.length) (u+1)) i < 2 ^ (n^r) :=
    fun i => st_lt _ _ _ _ _ _
  have heq : ∀ k (h : k < (B ++ tail r B.length).length),
      getRel (st n r m (B ++ tail r B.length) (u+1)) (k+1) =
        evalRule n r m (st n r m (B ++ tail r B.length) u)
          (st n r m (B ++ tail r B.length) (u+1)) (B ++ tail r B.length)[k] := by
    intro k h
    rw [st_succ]
    exact round_eq _ _ _ _ o _ _ k h (hok k h)
  have hw : getRel (st n r m (B ++ tail r B.length) (u+1)) B.length
      = getRel (st n r m B (u+1)) B.length := by
    rw [← st_take n r m o B (tail r B.length) hB (u+1)]
    unfold getRel
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  have hnot : getRel (st n r m (B ++ tail r B.length) (u+1)) (B.length+1)
      = (2 ^ (n^r) - 1) ^^^ getRel (st n r m B (u+1)) B.length := by
    rw [heq B.length (by omega)]
    have : (B ++ tail r B.length)[B.length]'(by omega) = .not B.length := by
      rw [List.getElem_append_right (le_refl _)]
      simp [tail]
    rw [this]
    simp only [evalRule]
    rw [hw]
  have hex : ∀ a < r, getRel (st n r m (B ++ tail r B.length) (u+1)) (B.length+1+(a+1))
      = maskOf (n^r) (fun t => (List.range n).any fun v => Nat.testBit
          (getRel (st n r m (B ++ tail r B.length) (u+1)) (B.length+1+a)) (setDig n t (a+1) v)) := by
    intro a ha
    rw [show B.length+1+(a+1) = (B.length+1+a)+1 by omega, heq (B.length+1+a) (by omega)]
    have : (B ++ tail r B.length)[B.length+1+a]'(by omega) = .ex (a+1) (B.length+1+a) := by
      rw [List.getElem_append_right (by omega)]
      have e : B.length+1+a - B.length = a + 1 := by omega
      simp [tail, e]
    rw [this]
    simp only [evalRule]
  have hwlt : getRel (st n r m B (u+1)) B.length < 2 ^ (n^r) := st_lt _ _ _ _ _ _
  generalize getRel (st n r m B (u+1)) B.length = w at hnot hwlt ⊢
  have hFlt : 2 ^ (n^r) - 1 < 2 ^ (n^r) := by
    have := Nat.two_pow_pos (n^r); omega
  have hw'lt : (2 ^ (n^r) - 1) ^^^ w < 2 ^ (n^r) := Nat.xor_lt_two_pow hFlt hwlt
  have chain := exists_chain n r _ hw'lt
    (fun a => getRel (st n r m (B ++ tail r B.length) (u+1)) (B.length+1+a))
    (by simpa using hnot) hex r (le_refl _)
  have hfin : B.length + 1 + r = (B.length + 1) + r := rfl
  have hF0 : 2 ^ (n^r) - 1 ≠ 0 := by
    have : 2 ^ 1 ≤ 2 ^ (n^r) := Nat.pow_le_pow_right (by norm_num) hNpos
    omega
  by_cases hwF : w = 2 ^ (n^r) - 1
  · have h0 : getRel (st n r m (B ++ tail r B.length) (u+1)) (B.length+1+r) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit, Bool.eq_false_iff]
      intro h
      obtain ⟨_, s, _, h2, _⟩ := (chain i).mp h
      rw [hwF, Nat.xor_self, Nat.zero_testBit] at h2
      exact Bool.noConfusion h2
    rw [h0, hwF]
    simp [Ne.symm hF0]
  · have hne : (2 ^ (n^r) - 1) ^^^ w ≠ 0 := by
      intro h
      apply hwF
      apply Nat.eq_of_testBit_eq
      intro i
      have := congrArg (fun x => Nat.testBit x i) h
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      revert this
      cases Nat.testBit (2 ^ (n^r) - 1) i <;> cases Nat.testBit w i <;> simp
    obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
    have hslt : s < n^r := by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hw'lt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hs
      exact Bool.noConfusion hs
    have h1 : getRel (st n r m (B ++ tail r B.length) (u+1)) (B.length+1+r) = 2 ^ (n^r) - 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, decide_eq_true_iff, chain i]
      constructor
      · exact fun h => h.1
      · intro hi
        refine ⟨hi, s, hslt, hs, ?_⟩
        rw [Nat.div_eq_of_lt hslt, Nat.div_eq_of_lt hi]
    rw [h1]
    simp [hwF]

lemma tail_wf (r : ℕ) (o : Bool) (B : List Rule) (hBne : B ≠ [])
    (hB : ∀ k (h : k < B.length), ruleOk r B.length o k B[k] = true) :
    WellFormed r o (B ++ tail r B.length) = true := by
  have hL : 1 ≤ B.length := List.length_pos_iff.mpr hBne
  rw [WF_iff]
  refine ⟨by simp [tail], fun k hk => ?_⟩
  by_cases h : k < B.length
  · rw [List.getElem_append_left h]
    exact ruleOk_mono _ _ _ _ _ _ (by simp) (hB k h)
  · rw [List.getElem_append_right (by omega)]
    have hk' : k - B.length < r + 1 := by
      simp [tail] at hk; omega
    obtain ⟨j, hj⟩ : ∃ j, k - B.length = j := ⟨_, rfl⟩
    simp only [hj]
    cases j with
    | zero => simp [tail, ruleOk]; omega
    | succ j => simp [tail, ruleOk]; omega

def tr (b V : ℕ) : Rule → Rule
  | .E a c => .E a c
  | .eq a c => .eq a c
  | .lt a c => .lt a c
  | .and i k => .and (V+i) (V+k)
  | .or i k => .or (V+i) (V+k)
  | .not i => .not (V+i)
  | .ex a i => .ex a (V+i)
  | .prev i => .and (b+5*i) (b+5*i)

def hrule (c V j : ℕ) : ℕ → Rule
  | 0 => .prev (V+j+1)
  | 1 => .prev (c+6+5*j+5)
  | 2 => .and 6 (c+6+5*j+1)
  | 3 => .and (c+6) (c+6+5*j+2)
  | _ => .or (c+6+5*j+3) (c+6+5*j+4)

def sf (c V : ℕ) (A : List Rule) (k : ℕ) : Rule :=
  if k = 0 then .prev 1 else if k = 1 then .not 1 else if k = 2 then .prev 2
  else if k = 3 then .not 3 else if k = 4 then .prev (c+5) else if k = 5 then .or 4 5
  else if k < c+5 then .prev k else if k = c+5 then .not 6
  else if k < c+6+5*A.length then hrule c V ((k-(c+6))/5) ((k-(c+6))%5)
  else if k < V then .prev 1
  else tr (c+6) V (A.getD (k-V) (.prev 1))

def slow (c V : ℕ) (A : List Rule) : List Rule :=
  (List.range (V + A.length)).map (sf c V A)

lemma slow_wf (r c V : ℕ) (o : Bool) (A : List Rule) (hc : 2 ≤ c)
    (hV : c+6+5*A.length ≤ V)
    (hA : ∀ k (h : k < A.length), ruleOk r A.length o k A[k] = true) :
    ∀ k (h : k < (slow c V A).length),
      ruleOk r (slow c V A).length o k (slow c V A)[k] = true := by
  intro k hk
  have hlen : (slow c V A).length = V + A.length := by simp [slow]
  have hk' : k < V + A.length := hlen ▸ hk
  have e : (slow c V A)[k] = sf c V A k := by simp [slow]
  rw [e, hlen]
  unfold sf
  split_ifs
  all_goals try (simp [ruleOk]; omega)
  · have hj : (k-(c+6))/5 < A.length := by omega
    have hk5 : k = c+6 + 5*((k-(c+6))/5) + (k-(c+6))%5 := by omega
    have ht : (k-(c+6))%5 < 5 := Nat.mod_lt _ (by norm_num)
    generalize (k-(c+6))/5 = j at hj hk5 ⊢
    generalize (k-(c+6))%5 = t at ht hk5 ⊢
    interval_cases t <;> simp [hrule, ruleOk] <;> omega
  · have hj : k - V < A.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have := hA (k-V) hj
    have hkV : k = V + (k - V) := by omega
    generalize A[k-V] = rl at this ⊢
    generalize k - V = j at this hj hkV
    cases rl <;> simp [ruleOk, tr] at this ⊢ <;> omega

lemma succ_mod' (u c : ℕ) (hc : 2 ≤ c) :
    (u+1) % c = if u % c + 1 = c then 0 else u % c + 1 := by
  have h := Nat.mod_lt u (show 0 < c by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c by omega)]
  split_ifs with h1
  · rw [h1, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma slow_sim (n r g c V : ℕ) (o : Bool) (A : List Rule) (hc : 2 ≤ c)
    (hV : c+6+5*A.length ≤ V)
    (hA : ∀ k (h : k < A.length), ruleOk r A.length o k A[k] = true) :
    ∀ u j, j < A.length →
      getRel (st n r g (slow c V A) (u+1)) (V+j+1) = getRel (st n r g A (u/c+1)) (j+1) := by
  have hok := slow_wf r c V o A hc hV hA
  have hlen : (slow c V A).length = V + A.length := by simp [slow]
  have heq : ∀ u k, k < V + A.length →
      getRel (st n r g (slow c V A) (u+1)) (k+1) =
        evalRule n r g (st n r g (slow c V A) u) (st n r g (slow c V A) (u+1)) (sf c V A k) := by
    intro u k hk
    have hk' : k < (slow c V A).length := by omega
    have e : (slow c V A)[k] = sf c V A k := by simp [slow]
    rw [st_succ, ← e]
    exact round_eq _ _ _ _ o _ _ k hk' (hok k hk')
  have hlt : ∀ t i, getRel (st n r g (slow c V A) t) i < 2 ^ (n^r) := fun t i => st_lt _ _ _ _ _ _
  have hz : ∀ i, getRel (st n r g (slow c V A) 0) i = 0 := fun i => st_zero _ _ _ _ _
  generalize st n r g (slow c V A) = R at heq hlt hz ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = 2 ^ (n^r) - 1 := ⟨_, rfl⟩
  have hFand : ∀ x, x < 2 ^ (n^r) → F &&& x = x := by
    intro x hx
    rw [Nat.and_comm, hF, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  have h0 : ∀ t, getRel (R t) 1 = 0 := by
    intro t
    induction t with
    | zero => exact hz _
    | succ t ih =>
      rw [heq t 0 (by omega)]
      simpa [sf, evalRule] using ih
  have h1 : ∀ t, getRel (R (t+1)) 2 = F := by
    intro t
    rw [heq t 1 (by omega)]
    simp [sf, evalRule, h0, hF]
  have h2 : ∀ t, getRel (R (t+1)) 3 = getRel (R t) 2 := by
    intro t
    rw [heq t 2 (by omega)]
    simp [sf, evalRule]
  have h3 : ∀ t, getRel (R (t+1)) 4 = F ^^^ getRel (R t) 2 := by
    intro t
    rw [heq t 3 (by omega), ← h2]
    simp [sf, evalRule, hF]
  have h4 : ∀ t, getRel (R (t+1)) 5 = getRel (R t) (c+5) := by
    intro t
    rw [heq t 4 (by omega)]
    simp [sf, evalRule]
  have h5 : ∀ t, getRel (R (t+1)) 6 = getRel (R (t+1)) 4 ||| getRel (R (t+1)) 5 := by
    intro t
    rw [heq t 5 (by omega)]
    simp [sf, evalRule]
  have h6 : ∀ t k, 6 ≤ k → k < c+5 → getRel (R (t+1)) (k+1) = getRel (R t) k := by
    intro t k hk1 hk2
    rw [heq t k (by omega)]
    have : sf c V A k = .prev k := by
      unfold sf
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
    rw [this]; rfl
  have hclock : ∀ u i, i < c →
      getRel (R (u+1)) (i+6) = if i ≤ u ∧ u % c = i then F else 0 := by
    intro u
    induction u with
    | zero =>
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [h5, h3, h4, hz, hz]
        simp
      · rw [h6 0 (i+5) (by omega) (by omega), hz, ite_eq_right (by omega)]
    | succ u ih =>
      intro i hi
      have hm := Nat.mod_lt u (show 0 < c by omega)
      have hle := Nat.mod_le u c
      have hs := succ_mod' u c hc
      by_cases hi0 : i = 0
      · subst hi0
        rw [h5, h3, h4, h1, Nat.xor_self, Nat.zero_or]
        rw [show c+5 = (c-1)+6 by omega, ih (c-1) (by omega)]
        apply if_congr _ rfl rfl
        by_cases hh : u % c + 1 = c
        · rw [ite_eq_left hh] at hs; omega
        · rw [ite_eq_right hh] at hs; omega
      · rw [h6 (u+1) (i+5) (by omega) (by omega), show i+5 = (i-1)+6 by omega, ih (i-1) (by omega)]
        apply if_congr _ rfl rfl
        by_cases hh : u % c + 1 = c
        · rw [ite_eq_left hh] at hs; omega
        · rw [ite_eq_right hh] at hs; omega
  have htick : ∀ u, getRel (R (u+1)) 6 = if u % c = 0 then F else 0 := by
    intro u
    have := hclock u 0 (by omega)
    simpa using this
  have hntick : ∀ u, getRel (R (u+1)) (c+6) = if u % c = 0 then 0 else F := by
    intro u
    rw [show c+6 = (c+5)+1 by omega, heq u (c+5) (by omega)]
    have : sf c V A (c+5) = .not 6 := by
      unfold sf
      simp (disch := omega) only [ite_eq_left, ite_eq_right, if_true]
    rw [this]
    simp only [evalRule]
    rw [htick, ← hF]
    split_ifs <;> simp
  have hblock : ∀ u j t, j < A.length → t < 5 →
      getRel (R (u+1)) (c+6+5*j+t+1) = evalRule n r g (R u) (R (u+1)) (hrule c V j t) := by
    intro u j t hj ht
    rw [heq u (c+6+5*j+t) (by omega)]
    have : sf c V A (c+6+5*j+t) = hrule c V j t := by
      unfold sf
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      congr 1 <;> omega
    rw [this]
  have hhold : ∀ u j, j < A.length →
      getRel (R (u+1)) (c+6+5*j+5) =
        if u % c = 0 then getRel (R u) (V+j+1) else getRel (R u) (c+6+5*j+5) := by
    intro u j hj
    have b0 := hblock u j 0 hj (by omega)
    have b1 := hblock u j 1 hj (by omega)
    have b2 := hblock u j 2 hj (by omega)
    have b3 := hblock u j 3 hj (by omega)
    have b4 := hblock u j 4 hj (by omega)
    simp only [hrule, evalRule, Nat.add_zero] at b0 b1 b2 b3 b4
    rw [show c+6+5*j+5 = c+6+5*j+4+1 by omega, b4,
      show c+6+5*j+3 = c+6+5*j+2+1 by omega, b2,
      show c+6+5*j+4 = c+6+5*j+3+1 by omega, b3, b0,
      show c+6+5*j+2 = c+6+5*j+1+1 by omega, b1, htick, hntick]
    rw [show c+6+5*j+3+1+1 = c+6+5*j+5 by omega]
    split_ifs
    · rw [hFand _ (hlt _ _), Nat.zero_and, Nat.or_zero]
    · rw [hFand _ (hlt _ _), Nat.zero_and, Nat.zero_or]
  have hAeq : ∀ q j (hj : j < A.length),
      getRel (st n r g A (q+1)) (j+1) =
        evalRule n r g (st n r g A q) (st n r g A (q+1)) A[j] := by
    intro q j hj
    rw [st_succ]
    exact round_eq _ _ _ _ o _ _ j hj (hA j hj)
  have hVpart : ∀ u q, (∀ j < A.length, getRel (R (u+1)) (c+6+5*j+5) = getRel (st n r g A q) (j+1)) →
      ∀ j < A.length, getRel (R (u+1)) (V+j+1) = getRel (st n r g A (q+1)) (j+1) := by
    intro u q hH j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rw [heq u (V+j) (by omega), hAeq q j hj]
      have : sf c V A (V+j) = tr (c+6) V A[j] := by
        unfold sf
        simp (disch := omega) only [ite_eq_right]
        rw [Nat.add_sub_cancel_left,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [this]
      have hcur : ∀ i, 1 ≤ i → i ≤ j →
          getRel (R (u+1)) (V+i) = getRel (st n r g A (q+1)) i := by
        intro i hi1 hi2
        have := ih (i-1) (by omega) (by omega)
        rwa [show V+(i-1)+1 = V+i by omega, show i-1+1 = i by omega] at this
      have hokj := hA j hj
      generalize A[j] = rl at hokj ⊢
      cases rl <;> simp [ruleOk] at hokj <;> simp only [tr, evalRule]
      · rw [hcur _ hokj.1.1 hokj.1.2, hcur _ hokj.2.1 hokj.2.2]
      · rw [hcur _ hokj.1.1 hokj.1.2, hcur _ hokj.2.1 hokj.2.2]
      · rw [hcur _ hokj.2.1 hokj.2.2]
      · rw [hcur _ hokj.1 hokj.2]
      · rename_i i
        have := hH (i-1) (by omega)
        rw [show c+6+5*(i-1)+5 = c+6+5*i by omega, show i-1+1 = i by omega] at this
        rw [Nat.and_self, this]
  have hH : ∀ u, ∀ j < A.length,
      getRel (R (u+1)) (c+6+5*j+5) = getRel (st n r g A (u/c)) (j+1) := by
    intro u
    induction u with
    | zero =>
      intro j hj
      rw [hhold 0 j hj, Nat.zero_div, st_zero]
      simp [hz]
    | succ u ih =>
      intro j hj
      rw [hhold (u+1) j hj, Nat.succ_div]
      by_cases h : (u+1) % c = 0
      · rw [ite_eq_left h, ite_eq_left (Nat.dvd_of_mod_eq_zero h)]
        exact hVpart u (u/c) ih j hj
      · rw [ite_eq_right h, ite_eq_right (fun hd => h (Nat.mod_eq_zero_of_dvd hd))]
        exact ih j hj
  intro u j hj
  exact hVpart u (u/c) (hH u) j hj

theorem main : (∀ (r : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r o A = true →
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ (r + 19) * A.length ∧
    ∀ n m : ℕ, 1 ≤ n → PEqualNP.UniformTemplate.answer n r m C = (!(PEqualNP.UniformTemplate.answer n r m A))) := by
  intro r o A hwf
  obtain ⟨hne, hA⟩ := (WF_iff _ _ _).mp hwf
  have hm : 1 ≤ A.length := List.length_pos_iff.mpr hne
  by_cases h1 : A.length = 1
  · have hC := tail_wf r o A hne hA
    refine ⟨A ++ tail r A.length, hC, ?_, ?_⟩
    · simp [tail, h1]; omega
    · intro n g hn
      rw [tail_answer n r g hn o A hne hA hC, answer_eq n r g A]
      have hN : 0 < n^r := pow_pos (by omega) _
      obtain ⟨rl, hrl⟩ := List.length_eq_one_iff.mp h1
      have hconst : ∀ t, st n r g A (t+1) = st n r g A 1 := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [st_succ, ih]
          have h0 := hA 0 (by omega)
          have hst : st n r g A 1 = round n r g A (st n r g A 0) := st_succ _ _ _ _ 0
          rw [hst]
          subst hrl
          simp [ruleOk] at h0
          cases rl with
          | prev i =>
            simp at h0
            have : i = 1 := by omega
            subst this
            rfl
          | E a b => rfl
          | eq a b => rfl
          | lt a b => rfl
          | and i k => simp at h0; omega
          | or i k => simp at h0; omega
          | not i => simp at h0; omega
          | ex a i => simp at h0; omega
      have key : ∀ t, 0 < t → st n r g A t = st n r g A 1 := by
        intro t ht
        have := hconst (t-1)
        rwa [show t-1+1 = t by omega] at this
      rw [key _ (Nat.mul_pos (by omega) hN), key (A.length * n^r) (Nat.mul_pos (by omega) hN)]
  · have hm2 : 2 ≤ A.length := by omega
    have hmul : (r+13) * 2 ≤ (r+13) * A.length := Nat.mul_le_mul_left _ hm2
    have hsplit : (r+19) * A.length = (r+13) * A.length + 6 * A.length := by ring
    obtain ⟨V, hVdef⟩ : ∃ V, V = (r+19) * A.length - r - 1 - A.length := ⟨_, rfl⟩
    have hV : (r+19)+6+5*A.length ≤ V := by omega
    have hlenS : (slow (r+19) V A).length = V + A.length := by simp [slow]
    have htot : V + A.length + 1 + r = (r+19) * A.length := by omega
    have hSne : slow (r+19) V A ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [hlenS] at this
      simp at this
      omega
    have hSok := slow_wf r (r+19) V o A (by omega) hV hA
    have hC := tail_wf r o _ hSne hSok
    refine ⟨_, hC, ?_, ?_⟩
    · simp [tail, hlenS]; omega
    · intro n g hn
      rw [tail_answer n r g hn o _ hSne hSok hC, answer_eq n r g A, hlenS, htot]
      have hN : 0 < n^r := pow_pos (by omega) _
      obtain ⟨M, hM⟩ : ∃ M, A.length * n^r = M + 1 := by
        have : 0 < A.length * n^r := Nat.mul_pos (by omega) hN
        exact ⟨A.length * n^r - 1, by omega⟩
      have hT : (r+19) * A.length * n^r = ((r+19) * M + (r+18)) + 1 := by
        rw [Nat.mul_assoc, hM]; ring
      have hdiv : ((r+19) * M + (r+18)) / (r+19) = M := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have := slow_sim n r g (r+19) V o A (by omega) hV hA ((r+19) * M + (r+18))
        (A.length - 1) (by omega)
      rw [hdiv, show V + (A.length - 1) + 1 = V + A.length by omega,
        show A.length - 1 + 1 = A.length by omega] at this
      rw [hT, this, hM]

end PEqualNP.Outside.L_lib_24644

theorem PEqualNP.Outside.L_lib_24644 : (∀ (r : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r o A = true →
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ (r + 19) * A.length ∧
    ∀ n m : ℕ, 1 ≤ n → PEqualNP.UniformTemplate.answer n r m C = (!(PEqualNP.UniformTemplate.answer n r m A))) := by
  exact PEqualNP.Outside.L_lib_24644.main

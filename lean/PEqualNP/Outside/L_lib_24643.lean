import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24643

open PEqualNP.UniformTemplate

theorem maskOf_succ (N : ℕ) (p : ℕ → Bool) :
    maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
  unfold maskOf
  rw [List.range_succ, List.foldl_append]
  rfl

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    rw [maskOf_succ]
    by_cases hp : p N
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases ht : t = N
      · subst ht; simp [hp]
      · have h1 : t < N + 1 ↔ t < N := by omega
        simp [h1, Ne.symm ht]
    · rw [if_neg hp, ih]
      by_cases ht : t = N
      · subst ht; simp [hp]
      · have h1 : t < N + 1 ↔ t < N := by omega
        simp [h1]

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  have : ¬ i < N := by omega
  simp [this]

theorem getRel_lt {l : List ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ x ∈ l, x < B) (i : ℕ) :
    getRel l i < B := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i - 1]? with
  | none => simpa
  | some x => simpa using h x (List.mem_of_getElem? hx)

theorem evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r)) (hc : ∀ x ∈ cur, x < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hB : 0 < 2 ^ (n ^ r) := by positivity
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt hB hc k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt hB hc i) (getRel_lt hB hc k)
  | ex a i => exact maskOf_lt _ _
  | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt hB one_pos) (getRel_lt hB hc i)
  | prev i => exact getRel_lt hB hp i

theorem foldl_lt (n r m : ℕ) (prv : List ℕ) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (rules : List Rule) (cur : List ℕ), (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
    ∀ x ∈ rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur, x < 2 ^ (n ^ r) := by
  intro rules
  induction rules with
  | nil => intro cur hc; simpa using hc
  | cons rl rest ih =>
    intro cur hc
    simp only [List.foldl_cons]
    apply ih
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact evalRule_lt n r m prv cur rl hp hc

theorem iter_lt (n r m : ℕ) (rules : List Rule) : ∀ k s, (∀ x ∈ s, x < 2 ^ (n ^ r)) →
    ∀ x ∈ iter n r m rules k s, x < 2 ^ (n ^ r) := by
  intro k
  induction k with
  | zero => intro s hs; simpa [iter] using hs
  | succ k ih =>
    intro s hs
    simp only [iter]
    exact ih _ (by unfold PEqualNP.UniformTemplate.round; exact foldl_lt n r m s hs rules [] (by simp))

theorem iter_succ' (n r m : ℕ) (rules : List Rule) :
    ∀ k s, iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    show iter n r m rules (k + 1) (PEqualNP.UniformTemplate.round n r m rules s) = _
    rw [ih]
    rfl

theorem getRel_zeros (l : List Rule) (i : ℕ) : getRel (l.map fun _ => (0 : ℕ)) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i - 1]? <;> rfl

theorem foldl_entries (n r m : ℕ) (prv : List ℕ) : ∀ (R : List Rule) (acc : List ℕ),
    ∃ X, R.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc = acc ++ X ∧
      X.length = R.length ∧
      ∀ p, p < R.length → getRel (acc ++ X) (acc.length + p + 1) =
        evalRule n r m prv ((acc ++ X).take (acc.length + p)) (R.getD p (.prev 1)) := by
  intro R
  induction R with
  | nil => intro acc; exact ⟨[], by simp, rfl, fun p hp => by simp at hp⟩
  | cons x R ih =>
    intro acc
    obtain ⟨X, hX, hl, hp⟩ := ih (acc ++ [evalRule n r m prv acc x])
    refine ⟨evalRule n r m prv acc x :: X, by simp [hX], by simp [hl], ?_⟩
    intro p hpl
    have e : acc ++ evalRule n r m prv acc x :: X = acc ++ [evalRule n r m prv acc x] ++ X := by simp
    rcases p with _ | p
    · have h1 : (acc ++ evalRule n r m prv acc x :: X).take (acc.length + 0) = acc :=
        List.take_left' (by simp)
      rw [h1]
      unfold getRel
      simp
    · have := hp p (by simpa using hpl)
      simp only [List.length_append, List.length_singleton] at this
      rw [e, show acc.length + (p + 1) + 1 = acc.length + 1 + p + 1 by omega,
        show acc.length + (p + 1) = acc.length + 1 + p by omega, this]
      simp

theorem round_entries (n r m : ℕ) (R : List Rule) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m R prv).length = R.length ∧ ∀ p, p < R.length →
      getRel (PEqualNP.UniformTemplate.round n r m R prv) (p + 1) =
        evalRule n r m prv ((PEqualNP.UniformTemplate.round n r m R prv).take p) (R.getD p (.prev 1)) := by
  obtain ⟨X, hX, hl, hp⟩ := foldl_entries n r m prv R []
  unfold PEqualNP.UniformTemplate.round
  rw [hX]
  refine ⟨by simp [hl], fun p hpl => ?_⟩
  have := hp p hpl
  simpa using this

theorem getRel_take {L : List ℕ} {p i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ p) :
    getRel (L.take p) i = getRel L i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp [show i - 1 < p by omega]

def ok (r d : ℕ) (ordered : Bool) (j : ℕ) (rl : Rule) : Bool :=
  match rl with
  | .E a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .eq a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .lt a b => ordered && decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .and i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .or i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .ex a i => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ i ∧ i ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | .prev i => decide (1 ≤ i ∧ i ≤ d)

theorem wfAux_cons (r d : ℕ) (o : Bool) (j : ℕ) (rl : Rule) (rest : List Rule) :
    wfAux r d o j (rl :: rest) = (ok r d o j rl && wfAux r d o (j + 1) rest) := by
  cases rl <;> rfl

theorem wfAux_iff (r d : ℕ) (o : Bool) : ∀ (R : List Rule) (j : ℕ),
    wfAux r d o j R = true ↔ ∀ p, p < R.length → ok r d o (j + p) (R.getD p (.prev 1)) = true := by
  intro R
  induction R with
  | nil => intro j; simp [wfAux]
  | cons x R ih =>
    intro j
    rw [wfAux_cons, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h⟩ p hp
      rcases p with _ | p
      · simpa using h0
      · have := h p (by simpa using hp)
        rw [show j + (p + 1) = j + 1 + p by omega]
        simpa using this
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun p hp => ?_⟩
      have := h (p + 1) (by simpa using hp)
      rw [show j + 1 + p = j + (p + 1) by omega]
      simpa using this

def gad (O c : ℕ) (T : List Rule) (q i : ℕ) : Rule :=
  match T.getD q (.prev 1) with
  | .prev j => if i = 0 then .prev (O + 5 * j) else if i = 1 then .and (O + 5 * q + 1) 6
      else if i = 2 then .prev (O + 5 * q + 5) else if i = 3 then .and (O + 5 * q + 3) (6 + c)
      else .or (O + 5 * q + 2) (O + 5 * q + 4)
  | .E a b => if i < 4 then .prev 1 else .E a b
  | .eq a b => if i < 4 then .prev 1 else .eq a b
  | .lt a b => if i < 4 then .prev 1 else .lt a b
  | .and a b => if i < 4 then .prev 1 else .and (O + 5 * a) (O + 5 * b)
  | .or a b => if i < 4 then .prev 1 else .or (O + 5 * a) (O + 5 * b)
  | .ex a k => if i < 4 then .prev 1 else .ex a (O + 5 * k)
  | .not k => if i < 4 then .prev 1 else .not (O + 5 * k)

def ruleAt (c L l : ℕ) (T : List Rule) (p : ℕ) : Rule :=
  if p = 0 then .prev 1 else if p = 1 then .not 1 else if p = 2 then .prev 2
  else if p = 3 then .not 3 else if p = 4 then .prev (5 + c) else if p = 5 then .or 5 4
  else if p < 5 + c then .prev p else if p = 5 + c then .not 6
  else if p < 6 + c + 5 * L then gad (6 + c) c T ((p - (6 + c)) / 5) ((p - (6 + c)) % 5)
  else if p + 1 < l then .prev 1
  else .or (6 + c + 5 * L) (6 + c + 5 * L)

def slow (c l : ℕ) (T : List Rule) : List Rule := List.ofFn fun p : Fin l => ruleAt c T.length l T p

theorem slow_length (c l : ℕ) (T : List Rule) : (slow c l T).length = l := by simp [slow]

theorem slow_getD {c l p : ℕ} {T : List Rule} (hp : p < l) :
    (slow c l T).getD p (.prev 1) = ruleAt c T.length l T p := by
  simp [slow, List.getD_eq_getElem?_getD, hp]

theorem raRing {c L l p : ℕ} {T : List Rule} (h1 : 6 ≤ p) (h2 : p < 5 + c) : ruleAt c L l T p = .prev p := by
  unfold ruleAt; split_ifs <;> first | rfl | omega

theorem raNB {c L l : ℕ} {T : List Rule} (hc : 1 ≤ c) : ruleAt c L l T (5 + c) = .not 6 := by
  unfold ruleAt; split_ifs <;> first | rfl | omega

theorem raGad {c L l q i : ℕ} {T : List Rule} (hq : q < L) (hi : i < 5) :
    ruleAt c L l T (6 + c + 5 * q + i) = gad (6 + c) c T q i := by
  unfold ruleAt
  split_ifs <;> first | omega | (congr 1 <;> omega)

theorem raPad {c L l p : ℕ} {T : List Rule} (h1 : 6 + c + 5 * L ≤ p) (h2 : p + 1 < l) :
    ruleAt c L l T p = .prev 1 := by
  unfold ruleAt; split_ifs <;> first | rfl | omega

theorem raLast {c L l : ℕ} {T : List Rule} (h1 : 6 + c + 5 * L + 1 ≤ l) :
    ruleAt c L l T (l - 1) = .or (6 + c + 5 * L) (6 + c + 5 * L) := by
  unfold ruleAt; split_ifs <;> first | rfl | omega

theorem slow_wf (r : ℕ) (o : Bool) (T : List Rule) (c l : ℕ) (hT : WellFormed r o T = true)
    (hc : 1 ≤ c) (hl : 5 * T.length + c + 8 ≤ l) : WellFormed r o (slow c l T) = true := by
  unfold PEqualNP.UniformTemplate.WellFormed at hT ⊢
  rw [Bool.and_eq_true] at hT ⊢
  obtain ⟨_, hw⟩ := hT
  rw [wfAux_iff] at hw
  refine ⟨?_, ?_⟩
  · have h := slow_length c l T
    cases hs : slow c l T with
    | nil => rw [hs] at h; simp at h; omega
    | cons _ _ => simp
  rw [wfAux_iff, slow_length]
  intro p hp
  rw [Nat.zero_add, slow_getD hp]
  rcases (show p ≤ 5 ∨ (6 ≤ p ∧ p < 5 + c) ∨ p = 5 + c ∨ (6 + c ≤ p ∧ p < 6 + c + 5 * T.length) ∨
      (6 + c + 5 * T.length ≤ p ∧ p + 1 < l) ∨ p = l - 1 by omega) with h | h | h | h | h | h
  · interval_cases p <;> simp [ruleAt, ok] <;> omega
  · rw [raRing h.1 h.2]; simp [ok]; omega
  · rw [h, raNB hc]; simp [ok]; omega
  · obtain ⟨q, i, hi, rfl⟩ : ∃ q i, i < 5 ∧ p = 6 + c + 5 * q + i :=
      ⟨(p - (6 + c)) / 5, (p - (6 + c)) % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    have hq : q < T.length := by omega
    rw [raGad hq hi]
    have hok := hw q hq
    rw [Nat.zero_add] at hok
    unfold gad
    cases hR : T.getD q (.prev 1) <;> rw [hR] at hok <;> simp only [] <;> split_ifs <;>
      simp [ok] at hok ⊢ <;> omega
  · rw [raPad h.1 h.2]; simp [ok]; omega
  · rw [h, raLast (by omega)]; simp [ok]; omega

theorem step (n r m : ℕ) (o : Bool) (T : List Rule) (c l : ℕ) (hc : 1 ≤ c)
    (hl : 5 * T.length + c + 8 ≤ l) (hL1 : 1 ≤ T.length)
    (hT : ∀ q, q < T.length → ok r T.length o q (T.getD q (.prev 1)) = true)
    (s sT P : List ℕ) (t : ℕ)
    (hP : (t % c = 0 ∧ P = sT) ∨ (t % c ≠ 0 ∧ PEqualNP.UniformTemplate.round n r m T P = sT))
    (hb : ∀ x ∈ sT, x < 2 ^ (n ^ r))
    (I2 : getRel s 1 = 0)
    (I3 : getRel s 2 = if 1 ≤ t then 2 ^ (n ^ r) - 1 else 0)
    (I5 : ∀ i, 1 ≤ i → i ≤ c → getRel s (5 + i) = if i ≤ t ∧ (t - i) % c = 0 then 2 ^ (n ^ r) - 1 else 0)
    (I6 : ∀ q, q < T.length → getRel s (6 + c + 5 * (q + 1)) = getRel sT (q + 1)) :
    getRel (PEqualNP.UniformTemplate.round n r m (slow c l T) s) 1 = 0 ∧
    getRel (PEqualNP.UniformTemplate.round n r m (slow c l T) s) 2 = 2 ^ (n ^ r) - 1 ∧
    (∀ i, 1 ≤ i → i ≤ c → getRel (PEqualNP.UniformTemplate.round n r m (slow c l T) s) (5 + i) =
      if i ≤ t + 1 ∧ (t + 1 - i) % c = 0 then 2 ^ (n ^ r) - 1 else 0) ∧
    (∀ q, q < T.length → getRel (PEqualNP.UniformTemplate.round n r m (slow c l T) s) (6 + c + 5 * (q + 1)) =
      getRel (PEqualNP.UniformTemplate.round n r m T P) (q + 1)) ∧
    getRel (PEqualNP.UniformTemplate.round n r m (slow c l T) s) l =
      getRel (PEqualNP.UniformTemplate.round n r m T P) T.length := by
  set s' := PEqualNP.UniformTemplate.round n r m (slow c l T) s with hs'
  set LT := PEqualNP.UniformTemplate.round n r m T P with hLT
  have hN : 0 < 2 ^ (n ^ r) := by positivity
  obtain ⟨_, E0⟩ := round_entries n r m (slow c l T) s
  have E : ∀ p, p < l → getRel s' (p + 1) = evalRule n r m s (s'.take p) (ruleAt c T.length l T p) := by
    intro p hp
    rw [← slow_getD hp]
    exact E0 p (by rw [slow_length]; exact hp)
  obtain ⟨_, ET⟩ := round_entries n r m T P
  have v1 : getRel s' 1 = 0 := by
    have h := E 0 (by omega)
    rw [show ruleAt c T.length l T 0 = .prev 1 by simp [ruleAt]] at h
    simp only [evalRule, Nat.reduceAdd, I2] at h
    exact h
  have v2 : getRel s' 2 = 2 ^ (n ^ r) - 1 := by
    have h := E 1 (by omega)
    rw [show ruleAt c T.length l T 1 = .not 1 by simp [ruleAt]] at h
    simp only [evalRule, Nat.reduceAdd] at h
    rw [h, getRel_take (le_refl 1) (le_refl 1), v1, Nat.xor_zero]
  have v3 : getRel s' 3 = if 1 ≤ t then 2 ^ (n ^ r) - 1 else 0 := by
    have h := E 2 (by omega)
    rw [show ruleAt c T.length l T 2 = .prev 2 by simp [ruleAt]] at h
    simp only [evalRule, Nat.reduceAdd] at h
    rw [h, I3]
  have v4 : getRel s' 4 = if t = 0 then 2 ^ (n ^ r) - 1 else 0 := by
    have h := E 3 (by omega)
    rw [show ruleAt c T.length l T 3 = .not 3 by simp [ruleAt]] at h
    simp only [evalRule, Nat.reduceAdd] at h
    rw [h, getRel_take (by norm_num) (le_refl 3), v3]
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht, show 1 ≤ t by omega]
  have v5 : getRel s' 5 = if c ≤ t ∧ (t - c) % c = 0 then 2 ^ (n ^ r) - 1 else 0 := by
    have h := E 4 (by omega)
    rw [show ruleAt c T.length l T 4 = .prev (5 + c) by simp [ruleAt]] at h
    simp only [evalRule, Nat.reduceAdd] at h
    rw [h, I5 c hc le_rfl]
  have vb1 : getRel s' 6 = if t % c = 0 then 2 ^ (n ^ r) - 1 else 0 := by
    have h := E 5 (by omega)
    rw [show ruleAt c T.length l T 5 = .or 5 4 by simp [ruleAt]] at h
    simp only [evalRule, Nat.reduceAdd] at h
    rw [h, getRel_take (by norm_num) (le_refl 5), getRel_take (by norm_num) (by norm_num), v5, v4]
    by_cases ht : t = 0
    · subst ht; simp [show ¬ c ≤ 0 by omega]
    · have key : (c ≤ t ∧ (t - c) % c = 0) ↔ t % c = 0 := by
        constructor
        · rintro ⟨h1, h2⟩
          have e : t = (t - c) + c := by omega
          rw [e, Nat.add_mod_right]; exact h2
        · intro h0
          have h1 : c ≤ t := by
            by_contra h1
            rw [Nat.mod_eq_of_lt (by omega)] at h0
            exact ht h0
          refine ⟨h1, ?_⟩
          have e : t = (t - c) + c := by omega
          rw [e, Nat.add_mod_right] at h0; exact h0
      simp only [key, ht, if_false, Nat.or_zero]
  have vb : ∀ i, 1 ≤ i → i ≤ c → getRel s' (5 + i) =
      if i ≤ t + 1 ∧ (t + 1 - i) % c = 0 then 2 ^ (n ^ r) - 1 else 0 := by
    intro i h1 hi
    rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | h2
    · rw [show (5 : ℕ) + 1 = 6 by rfl, vb1]; simp
    · have h := E (4 + i) (by omega)
      rw [raRing (by omega) (by omega)] at h
      simp only [evalRule] at h
      rw [show 4 + i + 1 = 5 + i by omega] at h
      rw [h, show 4 + i = 5 + (i - 1) by omega, I5 (i - 1) (by omega) (by omega)]
      have e1 : (i - 1 ≤ t) ↔ (i ≤ t + 1) := by omega
      have e2 : t - (i - 1) = t + 1 - i := by omega
      simp only [e1, e2]
  have vnb : getRel s' (6 + c) = if t % c = 0 then 0 else 2 ^ (n ^ r) - 1 := by
    have h := E (5 + c) (by omega)
    rw [raNB hc] at h
    simp only [evalRule] at h
    rw [show 5 + c + 1 = 6 + c by omega] at h
    rw [h, getRel_take (by norm_num) (by omega), vb1]
    split_ifs <;> simp
  have copy : ∀ q, q < T.length → getRel s' (6 + c + 5 * (q + 1)) = getRel LT (q + 1) := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
    intro hq
    have hok := hT q hq
    have hG : ∀ i p p', i < 5 → p = 6 + c + 5 * q + i → p' = p + 1 →
        getRel s' p' = evalRule n r m s (s'.take p) (gad (6 + c) c T q i) := by
      intro i p p' hi hp hp'
      subst hp hp'
      rw [← raGad (l := l) hq hi]
      exact E _ (by omega)
    have cur : ∀ a, 1 ≤ a → a ≤ q →
        getRel (s'.take (6 + c + 5 * q + 4)) (6 + c + 5 * a) = getRel (LT.take q) a := by
      intro a h1 h2
      rw [getRel_take (by omega) (by omega), getRel_take h1 h2]
      have := ih (a - 1) (by omega) (by omega)
      rwa [show a - 1 + 1 = a by omega] at this
    rw [hG 4 (6 + c + 5 * q + 4) _ (by norm_num) rfl (by ring)]
    have hET := ET q (by omega)
    cases hR : T.getD q (.prev 1) with
    | prev j0 =>
      have hj := hok
      rw [hR] at hj
      simp [ok] at hj
      rw [show gad (6 + c) c T q 4 = .or (6 + c + 5 * q + 2) (6 + c + 5 * q + 4) by unfold gad; rw [hR]; rfl]
      simp only [evalRule]
      rw [getRel_take (by omega) (by omega), getRel_take (by omega) (by omega)]
      have h0 := hG 0 (6 + c + 5 * q) (6 + c + 5 * q + 1) (by norm_num) (by ring) rfl
      rw [show gad (6 + c) c T q 0 = .prev (6 + c + 5 * j0) by unfold gad; rw [hR]; rfl] at h0
      simp only [evalRule] at h0
      have h1 := hG 1 (6 + c + 5 * q + 1) (6 + c + 5 * q + 2) (by norm_num) rfl rfl
      rw [show gad (6 + c) c T q 1 = .and (6 + c + 5 * q + 1) 6 by unfold gad; rw [hR]; rfl] at h1
      simp only [evalRule] at h1
      rw [getRel_take (by omega) (le_refl _), getRel_take (by norm_num) (by omega)] at h1
      have h2 := hG 2 (6 + c + 5 * q + 2) (6 + c + 5 * q + 3) (by norm_num) rfl rfl
      rw [show gad (6 + c) c T q 2 = .prev (6 + c + 5 * q + 5) by unfold gad; rw [hR]; rfl] at h2
      simp only [evalRule] at h2
      have h3 := hG 3 (6 + c + 5 * q + 3) (6 + c + 5 * q + 4) (by norm_num) rfl rfl
      rw [show gad (6 + c) c T q 3 = .and (6 + c + 5 * q + 3) (6 + c) by unfold gad; rw [hR]; rfl] at h3
      simp only [evalRule] at h3
      rw [getRel_take (by omega) (le_refl _), getRel_take (by omega) (by omega)] at h3
      have i6 := I6 (j0 - 1) (by omega)
      rw [show j0 - 1 + 1 = j0 by omega] at i6
      have iq := I6 q hq
      rw [show 6 + c + 5 * (q + 1) = 6 + c + 5 * q + 5 by ring] at iq
      rw [h1, h3, h0, h2, i6, iq, vb1, vnb]
      rcases hP with ⟨htc, hPs⟩ | ⟨htc, hPs⟩
      · rw [hET, hR]
        simp only [evalRule, htc, if_true, Nat.and_zero, Nat.or_zero]
        rw [Nat.and_two_pow_sub_one_of_lt_two_pow (getRel_lt hN hb j0), hPs]
      · have hLs : LT = sT := hPs
        rw [hLs]
        simp only [htc, if_false, Nat.and_zero, Nat.zero_or]
        exact Nat.and_two_pow_sub_one_of_lt_two_pow (getRel_lt hN hb (q + 1))
    | E a b =>
      rw [show gad (6 + c) c T q 4 = .E a b by unfold gad; rw [hR]; rfl, hET, hR]
      rfl
    | eq a b =>
      rw [show gad (6 + c) c T q 4 = .eq a b by unfold gad; rw [hR]; rfl, hET, hR]
      rfl
    | lt a b =>
      rw [show gad (6 + c) c T q 4 = .lt a b by unfold gad; rw [hR]; rfl, hET, hR]
      rfl
    | and a b =>
      have hj := hok
      rw [hR] at hj
      simp [ok] at hj
      rw [show gad (6 + c) c T q 4 = .and (6 + c + 5 * a) (6 + c + 5 * b) by unfold gad; rw [hR]; rfl, hET, hR]
      simp only [evalRule]
      rw [cur a (by omega) (by omega), cur b (by omega) (by omega)]
    | or a b =>
      have hj := hok
      rw [hR] at hj
      simp [ok] at hj
      rw [show gad (6 + c) c T q 4 = .or (6 + c + 5 * a) (6 + c + 5 * b) by unfold gad; rw [hR]; rfl, hET, hR]
      simp only [evalRule]
      rw [cur a (by omega) (by omega), cur b (by omega) (by omega)]
    | ex a k =>
      have hj := hok
      rw [hR] at hj
      simp [ok] at hj
      rw [show gad (6 + c) c T q 4 = .ex a (6 + c + 5 * k) by unfold gad; rw [hR]; rfl, hET, hR]
      simp only [evalRule]
      rw [cur k (by omega) (by omega)]
    | not k =>
      have hj := hok
      rw [hR] at hj
      simp [ok] at hj
      rw [show gad (6 + c) c T q 4 = .not (6 + c + 5 * k) by unfold gad; rw [hR]; rfl, hET, hR]
      simp only [evalRule]
      rw [cur k (by omega) (by omega)]
  have vlast : getRel s' l = getRel LT T.length := by
    have h := E (l - 1) (by omega)
    rw [raLast (by omega)] at h
    simp only [evalRule] at h
    rw [getRel_take (by omega) (by omega), Nat.or_self, show l - 1 + 1 = l by omega] at h
    rw [h]
    have := copy (T.length - 1) (by omega)
    rwa [show T.length - 1 + 1 = T.length by omega] at this
  exact ⟨v1, v2, vb, copy, vlast⟩

def Inv (n r m : ℕ) (T : List Rule) (c l t j : ℕ) (s : List ℕ) : Prop :=
  getRel s 1 = 0 ∧ getRel s 2 = (if 1 ≤ t then 2 ^ (n ^ r) - 1 else 0) ∧
  (∀ i, 1 ≤ i → i ≤ c → getRel s (5 + i) = if i ≤ t ∧ (t - i) % c = 0 then 2 ^ (n ^ r) - 1 else 0) ∧
  (∀ q, q < T.length → getRel s (6 + c + 5 * (q + 1)) =
    getRel (iter n r m T j (T.map fun _ => 0)) (q + 1)) ∧
  getRel s l = getRel (iter n r m T j (T.map fun _ => 0)) T.length

theorem inv_step (n r m : ℕ) (o : Bool) (T : List Rule) (c l : ℕ) (hc : 1 ≤ c)
    (hl : 5 * T.length + c + 8 ≤ l) (hL1 : 1 ≤ T.length)
    (hT : ∀ q, q < T.length → ok r T.length o q (T.getD q (.prev 1)) = true) (t j : ℕ)
    (h : Inv n r m T c l t j (iter n r m (slow c l T) t ((slow c l T).map fun _ => 0))) :
    (t % c = 0 → Inv n r m T c l (t + 1) (j + 1)
      (iter n r m (slow c l T) (t + 1) ((slow c l T).map fun _ => 0))) ∧
    (t % c ≠ 0 → 1 ≤ j → Inv n r m T c l (t + 1) j
      (iter n r m (slow c l T) (t + 1) ((slow c l T).map fun _ => 0))) := by
  obtain ⟨I2, I3, I5, I6, _⟩ := h
  have hb := iter_lt n r m T j (T.map fun _ => 0) (by simp)
  constructor
  · intro htc
    obtain ⟨a, b, d, e, f⟩ := step n r m o T c l hc hl hL1 hT _ _ _ t (Or.inl ⟨htc, rfl⟩) hb I2 I3 I5 I6
    unfold Inv
    rw [iter_succ' n r m (slow c l T), iter_succ' n r m T]
    exact ⟨a, by rw [b, if_pos (by omega)], d, e, f⟩
  · intro htc hj
    have hPs : PEqualNP.UniformTemplate.round n r m T (iter n r m T (j - 1) (T.map fun _ => 0)) =
        iter n r m T j (T.map fun _ => 0) := by
      rw [← iter_succ', Nat.sub_add_cancel hj]
    obtain ⟨a, b, d, e, f⟩ := step n r m o T c l hc hl hL1 hT _ _ _ t (Or.inr ⟨htc, hPs⟩) hb I2 I3 I5 I6
    unfold Inv
    rw [iter_succ' n r m (slow c l T)]
    rw [hPs] at e f
    exact ⟨a, by rw [b, if_pos (by omega)], d, e, f⟩

theorem inv_all (n r m : ℕ) (o : Bool) (T : List Rule) (c l : ℕ) (hc : 1 ≤ c)
    (hl : 5 * T.length + c + 8 ≤ l) (hL1 : 1 ≤ T.length)
    (hT : ∀ q, q < T.length → ok r T.length o q (T.getD q (.prev 1)) = true) :
    ∀ k, Inv n r m T c l (c * k) k (iter n r m (slow c l T) (c * k) ((slow c l T).map fun _ => 0)) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.mul_zero]
    refine ⟨?_, ?_, fun i hi _ => ?_, fun q _ => ?_, ?_⟩
    · simp only [iter, getRel_zeros]
    · simp only [iter, getRel_zeros]
      rw [if_neg (by omega)]
    · simp only [iter, getRel_zeros]
      rw [if_neg (fun h => absurd h.1 (by omega))]
    · simp only [iter, getRel_zeros]
    · simp only [iter, getRel_zeros]
  | succ k ih =>
    have h1 := (inv_step n r m o T c l hc hl hL1 hT (c * k) k ih).1 (Nat.mul_mod_right c k)
    have hrun : ∀ s, 1 ≤ s → s ≤ c → Inv n r m T c l (c * k + s) (k + 1)
        (iter n r m (slow c l T) (c * k + s) ((slow c l T).map fun _ => 0)) := by
      intro s
      induction s with
      | zero => intro h; omega
      | succ s ihs =>
        intro _ hs2
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · subst h0; exact h1
        · have hmod : (c * k + s) % c ≠ 0 := by
            rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
          exact (inv_step n r m o T c l hc hl hL1 hT (c * k + s) (k + 1) (ihs h0 (by omega))).2 hmod (by omega)
    have := hrun c hc le_rfl
    rwa [show c * k + c = c * (k + 1) by ring] at this

end PEqualNP.Outside.L_lib_24643

theorem PEqualNP.Outside.L_lib_24643 : (
  ∀ (r : ℕ) (o : Bool) (T : List PEqualNP.UniformTemplate.Rule) (c l : ℕ), PEqualNP.UniformTemplate.WellFormed r o T = true → 1 ≤ c → 5 * T.length + c + 8 ≤ l →
    ∃ S : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o S = true ∧ S.length = l ∧
      ∀ n m k : ℕ, 1 ≤ n →
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m S (c * k) (S.map fun _ => 0)) S.length =
        PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) T.length
  ) := by
  intro r o T c l hT hc hl
  have hT' := hT
  unfold PEqualNP.UniformTemplate.WellFormed at hT'
  rw [Bool.and_eq_true, PEqualNP.Outside.L_lib_24643.wfAux_iff] at hT'
  obtain ⟨hne, hw⟩ := hT'
  have hL1 : 1 ≤ T.length := by
    cases T with
    | nil => simp at hne
    | cons _ _ => simp
  refine ⟨PEqualNP.Outside.L_lib_24643.slow c l T, PEqualNP.Outside.L_lib_24643.slow_wf r o T c l hT hc hl,
    PEqualNP.Outside.L_lib_24643.slow_length c l T, ?_⟩
  intro n m k _
  have := (PEqualNP.Outside.L_lib_24643.inv_all n r m o T c l hc hl hL1
    (fun q hq => by simpa using hw q hq) k).2.2.2.2
  rw [PEqualNP.Outside.L_lib_24643.slow_length]
  exact this

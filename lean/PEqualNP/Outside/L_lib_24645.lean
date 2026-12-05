import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24645

open PEqualNP.UniformTemplate

def good (r : ℕ) (o : Bool) (d j : ℕ) : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .eq a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .lt a b => o && decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .and i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .or i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | .ex a i => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ i ∧ i ≤ j)
  | .prev i => decide (1 ≤ i ∧ i ≤ d)

lemma wfAux_cons (r d : ℕ) (o : Bool) (j : ℕ) (x : Rule) (l : List Rule) :
    wfAux r d o j (x :: l) = (good r o d j x && wfAux r d o (j+1) l) := by
  cases x <;> rfl

lemma wfAux_iff (r d : ℕ) (o : Bool) (l : List Rule) : ∀ j,
    wfAux r d o j l = true ↔ ∀ i rl, l[i]? = some rl → good r o d (j+i) rl = true := by
  induction l with
  | nil => intro j; simp [wfAux]
  | cons x l ih =>
    intro j
    rw [wfAux_cons, Bool.and_eq_true, ih (j+1)]
    constructor
    · rintro ⟨h1, h2⟩ i rl hi
      cases i with
      | zero => simp at hi; subst hi; simpa using h1
      | succ i =>
        simp at hi
        have := h2 i rl hi
        rwa [show j + (i+1) = j+1+i by omega]
    · intro h
      refine ⟨by simpa using h 0 x (by simp), fun i rl hi => ?_⟩
      have := h (i+1) rl (by simpa using hi)
      rwa [show j+1+i = j + (i+1) by omega]

def WF (r : ℕ) (o : Bool) (T : List Rule) : Prop :=
  ∀ i rl, T[i]? = some rl → good r o T.length i rl = true

lemma WellFormed_iff (r : ℕ) (o : Bool) (T : List Rule) :
    WellFormed r o T = true ↔ T ≠ [] ∧ WF r o T := by
  unfold WellFormed WF
  rw [Bool.and_eq_true, wfAux_iff]
  simp

lemma round_snoc (n r m : ℕ) (l : List Rule) (x : Rule) (prv : List ℕ) :
    round n r m (l ++ [x]) prv = round n r m l prv ++ [evalRule n r m prv (round n r m l prv) x] := by
  unfold PEqualNP.UniformTemplate.round
  rw [List.foldl_append]
  rfl

lemma round_length (n r m : ℕ) (l : List Rule) (prv : List ℕ) :
    (round n r m l prv).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => simp [round_snoc, ih]

lemma round_get (n r m : ℕ) (l : List Rule) (prv : List ℕ) :
    ∀ j rl, l[j]? = some rl →
      getRel (round n r m l prv) (j+1) = evalRule n r m prv ((round n r m l prv).take j) rl := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    intro j rl h
    have hlen := round_length n r m l prv
    rw [round_snoc]
    unfold getRel
    simp only [Nat.add_sub_cancel]
    rcases lt_trichotomy j l.length with hj | hj | hj
    · rw [List.getElem?_append_left hj] at h
      have := ih j rl h
      unfold getRel at this
      simp only [Nat.add_sub_cancel] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, this, List.take_append_of_le_length (by omega)]
    · subst hj
      simp at h
      subst h
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp [hlen]
    · rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h

lemma getRel_take (l : List ℕ) (i j : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ j) :
    getRel (l.take j) i = getRel l i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

lemma sol (n r m : ℕ) (o : Bool) (T : List Rule) (hT : WF r o T) (prv : List ℕ)
    (j : ℕ) (rl : Rule) (h : T[j]? = some rl) :
    getRel (round n r m T prv) (j+1) = evalRule n r m prv (round n r m T prv) rl := by
  rw [round_get n r m T prv j rl h]
  have hg := hT j rl h
  cases rl <;> simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg <;>
    simp only [evalRule]
  · rw [getRel_take _ _ _ hg.1.1 hg.1.2, getRel_take _ _ _ hg.2.1 hg.2.2]
  · rw [getRel_take _ _ _ hg.1.1 hg.1.2, getRel_take _ _ _ hg.2.1 hg.2.2]
  · rw [getRel_take _ _ _ hg.2.1 hg.2.2]
  · rw [getRel_take _ _ _ hg.1 hg.2]

def st (n r m : ℕ) (T : List Rule) : ℕ → List ℕ
  | 0 => T.map fun _ => 0
  | R+1 => round n r m T (st n r m T R)

lemma iter_st (n r m : ℕ) (T : List Rule) (k : ℕ) : ∀ j,
    iter n r m T k (st n r m T j) = st n r m T (j+k) := by
  induction k with
  | zero => intro j; rfl
  | succ k ih =>
    intro j
    show iter n r m T k (st n r m T (j+1)) = _
    rw [ih (j+1)]
    congr 1
    omega

lemma answer_eq (n r m : ℕ) (T : List Rule) :
    answer n r m T = (getRel (st n r m T (T.length * n^r)) T.length == 2^(n^r) - 1) := by
  have := iter_st n r m T (T.length * n^r) 0
  rw [Nat.zero_add] at this
  rw [← this]
  rfl

lemma getRel_zero (n r m : ℕ) (T : List Rule) (i : ℕ) : getRel (st n r m T 0) i = 0 := by
  unfold getRel st
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[i-1]? <;> rfl

lemma foldl_lt (N : ℕ) (p : ℕ → Bool) (l : List ℕ) (hl : ∀ t ∈ l, t < N) :
    ∀ acc, acc < 2^N → l.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) acc < 2^N := by
  induction l with
  | nil => intro acc h; simpa using h
  | cons x l ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    split
    · apply Nat.or_lt_two_pow h
      rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right (by omega) (hl x List.mem_cons_self)
    · exact h

lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2^N := by
  unfold maskOf
  exact foldl_lt N p _ (fun t ht => List.mem_range.1 ht) 0 (Nat.two_pow_pos N)

lemma evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hp : ∀ i, getRel prv i < 2^(n^r)) (hc : ∀ i, getRel cur i < 2^(n^r)) :
    evalRule n r m prv cur rl < 2^(n^r) := by
  cases rl <;> simp only [evalRule]
  · exact maskOf_lt _ _
  · exact maskOf_lt _ _
  · exact maskOf_lt _ _
  · exact Nat.and_lt_two_pow _ (hc _)
  · exact Nat.or_lt_two_pow (hc _) (hc _)
  · exact maskOf_lt _ _
  · refine Nat.xor_lt_two_pow ?_ (hc _)
    have := Nat.two_pow_pos (n^r)
    omega
  · exact hp _

lemma round_lt (n r m : ℕ) (T : List Rule) (prv : List ℕ)
    (hp : ∀ i, getRel prv i < 2^(n^r)) : ∀ i, getRel (round n r m T prv) i < 2^(n^r) := by
  induction T using List.reverseRecOn with
  | nil =>
    intro i
    show getRel [] i < _
    simp [getRel, Nat.two_pow_pos]
  | append_singleton l x ih =>
    intro i
    rw [round_snoc]
    unfold getRel
    rw [List.getD_eq_getElem?_getD, List.getElem?_append]
    split
    · rw [← List.getD_eq_getElem?_getD]; exact ih i
    · rw [List.getElem?_singleton]
      split
      · exact evalRule_lt _ _ _ _ _ _ hp ih
      · exact Nat.two_pow_pos _

lemma st_lt (n r m : ℕ) (T : List Rule) (R : ℕ) : ∀ i, getRel (st n r m T R) i < 2^(n^r) := by
  induction R with
  | zero => intro i; rw [getRel_zero]; exact Nat.two_pow_pos _
  | succ R ih => exact round_lt n r m T _ ih

lemma full_and (N x : ℕ) (h : x < 2^N) : (2^N - 1) &&& x = x := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

lemma or_compl (N x : ℕ) (h : x < 2^N) : x ||| ((2^N - 1) ^^^ x) = 2^N - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < N
  · simp [hi]
  · have : x.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, this]

lemma and_beq_full (N x y : ℕ) (hx : x < 2^N) (hy : y < 2^N) :
    ((x &&& y) == 2^N - 1) = ((x == 2^N - 1) && (y == 2^N - 1)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    have h1 : x &&& y ≤ x := Nat.and_le_left
    have h2 : x &&& y ≤ y := Nat.and_le_right
    omega
  · rintro ⟨h1, h2⟩
    subst h1 h2
    exact Nat.and_self _

def hdr (k : ℕ) : List Rule :=
  [.prev 1, .not 1, .or 1 2, .prev 3, .not 4, .prev (6+k), .or 5 6]
    ++ (List.range (k-1)).map (fun j => Rule.prev (7+j)) ++ [.not (6+k)]

def tr (h : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i j => .and (h+5*(i-1)+1) (h+5*(j-1)+1)
  | .or i j => .or (h+5*(i-1)+1) (h+5*(j-1)+1)
  | .not i => .not (h+5*(i-1)+1)
  | .ex a i => .ex a (h+5*(i-1)+1)
  | .prev i => .prev (h+5*i)

def blk (k b : ℕ) (rl : Rule) : List Rule :=
  [rl, .and (6+k) (b+1), .prev (b+5), .and (7+k) (b+3), .or (b+2) (b+4)]

def body (k : ℕ) : ℕ → List Rule → List Rule
  | _, [] => []
  | b, rl :: rest => blk k b (tr (k+7) rl) ++ body k (b+5) rest

def slow (k : ℕ) (T : List Rule) : List Rule := hdr k ++ body k (k+7) T

lemma hdr_length (k : ℕ) (hk : 1 ≤ k) : (hdr k).length = k+7 := by
  simp [hdr]; omega

lemma body_length (k : ℕ) (T : List Rule) : ∀ b, (body k b T).length = 5 * T.length := by
  induction T with
  | nil => intro b; rfl
  | cons x T ih => intro b; simp [body, blk, ih]; omega

lemma slow_length (k : ℕ) (hk : 1 ≤ k) (T : List Rule) :
    (slow k T).length = k + 7 + 5 * T.length := by
  simp [slow, hdr_length k hk, body_length]

lemma body_get (k : ℕ) (T : List Rule) : ∀ b i c rl, T[i]? = some rl → c < 5 →
    (body k b T)[5*i+c]? = (blk k (b+5*i) (tr (k+7) rl))[c]? := by
  induction T with
  | nil => intro b i c rl h; simp at h
  | cons x T ih =>
    intro b i c rl h hc
    have hl : (blk k b (tr (k+7) x)).length = 5 := rfl
    cases i with
    | zero =>
      simp at h
      subst h
      simp only [body, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i =>
      simp at h
      simp only [body]
      rw [List.getElem?_append_right (by omega), hl,
        show 5*(i+1)+c-5 = 5*i+c by omega, ih (b+5) i c rl h hc,
        show b+5+5*i = b+5*(i+1) by omega]

lemma slow_get_body (k : ℕ) (hk : 1 ≤ k) (T : List Rule) (i c : ℕ) (rl : Rule)
    (h : T[i]? = some rl) (hc : c < 5) :
    (slow k T)[k+7+5*i+c]? = (blk k (k+7+5*i) (tr (k+7) rl))[c]? := by
  unfold slow
  rw [List.getElem?_append_right (by rw [hdr_length k hk]; omega), hdr_length k hk,
    show k+7+5*i+c-(k+7) = 5*i+c by omega]
  exact body_get k T (k+7) i c rl h hc

lemma slow_get_hdr (k : ℕ) (hk : 1 ≤ k) (T : List Rule) (j : ℕ) (hj : j < k+7) :
    (slow k T)[j]? = (hdr k)[j]? := by
  unfold slow
  rw [List.getElem?_append_left (by rw [hdr_length k hk]; omega)]

lemma hdr_first (k j : ℕ) (hj : j < 7) :
    (hdr k)[j]? = ([.prev 1, .not 1, .or 1 2, .prev 3, .not 4, .prev (6+k), .or 5 6] : List Rule)[j]? := by
  unfold hdr
  rw [List.append_assoc, List.getElem?_append_left (by simpa using hj)]

lemma hdr_ring (k t : ℕ) (ht : t < k-1) : (hdr k)[7+t]? = some (.prev (7+t)) := by
  unfold hdr
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp [ht]

lemma hdr_last (k : ℕ) (hk : 1 ≤ k) : (hdr k)[6+k]? = some (.not (6+k)) := by
  unfold hdr
  rw [List.getElem?_append_right (by simp; omega)]
  simp [show 6+k - (k-1+7) = 0 by omega]

lemma slow_cases (k : ℕ) (hk : 1 ≤ k) (T : List Rule) (j : ℕ) (rl : Rule)
    (h : (slow k T)[j]? = some rl) :
    (j < 7 ∧ ([.prev 1, .not 1, .or 1 2, .prev 3, .not 4, .prev (6+k), .or 5 6] : List Rule)[j]? = some rl)
    ∨ (∃ t, t < k-1 ∧ j = 7+t ∧ rl = .prev (7+t))
    ∨ (j = 6+k ∧ rl = .not (6+k))
    ∨ (∃ i c x, T[i]? = some x ∧ c < 5 ∧ j = k+7+5*i+c ∧
        (blk k (k+7+5*i) (tr (k+7) x))[c]? = some rl) := by
  have hlt : j < (slow k T).length := (List.getElem?_eq_some_iff.1 h).1
  rw [slow_length k hk] at hlt
  by_cases h1 : j < 7
  · left
    refine ⟨h1, ?_⟩
    rw [slow_get_hdr k hk T j (by omega), hdr_first k j h1] at h
    exact h
  by_cases h2 : j < 6+k
  · right; left
    refine ⟨j-7, by omega, by omega, ?_⟩
    rw [slow_get_hdr k hk T j (by omega), show j = 7+(j-7) by omega, hdr_ring k (j-7) (by omega)] at h
    exact (Option.some.inj h).symm
  by_cases h3 : j = 6+k
  · right; right; left
    refine ⟨h3, ?_⟩
    rw [slow_get_hdr k hk T j (by omega), h3, hdr_last k hk] at h
    exact (Option.some.inj h).symm
  right; right; right
  have hi : (j-(k+7))/5 < T.length := by omega
  refine ⟨(j-(k+7))/5, (j-(k+7))%5, T[(j-(k+7))/5], List.getElem?_eq_getElem hi,
    by omega, by omega, ?_⟩
  rw [← slow_get_body k hk T _ _ _ (List.getElem?_eq_getElem hi) (by omega),
    show k+7+5*((j-(k+7))/5) + (j-(k+7))%5 = j by omega]
  exact h

lemma slow_wf (r : ℕ) (o : Bool) (k : ℕ) (hk : 1 ≤ k) (T : List Rule) (hT : WF r o T)
    (hne : 1 ≤ T.length) : WF r o (slow k T) := by
  intro j rl h
  have hL := slow_length k hk T
  rcases slow_cases k hk T j rl h with ⟨hj, h'⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨i, c, x, hx, hc, rfl, h'⟩
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at h' <;> subst h' <;> simp [good] <;> omega
  · simp [good]; omega
  · simp [good]; omega
  · have hi : i < T.length := (List.getElem?_eq_some_iff.1 hx).1
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · simp [blk] at h'
      subst h'
      have hg := hT i x hx
      cases x <;> simp only [good, tr, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
      · exact hg
      · exact hg
      · exact hg
      · omega
      · omega
      · exact ⟨hg.1, by omega⟩
      · omega
      · omega
    all_goals
      simp [blk] at h'
      subst h'
      simp [good]
      try omega

lemma mod_step (k q : ℕ) (hk : 1 ≤ k) :
    (q+1) % k = if q % k = k-1 then 0 else q % k + 1 := by
  have h1 : q % k < k := Nat.mod_lt _ (by omega)
  rw [← Nat.mod_add_mod]
  split
  · rw [show q % k + 1 = k by omega, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

structure Inv (n r m k : ℕ) (T : List Rule) (R : ℕ) : Prop where
  one : getRel (st n r m (slow k T) R) 3 = if 1 ≤ R then 2^(n^r)-1 else 0
  ring : ∀ j, 1 ≤ j → j ≤ k → getRel (st n r m (slow k T) R) (6+j) =
    if 1 ≤ R ∧ (R-1) % k = j-1 then 2^(n^r)-1 else 0
  reg : ∀ i, 1 ≤ i → i ≤ T.length →
    getRel (st n r m (slow k T) R) (k+7+5*i) = getRel (st n r m T (R/k)) i

lemma inv (n r m : ℕ) (o : Bool) (k : ℕ) (hk : 1 ≤ k) (T : List Rule) (hT : WF r o T)
    (hne : 1 ≤ T.length) (R : ℕ) : Inv n r m k T R := by
  induction R with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [getRel_zero]; simp
    · intro j _ _; rw [getRel_zero]; simp
    · intro i _ _; rw [getRel_zero, Nat.zero_div, getRel_zero]
  | succ R ih =>
    have hS := slow_wf r o k hk T hT hne
    have hb : ∀ i, getRel (st n r m (slow k T) R) i < 2^(n^r) := st_lt _ _ _ _ _
    have hb' : ∀ i, getRel (st n r m (slow k T) (R+1)) i < 2^(n^r) := st_lt _ _ _ _ _
    have key : ∀ j rl, (slow k T)[j]? = some rl → getRel (st n r m (slow k T) (R+1)) (j+1) =
        evalRule n r m (st n r m (slow k T) R) (st n r m (slow k T) (R+1)) rl :=
      fun j rl h => sol n r m o _ hS _ j rl h
    have hh : ∀ j rl, j < 7 →
        ([.prev 1, .not 1, .or 1 2, .prev 3, .not 4, .prev (6+k), .or 5 6] : List Rule)[j]? = some rl →
        getRel (st n r m (slow k T) (R+1)) (j+1) =
        evalRule n r m (st n r m (slow k T) R) (st n r m (slow k T) (R+1)) rl := by
      intro j rl hj h
      apply key
      rw [slow_get_hdr k hk T j (by omega), hdr_first k j hj]
      exact h
    have v2 := hh 1 (.not 1) (by omega) rfl
    have v3 := hh 2 (.or 1 2) (by omega) rfl
    have v4 := hh 3 (.prev 3) (by omega) rfl
    have v5 := hh 4 (.not 4) (by omega) rfl
    have v6 := hh 5 (.prev (6+k)) (by omega) rfl
    have v7 := hh 6 (.or 5 6) (by omega) rfl
    simp only [evalRule, Nat.reduceAdd] at v2 v3 v4 v5 v6 v7
    have one' : getRel (st n r m (slow k T) (R+1)) 3 = 2^(n^r)-1 := by
      rw [v3, v2]
      exact or_compl _ _ (hb' 1)
    have ring' : ∀ j, 1 ≤ j → j ≤ k → getRel (st n r m (slow k T) (R+1)) (6+j) =
        if R % k = j-1 then 2^(n^r)-1 else 0 := by
      intro j hj1 hjk
      by_cases hj : j = 1
      · subst hj
        simp only [Nat.reduceAdd, Nat.sub_self]
        rw [v7, v5, v6, v4, ih.one, ih.ring k hk (le_refl _)]
        rcases Nat.eq_zero_or_pos R with h0 | h0
        · subst h0; simp
        · obtain ⟨q, rfl⟩ : ∃ q, R = q+1 := ⟨R-1, by omega⟩
          have hq : q % k < k := Nat.mod_lt _ (by omega)
          have e : ((q+1) % k = 0) ↔ (q % k = k-1) := by
            rw [mod_step k q hk]; split <;> omega
          simp [e]
      · have hget : (slow k T)[7+(j-2)]? = some (.prev (7+(j-2))) := by
          rw [slow_get_hdr k hk T _ (by omega), hdr_ring k (j-2) (by omega)]
        have v := key _ _ hget
        simp only [evalRule] at v
        rw [show 6+j = 7+(j-2)+1 by omega, v, show 7+(j-2) = 6+(j-1) by omega,
          ih.ring (j-1) (by omega) (by omega)]
        refine if_congr ?_ rfl rfl
        rcases Nat.eq_zero_or_pos R with h0 | h0
        · subst h0; simp; omega
        · obtain ⟨q, rfl⟩ : ∃ q, R = q+1 := ⟨R-1, by omega⟩
          have hq : q % k < k := Nat.mod_lt _ (by omega)
          rw [mod_step k q hk, Nat.add_sub_cancel]
          split <;> omega
    refine ⟨by rw [one']; simp, ?_, ?_⟩
    · intro j hj1 hjk
      rw [ring' j hj1 hjk]
      simp
    · intro i hi1 hia

      have new : ∀ i x, T[i]? = some x →
          getRel (st n r m (slow k T) (R+1)) (k+7+5*i+1) = getRel (st n r m T (R/k+1)) (i+1) := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i IH =>
          intro x hx
          have hi : i < T.length := (List.getElem?_eq_some_iff.1 hx).1
          have hget : (slow k T)[k+7+5*i]? = some (tr (k+7) x) := by
            have := slow_get_body k hk T i 0 x hx (by omega)
            simpa [blk] using this
          rw [key _ _ hget]
          rw [show st n r m T (R/k+1) = round n r m T (st n r m T (R/k)) from rfl,
            sol n r m o T hT _ i x hx]
          rw [show round n r m T (st n r m T (R/k)) = st n r m T (R/k+1) from rfl]
          have ref : ∀ e, 1 ≤ e → e ≤ i →
              getRel (st n r m (slow k T) (R+1)) (k+7+5*(e-1)+1) = getRel (st n r m T (R/k+1)) e := by
            intro e he1 hei
            have := IH (e-1) (by omega) _ (List.getElem?_eq_getElem (show e-1 < T.length by omega))
            rwa [show e-1+1 = e by omega] at this
          have hg := hT i x hx
          cases x <;> simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg <;>
            simp only [tr, evalRule]
          · rw [ref _ hg.1.1 hg.1.2, ref _ hg.2.1 hg.2.2]
          · rw [ref _ hg.1.1 hg.1.2, ref _ hg.2.1 hg.2.2]
          · rw [ref _ hg.2.1 hg.2.2]
          · rw [ref _ hg.1 hg.2]
          · exact ih.reg _ hg.1 hg.2
      obtain ⟨i0, rfl⟩ : ∃ i0, i = i0+1 := ⟨i-1, by omega⟩
      have hx : T[i0]? = some T[i0] := List.getElem?_eq_getElem (by omega)
      have g : ∀ c rl, c < 5 → (blk k (k+7+5*i0) (tr (k+7) T[i0]))[c]? = some rl →
          getRel (st n r m (slow k T) (R+1)) (k+7+5*i0+c+1) =
          evalRule n r m (st n r m (slow k T) R) (st n r m (slow k T) (R+1)) rl := by
        intro c rl hc h
        apply key
        rw [slow_get_body k hk T i0 c _ hx hc]
        exact h
      have w1 := g 1 _ (by omega) rfl
      have w2 := g 2 _ (by omega) rfl
      have w3 := g 3 _ (by omega) rfl
      have w4 := g 4 _ (by omega) rfl
      simp only [evalRule] at w1 w2 w3 w4
      have tick := ring' k hk (le_refl _)
      have vnot := key _ _ (by rw [slow_get_hdr k hk T (6+k) (by omega), hdr_last k hk])
      simp only [evalRule] at vnot
      rw [show 6+k+1 = 7+k by omega, tick] at vnot
      rw [show k+7+5*(i0+1) = k+7+5*i0+4+1 by omega, w4,
        show k+7+5*i0+2 = k+7+5*i0+1+1 by omega, w1,
        show k+7+5*i0+4 = k+7+5*i0+3+1 by omega, w3,
        show k+7+5*i0+3 = k+7+5*i0+2+1 by omega, w2,
        show k+7+5*i0+5 = k+7+5*(i0+1) by omega,
        ih.reg (i0+1) hi1 hia, new i0 _ hx, tick, vnot]
      have hv : getRel (st n r m T (R/k+1)) (i0+1) < 2^(n^r) := st_lt _ _ _ _ _ _
      have hw : getRel (st n r m T (R/k)) (i0+1) < 2^(n^r) := st_lt _ _ _ _ _ _
      have hdiv : (R+1)/k = R/k + if R % k = k-1 then 1 else 0 := by
        rw [Nat.succ_div]
        congr 1
        refine if_congr ?_ rfl rfl
        rw [Nat.dvd_iff_mod_eq_zero, mod_step k R hk]
        have : R % k < k := Nat.mod_lt _ (by omega)
        split <;> omega
      rw [hdiv]
      by_cases ht : R % k = k-1
      · simp only [if_pos ht, Nat.xor_self, Nat.zero_and, Nat.or_zero]
        exact full_and _ _ hv
      · simp only [if_neg ht, Nat.zero_and, Nat.zero_or, Nat.xor_zero, Nat.add_zero]
        exact full_and _ _ hw

lemma slow_spec (n r m : ℕ) (o : Bool) (k : ℕ) (hk : 1 ≤ k) (T : List Rule) (hT : WF r o T)
    (hne : 1 ≤ T.length) (t : ℕ) :
    getRel (st n r m (slow k T) (k*t)) (slow k T).length = getRel (st n r m T t) T.length := by
  rw [slow_length k hk, (inv n r m o k hk T hT hne (k*t)).reg _ hne (le_refl _),
    Nat.mul_div_cancel_left t (by omega : 0 < k)]

def shift (d : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i j => .and (d+i) (d+j)
  | .or i j => .or (d+i) (d+j)
  | .not i => .not (d+i)
  | .ex a i => .ex a (d+i)
  | .prev i => .prev (d+i)

lemma shift_zero (x : Rule) : shift 0 x = x := by
  cases x <;> simp [shift]

lemma good_shift (r : ℕ) (o : Bool) (d d' j off : ℕ) (x : Rule) (h : good r o d j x = true)
    (hd : off + d ≤ d') : good r o d' (off+j) (shift off x) = true := by
  cases x <;> simp only [good, shift, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  · exact h
  · exact h
  · exact h
  · omega
  · omega
  · exact ⟨h.1, by omega⟩
  · omega
  · omega

lemma embed (n r m : ℕ) (o : Bool) (X C : List Rule) (off : ℕ) (hX : WF r o X) (hC : WF r o C)
    (he : ∀ j x, X[j]? = some x → C[off+j]? = some (shift off x)) (R : ℕ) :
    ∀ j, 1 ≤ j → j ≤ X.length → getRel (st n r m C R) (off+j) = getRel (st n r m X R) j := by
  induction R with
  | zero => intro j _ _; rw [getRel_zero, getRel_zero]
  | succ R ih =>
    have new : ∀ i x, X[i]? = some x →
        getRel (st n r m C (R+1)) (off+i+1) = getRel (st n r m X (R+1)) (i+1) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i IH =>
        intro x hx
        have hi : i < X.length := (List.getElem?_eq_some_iff.1 hx).1
        have a := sol n r m o C hC (st n r m C R) _ _ (he i x hx)
        have b := sol n r m o X hX (st n r m X R) _ _ hx
        change getRel (st n r m C (R+1)) (off+i+1) =
          evalRule n r m (st n r m C R) (st n r m C (R+1)) (shift off x) at a
        change getRel (st n r m X (R+1)) (i+1) =
          evalRule n r m (st n r m X R) (st n r m X (R+1)) x at b
        rw [a, b]
        have ref : ∀ e, 1 ≤ e → e ≤ i →
            getRel (st n r m C (R+1)) (off+e) = getRel (st n r m X (R+1)) e := by
          intro e he1 hei
          have := IH (e-1) (by omega) _ (List.getElem?_eq_getElem (show e-1 < X.length by omega))
          rwa [show off+(e-1)+1 = off+e by omega, show e-1+1 = e by omega] at this
        have hg := hX i x hx
        cases x <;> simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg <;>
          simp only [shift, evalRule]
        · rw [ref _ hg.1.1 hg.1.2, ref _ hg.2.1 hg.2.2]
        · rw [ref _ hg.1.1 hg.1.2, ref _ hg.2.1 hg.2.2]
        · rw [ref _ hg.2.1 hg.2.2]
        · rw [ref _ hg.1 hg.2]
        · exact ih _ hg.1 hg.2
    intro j hj1 hj2
    have := new (j-1) _ (List.getElem?_eq_getElem (show j-1 < X.length by omega))
    rwa [show off+(j-1)+1 = off+j by omega, show j-1+1 = j by omega] at this

lemma main (r : ℕ) (o : Bool) (A B : List Rule) (hA : WellFormed r o A = true)
    (hB : WellFormed r o B = true) :
    ∃ C : List Rule, WellFormed r o C = true ∧ C.length ≤ 441 * A.length * B.length ∧
      ∀ n m : ℕ, 1 ≤ n → answer n r m C = (answer n r m A && answer n r m B) := by
  rw [WellFormed_iff] at hA hB
  obtain ⟨hAne, hA⟩ := hA
  obtain ⟨hBne, hB⟩ := hB
  have ha : 1 ≤ A.length := List.length_pos_iff.2 hAne
  have hb : 1 ≤ B.length := List.length_pos_iff.2 hBne
  generalize haa : A.length = a at *
  generalize hbb : B.length = b at *
  have k21 : 1 ≤ 21 := by omega
  have ka : 1 ≤ 21 * a := by omega
  have kb : 1 ≤ 21 * b := by omega
  have lA1 : (slow 21 A).length = 28 + 5 * a := by rw [slow_length _ k21, haa]
  have lB1 : (slow 21 B).length = 28 + 5 * b := by rw [slow_length _ k21, hbb]
  have wA1 := slow_wf r o 21 k21 A hA (by omega)
  have wB1 := slow_wf r o 21 k21 B hB (by omega)
  have wX := slow_wf r o (21*b) kb _ wA1 (by omega)
  have wY := slow_wf r o (21*a) ka _ wB1 (by omega)
  have lX : (slow (21*b) (slow 21 A)).length = 21*b + 147 + 25*a := by
    rw [slow_length _ kb, lA1]; omega
  have lY : (slow (21*a) (slow 21 B)).length = 21*a + 147 + 25*b := by
    rw [slow_length _ ka, lB1]; omega
  have sA : ∀ n m, getRel (st n r m (slow (21*b) (slow 21 A)) ((21*b) * (21 * (a * n^r))))
      (slow (21*b) (slow 21 A)).length = getRel (st n r m A (a * n^r)) a := by
    intro n m
    rw [slow_spec n r m o (21*b) kb _ wA1 (by omega),
      slow_spec n r m o 21 k21 A hA (by omega), haa]
  have sB : ∀ n m, getRel (st n r m (slow (21*a) (slow 21 B)) ((21*a) * (21 * (b * n^r))))
      (slow (21*a) (slow 21 B)).length = getRel (st n r m B (b * n^r)) b := by
    intro n m
    rw [slow_spec n r m o (21*a) ka _ wB1 (by omega),
      slow_spec n r m o 21 k21 B hB (by omega), hbb]
  generalize slow (21*b) (slow 21 A) = X at *
  generalize slow (21*a) (slow 21 B) = Y at *
  have hab1 : a ≤ a * b := Nat.le_mul_of_pos_right a hb
  have hab2 : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  have hab3 : 1 ≤ a * b := le_trans ha hab1
  have hL : 441 * a * b = 441 * (a * b) := by ring
  have hsize : X.length + Y.length + 1 ≤ 441 * a * b := by omega
  obtain ⟨p, hp⟩ : ∃ p, 441 * a * b = X.length + Y.length + p + 1 :=
    ⟨441 * a * b - (X.length + Y.length + 1), by omega⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = X ++ Y.map (shift X.length) ++ List.replicate p (Rule.prev 1)
      ++ [Rule.and X.length (X.length + Y.length)] := ⟨_, rfl⟩
  have lC : C.length = 441 * a * b := by
    rw [hCdef, hp]; simp; omega
  have hXpos : 1 ≤ X.length := by omega
  have hYpos : 1 ≤ Y.length := by omega
  have eX : ∀ j x, X[j]? = some x → C[0+j]? = some (shift 0 x) := by
    intro j x h
    have hj : j < X.length := (List.getElem?_eq_some_iff.1 h).1
    rw [Nat.zero_add, shift_zero, hCdef, List.append_assoc, List.append_assoc,
      List.getElem?_append_left hj]
    exact h
  have eY : ∀ j x, Y[j]? = some x → C[X.length+j]? = some (shift X.length x) := by
    intro j x h
    have hj : j < Y.length := (List.getElem?_eq_some_iff.1 h).1
    rw [hCdef, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, h]
    rfl
  have eLast : C[X.length + Y.length + p]? = some (Rule.and X.length (X.length + Y.length)) := by
    rw [hCdef, List.getElem?_append_right (by simp; omega)]
    simp [Nat.add_assoc]
  have wC : WF r o C := by
    intro j x h
    have hj : j < C.length := (List.getElem?_eq_some_iff.1 h).1
    by_cases h1 : j < X.length
    · have hx := List.getElem?_eq_getElem h1
      have := eX j _ hx
      rw [Nat.zero_add, shift_zero] at this
      rw [this] at h
      cases h
      have := good_shift r o X.length C.length j 0 _ (wX j _ hx) (by omega)
      rwa [Nat.zero_add, shift_zero] at this
    by_cases h2 : j < X.length + Y.length
    · have hy := List.getElem?_eq_getElem (show j - X.length < Y.length by omega)
      have := eY _ _ hy
      rw [show X.length + (j - X.length) = j by omega] at this
      rw [this] at h
      cases h
      have := good_shift r o Y.length C.length (j - X.length) X.length _ (wY _ _ hy) (by omega)
      rwa [show X.length + (j - X.length) = j by omega] at this
    by_cases h3 : j < X.length + Y.length + p
    · rw [hCdef, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega), List.getElem?_replicate] at h
      split at h
      · cases h
        simp [good]; omega
      · cases h
    · have : j = X.length + Y.length + p := by omega
      subst this
      rw [eLast] at h
      cases h
      simp [good]; omega
  refine ⟨C, ?_, le_of_eq lC, ?_⟩
  · rw [WellFormed_iff]
    refine ⟨?_, wC⟩
    rw [hCdef]; simp
  · intro n m hn
    have hN : 1 ≤ n^r := Nat.one_le_pow _ _ hn
    rw [answer_eq, answer_eq, answer_eq, lC, haa, hbb]
    have hT : 1 ≤ 441 * a * b * n^r := Nat.mul_pos (by omega) hN
    obtain ⟨R, hR⟩ : ∃ R, 441 * a * b * n^r = R + 1 := ⟨441 * a * b * n^r - 1, by omega⟩
    have last := sol n r m o C wC (st n r m C R) _ _ eLast
    change getRel (st n r m C (R+1)) (X.length + Y.length + p + 1) =
      evalRule n r m (st n r m C R) (st n r m C (R+1))
        (Rule.and X.length (X.length + Y.length)) at last
    rw [← hp, ← hR] at last
    simp only [evalRule] at last
    have vX := embed n r m o X C 0 wX wC eX (441 * a * b * n^r) X.length hXpos (le_refl _)
    rw [Nat.zero_add] at vX
    have vY := embed n r m o Y C X.length wY wC eY (441 * a * b * n^r) Y.length hYpos (le_refl _)
    have tA : 441 * a * b * n^r = (21*b) * (21 * (a * n^r)) := by ring
    have tB : 441 * a * b * n^r = (21*a) * (21 * (b * n^r)) := by ring
    have xA : getRel (st n r m C (441 * a * b * n^r)) X.length
        = getRel (st n r m A (a * n^r)) a := by
      rw [vX, tA, sA]
    have xB : getRel (st n r m C (441 * a * b * n^r)) (X.length + Y.length)
        = getRel (st n r m B (b * n^r)) b := by
      rw [vY, tB, sB]
    rw [last, xA, xB]
    exact and_beq_full _ _ _ (st_lt _ _ _ _ _ _) (st_lt _ _ _ _ _ _)

end PEqualNP.Outside.L_lib_24645

open PEqualNP.Outside.L_lib_24645 in

theorem PEqualNP.Outside.L_lib_24645 : (∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule), PEqualNP.UniformTemplate.WellFormed r o A = true → PEqualNP.UniformTemplate.WellFormed r o B = true →
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ 441 * A.length * B.length ∧
    ∀ n m : ℕ, 1 ≤ n → PEqualNP.UniformTemplate.answer n r m C = (PEqualNP.UniformTemplate.answer n r m A && PEqualNP.UniformTemplate.answer n r m B)) := by
  intro r o A B hA hB
  exact PEqualNP.Outside.L_lib_24645.main r o A B hA hB

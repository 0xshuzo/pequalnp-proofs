import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24650

open PEqualNP.UniformTemplate

def sh (p : Nat) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i k => .and (i - 1 + 1 + p) (k - 1 + 1 + p)
  | .or i k => .or (i - 1 + 1 + p) (k - 1 + 1 + p)
  | .ex a i => .ex a (i - 1 + 1 + p)
  | .not i => .not (i - 1 + 1 + p)
  | .prev i => .prev (i - 1 + 1 + p)

def chain (base : Nat) : Nat → List Rule
  | 0 => []
  | j + 1 => chain base j ++ [.ex (j + 1) (base + j)]

def tl (r a b L : Nat) : List Rule :=
  [.not L] ++ (chain (L + 1) r ++
    [.not (L + r + 1), .and a (L + r + 2), .and b (L + r + 1), .or (L + r + 3) (L + r + 4)])

def comb (r : Nat) (A B D : List Rule) : List Rule :=
  A.map (sh 0) ++ (B.map (sh A.length) ++ (D.map (sh (A.length + B.length)) ++
    tl r A.length (A.length + B.length) (A.length + B.length + D.length)))

theorem chain_len (base : Nat) : ∀ j, (chain base j).length = j := by
  intro j; induction j with
  | zero => rfl
  | succ j ih => simp [chain, ih]

theorem foldl_len (n r m : Nat) (prv : List Nat) (l : List Rule) : ∀ c : List Nat,
    (l.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) c).length = c.length + l.length := by
  induction l with
  | nil => intro c; simp
  | cons x xs ih => intro c; simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
      List.length_nil]; omega

theorem foldl_pre (n r m : Nat) (prv : List Nat) (l : List Rule) : ∀ c : List Nat,
    ∃ e, (l.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) c) = c ++ e := by
  induction l with
  | nil => intro c; exact ⟨[], by simp⟩
  | cons x xs ih =>
    intro c
    obtain ⟨e, he⟩ := ih (c ++ [evalRule n r m prv c x])
    exact ⟨[evalRule n r m prv c x] ++ e, by rw [List.foldl_cons, he, List.append_assoc]⟩

theorem round_len (n r m : Nat) (rules : List Rule) (prv : List Nat) :
    (PEqualNP.UniformTemplate.round n r m rules prv).length = rules.length := by
  unfold PEqualNP.UniformTemplate.round; rw [foldl_len]; simp

theorem iter_len (n r m : Nat) (rules : List Rule) : ∀ k (s : List Nat),
    (iter n r m rules (k + 1) s).length = rules.length := by
  intro k; induction k with
  | zero => intro s; exact round_len _ _ _ _ _
  | succ k ih => intro s; exact ih _

theorem iter_len' (n r m : Nat) (rules : List Rule) (k : Nat) :
    (iter n r m rules k (rules.map fun _ => 0)).length = rules.length := by
  cases k with
  | zero => simp [iter]
  | succ k => exact iter_len _ _ _ _ _ _

theorem iter_succ' (n r m : Nat) (rules : List Rule) : ∀ k (s : List Nat),
    iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s) := by
  intro k; induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; show iter n r m rules (k + 1) (PEqualNP.UniformTemplate.round n r m rules s) = _; rw [ih]; rfl

theorem getRel_shift (c0 c : List Nat) (i : Nat) :
    getRel (c0 ++ c) (i - 1 + 1 + c0.length) = getRel c i := by
  unfold getRel
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem getRel_left (l l' : List Nat) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    getRel (l ++ l') i = getRel l i := by
  unfold getRel
  rw [List.getD_append _ _ _ _ (by omega)]

theorem getRel_last (l : List Nat) (x i : Nat) (h : i = l.length + 1) :
    getRel (l ++ [x]) i = x := by
  subst h
  unfold getRel
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem block (n r m : Nat) (prv prvP c0 : List Nat) (P : List Rule)
    (hprv : ∀ i, Rule.prev i ∈ P → getRel prv (i - 1 + 1 + c0.length) = getRel prvP i) :
    ∀ c : List Nat, (P.map (sh c0.length)).foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) (c0 ++ c)
      = c0 ++ P.foldl (fun cur rl => cur ++ [evalRule n r m prvP cur rl]) c := by
  induction P with
  | nil => intro c; simp
  | cons x xs ih =>
    intro c
    have hx : evalRule n r m prv (c0 ++ c) (sh c0.length x) = evalRule n r m prvP c x := by
      cases x <;> simp only [sh, evalRule, getRel_shift]
      exact hprv _ (by simp)
    simp only [List.map_cons, List.foldl_cons, hx]
    rw [List.append_assoc]
    exact ih (fun i hi => hprv i (by simp [hi])) _

theorem block' (n r m : Nat) (prv prvP c0 : List Nat) (P : List Rule) (p : Nat) (hp : c0.length = p)
    (hprv : ∀ i, Rule.prev i ∈ P → getRel prv (i - 1 + 1 + p) = getRel prvP i) :
    (P.map (sh p)).foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) c0
      = c0 ++ PEqualNP.UniformTemplate.round n r m P prvP := by
  subst hp
  have := block n r m prv prvP c0 P hprv []
  simpa [PEqualNP.UniformTemplate.round] using this

theorem wf_prev (r d : Nat) (o : Bool) : ∀ (Q : List Rule) (j : Nat), wfAux r d o j Q = true →
    ∀ i, Rule.prev i ∈ Q → 1 ≤ i ∧ i ≤ d := by
  intro Q; induction Q with
  | nil => intro j _ i hi; simp at hi
  | cons x xs ih =>
    intro j h i hi
    simp only [wfAux, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hi with h1 | h1
    · subst h1; simpa using h.1
    · exact ih _ h.2 i h1

theorem wf_sh (r dQ dC : Nat) (o : Bool) (p : Nat) (hd : dQ + p ≤ dC) : ∀ (Q : List Rule) (j : Nat),
    wfAux r dQ o j Q = true → wfAux r dC o (j + p) (Q.map (sh p)) = true := by
  intro Q; induction Q with
  | nil => intro j _; simp [wfAux]
  | cons x xs ih =>
    intro j h
    simp only [wfAux, Bool.and_eq_true] at h
    simp only [List.map_cons, wfAux, Bool.and_eq_true]
    refine ⟨?_, by have := ih (j + 1) h.2; rwa [show j + 1 + p = j + p + 1 by omega] at this⟩
    have h1 := h.1
    cases x <;> simp [sh] at h1 ⊢ <;> first | exact h1 | omega

theorem wf_append (r d : Nat) (o : Bool) : ∀ (l1 l2 : List Rule) (j : Nat),
    wfAux r d o j (l1 ++ l2) = (wfAux r d o j l1 && wfAux r d o (j + l1.length) l2) := by
  intro l1; induction l1 with
  | nil => intro l2 j; simp [wfAux]
  | cons x xs ih =>
    intro l2 j
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j + 1 + xs.length = j + (xs.length + 1) by omega]

theorem wf_chain (r d : Nat) (o : Bool) (L : Nat) : ∀ j, j ≤ r →
    wfAux r d o (L + 1) (chain (L + 1) j) = true := by
  intro j; induction j with
  | zero => intro _; simp [chain, wfAux]
  | succ j ih =>
    intro hj
    simp only [chain, wf_append, ih (by omega), Bool.true_and, chain_len]
    simp [wfAux]; omega

theorem wf_tl (r d : Nat) (o : Bool) (a b L : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ L) (hbL : b ≤ L) :
    wfAux r d o L (tl r a b L) = true := by
  unfold tl
  rw [wf_append, wf_append, List.length_singleton, wf_chain r d o L r le_rfl]
  simp [wfAux, chain_len]
  omega


theorem testBit_fold (p : Nat → Bool) (i : Nat) : ∀ N acc, Nat.testBit ((List.range N).foldl
    (fun acc t => if p t then acc ||| (1 <<< t) else acc) acc) i
      = (Nat.testBit acc i || (decide (i < N) && p i)) := by
  intro N; induction N with
  | zero => intro acc; simp
  | succ N ih =>
    intro acc
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N
    · have h1 : (1 <<< N).testBit i = decide (N = i) := by rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
      simp only [hp, ite_true, Nat.testBit_or, ih, h1]
      by_cases hi : i = N
      · subst hi; simp [hp]
      · have : i < N + 1 ↔ i < N := by omega
        simp [this, Ne.symm hi]
    · simp only [hp, Bool.false_eq_true, ite_false, ih]
      by_cases hi : i = N
      · subst hi; simp [hp]
      · have : i < N + 1 ↔ i < N := by omega
        simp [this]

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (i : Nat) :
    Nat.testBit (maskOf N p) i = (decide (i < N) && p i) := by
  unfold maskOf; rw [testBit_fold]; simp

theorem maskOf_lt (N : Nat) (p : Nat → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have : ¬ i < N := by omega
  rw [testBit_maskOf]; simp [this]

def Bd (N : Nat) (l : List Nat) : Prop := ∀ x ∈ l, x < 2 ^ N

theorem getRel_lt (N : Nat) (l : List Nat) (h : Bd N l) (i : Nat) : getRel l i < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hc : l[i - 1]? with
  | none => simp
  | some x => simp; exact h x (List.mem_of_getElem? hc)

theorem evalRule_lt (n r m : Nat) (prv cur : List Nat) (hp : Bd (n ^ r) prv) (hc : Bd (n ^ r) cur)
    (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hpos : 0 < 2 ^ (n ^ r) := Nat.two_pow_pos _
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt _ _ hc _)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt _ _ hc _) (getRel_lt _ _ hc _)
  | ex a i => exact maskOf_lt _ _
  | not i => exact Nat.xor_lt_two_pow (by omega) (getRel_lt _ _ hc _)
  | prev i => exact getRel_lt _ _ hp _

theorem fold_bd (n r m : Nat) (prv : List Nat) (hp : Bd (n ^ r) prv) (l : List Rule) :
    ∀ c : List Nat, Bd (n ^ r) c →
    Bd (n ^ r) (l.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) c) := by
  induction l with
  | nil => intro c hc; simpa using hc
  | cons x xs ih =>
    intro c hc
    apply ih
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact hc y h
    · simp at h; subst h; exact evalRule_lt _ _ _ _ _ hp hc _

theorem iter_bd (n r m : Nat) (rules : List Rule) : ∀ k (s : List Nat), Bd (n ^ r) s →
    Bd (n ^ r) (iter n r m rules k s) := by
  intro k; induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    apply ih
    exact fold_bd _ _ _ _ h _ _ (by intro y hy; simp at hy)

theorem zero_bd (n r : Nat) (rules : List Rule) : Bd (n ^ r) (rules.map fun _ => 0) := by
  intro y hy; simp at hy; obtain ⟨_, _, rfl⟩ := hy; exact Nat.two_pow_pos _

def Zf (n r Y : Nat) : Nat → Nat
  | 0 => Y
  | j + 1 => maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit (Zf n r Y j) (setDig n t (j + 1) v)

theorem setDig_eq (n t j v : Nat) :
    setDig n t (j + 1) v = n ^ j * (n * (t / n ^ j / n) + v) + t % n ^ j := by
  unfold setDig dig
  rw [Nat.add_sub_cancel]
  have h1 := Nat.div_add_mod t (n ^ j)
  have h2 := Nat.div_add_mod (t / n ^ j) n
  generalize t / n ^ j = Q at h1 h2 ⊢
  generalize Q / n = q at h2 ⊢
  generalize Q % n = d at h2 ⊢
  generalize t % n ^ j = ρ at h1 ⊢
  generalize n ^ j = P at h1 ⊢
  subst h2; subst h1
  have e : P * (n * q + d) + ρ = (P * (n * q) + ρ) + d * P := by ring
  rw [e, Nat.add_sub_cancel]; ring

theorem setDig_div (n t j v : Nat) (hn : 1 ≤ n) :
    setDig n t (j + 1) v / n ^ j = n * (t / n ^ j / n) + v := by
  have hP : 0 < n ^ j := Nat.pow_pos (by omega)
  rw [setDig_eq, Nat.mul_add_div hP, Nat.div_eq_of_lt (Nat.mod_lt _ hP)]; simp

theorem div_succ (n t j : Nat) : t / n ^ (j + 1) = t / n ^ j / n := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem setDig_lt (n r t j v : Nat) (hn : 1 ≤ n) (hv : v < n) (hj : j + 1 ≤ r) (ht : t < n ^ r) :
    setDig n t (j + 1) v < n ^ r := by
  have hP : 0 < n ^ (j + 1) := Nat.pow_pos (by omega)
  have hr : n ^ r = n ^ (r - (j + 1)) * n ^ (j + 1) := by rw [← pow_add]; congr 1; omega
  rw [hr] at ht ⊢
  rw [← Nat.div_lt_iff_lt_mul hP] at ht ⊢
  rw [div_succ] at ht ⊢
  rw [setDig_div n t j v hn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv]; simpa using ht

theorem zf_bit (n r Y : Nat) (hn : 1 ≤ n) : ∀ j, j ≤ r → ∀ s, s < n ^ r →
    (Nat.testBit (Zf n r Y j) s = true ↔
      ∃ t, t < n ^ r ∧ t / n ^ j = s / n ^ j ∧ Nat.testBit Y t = true) := by
  intro j; induction j with
  | zero =>
    intro _ s hs
    simp only [Zf, pow_zero, Nat.div_one]
    constructor
    · intro h; exact ⟨s, hs, rfl, h⟩
    · rintro ⟨t, _, rfl, h⟩; exact h
  | succ j ih =>
    intro hj s hs
    simp only [Zf, testBit_maskOf, hs, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨t, ht, he, hbt⟩ := (ih (by omega) _ (setDig_lt n r s j v hn hv hj hs)).1 hb
      refine ⟨t, ht, ?_, hbt⟩
      rw [div_succ, div_succ, he, setDig_div _ _ _ _ hn, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hv]; simp
    · rintro ⟨t, ht, he, hbt⟩
      refine ⟨t / n ^ j % n, Nat.mod_lt _ (by omega), ?_⟩
      apply (ih (by omega) _ (setDig_lt n r s j _ hn (Nat.mod_lt _ (by omega)) hj hs)).2
      refine ⟨t, ht, ?_, hbt⟩
      rw [setDig_div _ _ _ _ hn, ← div_succ, ← he, div_succ]
      exact (Nat.div_add_mod _ _).symm

theorem zf_lt (n r Y : Nat) (hY : Y < 2 ^ (n ^ r)) : ∀ j, Zf n r Y j < 2 ^ (n ^ r)
  | 0 => hY
  | _ + 1 => maskOf_lt _ _

theorem zf_val (n r Y : Nat) (hn : 1 ≤ n) (hY : Y < 2 ^ (n ^ r)) :
    Zf n r Y r = if (∃ t, t < n ^ r ∧ Nat.testBit Y t = true) then 2 ^ (n ^ r) - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n ^ r
  · have key := zf_bit n r Y hn r le_rfl i hi
    have e : ∀ t, t < n ^ r → t / n ^ r = 0 := fun t ht => Nat.div_eq_of_lt ht
    split_ifs with hE
    · rw [Nat.testBit_two_pow_sub_one]; simp only [hi, decide_true]
      rw [key]; obtain ⟨t, ht, hb⟩ := hE; exact ⟨t, ht, by rw [e t ht, e i hi], hb⟩
    · rw [Nat.zero_testBit]
      cases hb : Nat.testBit (Zf n r Y r) i
      · rfl
      · obtain ⟨t, ht, _, hbt⟩ := key.1 hb; exact absurd ⟨t, ht, hbt⟩ hE
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (zf_lt n r Y hY r)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    split_ifs
    · rw [Nat.testBit_two_pow_sub_one]; simp [hi]
    · simp

theorem getRel_app (l l' : List Nat) (i : Nat) :
    getRel (l ++ l') i = if i - 1 < l.length then getRel l i else getRel l' (i - l.length) := by
  unfold getRel
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

theorem getRel_single (x i : Nat) : getRel [x] i = if i ≤ 1 then x else 0 := by
  unfold getRel
  rcases i with _ | _ | i <;> simp

theorem chain_sem (n r m : Nat) (prv R1 : List Nat) (base Y : Nat) (h : R1.length = base)
    (hY : getRel R1 base = Y) : ∀ j, ∃ e : List Nat, e.length = j ∧
      (chain base j).foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) R1 = R1 ++ e ∧
      getRel (R1 ++ e) (base + j) = Zf n r Y j := by
  intro j; induction j with
  | zero => exact ⟨[], rfl, by simp [chain], by simpa [Zf] using hY⟩
  | succ j ih =>
    obtain ⟨e, he1, he2, he3⟩ := ih
    refine ⟨e ++ [Zf n r Y (j + 1)], by simp [he1], ?_, ?_⟩
    · rw [chain, List.foldl_append, he2]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [show evalRule n r m prv (R1 ++ e) (Rule.ex (j + 1) (base + j)) = Zf n r Y (j + 1) by
        simp only [evalRule, he3, Zf], List.append_assoc]
    · rw [← List.append_assoc, getRel_last _ _ _ (by simp [h, he1]; omega)]

theorem last4 (n r m : Nat) (prv Q : List Nat) (K a b : Nat) (hK : Q.length = K) (ha : 1 ≤ a)
    (hab : a + b ≤ K) :
    getRel ([Rule.not K, Rule.and a (K + 1), Rule.and (a + b) K, Rule.or (K + 2) (K + 3)].foldl
      (fun cur rl => cur ++ [evalRule n r m prv cur rl]) Q) (K + 4) =
      ((getRel Q a &&& ((2 ^ (n ^ r) - 1) ^^^ getRel Q K)) |||
        (getRel Q (a + b) &&& getRel Q K)) := by
  simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel_app, getRel_single,
    List.length_append, List.length_singleton, hK]
  simp (disch := omega) only [if_pos, if_neg]

theorem tail_sem (n r m : Nat) (prv R : List Nat) (a b L : Nat) (hR : R.length = L) (ha : 1 ≤ a)
    (hab : a + b ≤ L) :
    getRel ((tl r a (a + b) L).foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) R)
      (L + r + 5) =
      ((getRel R a &&& ((2 ^ (n ^ r) - 1) ^^^ Zf n r ((2 ^ (n ^ r) - 1) ^^^ getRel R L) r)) |||
        (getRel R (a + b) &&& Zf n r ((2 ^ (n ^ r) - 1) ^^^ getRel R L) r)) := by
  unfold tl
  rw [List.foldl_append, List.foldl_append]
  obtain ⟨e, he1, he2, he3⟩ := chain_sem n r m prv (R ++ [evalRule n r m prv R (Rule.not L)]) (L + 1)
    ((2 ^ (n ^ r) - 1) ^^^ getRel R L) (by simp [hR])
    (by rw [getRel_last _ _ _ (by simp [hR])]; rfl) r
  have h1 : [Rule.not L].foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) R =
    R ++ [evalRule n r m prv R (Rule.not L)] := rfl
  rw [h1, he2]
  have := last4 n r m prv (R ++ [evalRule n r m prv R (Rule.not L)] ++ e) (L + r + 1) a b
    (by simp [hR, he1]; omega) ha (by omega)
  refine Eq.trans this ?_
  rw [show L + r + 1 = L + 1 + r by omega, he3]
  rw [List.append_assoc, getRel_left _ _ _ ha (by omega), getRel_left _ _ _ (by omega) (by omega)]

theorem round_comb (n r m : Nat) (A B D : List Rule)
    (hpA : ∀ i, Rule.prev i ∈ A → 1 ≤ i ∧ i ≤ A.length)
    (hpB : ∀ i, Rule.prev i ∈ B → 1 ≤ i ∧ i ≤ B.length)
    (hpD : ∀ i, Rule.prev i ∈ D → 1 ≤ i ∧ i ≤ D.length)
    (sA sB sD sT : List Nat) (ha : sA.length = A.length) (hb : sB.length = B.length)
    (hd : sD.length = D.length) :
    PEqualNP.UniformTemplate.round n r m (comb r A B D) (sA ++ (sB ++ (sD ++ sT))) =
      (tl r A.length (A.length + B.length) (A.length + B.length + D.length)).foldl
        (fun cur rl => cur ++ [evalRule n r m (sA ++ (sB ++ (sD ++ sT))) cur rl])
        ((PEqualNP.UniformTemplate.round n r m A sA ++ PEqualNP.UniformTemplate.round n r m B sB) ++
          PEqualNP.UniformTemplate.round n r m D sD) := by
  conv_lhs => unfold PEqualNP.UniformTemplate.round
  unfold comb
  rw [List.foldl_append, List.foldl_append, List.foldl_append]
  rw [block' n r m _ sA [] A 0 rfl (by
    intro i hi
    obtain ⟨h1, h2⟩ := hpA i hi
    rw [show i - 1 + 1 + 0 = i by omega, getRel_left _ _ _ h1 (by omega)])]
  rw [List.nil_append]
  rw [block' n r m _ sB _ B A.length (round_len _ _ _ _ _) (by
    intro i hi
    obtain ⟨h1, h2⟩ := hpB i hi
    rw [← ha, getRel_shift, getRel_left _ _ _ h1 (by omega)])]
  rw [block' n r m _ sD _ D (A.length + B.length) (by simp [round_len]) (by
    intro i hi
    obtain ⟨h1, h2⟩ := hpD i hi
    rw [← List.append_assoc, show A.length + B.length = (sA ++ sB).length by simp [ha, hb],
      getRel_shift, getRel_left _ _ _ h1 (by omega)])]

theorem inv (n r m : Nat) (A B D : List Rule)
    (hpA : ∀ i, Rule.prev i ∈ A → 1 ≤ i ∧ i ≤ A.length)
    (hpB : ∀ i, Rule.prev i ∈ B → 1 ≤ i ∧ i ≤ B.length)
    (hpD : ∀ i, Rule.prev i ∈ D → 1 ≤ i ∧ i ≤ D.length) : ∀ k, ∃ sT : List Nat,
    iter n r m (comb r A B D) k ((comb r A B D).map fun _ => 0) =
      iter n r m A k (A.map fun _ => 0) ++ (iter n r m B k (B.map fun _ => 0) ++
        (iter n r m D k (D.map fun _ => 0) ++ sT)) := by
  intro k; induction k with
  | zero =>
    refine ⟨(tl r A.length (A.length + B.length) (A.length + B.length + D.length)).map fun _ => 0, ?_⟩
    simp [iter, comb, Function.comp_def]
  | succ k ih =>
    obtain ⟨sT, hsT⟩ := ih
    rw [iter_succ', hsT, round_comb n r m A B D hpA hpB hpD _ _ _ _ (iter_len' _ _ _ _ _)
      (iter_len' _ _ _ _ _) (iter_len' _ _ _ _ _)]
    obtain ⟨e, he⟩ := foldl_pre n r m (iter n r m A k (A.map fun _ => 0) ++
      (iter n r m B k (B.map fun _ => 0) ++ (iter n r m D k (D.map fun _ => 0) ++ sT)))
      (tl r A.length (A.length + B.length) (A.length + B.length + D.length)) _
    rw [he]
    refine ⟨e, ?_⟩
    rw [iter_succ', iter_succ', iter_succ']
    simp only [List.append_assoc]

end PEqualNP.Outside.L_lib_24650

theorem PEqualNP.Outside.L_lib_24650 : (
  ∀ (r : ℕ) (o : Bool) (A B D : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r o A = true → PEqualNP.UniformTemplate.WellFormed r o B = true → PEqualNP.UniformTemplate.WellFormed r o D = true →
    let steady : ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun n m T =>
      ∀ k : ℕ, T.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m T;
    ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧
      C.length ≤ A.length + B.length + D.length + r + 6 ∧
      ∀ n m : ℕ, 1 ≤ n → steady n m A → steady n m B → steady n m D →
        (PEqualNP.UniformTemplate.answer n r m D = true → PEqualNP.UniformTemplate.answer n r m A = PEqualNP.UniformTemplate.threeCol n m) →
        (PEqualNP.UniformTemplate.answer n r m D = false → PEqualNP.UniformTemplate.answer n r m B = PEqualNP.UniformTemplate.threeCol n m) →
        steady n m C ∧ PEqualNP.UniformTemplate.answer n r m C = PEqualNP.UniformTemplate.threeCol n m
  ) := by
  intro r o A B D hA hB hD steady
  have hA' : A ≠ [] ∧ PEqualNP.UniformTemplate.wfAux r A.length o 0 A = true := by
    simpa [PEqualNP.UniformTemplate.WellFormed] using hA
  have hB' : B ≠ [] ∧ PEqualNP.UniformTemplate.wfAux r B.length o 0 B = true := by
    simpa [PEqualNP.UniformTemplate.WellFormed] using hB
  have hD' : D ≠ [] ∧ PEqualNP.UniformTemplate.wfAux r D.length o 0 D = true := by
    simpa [PEqualNP.UniformTemplate.WellFormed] using hD
  have hpA := L_lib_24650.wf_prev r A.length o A 0 hA'.2
  have hpB := L_lib_24650.wf_prev r B.length o B 0 hB'.2
  have hpD := L_lib_24650.wf_prev r D.length o D 0 hD'.2
  have la : 1 ≤ A.length := List.length_pos_of_ne_nil hA'.1
  have lb : 1 ≤ B.length := List.length_pos_of_ne_nil hB'.1
  have ld : 1 ≤ D.length := List.length_pos_of_ne_nil hD'.1
  have hlen : (L_lib_24650.comb r A B D).length = A.length + B.length + D.length + (r + 5) := by
    simp [L_lib_24650.comb, L_lib_24650.tl, L_lib_24650.chain_len] <;> omega
  refine ⟨L_lib_24650.comb r A B D, ?_, ?_, ?_⟩
  · unfold PEqualNP.UniformTemplate.WellFormed
    rw [hlen]
    have h1 := L_lib_24650.wf_sh r A.length (A.length + B.length + D.length + (r + 5)) o 0 (by omega) A 0 hA'.2
    have h2 := L_lib_24650.wf_sh r B.length (A.length + B.length + D.length + (r + 5)) o A.length
      (by omega) B 0 hB'.2
    have h3 := L_lib_24650.wf_sh r D.length (A.length + B.length + D.length + (r + 5)) o
      (A.length + B.length) (by omega) D 0 hD'.2
    have h4 := L_lib_24650.wf_tl r (A.length + B.length + D.length + (r + 5)) o A.length
      (A.length + B.length) (A.length + B.length + D.length) la (by omega) (by omega) (by omega)
    simp only [Nat.zero_add] at h1 h2 h3
    unfold L_lib_24650.comb
    rw [L_lib_24650.wf_append, L_lib_24650.wf_append, L_lib_24650.wf_append]
    simp only [List.length_map, Nat.zero_add, h1, h2, h3, h4]
    simp [L_lib_24650.tl]
  · rw [hlen]; omega
  · intro n m hn sA sB sD hDA hDB
    have hpos : 0 < n ^ r := Nat.pow_pos (by omega)
    have key : ∀ k, (L_lib_24650.comb r A B D).length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m (L_lib_24650.comb r A B D) k
          ((L_lib_24650.comb r A B D).map fun _ => 0)) (L_lib_24650.comb r A B D).length == 2 ^ (n ^ r) - 1)
          = PEqualNP.UniformTemplate.threeCol n m := by
      intro k hk
      rw [hlen] at hk ⊢
      have hk1 : 1 ≤ (A.length + B.length + D.length + (r + 5)) * n ^ r := Nat.mul_pos (by omega) hpos
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hkA : A.length * n ^ r ≤ k' + 1 :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hk
      have hkB : B.length * n ^ r ≤ k' + 1 :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hk
      have hkD : D.length * n ^ r ≤ k' + 1 :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hk
      have hsA := sA (k' + 1) hkA
      have hsB := sB (k' + 1) hkB
      have hsD := sD (k' + 1) hkD
      obtain ⟨sT, hsT⟩ := L_lib_24650.inv n r m A B D hpA hpB hpD k'
      rw [L_lib_24650.iter_succ', hsT, L_lib_24650.round_comb n r m A B D hpA hpB hpD _ _ _ _
        (L_lib_24650.iter_len' _ _ _ _ _) (L_lib_24650.iter_len' _ _ _ _ _) (L_lib_24650.iter_len' _ _ _ _ _),
        show A.length + B.length + D.length + (r + 5) = A.length + B.length + D.length + r + 5 by omega,
        L_lib_24650.tail_sem n r m _ _ A.length B.length (A.length + B.length + D.length)
          (by simp [L_lib_24650.round_len] <;> omega) la (by omega)]
      have gA : ∀ (x y z : List Nat), x.length = A.length → y.length = B.length →
          PEqualNP.UniformTemplate.getRel ((x ++ y) ++ z) A.length = PEqualNP.UniformTemplate.getRel x A.length := by
        intro x y z hx hy
        rw [List.append_assoc, L_lib_24650.getRel_left _ _ _ la (by omega)]
      have gB : ∀ (x y z : List Nat), x.length = A.length → y.length = B.length →
          PEqualNP.UniformTemplate.getRel ((x ++ y) ++ z) (A.length + B.length) =
            PEqualNP.UniformTemplate.getRel y B.length := by
        intro x y z hx hy
        rw [L_lib_24650.getRel_left _ _ _ (by omega) (by simp; omega), L_lib_24650.getRel_app, if_neg (by omega),
          hx, Nat.add_sub_cancel_left]
      have gD : ∀ (x y z : List Nat), x.length = A.length → y.length = B.length →
          PEqualNP.UniformTemplate.getRel ((x ++ y) ++ z) (A.length + B.length + D.length) =
            PEqualNP.UniformTemplate.getRel z D.length := by
        intro x y z hx hy
        rw [L_lib_24650.getRel_app, if_neg (by simp; omega)]
        simp [hx, hy]
      rw [gA _ _ _ (L_lib_24650.round_len _ _ _ _ _) (L_lib_24650.round_len _ _ _ _ _),
        gB _ _ _ (L_lib_24650.round_len _ _ _ _ _) (L_lib_24650.round_len _ _ _ _ _),
        gD _ _ _ (L_lib_24650.round_len _ _ _ _ _) (L_lib_24650.round_len _ _ _ _ _)]
      rw [← L_lib_24650.iter_succ', ← L_lib_24650.iter_succ', ← L_lib_24650.iter_succ'] at *
      have bA := L_lib_24650.getRel_lt _ _ (L_lib_24650.iter_bd n r m A (k' + 1) _ (L_lib_24650.zero_bd n r A)) A.length
      have bB := L_lib_24650.getRel_lt _ _ (L_lib_24650.iter_bd n r m B (k' + 1) _ (L_lib_24650.zero_bd n r B)) B.length
      have bD := L_lib_24650.getRel_lt _ _ (L_lib_24650.iter_bd n r m D (k' + 1) _ (L_lib_24650.zero_bd n r D)) D.length
      revert hsA hsB hsD bA bB bD
      generalize PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m A (k' + 1)
        (A.map fun _ => 0)) A.length = α
      generalize PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m B (k' + 1)
        (B.map fun _ => 0)) B.length = β
      generalize PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m D (k' + 1)
        (D.map fun _ => 0)) D.length = δ
      intro hsA hsB hsD bA bB bD
      have hfull : 2 ^ (n ^ r) - 1 < 2 ^ (n ^ r) := by omega
      rw [L_lib_24650.zf_val n r _ hn (Nat.xor_lt_two_pow hfull bD)]
      cases hDv : PEqualNP.UniformTemplate.answer n r m D
      · have hne : δ ≠ 2 ^ (n ^ r) - 1 := by
          intro h; rw [h, hDv] at hsD; simp at hsD
        have hY : (2 ^ (n ^ r) - 1) ^^^ δ ≠ 0 := by
          intro h
          have e : δ = (2 ^ (n ^ r) - 1) ^^^ ((2 ^ (n ^ r) - 1) ^^^ δ) := by
            rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [h, Nat.xor_zero] at e; exact hne e
        obtain ⟨i, hi, _⟩ := Nat.exists_most_significant_bit hY
        have hiN : i < n ^ r := by
          by_contra hc
          rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.xor_lt_two_pow hfull bD)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
          exact absurd hi (by simp)
        rw [if_pos ⟨i, hiN, hi⟩, Nat.xor_self, Nat.and_zero, Nat.zero_or,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bB, hsB, hDB hDv]
      · have he : δ = 2 ^ (n ^ r) - 1 := by rw [hDv] at hsD; simpa using hsD
        rw [he, Nat.xor_self, if_neg (by simp), Nat.xor_zero, Nat.and_zero, Nat.or_zero,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bA, hsA, hDA hDv]
    have hans : PEqualNP.UniformTemplate.answer n r m (L_lib_24650.comb r A B D) =
        PEqualNP.UniformTemplate.threeCol n m := by
      unfold PEqualNP.UniformTemplate.answer; exact key _ le_rfl
    exact ⟨fun k hk => by rw [key k hk, hans], hans⟩

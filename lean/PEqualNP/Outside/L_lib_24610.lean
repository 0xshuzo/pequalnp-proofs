import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24610_aux

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (j : ℕ) :
    (maskOf N p).testBit j = (decide (j < N) && p j) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have : maskOf (N+1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [this]
    split_ifs with h
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hj : j = N
      · subst hj; simp [h]
      · by_cases hj2 : j < N
        · simp [hj2, show j < N + 1 by omega, Ne.symm hj]
        · simp [hj2, show ¬ j < N + 1 by omega, Ne.symm hj]
    · rw [ih]
      by_cases hj : j = N
      · subst hj; simp [h]
      · by_cases hj2 : j < N
        · simp [hj2, show j < N + 1 by omega]
        · simp [hj2, show ¬ j < N + 1 by omega]

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]; simp; omega

theorem eq_full_of {N x : ℕ} (hx : x < 2 ^ N) (h : ∀ t, t < N → x.testBit t = true) :
    x = 2 ^ N - 1 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_two_pow_sub_one]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp only [ht, decide_false]
    exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem eq_zero_of {x : ℕ} (h : ∀ t, x.testBit t = false) : x = 0 :=
  Nat.eq_of_testBit_eq (by simpa using h)

theorem getD_snoc (l : List ℕ) (a i : ℕ) : (l ++ [a]).getD i 0 =
    if i < l.length then l.getD i 0 else if i = l.length then a else 0 := by
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · subst h2; simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have : i - l.length ≠ 0 := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero this
    rw [ht]; simp

theorem getRel_append_left (l1 l2 : List ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ l1.length) :
    getRel (l1 ++ l2) i = getRel l1 i := by
  unfold getRel; rw [List.getD_append _ _ _ _ (by omega)]

theorem getRel_append_right (l1 l2 : List ℕ) (i : ℕ) (h : l1.length < i) :
    getRel (l1 ++ l2) i = getRel l2 (i - l1.length) := by
  unfold getRel; rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

theorem getRel_snoc_last (l : List ℕ) (x i : ℕ) (h : i = l.length + 1) :
    getRel (l ++ [x]) i = x := by
  rw [getRel_append_right _ _ _ (by omega), show i - l.length = 1 by omega]; rfl

def ok (r d : ℕ) (ordered : Bool) (j : ℕ) : Rule → Bool
  | .E a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .eq a b => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .lt a b => ordered && decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ b ∧ b ≤ r)
  | .and i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .or i k => decide (1 ≤ i ∧ i ≤ j) && decide (1 ≤ k ∧ k ≤ j)
  | .not i => decide (1 ≤ i ∧ i ≤ j)
  | .ex a i => decide (1 ≤ a ∧ a ≤ r) && decide (1 ≤ i ∧ i ≤ j)
  | .prev i => decide (1 ≤ i ∧ i ≤ d)

theorem wfAux_cons (r d : ℕ) (o : Bool) (j : ℕ) (rl : Rule) (rest : List Rule) :
    wfAux r d o j (rl :: rest) = (ok r d o j rl && wfAux r d o (j + 1) rest) := by
  cases rl <;> rfl

theorem wfAux_append (r d : ℕ) (o : Bool) (l1 l2 : List Rule) :
    ∀ j, wfAux r d o j (l1 ++ l2) = (wfAux r d o j l1 && wfAux r d o (j + l1.length) l2) := by
  induction l1 with
  | nil => intro j; simp [wfAux]
  | cons rl rest ih =>
    intro j
    rw [List.cons_append, wfAux_cons, wfAux_cons, ih, Bool.and_assoc]
    simp only [List.length_cons, show j + 1 + rest.length = j + (rest.length + 1) by omega]

def sh (o : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i k => .and (i + o) (k + o)
  | .or i k => .or (i + o) (k + o)
  | .ex a i => .ex a (i + o)
  | .not i => .not (i + o)
  | .prev i => .prev (i + o)

theorem ok_sh (r d d' : ℕ) (o : Bool) (j s : ℕ) (rl : Rule) (h : ok r d o j rl = true)
    (hd : d + s ≤ d') : ok r d' o (j + s) (sh s rl) = true := by
  cases rl <;> simp only [ok, sh, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;> omega

theorem wfAux_sh (r d d' : ℕ) (o : Bool) (s : ℕ) (hd : d + s ≤ d') :
    ∀ (L : List Rule) (j : ℕ), wfAux r d o j L = true → wfAux r d' o (j + s) (L.map (sh s)) = true := by
  intro L
  induction L with
  | nil => intro j _; simp [wfAux]
  | cons rl rest ih =>
    intro j h
    rw [wfAux_cons, Bool.and_eq_true] at h
    rw [List.map_cons, wfAux_cons, Bool.and_eq_true]
    refine ⟨ok_sh r d d' o j s rl h.1 hd, ?_⟩
    have := ih (j + 1) h.2
    rwa [show j + 1 + s = j + s + 1 by omega] at this

theorem evalRule_sh (n r m o d : ℕ) (ordered : Bool) (pre c prv ppre pq psuf : List ℕ) (rl : Rule)
    (hpre : pre.length = o) (hppre : ppre.length = o) (hpq : pq.length = d)
    (hprv : prv = ppre ++ pq ++ psuf)
    (hwf : ok r d ordered c.length rl = true) :
    evalRule n r m prv (pre ++ c) (sh o rl) = evalRule n r m pq c rl := by
  have hc : ∀ i, 1 ≤ i → getRel (pre ++ c) (i + o) = getRel c i := by
    intro i hi; rw [getRel_append_right _ _ _ (by omega), show i + o - pre.length = i by omega]
  have hp : ∀ i, 1 ≤ i → i ≤ d → getRel prv (i + o) = getRel pq i := by
    intro i hi hid
    rw [hprv, List.append_assoc, getRel_append_right _ _ _ (by omega),
      show i + o - ppre.length = i by omega]
    exact getRel_append_left _ _ _ hi (by omega)
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and i k =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [sh, evalRule]; rw [hc i (by omega), hc k (by omega)]
  | or i k =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [sh, evalRule]; rw [hc i (by omega), hc k (by omega)]
  | not i =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [sh, evalRule]; rw [hc i (by omega)]
  | ex a i =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [sh, evalRule]; rw [hc i (by omega)]
  | prev i =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [sh, evalRule]; rw [hp i (by omega) (by omega)]

theorem foldl_sh (n r m o d : ℕ) (ordered : Bool) (pre prv ppre pq psuf : List ℕ)
    (hpre : pre.length = o) (hppre : ppre.length = o) (hpq : pq.length = d)
    (hprv : prv = ppre ++ pq ++ psuf) :
    ∀ (Q : List Rule) (c : List ℕ), wfAux r d ordered c.length Q = true →
    (Q.map (sh o)).foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) (pre ++ c)
      = pre ++ Q.foldl (fun cur rl => cur ++ [evalRule n r m pq cur rl]) c := by
  intro Q
  induction Q with
  | nil => intro c _; simp
  | cons rl rest ih =>
    intro c hwf
    rw [wfAux_cons, Bool.and_eq_true] at hwf
    simp only [List.map_cons, List.foldl_cons]
    rw [evalRule_sh n r m o d ordered pre c prv ppre pq psuf rl hpre hppre hpq hprv hwf.1,
      List.append_assoc]
    apply ih
    simpa using hwf.2

theorem foldl_len (n r m : ℕ) (prv : List ℕ) (rs : List Rule) :
    ∀ (cur : List ℕ), (rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).length
      = cur.length + rs.length := by
  induction rs with
  | nil => intro cur; simp
  | cons rl rs ih => intro cur; simp only [List.foldl_cons]; rw [ih]; simp; omega

theorem foldl_prefix (n r m : ℕ) (prv : List ℕ) (rs : List Rule) :
    ∀ (cur : List ℕ), ∃ x, rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur
      = cur ++ x := by
  induction rs with
  | nil => intro cur; exact ⟨[], by simp⟩
  | cons rl rs ih =>
    intro cur; simp only [List.foldl_cons]
    obtain ⟨x, hx⟩ := ih (cur ++ [evalRule n r m prv cur rl])
    exact ⟨evalRule n r m prv cur rl :: x, by rw [hx]; simp⟩

theorem round_len (n r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m rules prv).length = rules.length := by
  unfold PEqualNP.UniformTemplate.round; rw [foldl_len]; simp

theorem iter_succ' (n r m : ℕ) (rules : List Rule) :
    ∀ k s, iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; show iter n r m rules (k + 1) (PEqualNP.UniformTemplate.round n r m rules s) = _; rw [ih]; rfl

theorem iter_len (n r m : ℕ) (rules : List Rule) :
    ∀ k s, s.length = rules.length → (iter n r m rules k s).length = rules.length := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih => intro s h; rw [iter_succ']; exact round_len _ _ _ _ _

theorem evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hp : ∀ i, prv.getD i 0 < 2 ^ (n ^ r)) (hc : ∀ i, cur.getD i 0 < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hg : ∀ l : List ℕ, (∀ i, l.getD i 0 < 2 ^ (n ^ r)) → ∀ i, getRel l i < 2 ^ (n ^ r) :=
    fun l h i => h (i-1)
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (hg _ hc k)
  | or i k => exact Nat.or_lt_two_pow (hg _ hc i) (hg _ hc k)
  | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (hg _ hc i)
  | ex a i => exact maskOf_lt _ _
  | prev i => exact hg _ hp i

theorem foldl_lt (n r m : ℕ) (prv : List ℕ) (hp : ∀ i, prv.getD i 0 < 2 ^ (n ^ r)) (rs : List Rule) :
    ∀ (cur : List ℕ), (∀ i, cur.getD i 0 < 2 ^ (n ^ r)) →
      ∀ i, (rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).getD i 0 < 2 ^ (n ^ r) := by
  induction rs with
  | nil => intro cur h; exact h
  | cons rl rs ih =>
    intro cur hc
    simp only [List.foldl_cons]
    apply ih
    intro i
    rw [getD_snoc]
    split_ifs
    · exact hc i
    · exact evalRule_lt _ _ _ _ _ _ hp hc
    · exact Nat.two_pow_pos _

theorem iter_lt (n r m : ℕ) (rules : List Rule) :
    ∀ k s, (∀ i, s.getD i 0 < 2 ^ (n ^ r)) → ∀ i, (iter n r m rules k s).getD i 0 < 2 ^ (n ^ r) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h; rw [iter_succ']
    exact foldl_lt n r m _ (ih s h) rules [] (fun i => by simp)

theorem zeros_lt (n r : ℕ) (L : List Rule) : ∀ i, (L.map fun _ => (0:ℕ)).getD i 0 < 2 ^ (n ^ r) := by
  intro i
  rw [List.getD_eq_getElem?_getD]
  rcases h : (L.map fun _ => (0:ℕ))[i]? with _ | x
  · simp [Nat.two_pow_pos]
  · simp only [Option.getD_some]
    have := List.mem_of_getElem? h
    simp at this; rw [this.2]; exact Nat.two_pow_pos _

def proj (n r w a : ℕ) : ℕ :=
  maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit w (setDig n t a v)

def exs : ℕ → ℕ → ℕ → List Rule
  | _, _, 0 => []
  | q, s, c + 1 => .ex s q :: exs (q + 1) (s + 1) c

def chain (n r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | w, _, 0 => w
  | w, s, c + 1 => chain n r (proj n r w s) (s + 1) c

theorem exs_len : ∀ c q s, (exs q s c).length = c := by
  intro c; induction c with
  | zero => intro q s; rfl
  | succ c ih => intro q s; simp [exs, ih]

theorem wfAux_exs (r d : ℕ) (o : Bool) : ∀ c q s, 1 ≤ q → 1 ≤ s → s + c ≤ r + 1 →
    wfAux r d o q (exs q s c) = true := by
  intro c; induction c with
  | zero => intro q s _ _ _; simp [exs, wfAux]
  | succ c ih =>
    intro q s hq hs hc
    simp only [exs]; rw [wfAux_cons, Bool.and_eq_true]
    refine ⟨?_, ih (q+1) (s+1) (by omega) (by omega) (by omega)⟩
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem foldl_exs (n r m : ℕ) (prv : List ℕ) : ∀ c q s (cur : List ℕ), cur.length = q → 1 ≤ q →
    let res := (exs q s c).foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur
    (∃ x, res = cur ++ x ∧ x.length = c) ∧ getRel res (q + c) = chain n r (getRel cur q) s c := by
  intro c; induction c with
  | zero => intro q s cur _ _; simp [exs, chain]
  | succ c ih =>
    intro q s cur hl hq
    simp only [exs, List.foldl_cons]
    obtain ⟨⟨x, hx1, hx2⟩, hg⟩ := ih (q+1) (s+1) (cur ++ [evalRule n r m prv cur (Rule.ex s q)])
      (by simp [hl]) (by omega)
    refine ⟨⟨evalRule n r m prv cur (Rule.ex s q) :: x, by rw [hx1]; simp, by simp [hx2]⟩, ?_⟩
    rw [show q + (c + 1) = q + 1 + c by omega, hg, chain]
    rw [getRel_snoc_last _ _ _ (by omega)]
    rfl

def tailR (dD dA p r : ℕ) : List Rule :=
  [Rule.not dD] ++ exs (p + 1) 1 r ++
    [Rule.not (p + r + 1), Rule.and (p + r + 2) (dD + dA), Rule.not (p + r + 2),
     Rule.and (p + r + 4) p, Rule.or (p + r + 3) (p + r + 5)]

def mkC (r : ℕ) (A B D : List Rule) : List Rule :=
  D.map (sh 0) ++ A.map (sh D.length) ++ B.map (sh (D.length + A.length)) ++
    tailR D.length A.length (D.length + A.length + B.length) r

theorem mkC_len (r : ℕ) (A B D : List Rule) :
    (mkC r A B D).length = D.length + A.length + B.length + r + 6 := by
  simp [mkC, tailR, exs_len]; omega

theorem proj_zero (n r a : ℕ) : proj n r 0 a = 0 := by
  apply eq_zero_of; intro t; unfold proj; rw [testBit_maskOf]; simp

theorem chain_zero (n r : ℕ) : ∀ c s, chain n r 0 s c = 0 := by
  intro c; induction c with
  | zero => intro s; rfl
  | succ c ih => intro s; simp only [chain, proj_zero, ih]

theorem chain_lt (n r : ℕ) : ∀ c s w, w < 2 ^ (n ^ r) → chain n r w s c < 2 ^ (n ^ r) := by
  intro c; induction c with
  | zero => intro s w h; exact h
  | succ c ih => intro s w _; simp only [chain]; exact ih _ _ (maskOf_lt _ _)

theorem xj_lt (n r j t0 t : ℕ) (hn : 1 ≤ n) (hj : j ≤ r) (ht0 : t0 < n ^ r) (ht : t < n ^ r) :
    n ^ j * (t0 / n ^ j) + t % n ^ j < n ^ r := by
  have hQ : 0 < n ^ j := pow_pos (by omega) _
  have hr : n ^ r = n ^ j * n ^ (r - j) := by rw [← pow_add]; congr 1; omega
  have h1 : t0 / n ^ j < n ^ (r - j) := Nat.div_lt_of_lt_mul (by rw [← hr]; exact ht0)
  have h2 : t % n ^ j < n ^ j := Nat.mod_lt _ hQ
  calc n ^ j * (t0 / n ^ j) + t % n ^ j < n ^ j * (t0 / n ^ j) + n ^ j := by omega
     _ = n ^ j * (t0 / n ^ j + 1) := by ring
     _ ≤ n ^ j * n ^ (r - j) := Nat.mul_le_mul_left _ h1
     _ = n ^ r := hr.symm

theorem xj_setDig (n j t0 t : ℕ) (hn : 1 ≤ n) :
    setDig n (n ^ (j + 1) * (t0 / n ^ (j + 1)) + t % n ^ (j + 1)) (j + 1) (t0 / n ^ j % n)
      = n ^ j * (t0 / n ^ j) + t % n ^ j := by
  unfold setDig dig
  simp only [Nat.add_sub_cancel]
  have hQ : 0 < n ^ j := pow_pos (by omega) _
  rw [pow_succ]
  generalize n ^ j = Q at hQ ⊢
  have e1 : t % (Q * n) = t % Q + Q * (t / Q % n) := Nat.mod_mul
  have e2 : t0 / Q = n * (t0 / (Q * n)) + t0 / Q % n := by
    rw [← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ _).symm
  have hR : t % Q < Q := Nat.mod_lt _ hQ
  generalize t0 / (Q * n) = H at e2 ⊢
  rw [e1]
  have ex : Q * n * H + (t % Q + Q * (t / Q % n)) = t % Q + Q * (n * H + t / Q % n) := by ring
  rw [ex, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hR, zero_add]
  rw [Nat.add_comm (n * H), Nat.add_mul_mod_self_left, Nat.mod_mod]
  generalize t0 / Q % n = v at e2 ⊢
  rw [e2]
  generalize t / Q % n = d1
  generalize t % Q = R
  have e3 : Q * (d1 + n * H) = Q * (n * H) + d1 * Q := by ring
  have e4 : Q * (n * H + v) = Q * (n * H) + v * Q := by ring
  rw [Nat.add_comm R, e3, e4]
  omega

theorem chain_bits (n r t0 : ℕ) (hn : 1 ≤ n) (ht0 : t0 < n ^ r) : ∀ c j w, j + c = r →
    (∀ t, t < n ^ r → w.testBit (n ^ j * (t0 / n ^ j) + t % n ^ j) = true) →
    ∀ t, t < n ^ r → (chain n r w (j + 1) c).testBit t = true := by
  intro c; induction c with
  | zero =>
    intro j w hj h t ht
    have := h t ht
    rw [show j = r by omega, Nat.div_eq_of_lt ht0, Nat.mod_eq_of_lt ht] at this
    simpa [chain] using this
  | succ c ih =>
    intro j w hj h
    simp only [chain]
    apply ih (j + 1) _ (by omega)
    intro t ht
    unfold proj; rw [testBit_maskOf]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    refine ⟨xj_lt n r (j+1) t0 t hn (by omega) ht0 ht, t0 / n ^ j % n, Nat.mod_lt _ (by omega), ?_⟩
    rw [xj_setDig n j t0 t hn]
    exact h t ht

theorem chain_full (n r w : ℕ) (hn : 1 ≤ n) (hw : w < 2 ^ (n ^ r)) (h0 : w ≠ 0) :
    chain n r w 1 r = 2 ^ (n ^ r) - 1 := by
  have : ∃ t0, w.testBit t0 = true := by
    by_contra hc; push Not at hc
    exact h0 (eq_zero_of (fun t => by simpa using hc t))
  obtain ⟨t0, ht0⟩ := this
  have hlt : t0 < n ^ r := by
    by_contra hc
    have h1 := Nat.ge_two_pow_of_testBit ht0
    have h2 : 2 ^ (n ^ r) ≤ 2 ^ t0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  apply eq_full_of (chain_lt n r r 1 w hw)
  apply chain_bits n r t0 hn hlt r 0 w (by omega)
  intro t _
  simpa [Nat.mod_one] using ht0

theorem full_and (N x : ℕ) (hx : x < 2 ^ N) : (2 ^ N - 1) &&& x = x := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem sel (n r xd xa xb : ℕ) (hn : 1 ≤ n) (hd : xd < 2 ^ (n ^ r)) (ha : xa < 2 ^ (n ^ r))
    (hb : xb < 2 ^ (n ^ r)) :
    (((2 ^ (n ^ r) - 1) ^^^ chain n r ((2 ^ (n ^ r) - 1) ^^^ xd) 1 r) &&& xa) |||
      (((2 ^ (n ^ r) - 1) ^^^ ((2 ^ (n ^ r) - 1) ^^^ chain n r ((2 ^ (n ^ r) - 1) ^^^ xd) 1 r)) &&& xb)
      = if xd = 2 ^ (n ^ r) - 1 then xa else xb := by
  split_ifs with h
  · rw [h, Nat.xor_self, chain_zero, Nat.xor_zero, Nat.xor_self, full_and _ _ ha, Nat.zero_and,
      Nat.or_zero]
  · have hne : (2 ^ (n ^ r) - 1) ^^^ xd ≠ 0 := by
      intro h0; apply h
      apply Nat.eq_of_testBit_eq; intro i
      have := congrArg (fun z => z.testBit i) h0
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      cases h1 : xd.testBit i <;> cases h2 : (2 ^ (n ^ r) - 1).testBit i <;> simp_all
    have hw : (2 ^ (n ^ r) - 1) ^^^ xd < 2 ^ (n ^ r) :=
      Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) hd
    rw [chain_full n r _ hn hw hne, Nat.xor_self, Nat.zero_and, Nat.xor_zero, full_and _ _ hb,
      Nat.zero_or]

theorem getRel_snoc_left (l : List ℕ) (x i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    getRel (l ++ [x]) i = getRel l i := getRel_append_left _ _ _ h1 h2

theorem tail_rest (n r m p dD dA : ℕ) (prv c2 : List ℕ) (g xa xb : ℕ)
    (hl : c2.length = p + 1 + r) (hg : getRel c2 (p + 1 + r) = g)
    (ha : getRel c2 (dD + dA) = xa) (hb : getRel c2 p = xb)
    (h1 : 1 ≤ dD + dA) (h2 : dD + dA ≤ p) :
    getRel ([Rule.not (p + r + 1), Rule.and (p + r + 2) (dD + dA), Rule.not (p + r + 2),
      Rule.and (p + r + 4) p, Rule.or (p + r + 3) (p + r + 5)].foldl
        (fun cur rl => cur ++ [evalRule n r m prv cur rl]) c2) (p + r + 6)
      = (((2 ^ (n ^ r) - 1) ^^^ g) &&& xa) |||
          (((2 ^ (n ^ r) - 1) ^^^ ((2 ^ (n ^ r) - 1) ^^^ g)) &&& xb) := by
  simp only [List.foldl_cons, List.foldl_nil]
  have s1 : evalRule n r m prv c2 (.not (p + r + 1)) = (2 ^ (n ^ r) - 1) ^^^ g := by
    simp only [evalRule]; rw [show p + r + 1 = p + 1 + r by omega, hg]
  rw [s1]
  generalize (2 ^ (n ^ r) - 1) ^^^ g = u
  have s2 : evalRule n r m prv (c2 ++ [u]) (.and (p + r + 2) (dD + dA)) = u &&& xa := by
    simp only [evalRule]
    rw [getRel_snoc_last c2 u (p + r + 2) (by omega), getRel_snoc_left c2 u (dD + dA) h1 (by omega), ha]
  rw [s2]
  generalize u &&& xa = X
  have s3 : evalRule n r m prv (c2 ++ [u] ++ [X]) (.not (p + r + 2))
      = (2 ^ (n ^ r) - 1) ^^^ u := by
    simp only [evalRule]
    rw [getRel_snoc_left (c2 ++ [u]) X (p + r + 2) (by omega) (by simp; omega),
      getRel_snoc_last c2 u (p + r + 2) (by omega)]
  rw [s3]
  generalize (2 ^ (n ^ r) - 1) ^^^ u = Nn
  have s4 : evalRule n r m prv (c2 ++ [u] ++ [X] ++ [Nn])
      (.and (p + r + 4) p) = Nn &&& xb := by
    simp only [evalRule]
    rw [getRel_snoc_last (c2 ++ [u] ++ [X]) Nn (p + r + 4) (by simp; omega),
      getRel_snoc_left (c2 ++ [u] ++ [X]) Nn p (by omega) (by simp; omega),
      getRel_snoc_left (c2 ++ [u]) X p (by omega) (by simp; omega),
      getRel_snoc_left c2 u p (by omega) (by omega), hb]
  rw [s4]
  generalize Nn &&& xb = Y
  rw [getRel_snoc_last (c2 ++ [u] ++ [X] ++ [Nn] ++ [Y]) _ (p + r + 6) (by simp; omega)]
  simp only [evalRule]
  rw [getRel_snoc_last (c2 ++ [u] ++ [X] ++ [Nn]) Y (p + r + 5) (by simp; omega),
    getRel_snoc_left (c2 ++ [u] ++ [X] ++ [Nn]) Y (p + r + 3) (by omega) (by simp; omega),
    getRel_snoc_left (c2 ++ [u] ++ [X]) Nn (p + r + 3) (by omega) (by simp; omega),
    getRel_snoc_last (c2 ++ [u]) X (p + r + 3) (by simp; omega)]

theorem tail_val (n r m : ℕ) (hn : 1 ≤ n) (prv cur : List ℕ) (dD dA dB : ℕ)
    (h1 : 1 ≤ dD) (h2 : 1 ≤ dA) (h3 : 1 ≤ dB) (hl : cur.length = dD + dA + dB)
    (hd : getRel cur dD < 2 ^ (n ^ r)) (ha : getRel cur (dD + dA) < 2 ^ (n ^ r))
    (hb : getRel cur (dD + dA + dB) < 2 ^ (n ^ r)) :
    getRel ((tailR dD dA (dD + dA + dB) r).foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
      (dD + dA + dB + r + 6)
      = if getRel cur dD = 2 ^ (n ^ r) - 1 then getRel cur (dD + dA) else getRel cur (dD + dA + dB) := by
  unfold tailR
  rw [List.foldl_append, List.foldl_append]
  have hc1 : ([Rule.not dD].foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
      = cur ++ [(2 ^ (n ^ r) - 1) ^^^ getRel cur dD] := rfl
  rw [hc1]
  obtain ⟨⟨x, hx, _⟩, hg⟩ := foldl_exs n r m prv r (dD + dA + dB + 1) 1
    (cur ++ [(2 ^ (n ^ r) - 1) ^^^ getRel cur dD]) (by simp [hl]) (by omega)
  try simp only at hx hg
  rw [tail_rest n r m (dD + dA + dB) dD dA prv _ _ (getRel cur (dD + dA)) (getRel cur (dD + dA + dB))
    (by rw [hx]; simp [hl, exs_len] at *; omega) hg]
  · rw [getRel_snoc_last _ _ _ (by simp [hl])]
    exact sel n r _ _ _ hn hd ha hb
  · rw [hx, List.append_assoc, getRel_append_left _ _ _ (by omega) (by omega)]
  · rw [hx, List.append_assoc, getRel_append_left _ _ _ (by omega) (by omega)]
  · omega
  · omega

theorem wf_pos (r : ℕ) (o : Bool) (T : List Rule) (h : WellFormed r o T = true) :
    1 ≤ T.length ∧ wfAux r T.length o 0 T = true := by
  unfold WellFormed at h; rw [Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  cases T with
  | nil => simp at h
  | cons _ _ => simp

theorem round_C (n r m : ℕ) (o : Bool) (A B D : List Rule) (hA : WellFormed r o A = true)
    (hB : WellFormed r o B = true) (hD : WellFormed r o D = true) (d a b t : List ℕ)
    (hd : d.length = D.length) (ha : a.length = A.length) (hb : b.length = B.length) :
    PEqualNP.UniformTemplate.round n r m (mkC r A B D) (d ++ a ++ b ++ t) =
      (tailR D.length A.length (D.length + A.length + B.length) r).foldl
        (fun cur rl => cur ++ [evalRule n r m (d ++ a ++ b ++ t) cur rl])
        (PEqualNP.UniformTemplate.round n r m D d ++ PEqualNP.UniformTemplate.round n r m A a ++
          PEqualNP.UniformTemplate.round n r m B b) := by
  have wD := (wf_pos r o D hD).2
  have wA := (wf_pos r o A hA).2
  have wB := (wf_pos r o B hB).2
  unfold mkC
  conv_lhs => unfold PEqualNP.UniformTemplate.round
  rw [List.foldl_append, List.foldl_append, List.foldl_append]
  have eD := foldl_sh n r m 0 D.length o [] (d ++ a ++ b ++ t) [] d (a ++ b ++ t) rfl rfl hd
    (by simp) D [] wD
  simp only [List.append_nil, List.nil_append] at eD
  rw [eD]
  have eA := foldl_sh n r m D.length A.length o (PEqualNP.UniformTemplate.round n r m D d)
    (d ++ a ++ b ++ t) d a (b ++ t) (round_len _ _ _ _ _) hd ha (by simp) A [] wA
  rw [List.append_nil] at eA
  rw [show List.foldl (fun cur rl => cur ++ [evalRule n r m d cur rl]) [] D
    = PEqualNP.UniformTemplate.round n r m D d from rfl, eA]
  have eB := foldl_sh n r m (D.length + A.length) B.length o
    (PEqualNP.UniformTemplate.round n r m D d ++ PEqualNP.UniformTemplate.round n r m A a)
    (d ++ a ++ b ++ t) (d ++ a) b t (by simp [round_len]) (by simp [hd, ha]) hb rfl B [] wB
  rw [List.append_nil] at eB
  rw [show List.foldl (fun cur rl => cur ++ [evalRule n r m a cur rl]) [] A
    = PEqualNP.UniformTemplate.round n r m A a from rfl, eB]
  rfl

theorem map_zero_map (L : List Rule) (f : Rule → Rule) :
    ((L.map f).map fun _ => (0:ℕ)) = L.map fun _ => (0:ℕ) := by
  simp [List.map_map, Function.comp_def]

theorem iter_C (n r m : ℕ) (o : Bool) (A B D : List Rule) (hA : WellFormed r o A = true)
    (hB : WellFormed r o B = true) (hD : WellFormed r o D = true) : ∀ k, ∃ t,
    iter n r m (mkC r A B D) k ((mkC r A B D).map fun _ => 0) =
      iter n r m D k (D.map fun _ => 0) ++ iter n r m A k (A.map fun _ => 0) ++
        iter n r m B k (B.map fun _ => 0) ++ t := by
  intro k
  induction k with
  | zero =>
    refine ⟨(tailR D.length A.length (D.length + A.length + B.length) r).map fun _ => 0, ?_⟩
    show (mkC r A B D).map _ = _
    simp only [mkC, List.map_append, map_zero_map]
    rfl
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    rw [iter_succ', ht, round_C n r m o A B D hA hB hD _ _ _ _ (iter_len _ _ _ _ _ _ (by simp))
      (iter_len _ _ _ _ _ _ (by simp)) (iter_len _ _ _ _ _ _ (by simp))]
    obtain ⟨x, hx⟩ := foldl_prefix n r m _ (tailR D.length A.length (D.length + A.length + B.length) r)
      (PEqualNP.UniformTemplate.round n r m D (iter n r m D k (D.map fun _ => 0)) ++
        PEqualNP.UniformTemplate.round n r m A (iter n r m A k (A.map fun _ => 0)) ++
        PEqualNP.UniformTemplate.round n r m B (iter n r m B k (B.map fun _ => 0)))
    rw [hx, ← iter_succ', ← iter_succ', ← iter_succ']
    exact ⟨x, rfl⟩

theorem wf_mkC (r : ℕ) (o : Bool) (A B D : List Rule) (hA : WellFormed r o A = true)
    (hB : WellFormed r o B = true) (hD : WellFormed r o D = true) :
    WellFormed r o (mkC r A B D) = true := by
  obtain ⟨lD, wD⟩ := wf_pos r o D hD
  obtain ⟨lA, wA⟩ := wf_pos r o A hA
  obtain ⟨lB, wB⟩ := wf_pos r o B hB
  have hlen := mkC_len r A B D
  unfold WellFormed
  rw [Bool.and_eq_true]
  constructor
  · cases h : mkC r A B D with
    | nil => rw [h] at hlen; simp at hlen
    | cons _ _ => rfl
  · rw [hlen]
    unfold mkC
    rw [wfAux_append, wfAux_append, wfAux_append]
    simp only [List.length_map, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := wfAux_sh r D.length (D.length + A.length + B.length + r + 6) o 0 (by omega) D 0 wD
      simpa using this
    · have := wfAux_sh r A.length (D.length + A.length + B.length + r + 6) o D.length (by omega) A 0 wA
      simpa using this
    · have := wfAux_sh r B.length (D.length + A.length + B.length + r + 6) o (D.length + A.length)
        (by omega) B 0 wB
      simpa [Nat.add_assoc] using this
    · unfold tailR
      rw [wfAux_append, wfAux_append, Bool.and_eq_true, Bool.and_eq_true]
      simp only [List.length_append, List.length_map, List.length_singleton, exs_len, zero_add]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [wfAux_cons]; simp only [ok, wfAux, Bool.and_true, decide_eq_true_eq]; omega
      · apply wfAux_exs <;> omega
      · simp only [wfAux_cons, ok, wfAux, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        omega

theorem key (n r m : ℕ) (o : Bool) (A B D : List Rule) (hA : WellFormed r o A = true)
    (hB : WellFormed r o B = true) (hD : WellFormed r o D = true) (hn : 1 ≤ n) (k : ℕ)
    (hk : (mkC r A B D).length * n ^ r ≤ k)
    (sA : (getRel (iter n r m A k (A.map fun _ => 0)) A.length == 2 ^ (n ^ r) - 1) = answer n r m A)
    (sB : (getRel (iter n r m B k (B.map fun _ => 0)) B.length == 2 ^ (n ^ r) - 1) = answer n r m B)
    (sD : (getRel (iter n r m D k (D.map fun _ => 0)) D.length == 2 ^ (n ^ r) - 1) = answer n r m D) :
    (getRel (iter n r m (mkC r A B D) k ((mkC r A B D).map fun _ => 0)) (mkC r A B D).length
        == 2 ^ (n ^ r) - 1) = if answer n r m D then answer n r m A else answer n r m B := by
  obtain ⟨lD, -⟩ := wf_pos r o D hD
  obtain ⟨lA, -⟩ := wf_pos r o A hA
  obtain ⟨lB, -⟩ := wf_pos r o B hB
  have hpos : 0 < n ^ r := pow_pos (by omega) r
  have h1 : 1 ≤ (mkC r A B D).length * n ^ r := Nat.mul_pos (by rw [mkC_len]; omega) hpos
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, ht⟩ := iter_C n r m o A B D hA hB hD k'
  have hDl := iter_len n r m D k' (D.map fun _ => 0) (by simp)
  have hAl := iter_len n r m A k' (A.map fun _ => 0) (by simp)
  have hBl := iter_len n r m B k' (B.map fun _ => 0) (by simp)
  rw [iter_succ', ht, round_C n r m o A B D hA hB hD _ _ _ _ hDl hAl hBl, mkC_len]
  rw [← iter_succ', ← iter_succ', ← iter_succ'] at *
  have rD := iter_len n r m D (k' + 1) (D.map fun _ => 0) (by simp)
  have rA := iter_len n r m A (k' + 1) (A.map fun _ => 0) (by simp)
  have rB := iter_len n r m B (k' + 1) (B.map fun _ => 0) (by simp)
  have bD : getRel (iter n r m D (k' + 1) (D.map fun _ => 0)) D.length < 2 ^ (n ^ r) :=
    iter_lt n r m D (k' + 1) _ (zeros_lt n r D) (D.length - 1)
  have bA : getRel (iter n r m A (k' + 1) (A.map fun _ => 0)) A.length < 2 ^ (n ^ r) :=
    iter_lt n r m A (k' + 1) _ (zeros_lt n r A) (A.length - 1)
  have bB : getRel (iter n r m B (k' + 1) (B.map fun _ => 0)) B.length < 2 ^ (n ^ r) :=
    iter_lt n r m B (k' + 1) _ (zeros_lt n r B) (B.length - 1)
  generalize iter n r m D (k' + 1) (D.map fun _ => 0) = RD at *
  generalize iter n r m A (k' + 1) (A.map fun _ => 0) = RA at *
  generalize iter n r m B (k' + 1) (B.map fun _ => 0) = RB at *
  have gD : getRel (RD ++ RA ++ RB) D.length = getRel RD D.length := by
    rw [List.append_assoc, getRel_append_left _ _ _ lD (by omega)]
  have gA : getRel (RD ++ RA ++ RB) (D.length + A.length) = getRel RA A.length := by
    rw [getRel_append_left _ _ _ (by omega) (by simp; omega), getRel_append_right _ _ _ (by omega)]
    congr 1; omega
  have gB : getRel (RD ++ RA ++ RB) (D.length + A.length + B.length) = getRel RB B.length := by
    rw [getRel_append_right _ _ _ (by simp; omega)]; congr 1; simp; omega
  rw [tail_val n r m hn _ (RD ++ RA ++ RB) D.length A.length B.length lD lA lB (by simp; omega)
    (by rw [gD]; exact bD) (by rw [gA]; exact bA) (by rw [gB]; exact bB)]
  rw [gD, gA, gB, ← sD, ← sA, ← sB]
  by_cases h : getRel RD D.length = 2 ^ (n ^ r) - 1 <;> simp [h]

end PEqualNP.Outside.L_lib_24610_aux

theorem PEqualNP.Outside.L_lib_24610 : ∀ (r : ℕ) (o : Bool) (A B D : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o A = true → PEqualNP.UniformTemplate.WellFormed r o B = true → PEqualNP.UniformTemplate.WellFormed r o D = true →
  let steady : ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun n m T =>
    ∀ k : ℕ, T.length * n ^ r ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m T;
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧
    C.length ≤ A.length + B.length + D.length + r + 6 ∧
    ∀ n m : ℕ, 1 ≤ n → steady n m A → steady n m B → steady n m D →
      steady n m C ∧
      PEqualNP.UniformTemplate.answer n r m C =
        ((PEqualNP.UniformTemplate.answer n r m D && PEqualNP.UniformTemplate.answer n r m A) || (!(PEqualNP.UniformTemplate.answer n r m D) && PEqualNP.UniformTemplate.answer n r m B)) := by
  intro r o A B D hA hB hD
  dsimp only
  refine ⟨PEqualNP.Outside.L_lib_24610_aux.mkC r A B D,
    PEqualNP.Outside.L_lib_24610_aux.wf_mkC r o A B D hA hB hD,
    by rw [PEqualNP.Outside.L_lib_24610_aux.mkC_len]; omega, ?_⟩
  intro n m hn sA sB sD
  have hlen := PEqualNP.Outside.L_lib_24610_aux.mkC_len r A B D
  have hk : ∀ k, (PEqualNP.Outside.L_lib_24610_aux.mkC r A B D).length * n ^ r ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m
        (PEqualNP.Outside.L_lib_24610_aux.mkC r A B D) k
        ((PEqualNP.Outside.L_lib_24610_aux.mkC r A B D).map fun _ => 0))
        (PEqualNP.Outside.L_lib_24610_aux.mkC r A B D).length == 2 ^ (n ^ r) - 1)
      = if PEqualNP.UniformTemplate.answer n r m D then PEqualNP.UniformTemplate.answer n r m A
        else PEqualNP.UniformTemplate.answer n r m B := by
    intro k hk
    have le : ∀ x, x ≤ (PEqualNP.Outside.L_lib_24610_aux.mkC r A B D).length →
        x * n ^ r ≤ k := fun x hx => le_trans (Nat.mul_le_mul_right _ hx) hk
    exact PEqualNP.Outside.L_lib_24610_aux.key n r m o A B D hA hB hD hn k hk
      (sA k (le _ (by omega))) (sB k (le _ (by omega))) (sD k (le _ (by omega)))
  have hans : PEqualNP.UniformTemplate.answer n r m (PEqualNP.Outside.L_lib_24610_aux.mkC r A B D)
      = if PEqualNP.UniformTemplate.answer n r m D then PEqualNP.UniformTemplate.answer n r m A
        else PEqualNP.UniformTemplate.answer n r m B := hk _ le_rfl
  refine ⟨fun k hk' => by rw [hk k hk', hans], ?_⟩
  rw [hans]
  cases PEqualNP.UniformTemplate.answer n r m D <;> simp

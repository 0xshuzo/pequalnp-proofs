import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24720_aux
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          simp [h3, h1]

theorem qA {n L i j : Nat} (Y : Nat) (hn : 0 < n) (hij : j < i) :
    (L + n ^ i * Y) / n ^ j % n = L / n ^ j % n := by
  have hp : n ^ i = n ^ j * (n * n ^ (i - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hp, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hn j), mul_assoc,
    Nat.add_mul_mod_self_left]

theorem qB {n L i : Nat} (Y : Nat) (hn : 0 < n) (hL : L < n ^ i) :
    (L + n ^ i * Y) / n ^ i = Y := by
  rw [Nat.add_mul_div_left _ _ (pow_pos hn i), Nat.div_eq_of_lt hL, zero_add]

theorem qC {n L i j : Nat} (Y : Nat) (hn : 0 < n) (hL : L < n ^ i) (hij : i < j) :
    (L + n ^ i * Y) / n ^ j = Y / n / n ^ (j - i - 1) := by
  have hp : n ^ j = n ^ i * n * n ^ (j - i - 1) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, qB Y hn hL]

theorem setDig_spec {n t r a v : Nat} (hn : 0 < n) (ht : t < n ^ r) (ha1 : 1 ≤ a) (har : a ≤ r)
    (hv : v < n) :
    setDig n t a v < n ^ r ∧ dig n (setDig n t a v) a = v ∧
    ∀ b, 1 ≤ b → b ≠ a → dig n (setDig n t a v) b = dig n t b := by
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hL : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  have hform : setDig n t a v =
      t % n ^ (a - 1) + n ^ (a - 1) * (v + n * (t / n ^ (a - 1) / n)) := by
    have h1 := Nat.mod_add_div t (n ^ (a - 1))
    have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
    unfold setDig dig
    rw [← h2, mul_add] at h1
    rw [mul_add, mul_comm (t / n ^ (a - 1) % n) (n ^ (a - 1)), mul_comm v (n ^ (a - 1))]
    generalize n ^ (a - 1) * (t / n ^ (a - 1) % n) = X at h1 ⊢
    generalize n ^ (a - 1) * (n * (t / n ^ (a - 1) / n)) = Z at h1 ⊢
    generalize n ^ (a - 1) * v = W at h1 ⊢
    generalize t % n ^ (a - 1) = L at h1 ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hra : a - 1 < r := by omega
    have e1 : setDig n t a v / n ^ r = t / n ^ (a - 1) / n / n ^ (r - (a - 1) - 1) := by
      rw [hform, qC _ hn hL hra, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
    have e2 : t / n ^ r = t / n ^ (a - 1) / n / n ^ (r - (a - 1) - 1) := by
      conv_lhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qC _ hn hL hra]
    have e3 : t / n ^ r = 0 := Nat.div_eq_of_lt ht
    by_contra hc
    push_neg at hc
    have := Nat.div_pos hc (pow_pos hn r)
    omega
  · unfold dig
    rw [hform, qB _ hn hL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · intro b hb1 hba
    unfold dig
    rw [hform]
    have hne : b - 1 ≠ a - 1 := by omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [qA _ hn h]
      conv_rhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qA _ hn h]
    · rw [qC _ hn hL h, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
      conv_rhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qC _ hn hL h]

theorem dig_ext {n : Nat} (hn : 0 < n) : ∀ (r s t : Nat), s < n ^ r → t < n ^ r →
    (∀ b, 1 ≤ b → b ≤ r → dig n s b = dig n t b) → s = t
  | 0, s, t, hs, ht, _ => by simp at hs ht; omega
  | r + 1, s, t, hs, ht, h => by
    have key : ∀ x b, 1 ≤ b → dig n (x / n) b = dig n x (b + 1) := by
      intro x b hb
      unfold dig
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show b + 1 - 1 = b - 1 + 1 by omega]
    have hs' : s / n < n ^ r := by rw [Nat.div_lt_iff_lt_mul hn, ← pow_succ]; exact hs
    have ht' : t / n < n ^ r := by rw [Nat.div_lt_iff_lt_mul hn, ← pow_succ]; exact ht
    have e1 : s / n = t / n := dig_ext hn r _ _ hs' ht' (fun b h1 h2 => by
      rw [key s b h1, key t b h1]; exact h (b + 1) (by omega) (by omega))
    have e0 : s % n = t % n := by
      have := h 1 le_rfl (by omega)
      simpa [dig] using this
    rw [← Nat.div_add_mod s n, ← Nat.div_add_mod t n, e1, e0]

theorem bnot {N t : Nat} (x : Nat) (ht : t < N) :
    ((2 ^ N - 1) ^^^ x).testBit t = !x.testBit t := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [ht]

theorem bex {n N t : Nat} (w a : Nat) (ht : t < N) :
    (maskOf N fun t => (List.range n).any fun v => w.testBit (setDig n t a v)).testBit t = true ↔
      ∃ v, v < n ∧ w.testBit (setDig n t a v) = true := by
  rw [tb_maskOf]
  simp [ht]

theorem getRel_lt {N : Nat} {l : List Nat} (h : ∀ x ∈ l, x < 2 ^ N) (i : Nat) :
    getRel l i < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i - 1]? with
  | none => simp only [Option.getD_none]; exact Nat.two_pow_pos N
  | some x => simp only [Option.getD_some]; exact h x (List.mem_of_getElem? hx)

theorem maskOf_lt (N : Nat) (p : Nat → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [tb_maskOf]
  have : ¬ i < N := by omega
  simp [this]

theorem evalRule_lt (n r m : Nat) (prv cur : List Nat) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r))
    (hc : ∀ x ∈ cur, x < 2 ^ (n ^ r)) (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt hc k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt hc i) (getRel_lt hc k)
  | not i => exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (getRel_lt hc i)
  | ex a i => exact maskOf_lt _ _
  | prev i => exact getRel_lt hp i

theorem fold_AB (n r m : Nat) (prv : List Nat) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (rs : List Rule) (cur : List Nat), (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur, x < 2 ^ (n ^ r)
  | [], _, h => h
  | rl :: rest, cur, h => by
    simp only [List.foldl_cons]
    apply fold_AB n r m prv hp rest
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · rw [List.mem_singleton.1 hx]; exact evalRule_lt n r m prv cur hp h rl

theorem iter_AB (n r m : Nat) (rules : List Rule) : ∀ (k : Nat) (s : List Nat),
    (∀ x ∈ s, x < 2 ^ (n ^ r)) → ∀ x ∈ iter n r m rules k s, x < 2 ^ (n ^ r)
  | 0, _, h => h
  | k + 1, s, h => iter_AB n r m rules k _ (fold_AB n r m s h rules [] (by simp))

theorem full_bits {N x : Nat} (hx : x < 2 ^ N) :
    (x == 2 ^ N - 1) = true ↔ ∀ t, t < N → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · rintro rfl t ht
    rw [Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · have : x.testBit t = false := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [ht, this]

theorem foldl_len (n r m : ℕ) (prv : List ℕ) :
    ∀ (rs : List Rule) (cur : List ℕ),
      (rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur).length
        = cur.length + rs.length := by
  intro rs
  induction rs with
  | nil => intro cur; simp
  | cons a rs ih =>
    intro cur
    simp only [List.foldl_cons]
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem foldl_eq (n r m : ℕ) (prv prv' : List ℕ) :
    ∀ (rs : List Rule),
      (∀ i : ℕ, Rule.prev i ∈ rs → getRel prv i = getRel prv' i) →
      ∀ (cur : List ℕ),
      rs.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur
        = rs.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) cur := by
  intro rs
  induction rs with
  | nil => intro _ cur; rfl
  | cons a rs ih =>
    intro h cur
    simp only [List.foldl_cons]
    have ha : evalRule n r m prv cur a = evalRule n r m prv' cur a := by
      cases a with
      | prev i =>
        simp only [evalRule]
        exact h i (List.mem_cons_self ..)
      | _ => rfl
    rw [ha]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _

theorem fold_pre (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat),
    ∃ ys, rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur = cur ++ ys
  | [], cur => ⟨[], by simp⟩
  | rl :: rest, cur => by
    obtain ⟨ys, h⟩ := fold_pre n r m prv rest (cur ++ [evalRule n r m prv cur rl])
    exact ⟨evalRule n r m prv cur rl :: ys, by rw [List.foldl_cons, h]; simp⟩

theorem fold_spec (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat) (j : Nat)
    (rl : Rule), rs[j]? = some rl →
    (rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur).getD (cur.length + j) 0 =
      evalRule n r m prv
        ((rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur).take (cur.length + j)) rl
  | [], _, _, _, h => by simp at h
  | a :: rest, cur, 0, rl, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    obtain ⟨ys, hy⟩ := fold_pre n r m prv rest (cur ++ [evalRule n r m prv cur a])
    rw [List.foldl_cons, hy]
    simp [List.getD_eq_getElem?_getD]
  | a :: rest, cur, j + 1, rl, h => by
    rw [List.getElem?_cons_succ] at h
    rw [List.foldl_cons, show cur.length + (j + 1) = (cur ++ [evalRule n r m prv cur a]).length + j by
      simp only [List.length_append, List.length_singleton]; omega]
    exact fold_spec n r m prv rest _ j rl h

theorem round_spec (n r m : Nat) (rules : List Rule) (s : List Nat) (j : Nat) (rl : Rule)
    (h : rules[j]? = some rl) :
    getRel (UniformTemplate.round n r m rules s) (j + 1) =
      evalRule n r m s ((UniformTemplate.round n r m rules s).take j) rl := by
  have := fold_spec n r m s rules [] j rl h
  simp only [List.length_nil, Nat.zero_add] at this
  show (UniformTemplate.round n r m rules s).getD (j + 1 - 1) 0 = _
  rw [Nat.add_sub_cancel]
  exact this

theorem getRel_take (l : List Nat) {i j : Nat} (h1 : 1 ≤ i) (h2 : i ≤ j) :
    getRel (l.take j) i = getRel l i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega)]

theorem iter_round (n r m : Nat) (rules : List Rule) : ∀ (k : Nat) (s : List Nat),
    iter n r m rules k (UniformTemplate.round n r m rules s) =
      UniformTemplate.round n r m rules (iter n r m rules k s)
  | 0, _ => rfl
  | k + 1, s => iter_round n r m rules k _

theorem iter_succ (n r m : Nat) (rules : List Rule) (j : Nat) (s : List Nat) :
    iter n r m rules (j + 1) s = UniformTemplate.round n r m rules (iter n r m rules j s) :=
  iter_round n r m rules j s

theorem roundTake (n r m : Nat) (T X : List Rule) (s : List Nat)
    (hp : ∀ i, Rule.prev i ∈ T → 1 ≤ i ∧ i ≤ T.length) :
    (UniformTemplate.round n r m (T ++ X) s).take T.length =
      UniformTemplate.round n r m T (s.take T.length) := by
  unfold UniformTemplate.round
  rw [List.foldl_append]
  obtain ⟨ys, hy⟩ := fold_pre n r m s X (T.foldl (fun c rl => c ++ [evalRule n r m s c rl]) [])
  rw [hy]
  have hlen : (T.foldl (fun c rl => c ++ [evalRule n r m s c rl]) []).length = T.length := by
    rw [foldl_len]; simp
  rw [List.take_left' hlen]
  exact foldl_eq n r m s (s.take T.length) T
    (fun i hi => (getRel_take s (hp i hi).1 (hp i hi).2).symm) []

theorem iterTake (n r m : Nat) (T X : List Rule)
    (hp : ∀ i, Rule.prev i ∈ T → 1 ≤ i ∧ i ≤ T.length) : ∀ (k : Nat) (s : List Nat),
    (iter n r m (T ++ X) k s).take T.length = iter n r m T k (s.take T.length)
  | 0, _ => rfl
  | k + 1, s => by
    show (iter n r m (T ++ X) k (UniformTemplate.round n r m (T ++ X) s)).take T.length =
      iter n r m T k (UniformTemplate.round n r m T (s.take T.length))
    rw [iterTake n r m T X hp k, roundTake n r m T X s hp]

theorem initTake (T X : List Rule) :
    ((T ++ X).map fun _ => (0 : Nat)).take T.length = T.map fun _ => (0 : Nat) := by
  rw [List.map_append]
  exact List.take_left' (by simp)

theorem wf_prev (r d : Nat) (o : Bool) : ∀ (A : List Rule) (j : Nat), wfAux r d o j A = true →
    ∀ i, Rule.prev i ∈ A → 1 ≤ i ∧ i ≤ d
  | [], _, _, i, hi => by simp at hi
  | a :: A, j, h, i, hi => by
    simp only [wfAux, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hi with he | he
    · subst he; simpa using h.1
    · exact wf_prev r d o A (j + 1) h.2 i he

theorem wfAux_mono (r d d' : Nat) (o : Bool) (hd : d ≤ d') : ∀ (A : List Rule) (j : Nat),
    wfAux r d o j A = true → wfAux r d' o j A = true
  | [], _, _ => rfl
  | a :: A, j, h => by
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, wfAux_mono r d d' o hd A (j + 1) h.2⟩
    have h1 := h.1
    cases a <;> simp_all <;> omega

theorem wfAux_append (r d : Nat) (o : Bool) : ∀ (A B : List Rule) (j : Nat),
    wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B)
  | [], B, j => by simp [wfAux]
  | a :: A, B, j => by
    rw [List.cons_append]
    simp only [wfAux]
    rw [wfAux_append r d o A B (j + 1), Bool.and_assoc, List.length_cons,
      show j + 1 + A.length = j + (A.length + 1) by omega]

def exChain : Nat → Nat → Nat → List Rule
  | _, _, 0 => []
  | p, a, J + 1 => Rule.ex a p :: exChain (p + 1) (a + 1) J

theorem exChain_len : ∀ (J p a : Nat), (exChain p a J).length = J
  | 0, _, _ => rfl
  | J + 1, p, a => by simp [exChain, exChain_len J]

theorem exChain_get : ∀ (J p a i : Nat), i < J →
    (exChain p a J)[i]? = some (Rule.ex (a + i) (p + i))
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | J + 1, p, a, 0, _ => rfl
  | J + 1, p, a, i + 1, h => by
    rw [show exChain p a (J + 1) = Rule.ex a p :: exChain (p + 1) (a + 1) J from rfl,
      List.getElem?_cons_succ, exChain_get J (p + 1) (a + 1) i (by omega)]
    congr 2 <;> omega

theorem exChain_wf (r d : Nat) (o : Bool) : ∀ (J p a : Nat), 1 ≤ a → a + J ≤ r + 1 → 1 ≤ p →
    wfAux r d o p (exChain p a J) = true
  | 0, _, _, _, _, _ => rfl
  | J + 1, p, a, ha, haJ, hp => by
    simp only [exChain, wfAux, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, exChain_wf r d o J (p + 1) (a + 1) (by omega) (by omega) (by omega)⟩

def kb : Bool → Nat → Rule
  | true, _ => Rule.eq 1 1
  | false, q => Rule.not q

def Rtail (L r : Nat) (b : Bool) : List Rule :=
  [Rule.not (L + r + 1), Rule.eq 1 2, Rule.not (L + r + 3), Rule.ex 1 (L + r + 4),
    Rule.ex 2 (L + r + 5), Rule.not (L + r + 6), Rule.eq 1 1, kb b (L + r + 8),
    Rule.and (L + r + 7) (L + r + 9), Rule.and (L + r + 6) (L + r + 2),
    Rule.or (L + r + 10) (L + r + 11)]

def Xr (L r : Nat) (b : Bool) : List Rule :=
  Rule.not L :: (exChain (L + 1) 1 r ++ Rtail L r b)

theorem Xr_len (L r : Nat) (b : Bool) : (Xr L r b).length = r + 12 := by
  simp only [Xr, Rtail, List.length_cons, List.length_append, exChain_len, List.length_nil]

theorem Xr_chain (L r : Nat) (b : Bool) (i : Nat) (h : i < r) :
    (Xr L r b)[1 + i]? = some (Rule.ex (1 + i) (L + 1 + i)) := by
  rw [show 1 + i = i + 1 by omega]
  unfold Xr
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [exChain_len]; exact h),
    exChain_get r (L + 1) 1 i h, Nat.add_comm 1 i]

theorem Xr_R (L r : Nat) (b : Bool) (q : Nat) :
    (Xr L r b)[1 + r + q]? = (Rtail L r b)[q]? := by
  rw [show 1 + r + q = (r + q) + 1 by omega]
  unfold Xr
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by rw [exChain_len]; omega),
    exChain_len, Nat.add_sub_cancel_left]

theorem wfC (r : Nat) (o : Bool) (T : List Rule) (b : Bool) (hr : 2 ≤ r)
    (hT : WellFormed r o T = true) : WellFormed r o (T ++ Xr T.length r b) = true := by
  unfold WellFormed at hT ⊢
  simp only [Bool.and_eq_true] at hT ⊢
  have hL : 1 ≤ T.length := by
    cases T with
    | nil => simp at hT
    | cons _ _ => simp
  refine ⟨by simp [Xr], ?_⟩
  rw [wfAux_append, Bool.and_eq_true]
  refine ⟨wfAux_mono r T.length _ o (by simp) T 0 hT.2, ?_⟩
  rw [Nat.zero_add]
  unfold Xr
  simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hL, le_rfl⟩, ?_⟩
  rw [wfAux_append, Bool.and_eq_true, exChain_len]
  refine ⟨exChain_wf r _ o r (T.length + 1) 1 le_rfl (by omega) (by omega), ?_⟩
  cases b <;> simp [Rtail, kb, wfAux] <;> omega

theorem chain_sem {n r : Nat} (hn : 0 < n) (F : List Nat) (p0 : Nat) : ∀ (J : Nat), J ≤ r →
    (∀ j, 1 ≤ j → j ≤ J → getRel F (p0 + j) = maskOf (n ^ r) (fun t => (List.range n).any
      fun v => (getRel F (p0 + j - 1)).testBit (setDig n t j v))) →
    ∀ t, t < n ^ r → ((getRel F (p0 + J)).testBit t = true ↔
      ∃ s, s < n ^ r ∧ (getRel F p0).testBit s = true ∧ ∀ b, J < b → b ≤ r → dig n s b = dig n t b)
  | 0, _, _ => by
    intro t ht
    simp only [Nat.add_zero]
    constructor
    · intro h; exact ⟨t, ht, h, fun _ _ _ => rfl⟩
    · rintro ⟨u, hu, h1, h2⟩
      have := dig_ext hn r u t hu ht (fun b hb1 hb2 => h2 b (by omega) hb2)
      subst this; exact h1
  | J + 1, hJ, H => by
    intro t ht
    have IH := chain_sem hn F p0 J (by omega) (fun j h1 h2 => H j h1 (by omega))
    rw [H (J + 1) (by omega) le_rfl, bex _ _ ht, show p0 + (J + 1) - 1 = p0 + J by omega]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨h1, h2, h3⟩ := setDig_spec (a := J + 1) hn ht (by omega) hJ hv
      obtain ⟨u, hu, hub, hud⟩ := (IH _ h1).1 hb
      exact ⟨u, hu, hub, fun c hc1 hc2 => by
        rw [hud c (by omega) hc2, h3 c (by omega) (by omega)]⟩
    · rintro ⟨u, hu, hub, hud⟩
      have hv : dig n u (J + 1) < n := Nat.mod_lt _ hn
      obtain ⟨h1, h2, h3⟩ := setDig_spec (a := J + 1) hn ht (by omega) hJ hv
      refine ⟨_, hv, (IH _ h1).2 ⟨u, hu, hub, fun c hc1 hc2 => ?_⟩⟩
      by_cases hc : c = J + 1
      · subst hc; rw [h2]
      · rw [h3 c (by omega) hc, hud c (by omega) hc2]

theorem lastBit {n r m : Nat} (hn : 1 ≤ n) (hr : 2 ≤ r) (T : List Rule) (b : Bool) (L : Nat)
    (hTL : T.length = L) (hL : 1 ≤ L) (s : List Nat) (hs : ∀ x ∈ s, x < 2 ^ (n ^ r)) :
    (getRel (UniformTemplate.round n r m (T ++ Xr L r b) s) (L + r + 12) == 2 ^ (n ^ r) - 1) =
      (if n = 1 then b else
        (getRel (UniformTemplate.round n r m (T ++ Xr L r b) s) L == 2 ^ (n ^ r) - 1)) := by
  have hn0 : 0 < n := hn
  obtain ⟨F, hF⟩ : ∃ F, F = UniformTemplate.round n r m (T ++ Xr L r b) s := ⟨_, rfl⟩
  rw [← hF]
  have hAB : ∀ x ∈ F, x < 2 ^ (n ^ r) := by
    rw [hF]; exact fold_AB n r m s hs _ [] (by simp)
  have P : ∀ q p rl, p = L + q + 1 → (Xr L r b)[q]? = some rl →
      getRel F p = evalRule n r m s (F.take (p - 1)) rl := by
    intro q p rl hp h
    subst hp
    rw [show L + q + 1 - 1 = L + q by omega, hF]
    apply round_spec
    rw [List.getElem?_append_right (by omega), show L + q - T.length = q by omega]
    exact h
  have PR : ∀ q p rl, p = L + r + 2 + q → (Rtail L r b)[q]? = some rl →
      getRel F p = evalRule n r m s (F.take (p - 1)) rl := by
    intro q p rl hp h
    exact P (1 + r + q) p rl (by omega) (by rw [Xr_R]; exact h)
  have e1 : getRel F (L + 1) = (2 ^ (n ^ r) - 1) ^^^ getRel F L := by
    rw [P 0 (L + 1) (Rule.not L) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have ech : ∀ j, 1 ≤ j → j ≤ r → getRel F (L + 1 + j) = maskOf (n ^ r) (fun t =>
      (List.range n).any fun v => (getRel F (L + 1 + j - 1)).testBit (setDig n t j v)) := by
    intro j h1 h2
    have hx : (Xr L r b)[j - 1 + 1]? = some (Rule.ex (1 + (j - 1)) (L + 1 + (j - 1))) := by
      rw [show j - 1 + 1 = 1 + (j - 1) by omega]; exact Xr_chain L r b (j - 1) (by omega)
    rw [P (j - 1 + 1) (L + 1 + j) _ (by omega) hx]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [show 1 + (j - 1) = j by omega, show L + 1 + (j - 1) = L + 1 + j - 1 by omega]
  have eU : getRel F (L + r + 2) = (2 ^ (n ^ r) - 1) ^^^ getRel F (L + r + 1) := by
    rw [PR 0 (L + r + 2) (Rule.not (L + r + 1)) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have e3 : getRel F (L + r + 3) = maskOf (n ^ r) (fun t => dig n t 1 == dig n t 2) := by
    rw [PR 1 (L + r + 3) (Rule.eq 1 2) (by omega) rfl]
    simp only [evalRule]
  have e4 : getRel F (L + r + 4) = (2 ^ (n ^ r) - 1) ^^^ getRel F (L + r + 3) := by
    rw [PR 2 (L + r + 4) (Rule.not (L + r + 3)) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have e5 : getRel F (L + r + 5) = maskOf (n ^ r) (fun t => (List.range n).any fun v =>
      (getRel F (L + r + 4)).testBit (setDig n t 1 v)) := by
    rw [PR 3 (L + r + 5) (Rule.ex 1 (L + r + 4)) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have e6 : getRel F (L + r + 6) = maskOf (n ^ r) (fun t => (List.range n).any fun v =>
      (getRel F (L + r + 5)).testBit (setDig n t 2 v)) := by
    rw [PR 4 (L + r + 6) (Rule.ex 2 (L + r + 5)) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have e7 : getRel F (L + r + 7) = (2 ^ (n ^ r) - 1) ^^^ getRel F (L + r + 6) := by
    rw [PR 5 (L + r + 7) (Rule.not (L + r + 6)) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have e8 : getRel F (L + r + 8) = maskOf (n ^ r) (fun t => dig n t 1 == dig n t 1) := by
    rw [PR 6 (L + r + 8) (Rule.eq 1 1) (by omega) rfl]
    simp only [evalRule]
  have eK : getRel F (L + r + 9) = evalRule n r m s (F.take (L + r + 8)) (kb b (L + r + 8)) := by
    rw [PR 7 (L + r + 9) (kb b (L + r + 8)) (by omega) rfl, show L + r + 9 - 1 = L + r + 8 by omega]
  have e10 : getRel F (L + r + 10) = getRel F (L + r + 7) &&& getRel F (L + r + 9) := by
    rw [PR 8 (L + r + 10) (Rule.and (L + r + 7) (L + r + 9)) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have e11 : getRel F (L + r + 11) = getRel F (L + r + 6) &&& getRel F (L + r + 2) := by
    rw [PR 9 (L + r + 11) (Rule.and (L + r + 6) (L + r + 2)) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have e12 : getRel F (L + r + 12) = getRel F (L + r + 10) ||| getRel F (L + r + 11) := by
    rw [PR 10 (L + r + 12) (Rule.or (L + r + 10) (L + r + 11)) (by omega) rfl]
    simp (disch := omega) only [evalRule, getRel_take]
  have hU : ∀ t, t < n ^ r → ((getRel F (L + r + 2)).testBit t = true ↔
      ∀ u, u < n ^ r → (getRel F L).testBit u = true) := by
    intro t ht
    have hc := chain_sem hn0 F (L + 1) r le_rfl ech t ht
    rw [eU, bnot _ ht, show L + r + 1 = L + 1 + r by omega]
    constructor
    · intro h u hu
      by_contra hne
      have h1 : (getRel F (L + 1)).testBit u = true := by
        rw [e1, bnot _ hu]; simpa using hne
      have h2 := hc.2 ⟨u, hu, h1, fun c hc1 hc2 => by omega⟩
      rw [h2] at h; simp at h
    · intro h
      cases hb : (getRel F (L + 1 + r)).testBit t with
      | false => rfl
      | true =>
        obtain ⟨u, hu, h1, -⟩ := hc.1 hb
        rw [e1, bnot _ hu, h u hu] at h1
        simp at h1
  have hNbit : ∀ u, u < n ^ r → (getRel F (L + r + 4)).testBit u = !(dig n u 1 == dig n u 2) := by
    intro u hu
    rw [e4, bnot _ hu, e3, tb_maskOf]
    simp [hu]
  have hN : ∀ t, t < n ^ r → ((getRel F (L + r + 6)).testBit t = true ↔ 2 ≤ n) := by
    intro t ht
    have H2 : ∀ j, 1 ≤ j → j ≤ 2 → getRel F (L + r + 4 + j) = maskOf (n ^ r) (fun t =>
        (List.range n).any fun v => (getRel F (L + r + 4 + j - 1)).testBit (setDig n t j v)) := by
      intro j h1 h2
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · rw [show L + r + 4 + 1 - 1 = L + r + 4 by omega, show L + r + 4 + 1 = L + r + 5 by omega]
        exact e5
      · rw [show L + r + 4 + 2 - 1 = L + r + 5 by omega, show L + r + 4 + 2 = L + r + 6 by omega]
        exact e6
    have hc := chain_sem hn0 F (L + r + 4) 2 hr H2 t ht
    rw [show L + r + 6 = L + r + 4 + 2 by omega, hc]
    constructor
    · rintro ⟨u, hu, h1, -⟩
      rw [hNbit u hu] at h1
      by_contra hlt
      have : n = 1 := by omega
      subst this
      simp [dig] at h1
    · intro h2
      obtain ⟨a1, a2, a3⟩ := setDig_spec (n := n) (t := t) (r := r) (a := 1) (v := 0) hn0 ht
        le_rfl (by omega) (by omega)
      obtain ⟨b1, b2, b3⟩ := setDig_spec (n := n) (t := setDig n t 1 0) (r := r) (a := 2) (v := 1)
        hn0 a1 (by omega) hr (by omega)
      refine ⟨_, b1, ?_, fun c hc1 hc2 => ?_⟩
      · rw [hNbit _ b1, b2, b3 1 le_rfl (by omega), a2]
        rfl
      · rw [b3 c (by omega) (by omega), a3 c (by omega) (by omega)]
  have hK : ∀ t, t < n ^ r → (getRel F (L + r + 9)).testBit t = b := by
    intro t ht
    rw [eK]
    cases b with
    | true =>
      simp only [kb, evalRule]
      rw [tb_maskOf]
      simp [ht]
    | false =>
      simp (disch := omega) only [kb, evalRule, getRel_take]
      rw [bnot _ ht, e8, tb_maskOf]
      simp [ht]
  have hLast : ∀ t, t < n ^ r → ((getRel F (L + r + 12)).testBit t = true ↔
      (n < 2 ∧ b = true) ∨ (2 ≤ n ∧ ∀ u, u < n ^ r → (getRel F L).testBit u = true)) := by
    intro t ht
    rw [e12, Nat.testBit_or, e10, e11, Nat.testBit_and, Nat.testBit_and, e7, bnot _ ht, hK t ht]
    by_cases hn2 : 2 ≤ n
    · have hb6 : (getRel F (L + r + 6)).testBit t = true := (hN t ht).2 hn2
      rw [hb6]
      simp [hU t ht, hn2, show ¬ n < 2 by omega]
    · have hb6 : (getRel F (L + r + 6)).testBit t = false := by
        cases h : (getRel F (L + r + 6)).testBit t with
        | false => rfl
        | true => exact absurd ((hN t ht).1 h) hn2
      rw [hb6]
      simp [hn2, show n < 2 by omega]
  have hN0 : 0 < n ^ r := pow_pos hn0 r
  rw [Bool.eq_iff_iff]
  by_cases hn1 : n = 1
  · rw [if_pos hn1, full_bits (getRel_lt hAB _)]
    constructor
    · intro h
      rcases (hLast 0 hN0).1 (h 0 hN0) with ⟨_, hb⟩ | ⟨h2, _⟩
      · exact hb
      · omega
    · intro hb t ht
      exact (hLast t ht).2 (Or.inl ⟨by omega, hb⟩)
  · rw [if_neg hn1, full_bits (getRel_lt hAB _), full_bits (getRel_lt hAB _)]
    constructor
    · intro h
      rcases (hLast 0 hN0).1 (h 0 hN0) with ⟨h1, _⟩ | ⟨_, h3⟩
      · omega
      · exact h3
    · intro h t ht
      exact (hLast t ht).2 (Or.inr ⟨by omega, h⟩)

theorem main_aux : ∀ (r : ℕ) (o : Bool) (T : List PEqualNP.UniformTemplate.Rule) (b : Bool), 2 ≤ r → PEqualNP.UniformTemplate.WellFormed r o T = true →
  let steady : ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun n m T =>
    ∀ k : ℕ, T.length * n ^ r ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m T;
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ T.length + 2 * r + 10 ∧
    ∀ n m : ℕ, 1 ≤ n → steady n m T →
      steady n m C ∧ PEqualNP.UniformTemplate.answer n r m C = (if n = 1 then b else PEqualNP.UniformTemplate.answer n r m T) := by
  intro r o T b hr hT steady
  have hL : 1 ≤ T.length := by
    cases T with
    | nil => simp [WellFormed] at hT
    | cons _ _ => simp
  have hp := wf_prev r T.length o T 0 (by
    unfold WellFormed at hT; simp only [Bool.and_eq_true] at hT; exact hT.2)
  refine ⟨T ++ Xr T.length r b, wfC r o T b hr hT, ?_, ?_⟩
  · rw [List.length_append, Xr_len]; omega
  · intro n m hn hs
    have hCl : (T ++ Xr T.length r b).length = T.length + r + 12 := by
      rw [List.length_append, Xr_len]; omega
    have key : ∀ k, 1 ≤ k →
        (getRel (iter n r m (T ++ Xr T.length r b) k ((T ++ Xr T.length r b).map fun _ => 0))
          (T ++ Xr T.length r b).length == 2 ^ (n ^ r) - 1) =
        (if n = 1 then b else
          (getRel (iter n r m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1)) := by
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hAB := iter_AB n r m (T ++ Xr T.length r b) j ((T ++ Xr T.length r b).map fun _ => 0)
        (by intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact Nat.two_pow_pos _)
      have e : iter n r m T (j + 1) (T.map fun _ => 0) =
          (UniformTemplate.round n r m (T ++ Xr T.length r b)
            (iter n r m (T ++ Xr T.length r b) j ((T ++ Xr T.length r b).map fun _ => 0))).take
              T.length := by
        rw [← iter_succ, iterTake n r m T _ hp, initTake]
      rw [iter_succ, hCl, e, getRel_take _ hL le_rfl]
      exact lastBit hn hr T b T.length rfl hL _ hAB
    have hpos : 1 ≤ (T ++ Xr T.length r b).length * n ^ r :=
      Nat.mul_pos (by omega) (pow_pos hn r)
    have hmono : ∀ k, (T ++ Xr T.length r b).length * n ^ r ≤ k → T.length * n ^ r ≤ k :=
      fun k hk => le_trans (Nat.mul_le_mul_right _ (by omega)) hk
    have hAC : answer n r m (T ++ Xr T.length r b) = if n = 1 then b else answer n r m T := by
      show (getRel (iter n r m (T ++ Xr T.length r b) ((T ++ Xr T.length r b).length * n ^ r)
        ((T ++ Xr T.length r b).map fun _ => 0)) (T ++ Xr T.length r b).length ==
          2 ^ (n ^ r) - 1) = _
      rw [key _ hpos]
      split_ifs
      · rfl
      · exact hs _ (hmono _ le_rfl)
    refine ⟨fun k hk => ?_, hAC⟩
    rw [key k (le_trans hpos hk), hAC]
    split_ifs
    · rfl
    · exact hs k (hmono k hk)

end PEqualNP.Outside.L_lib_24720_aux

theorem PEqualNP.Outside.L_lib_24720 : ∀ (r : ℕ) (o : Bool) (T : List PEqualNP.UniformTemplate.Rule) (b : Bool), 2 ≤ r → PEqualNP.UniformTemplate.WellFormed r o T = true →
  let steady : ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun n m T =>
    ∀ k : ℕ, T.length * n ^ r ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m T;
  ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ T.length + 2 * r + 10 ∧
    ∀ n m : ℕ, 1 ≤ n → steady n m T →
      steady n m C ∧ PEqualNP.UniformTemplate.answer n r m C = (if n = 1 then b else PEqualNP.UniformTemplate.answer n r m T) :=
  PEqualNP.Outside.L_lib_24720_aux.main_aux

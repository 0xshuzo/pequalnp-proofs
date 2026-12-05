import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24609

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

theorem eq_full_iff {N x : ℕ} (hx : x < 2 ^ N) : x = 2 ^ N - 1 ↔ ∀ i < N, x.testBit i = true := by
  constructor
  · rintro rfl i hi
    simp [Nat.testBit_two_pow_sub_one, hi]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · simp [hi, h i hi]
    · simp only [hi, decide_false]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))

def exChain (n r w : ℕ) : ℕ → ℕ
  | 0 => w
  | j + 1 => maskOf (n ^ r) fun t =>
      (List.range n).any fun v => (exChain n r w j).testBit (setDig n t (j + 1) v)

theorem exChain_of_zero (n r : ℕ) : ∀ j t, (exChain n r 0 j).testBit t = false := by
  intro j
  induction j with
  | zero => intro t; simp [exChain]
  | succ j ih => intro t; simp [exChain, testBit_maskOf, ih]

theorem div_succ_eq (n t j : ℕ) : t / n ^ j = n * (t / n ^ (j + 1)) + dig n t (j + 1) := by
  unfold dig
  simp only [Nat.add_sub_cancel]
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod (t / n ^ j) n).symm

theorem setDig_div (n t j v : ℕ) (hn : 0 < n) :
    setDig n t (j + 1) v / n ^ j = n * (t / n ^ (j + 1)) + v := by
  have hP : 0 < n ^ j := pow_pos hn j
  have h1 := div_succ_eq n t j
  have h2 := Nat.div_add_mod t (n ^ j)
  have h3 := Nat.mod_lt t hP
  have ht : t = n ^ j * (n * (t / n ^ (j + 1))) + dig n t (j + 1) * n ^ j + t % n ^ j := by
    rw [h1] at h2
    nth_rewrite 1 [← h2]
    ring
  have hs : setDig n t (j + 1) v = n ^ j * (n * (t / n ^ (j + 1)) + v) + t % n ^ j := by
    unfold setDig
    simp only [Nat.add_sub_cancel]
    rw [mul_add, mul_comm (n ^ j) v]
    generalize t % n ^ j = R at ht ⊢
    generalize n ^ j * (n * (t / n ^ (j + 1))) = X at ht ⊢
    generalize dig n t (j + 1) * n ^ j = Y at ht ⊢
    generalize v * n ^ j = Z
    omega
  rw [hs, Nat.mul_add_div hP, Nat.div_eq_of_lt h3, add_zero]

theorem lt_of_div_eq {n r j a b : ℕ} (hn : 0 < n) (hj : j ≤ r) (hb : b < n ^ r)
    (h : a / n ^ j = b / n ^ j) : a < n ^ r := by
  have hP : 0 < n ^ j := pow_pos hn j
  have e : n ^ (r - j) * n ^ j = n ^ r := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hb' : b / n ^ j < n ^ (r - j) := (Nat.div_lt_iff_lt_mul hP).2 (by rw [e]; exact hb)
  have ha' : a / n ^ j < n ^ (r - j) := h ▸ hb'
  have := (Nat.div_lt_iff_lt_mul hP).1 ha'
  rwa [e] at this

theorem exChain_full (n r w t' : ℕ) (hn : 0 < n) (ht' : t' < n ^ r) (hw : w.testBit t' = true) :
    ∀ j, j ≤ r → ∀ t, t < n ^ r → t / n ^ j = t' / n ^ j → (exChain n r w j).testBit t = true := by
  intro j
  induction j with
  | zero =>
    intro _ t _ h
    simp only [pow_zero, Nat.div_one] at h
    subst h
    simpa [exChain] using hw
  | succ j ih =>
    intro hj t ht h
    simp only [exChain, testBit_maskOf, ht, decide_true, Bool.true_and, List.any_eq_true,
      List.mem_range]
    have hd : dig n t' (j + 1) < n := by unfold dig; exact Nat.mod_lt _ hn
    have he : setDig n t (j + 1) (dig n t' (j + 1)) / n ^ j = t' / n ^ j := by
      rw [setDig_div n t j _ hn, div_succ_eq n t' j, h]
    exact ⟨dig n t' (j + 1), hd, ih (by omega) _ (lt_of_div_eq hn (by omega) ht' he) he⟩

theorem exChain_eq_full (n r a : ℕ) (hn : 0 < n) (ha : a < 2 ^ (n ^ r)) :
    (exChain n r ((2 ^ (n ^ r) - 1) ^^^ a) r == 2 ^ (n ^ r) - 1) = !(a == 2 ^ (n ^ r) - 1) := by
  have hN : 0 < n ^ r := pow_pos hn r
  by_cases hfull : a = 2 ^ (n ^ r) - 1
  · rw [hfull, Nat.xor_self]
    have hne : exChain n r 0 r ≠ 2 ^ (n ^ r) - 1 := by
      intro h
      have h0 := exChain_of_zero n r r 0
      rw [h, Nat.testBit_two_pow_sub_one] at h0
      simp [hN] at h0
    simp [hne]
  · have hex : ∃ t', t' < n ^ r ∧ a.testBit t' = false := by
      by_contra hc
      push Not at hc
      exact hfull ((eq_full_iff ha).2 (fun i hi => by simpa using hc i hi))
    obtain ⟨t', ht', hbit⟩ := hex
    have hw : ((2 ^ (n ^ r) - 1) ^^^ a).testBit t' = true := by
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hbit]
      simp [ht']
    have hB : 0 < 2 ^ (n ^ r) := by positivity
    have hlt : exChain n r ((2 ^ (n ^ r) - 1) ^^^ a) r < 2 ^ (n ^ r) := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · have e : exChain n r ((2 ^ (n ^ r) - 1) ^^^ a) r = (2 ^ (n ^ r) - 1) ^^^ a := by
          rw [h0]; rfl
        rw [e]
        exact Nat.xor_lt_two_pow (Nat.sub_lt hB one_pos) ha
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [exChain]
        exact maskOf_lt _ _
    have hall := exChain_full n r _ t' hn ht' hw r le_rfl
    have heq : exChain n r ((2 ^ (n ^ r) - 1) ^^^ a) r = 2 ^ (n ^ r) - 1 :=
      (eq_full_iff hlt).2 (fun t ht => hall t ht (by rw [Nat.div_eq_of_lt ht, Nat.div_eq_of_lt ht']))
    simp [heq, hfull]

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

theorem foldl_app (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (cur : List ℕ),
    ∃ X, rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur = cur ++ X ∧
      X.length = rules.length := by
  intro rules
  induction rules with
  | nil => intro cur; exact ⟨[], by simp, rfl⟩
  | cons rl rest ih =>
    intro cur
    obtain ⟨X, hX, hl⟩ := ih (cur ++ [evalRule n r m prv cur rl])
    exact ⟨evalRule n r m prv cur rl :: X, by simp [hX], by simp [hl]⟩

theorem round_length (n r m : ℕ) (rules : List Rule) (s : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m rules s).length = rules.length := by
  obtain ⟨X, hX, hl⟩ := foldl_app n r m s rules []
  unfold PEqualNP.UniformTemplate.round
  rw [hX]
  simp [hl]

theorem wf_prev (r d : ℕ) (o : Bool) : ∀ (rules : List Rule) (j : ℕ), wfAux r d o j rules = true →
    ∀ i, Rule.prev i ∈ rules → i ≤ d := by
  intro rules
  induction rules with
  | nil => intro j _ i h; simp at h
  | cons rl rest ih =>
    intro j h i hi
    simp only [wfAux, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hi with rfl | hi
    · have h1 := h.1
      simp at h1
      omega
    · exact ih (j + 1) h.2 i hi

theorem foldl_congr_prv (n r m : ℕ) (p1 p2 : List ℕ) (d : ℕ)
    (hp : ∀ i, i ≤ d → getRel p1 i = getRel p2 i) :
    ∀ (rules : List Rule), (∀ i, Rule.prev i ∈ rules → i ≤ d) → ∀ cur,
    rules.foldl (fun cur rl => cur ++ [evalRule n r m p1 cur rl]) cur =
    rules.foldl (fun cur rl => cur ++ [evalRule n r m p2 cur rl]) cur := by
  intro rules
  induction rules with
  | nil => intro _ cur; rfl
  | cons rl rest ih =>
    intro hpr cur
    simp only [List.foldl_cons]
    have he : evalRule n r m p1 cur rl = evalRule n r m p2 cur rl := by
      cases rl with
      | prev i => exact hp i (hpr i (by simp))
      | _ => rfl
    rw [he]
    exact ih (fun i hi => hpr i (List.mem_cons_of_mem _ hi)) _

def blk (a0 r : ℕ) : List Rule :=
  Rule.not a0 :: (List.range r).map fun j => Rule.ex (j + 1) (a0 + j + 1)

theorem getRel_snoc (L : List ℕ) (x : ℕ) : getRel (L ++ [x]) (L.length + 1) = x := by
  unfold getRel
  simp

theorem getRel_app {L X : List ℕ} {i : ℕ} (hL : 1 ≤ L.length) (hi : i ≤ L.length) :
    getRel (L ++ X) i = getRel L i := by
  unfold getRel
  exact List.getD_append _ _ _ _ (by omega)

theorem chain (n r m : ℕ) (s L1 : List ℕ) (a0 : ℕ) (hL1 : L1.length = a0 + 1) : ∀ j,
    (((List.range j).map fun j => Rule.ex (j + 1) (a0 + j + 1)).foldl
        (fun cur rl => cur ++ [evalRule n r m s cur rl]) L1).length = a0 + 1 + j ∧
    getRel (((List.range j).map fun j => Rule.ex (j + 1) (a0 + j + 1)).foldl
        (fun cur rl => cur ++ [evalRule n r m s cur rl]) L1) (a0 + 1 + j) =
      exChain n r (getRel L1 (a0 + 1)) j := by
  intro j
  induction j with
  | zero => simp [hL1, exChain]
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    obtain ⟨ihl, ihr⟩ := ih
    set Lj := ((List.range j).map fun j => Rule.ex (j + 1) (a0 + j + 1)).foldl
        (fun cur rl => cur ++ [evalRule n r m s cur rl]) L1
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have e1 : a0 + j + 1 = a0 + 1 + j := by omega
    refine ⟨by simp [ihl]; omega, ?_⟩
    have e2 : a0 + 1 + (j + 1) = Lj.length + 1 := by omega
    rw [e2, getRel_snoc]
    simp only [evalRule, exChain, e1, ihr]

theorem blk_run (n r m : ℕ) (s L : List ℕ) (a0 : ℕ) (hL : L.length = a0) :
    let L' := (blk a0 r).foldl (fun cur rl => cur ++ [evalRule n r m s cur rl]) L
    L'.length = a0 + 1 + r ∧
      getRel L' (a0 + 1 + r) = exChain n r ((2 ^ (n ^ r) - 1) ^^^ getRel L a0) r := by
  intro L'
  have h1 : (L ++ [evalRule n r m s L (Rule.not a0)]).length = a0 + 1 := by simp [hL]
  have h2 := chain n r m s (L ++ [evalRule n r m s L (Rule.not a0)]) a0 h1 r
  have h3 : getRel (L ++ [evalRule n r m s L (Rule.not a0)]) (a0 + 1) =
      (2 ^ (n ^ r) - 1) ^^^ getRel L a0 := by
    rw [← hL, getRel_snoc]; rfl
  rw [h3] at h2
  exact h2

theorem wfAux_append (r d : ℕ) (o : Bool) (B : List Rule) : ∀ (A : List Rule) (j : ℕ),
    wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B) := by
  intro A
  induction A with
  | nil => intro j; simp [wfAux]
  | cons rl rest ih =>
    intro j
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j + 1 + rest.length = j + (rest.length + 1) by omega]

theorem wfAux_mono (r d d' : ℕ) (o : Bool) (hd : d ≤ d') : ∀ (A : List Rule) (j : ℕ),
    wfAux r d o j A = true → wfAux r d' o j A = true := by
  intro A
  induction A with
  | nil => intro j _; rfl
  | cons rl rest ih =>
    intro j h
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    rcases h with ⟨h1, h2⟩
    refine ⟨?_, ih (j + 1) h2⟩
    cases rl with
    | prev i => simp at h1 ⊢; omega
    | _ => exact h1

theorem wf_exs (r d : ℕ) (o : Bool) (a0 : ℕ) : ∀ len s, s + len ≤ r →
    wfAux r d o (a0 + 1 + s) ((List.range' s len).map fun j => Rule.ex (j + 1) (a0 + j + 1)) = true := by
  intro len
  induction len with
  | zero => intro s _; simp [wfAux]
  | succ len ih =>
    intro s hs
    rw [List.range'_succ, List.map_cons]
    simp only [wfAux, Bool.and_eq_true]
    refine ⟨by simp; omega, ?_⟩
    have := ih (s + 1) (by omega)
    rw [show a0 + 1 + (s + 1) = a0 + 1 + s + 1 by omega] at this
    simpa using this

theorem wf_blk (r d : ℕ) (o : Bool) (a0 : ℕ) (ha0 : 1 ≤ a0) : wfAux r d o a0 (blk a0 r) = true := by
  unfold blk
  simp only [wfAux, Bool.and_eq_true]
  refine ⟨by simp; omega, ?_⟩
  have := wf_exs r d o a0 r 0 (by omega)
  rw [← List.range_eq_range'] at this
  simpa using this

theorem getRel_zeros (l : List Rule) (i : ℕ) : getRel (l.map fun _ => (0 : ℕ)) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i - 1]? <;> rfl

end PEqualNP.Outside.L_lib_24609

theorem PEqualNP.Outside.L_lib_24609 : (
  ∀ (r : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r o A = true →
    let steady : ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun n m T =>
      ∀ k : ℕ, T.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m T;
    ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ A.length + r + 1 ∧
      ∀ n m : ℕ, 1 ≤ n → steady n m A →
        steady n m C ∧ PEqualNP.UniformTemplate.answer n r m C = (!(PEqualNP.UniformTemplate.answer n r m A))
  ) := by
  intro r o A hWF
  dsimp only
  have hWF' := hWF
  unfold PEqualNP.UniformTemplate.WellFormed at hWF'
  rw [Bool.and_eq_true] at hWF'
  obtain ⟨hne, hwf⟩ := hWF'
  have ha0 : 1 ≤ A.length := by
    cases A with
    | nil => simp at hne
    | cons _ _ => simp
  have hprev := PEqualNP.Outside.L_lib_24609.wf_prev r A.length o A 0 hwf
  set B := PEqualNP.Outside.L_lib_24609.blk A.length r with hB
  have hBlen : B.length = r + 1 := by simp [hB, PEqualNP.Outside.L_lib_24609.blk]
  have hClen : (A ++ B).length = A.length + 1 + r := by simp [hBlen]; omega
  refine ⟨A ++ B, ?_, by omega, ?_⟩
  · unfold PEqualNP.UniformTemplate.WellFormed
    rw [Bool.and_eq_true]
    refine ⟨by cases A with | nil => simp at ha0 | cons _ _ => simp, ?_⟩
    rw [PEqualNP.Outside.L_lib_24609.wfAux_append, Bool.and_eq_true]
    refine ⟨PEqualNP.Outside.L_lib_24609.wfAux_mono r A.length _ o (by simp) A 0 hwf, ?_⟩
    rw [Nat.zero_add, hB]
    exact PEqualNP.Outside.L_lib_24609.wf_blk r _ o A.length ha0
  intro n m hn hA
  have hN : 0 < n ^ r := pow_pos hn r

  have agree : ∀ k, ∀ i, i ≤ A.length →
      PEqualNP.UniformTemplate.getRel
        (PEqualNP.UniformTemplate.iter n r m (A ++ B) k ((A ++ B).map fun _ => 0)) i =
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m A k (A.map fun _ => 0)) i := by
    intro k
    induction k with
    | zero =>
      intro i _
      simp only [PEqualNP.UniformTemplate.iter, PEqualNP.Outside.L_lib_24609.getRel_zeros]
    | succ k ih =>
      intro i hi
      rw [PEqualNP.Outside.L_lib_24609.iter_succ', PEqualNP.Outside.L_lib_24609.iter_succ']
      unfold PEqualNP.UniformTemplate.round
      rw [List.foldl_append, PEqualNP.Outside.L_lib_24609.foldl_congr_prv n r m _ _ A.length ih A hprev []]
      obtain ⟨X, hX, _⟩ := PEqualNP.Outside.L_lib_24609.foldl_app n r m
        (PEqualNP.UniformTemplate.iter n r m (A ++ B) k ((A ++ B).map fun _ => 0)) B
        (A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m
          (PEqualNP.UniformTemplate.iter n r m A k (A.map fun _ => 0)) cur rl]) [])
      rw [hX]
      have hl := PEqualNP.Outside.L_lib_24609.round_length n r m A
        (PEqualNP.UniformTemplate.iter n r m A k (A.map fun _ => 0))
      unfold PEqualNP.UniformTemplate.round at hl
      exact PEqualNP.Outside.L_lib_24609.getRel_app (by omega) (by omega)

  have key : ∀ k,
      (PEqualNP.UniformTemplate.getRel
        (PEqualNP.UniformTemplate.iter n r m (A ++ B) (k + 1) ((A ++ B).map fun _ => 0)) (A ++ B).length ==
        2 ^ (n ^ r) - 1) =
      !(PEqualNP.UniformTemplate.getRel
        (PEqualNP.UniformTemplate.iter n r m A (k + 1) (A.map fun _ => 0)) A.length == 2 ^ (n ^ r) - 1) := by
    intro k
    rw [PEqualNP.Outside.L_lib_24609.iter_succ', PEqualNP.Outside.L_lib_24609.iter_succ']
    have hl := PEqualNP.Outside.L_lib_24609.round_length n r m A
      (PEqualNP.UniformTemplate.iter n r m A k (A.map fun _ => 0))
    have hlt : PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m A
        (PEqualNP.UniformTemplate.iter n r m A k (A.map fun _ => 0))) A.length < 2 ^ (n ^ r) := by
      apply PEqualNP.Outside.L_lib_24609.getRel_lt (by positivity)
      rw [← PEqualNP.Outside.L_lib_24609.iter_succ']
      exact PEqualNP.Outside.L_lib_24609.iter_lt n r m A (k + 1) _ (by simp)
    have hrun := PEqualNP.Outside.L_lib_24609.blk_run n r m
      (PEqualNP.UniformTemplate.iter n r m (A ++ B) k ((A ++ B).map fun _ => 0))
      (PEqualNP.UniformTemplate.round n r m A (PEqualNP.UniformTemplate.iter n r m A k (A.map fun _ => 0)))
      A.length hl
    unfold PEqualNP.UniformTemplate.round
    rw [List.foldl_append, PEqualNP.Outside.L_lib_24609.foldl_congr_prv n r m _ _ A.length (agree k) A hprev [],
      hClen]
    unfold PEqualNP.UniformTemplate.round at hrun hlt
    rw [← hB] at hrun
    rw [hrun.2]
    exact PEqualNP.Outside.L_lib_24609.exChain_eq_full n r _ hn hlt
  have hpos : 1 ≤ (A ++ B).length * n ^ r := Nat.mul_pos (by rw [hClen]; omega) hN
  have hans : PEqualNP.UniformTemplate.answer n r m (A ++ B) = !(PEqualNP.UniformTemplate.answer n r m A) := by
    have e : PEqualNP.UniformTemplate.answer n r m (A ++ B) =
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m (A ++ B)
          ((A ++ B).length * n ^ r - 1 + 1) ((A ++ B).map fun _ => 0)) (A ++ B).length == 2 ^ (n ^ r) - 1) := by
      rw [Nat.sub_add_cancel hpos]; rfl
    rw [e, key, hA _ (by rw [Nat.sub_add_cancel hpos, hClen]; exact Nat.mul_le_mul_right _ (by omega))]
  refine ⟨fun k hk => ?_, hans⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [key, hans, hA _ (le_trans (Nat.mul_le_mul_right _ (by omega)) (hClen ▸ hk))]

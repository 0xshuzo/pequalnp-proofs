import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24608

open PEqualNP.UniformTemplate

def shiftR (p : ℕ) : Rule → Rule
  | .E a b => .E a b
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .and i k => .and (i + p) (k + p)
  | .or i k => .or (i + p) (k + p)
  | .ex a i => .ex a (i + p)
  | .not i => .not (i + p)
  | .prev i => .prev (i + p)

lemma shiftR_zero (rl : Rule) : shiftR 0 rl = rl := by cases rl <;> rfl

def chain (r q : ℕ) : List Rule := (List.range r).map (fun j => Rule.ex (j+1) (q+1+j))

def gadget (r p q : ℕ) : List Rule :=
  [Rule.not p] ++ chain r q ++ [Rule.not (q+r+1), Rule.or (q+r+2) q]

def mkC (r : ℕ) (A B : List Rule) : List Rule :=
  A ++ (B.map (shiftR A.length) ++ gadget r A.length (A.length + B.length))

lemma mkC_length (r : ℕ) (A B : List Rule) :
    (mkC r A B).length = A.length + B.length + r + 3 := by
  simp [mkC, gadget, chain]; omega

lemma wfAux_append (r d : ℕ) (o : Bool) (X Y : List Rule) : ∀ j,
    wfAux r d o j (X ++ Y) = (wfAux r d o j X && wfAux r d o (j + X.length) Y) := by
  induction X with
  | nil => intro j; simp [wfAux]
  | cons a X ih =>
    intro j
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j + 1 + X.length = j + (X.length + 1) by omega]

lemma map_shiftR_zero (A : List Rule) : A.map (shiftR 0) = A := by
  induction A <;> simp [shiftR_zero, *]

lemma wfAux_shift (r d d' p : ℕ) (o : Bool) (hd : d + p ≤ d') (X : List Rule) :
    ∀ j, wfAux r d o j X = true → wfAux r d' o (j + p) (X.map (shiftR p)) = true := by
  induction X with
  | nil => intro j _; simp [wfAux]
  | cons rl X ih =>
    intro j h
    simp only [wfAux, Bool.and_eq_true] at h
    simp only [List.map_cons, wfAux, Bool.and_eq_true]
    refine ⟨?_, by simpa [show j + p + 1 = j + 1 + p by omega] using ih (j+1) h.2⟩
    have h1 := h.1
    cases rl <;> simp_all [shiftR] <;> omega

lemma wf_chain (r d q : ℕ) (o : Bool) : ∀ r' ≤ r,
    wfAux r d o (q+1) (chain r' q) = true := by
  intro r' hr'
  induction r' with
  | zero => simp [wfAux, chain]
  | succ k ih =>
    rw [chain, List.range_succ, List.map_append, wfAux_append, ← chain, ih (by omega)]
    simp [wfAux, chain]; omega

lemma wf_gadget (r d p q : ℕ) (o : Bool) (hp : 1 ≤ p) (hpq : p ≤ q) :
    wfAux r d o q (gadget r p q) = true := by
  have hc : wfAux r d o (q + [Rule.not p].length) (chain r q) = true := by
    simpa using wf_chain r d q o r le_rfl
  rw [gadget, wfAux_append, wfAux_append, hc]
  simp [wfAux, chain]; omega

lemma wf_mkC (r : ℕ) (o : Bool) (A B : List Rule) (hA : WellFormed r o A = true)
    (hB : WellFormed r o B = true) : WellFormed r o (mkC r A B) = true := by
  unfold WellFormed at *
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hA hB ⊢
  refine ⟨by unfold mkC; intro h; simp at h; exact hA.1 h.1, ?_⟩
  have hA2 := wfAux_shift r A.length (mkC r A B).length 0 o
    (by rw [mkC_length]; omega) A 0 hA.2
  have hB2 := wfAux_shift r B.length (mkC r A B).length A.length o
    (by rw [mkC_length]; omega) B 0 hB.2
  have hAl : A.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hA.1
  have hBl : B.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hB.1
  have hG := wf_gadget r (mkC r A B).length A.length (A.length + B.length) o
    (by omega) (by omega)
  rw [map_shiftR_zero] at hA2
  simp only [Nat.zero_add] at hB2
  conv => lhs; arg 5; unfold mkC
  rw [wfAux_append, wfAux_append]
  simp only [List.length_map, Nat.zero_add]
  rw [hA2, hB2, hG]; rfl

lemma getRel_append_left (L1 L2 : List ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ L1.length) :
    getRel (L1 ++ L2) i = getRel L1 i := by
  unfold getRel; rw [List.getD_append _ _ _ _ (by omega)]

lemma getRel_append_right (L1 L2 : List ℕ) (i : ℕ) (h1 : 1 ≤ i) :
    getRel (L1 ++ L2) (i + L1.length) = getRel L2 i := by
  unfold getRel; rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

lemma getRel_lt (l : List ℕ) (i M : ℕ) (hM : 0 < M) (h : ∀ x ∈ l, x < M) :
    getRel l i < M := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i-1]? with
  | none => simpa using hM
  | some x => simpa using h x (List.mem_of_getElem? hx)

abbrev stepF (n r m : ℕ) (prv : List ℕ) := fun (cur : List ℕ) (rl : Rule) =>
  cur ++ [evalRule n r m prv cur rl]

lemma foldl_length (n r m : ℕ) (prv : List ℕ) (X : List Rule) : ∀ Y : List ℕ,
    (X.foldl (stepF n r m prv) Y).length = Y.length + X.length := by
  induction X with
  | nil => intro Y; simp
  | cons a X ih => intro Y; simp [ih]; omega

lemma round_length (n r m : ℕ) (X : List Rule) (prv : List ℕ) :
    (round n r m X prv).length = X.length := by
  show (X.foldl (stepF n r m prv) []).length = _
  rw [foldl_length]; simp

lemma iter_succ' (n r m : ℕ) (X : List Rule) : ∀ k s,
    iter n r m X (k+1) s = round n r m X (iter n r m X k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [iter, ih]; rfl

lemma iter_length (n r m : ℕ) (X : List Rule) (s : List ℕ) (hs : s.length = X.length) :
    ∀ k, (iter n r m X k s).length = X.length := by
  intro k
  induction k with
  | zero => simpa [iter] using hs
  | succ k ih => rw [iter_succ', round_length]

lemma fold_frame (n r m d p : ℕ) (o : Bool) (prv prvBig cur0 : List ℕ) (hc : cur0.length = p)
    (hprv : ∀ i, 1 ≤ i → i ≤ d → getRel prvBig (i + p) = getRel prv i) (X : List Rule) :
    ∀ (Y : List ℕ), wfAux r d o Y.length X = true →
      (X.map (shiftR p)).foldl (stepF n r m prvBig) (cur0 ++ Y)
        = cur0 ++ X.foldl (stepF n r m prv) Y := by
  induction X with
  | nil => intro Y _; simp
  | cons rl X ih =>
    intro Y h
    simp only [wfAux, Bool.and_eq_true] at h
    simp only [List.map_cons, List.foldl_cons]
    have hg : ∀ i, 1 ≤ i → i ≤ Y.length → getRel (cur0 ++ Y) (i + p) = getRel Y i := by
      intro i h1 _; rw [← hc]; exact getRel_append_right _ _ _ h1
    have hev : evalRule n r m prvBig (cur0 ++ Y) (shiftR p rl) = evalRule n r m prv Y rl := by
      have h1 := h.1
      cases rl with
      | E a b => rfl
      | eq a b => rfl
      | lt a b => rfl
      | and i k =>
        simp at h1
        simp only [shiftR, evalRule]; rw [hg i (by omega) (by omega), hg k (by omega) (by omega)]
      | or i k =>
        simp at h1
        simp only [shiftR, evalRule]; rw [hg i (by omega) (by omega), hg k (by omega) (by omega)]
      | ex a i =>
        simp at h1
        simp only [shiftR, evalRule]; rw [hg i (by omega) (by omega)]
      | not i =>
        simp at h1
        simp only [shiftR, evalRule]; rw [hg i (by omega) (by omega)]
      | prev i =>
        simp at h1
        simp only [shiftR, evalRule]; rw [hprv i (by omega) (by omega)]
    simp only [stepF] at ih ⊢
    rw [hev, List.append_assoc]
    exact ih (Y ++ [_]) (by simpa using h.2)

def gseq (n r α : ℕ) : ℕ → ℕ
  | 0 => (2 ^ (n ^ r) - 1) ^^^ α
  | j+1 => maskOf (n ^ r) fun t => (List.range n).any fun v =>
      Nat.testBit (gseq n r α j) (setDig n t (j+1) v)

def finalOf (n r α β : ℕ) : ℕ := ((2 ^ (n ^ r) - 1) ^^^ gseq n r α r) ||| β

lemma chain_fold (n r m q : ℕ) (prv cur : List ℕ) (hc : cur.length = q) (α : ℕ) :
    ∀ j, (chain j q).foldl (stepF n r m prv) (cur ++ [gseq n r α 0])
      = cur ++ (List.range (j+1)).map (gseq n r α) := by
  intro j
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    rw [chain, List.range_succ, List.map_append, List.foldl_append, ← chain, ih]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, stepF]
    have hget : getRel (cur ++ List.map (gseq n r α) (List.range (j + 1))) (q + 1 + j)
        = gseq n r α j := by
      rw [show q + 1 + j = (j + 1) + cur.length by omega, getRel_append_right _ _ _ (by omega)]
      simp [getRel]
    rw [List.range_succ (n := j+1), List.map_append, ← List.append_assoc]
    simp only [evalRule, hget]
    rfl

lemma gadget_fold (n r m p q : ℕ) (prv cur : List ℕ) (hc : cur.length = q)
    (hp1 : 1 ≤ p) (hpq : p ≤ q) :
    ∃ sG : List ℕ, sG.length = r + 3 ∧
      (gadget r p q).foldl (stepF n r m prv) cur = cur ++ sG ∧
      getRel sG (r + 3) = finalOf n r (getRel cur p) (getRel cur q) := by
  set α := getRel cur p
  refine ⟨(List.range (r+1)).map (gseq n r α) ++
      [(2 ^ (n ^ r) - 1) ^^^ gseq n r α r, finalOf n r α (getRel cur q)], by simp, ?_, ?_⟩
  · rw [gadget, List.foldl_append, List.foldl_append]
    have h0 : [Rule.not p].foldl (stepF n r m prv) cur = cur ++ [gseq n r α 0] := by
      simp [stepF, evalRule, gseq, α]
    rw [h0, chain_fold n r m q prv cur hc α r]
    have hlen : (cur ++ List.map (gseq n r α) (List.range (r + 1))).length = q + r + 1 := by
      simp [hc]; omega
    have hg1 : getRel (cur ++ List.map (gseq n r α) (List.range (r + 1))) (q + r + 1)
        = gseq n r α r := by
      rw [show q + r + 1 = (r + 1) + cur.length by omega, getRel_append_right _ _ _ (by omega)]
      simp [getRel]
    simp only [List.foldl_cons, List.foldl_nil, stepF]
    simp only [evalRule]
    rw [hg1]
    have hg2 : getRel ((cur ++ List.map (gseq n r α) (List.range (r + 1))) ++
        [(2 ^ (n ^ r) - 1) ^^^ gseq n r α r]) (q + r + 2) = (2 ^ (n ^ r) - 1) ^^^ gseq n r α r := by
      rw [show q + r + 2 = 1 + (cur ++ List.map (gseq n r α) (List.range (r + 1))).length by
        rw [hlen]; omega, getRel_append_right _ _ _ le_rfl]
      simp [getRel]
    have hg3 : getRel ((cur ++ List.map (gseq n r α) (List.range (r + 1))) ++
        [(2 ^ (n ^ r) - 1) ^^^ gseq n r α r]) q = getRel cur q := by
      rw [getRel_append_left _ _ _ (by omega) (by rw [hlen]; omega),
        getRel_append_left _ _ _ (by omega) (by omega)]
    rw [hg2, hg3]
    simp [finalOf]
  · simp [getRel]

lemma round_C (n r m : ℕ) (o : Bool) (A B : List Rule) (hA : WellFormed r o A = true)
    (hB : WellFormed r o B = true) (sA sB sG : List ℕ) (hsA : sA.length = A.length)
    (hsB : sB.length = B.length) :
    ∃ sG' : List ℕ, sG'.length = r + 3 ∧
      round n r m (mkC r A B) (sA ++ sB ++ sG) = round n r m A sA ++ round n r m B sB ++ sG' ∧
      getRel sG' (r + 3) = finalOf n r (getRel (round n r m A sA) A.length)
        (getRel (round n r m B sB) B.length) := by
  unfold WellFormed at hA hB
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hA hB
  have hAl : A.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hA.1
  have hBl : B.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hB.1
  show ∃ sG', _ ∧ (mkC r A B).foldl (stepF n r m (sA ++ sB ++ sG)) [] = _ ∧ _
  unfold mkC
  rw [List.foldl_append, List.foldl_append]
  have h1 : A.foldl (stepF n r m (sA ++ sB ++ sG)) [] = round n r m A sA := by
    have := fold_frame n r m A.length 0 o sA (sA ++ sB ++ sG) [] rfl
      (fun i h1 h2 => by rw [Nat.add_zero, List.append_assoc]
                         exact getRel_append_left _ _ _ h1 (by omega)) A [] hA.2
    rw [map_shiftR_zero] at this
    simp only [List.nil_append, List.append_nil] at this
    exact this
  have h2 : (B.map (shiftR A.length)).foldl (stepF n r m (sA ++ sB ++ sG)) (round n r m A sA)
      = round n r m A sA ++ round n r m B sB := by
    have := fold_frame n r m B.length A.length o sB (sA ++ sB ++ sG) (round n r m A sA)
      (round_length _ _ _ _ _)
      (fun i h1 h2 => by
        rw [List.append_assoc, ← hsA, getRel_append_right _ _ _ h1]
        exact getRel_append_left _ _ _ h1 (by omega)) B [] hB.2
    simp only [List.nil_append, List.append_nil] at this
    exact this
  rw [h1, h2]
  obtain ⟨sG', hl, he, hv⟩ := gadget_fold n r m A.length (A.length + B.length) (sA ++ sB ++ sG)
    (round n r m A sA ++ round n r m B sB) (by simp [round_length]) (by omega) (by omega)
  refine ⟨sG', hl, he, ?_⟩
  rw [hv, getRel_append_left _ _ _ (by omega) (by rw [round_length]),
    show A.length + B.length = B.length + (round n r m A sA).length by rw [round_length]; omega,
    getRel_append_right _ _ _ (by omega)]

lemma iter_C (n r m : ℕ) (o : Bool) (A B : List Rule) (hA : WellFormed r o A = true)
    (hB : WellFormed r o B = true) : ∀ k,
    ∃ sG : List ℕ, sG.length = r + 3 ∧
      iter n r m (mkC r A B) k ((mkC r A B).map fun _ => 0) =
        iter n r m A k (A.map fun _ => 0) ++ iter n r m B k (B.map fun _ => 0) ++ sG ∧
      (1 ≤ k → getRel sG (r + 3) = finalOf n r (getRel (iter n r m A k (A.map fun _ => 0)) A.length)
        (getRel (iter n r m B k (B.map fun _ => 0)) B.length)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨(gadget r A.length (A.length + B.length)).map fun _ => 0, by simp [gadget, chain], ?_,
      fun h => absurd h (by omega)⟩
    show (A ++ (B.map (shiftR A.length) ++ gadget r A.length (A.length + B.length))).map
        (fun _ => 0) = A.map (fun _ => 0) ++ B.map (fun _ => 0) ++ _
    rw [List.map_append, List.map_append, List.map_map, List.append_assoc]; rfl
  | succ k ih =>
    obtain ⟨sG, _, he, _⟩ := ih
    obtain ⟨sG', hl', he', hv'⟩ := round_C n r m o A B hA hB _ _ sG
      (iter_length n r m A (A.map fun _ => 0) (by simp) k)
      (iter_length n r m B (B.map fun _ => 0) (by simp) k)
    refine ⟨sG', hl', ?_, fun _ => ?_⟩
    · rw [iter_succ', he, he', iter_succ', iter_succ']
    · rw [hv', iter_succ', iter_succ']

lemma testBit_foldl (p : ℕ → Bool) (l : List ℕ) (t : ℕ) : ∀ acc : ℕ,
    Nat.testBit (l.foldl (fun acc t => if p t then acc ||| (1 <<< t) else acc) acc) t
      = (Nat.testBit acc t || (decide (t ∈ l) && p t)) := by
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hp : p a
    · simp only [hp, ite_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases ht : t = a
      · subst ht; simp [hp]
      · simp [ht, Ne.symm ht]
    · simp only [hp]
      by_cases ht : t = a
      · subst ht; simp [hp]
      · simp [ht]

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  unfold maskOf; rw [testBit_foldl]; simp

lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]; simp; omega

lemma full_lt (N : ℕ) : 2 ^ N - 1 < 2 ^ N := by
  have := Nat.one_le_two_pow (n := N); omega

lemma evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r))
    (hc : ∀ x ∈ cur, x < 2 ^ (n ^ r)) (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hpos : 0 < 2 ^ (n ^ r) := Nat.two_pow_pos _
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt _ k _ hpos hc)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt _ i _ hpos hc) (getRel_lt _ k _ hpos hc)
  | ex a i => exact maskOf_lt _ _
  | not i => exact Nat.xor_lt_two_pow (full_lt _) (getRel_lt _ i _ hpos hc)
  | prev i => exact getRel_lt _ i _ hpos hp

lemma fold_lt (n r m : ℕ) (prv : List ℕ) (hp : ∀ x ∈ prv, x < 2 ^ (n ^ r)) (X : List Rule) :
    ∀ Y : List ℕ, (∀ x ∈ Y, x < 2 ^ (n ^ r)) →
      ∀ x ∈ X.foldl (stepF n r m prv) Y, x < 2 ^ (n ^ r) := by
  induction X with
  | nil => intro Y hY; simpa using hY
  | cons rl X ih =>
    intro Y hY
    apply ih
    intro x hx
    simp only [stepF, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact hY x hx
    · subst hx; exact evalRule_lt n r m prv Y hp hY rl

lemma iter_lt (n r m : ℕ) (X : List Rule) : ∀ k, ∀ x ∈ iter n r m X k (X.map fun _ => 0),
    x < 2 ^ (n ^ r) := by
  intro k
  induction k with
  | zero => intro x hx; simp [iter] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.two_pow_pos _
  | succ k ih =>
    rw [iter_succ']
    exact fold_lt n r m _ ih X [] (by simp)

lemma gseq_lt (n r α : ℕ) (hα : α < 2 ^ (n ^ r)) : ∀ j, gseq n r α j < 2 ^ (n ^ r)
  | 0 => Nat.xor_lt_two_pow (full_lt _) hα
  | j+1 => maskOf_lt _ _

lemma gseq_full (n r : ℕ) : ∀ j, gseq n r (2 ^ (n ^ r) - 1) j = 0
  | 0 => by simp [gseq]
  | j+1 => by
    apply Nat.eq_of_testBit_eq
    intro t
    simp [gseq, testBit_maskOf, gseq_full n r j]

lemma setDig_props (n r j s t : ℕ) (hn : 1 ≤ n) (hj : j < r) (hs : s < n ^ r)
    (h : t / n ^ (j+1) = s / n ^ (j+1)) :
    setDig n t (j+1) (dig n s (j+1)) < n ^ r ∧
      setDig n t (j+1) (dig n s (j+1)) / n ^ j = s / n ^ j := by
  unfold setDig dig
  simp only [Nat.add_sub_cancel]
  have hPpos : 0 < n ^ j := Nat.pow_pos (by omega)
  have hr : n ^ r = n ^ j * n ^ (r - j) := by rw [← pow_add]; congr 1; omega
  rw [hr] at hs ⊢
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
  generalize n ^ j = P at *
  generalize n ^ (r - j) = M at *
  have e1 := Nat.div_add_mod t P
  have e2 := Nat.div_add_mod (t / P) n
  have e3 := Nat.div_add_mod (s / P) n
  rw [h] at e2
  have hle : t / P % n * P ≤ t := by
    have : t / P % n ≤ t / P := Nat.mod_le _ _
    calc t / P % n * P ≤ t / P * P := Nat.mul_le_mul_right _ this
      _ ≤ t := Nat.div_mul_le_self _ _
  have hb : s / P < M := (Nat.div_lt_iff_lt_mul hPpos).2 (by rw [mul_comm]; exact hs)
  have hc : t % P < P := Nat.mod_lt _ hPpos
  generalize t / P % n = da at *
  generalize s / P % n = db at *
  generalize s / P / n = Q at *
  generalize t / P = a at *
  generalize s / P = b at *
  generalize t % P = c at *
  have key : t - da * P + db * P = P * b + c := by
    zify [hle] at *
    linear_combination (-1 : ℤ) * e1 - (P : ℤ) * e2 + (P : ℤ) * e3
  rw [key]
  constructor
  · calc P * b + c < P * b + P := by omega
      _ = P * (b + 1) := by ring
      _ ≤ P * M := Nat.mul_le_mul_left _ hb
  · rw [Nat.mul_add_div hPpos, Nat.div_eq_of_lt hc, Nat.add_zero]

lemma gseq_reach (n r α s : ℕ) (hn : 1 ≤ n) (hs : s < n ^ r)
    (hbit : Nat.testBit (gseq n r α 0) s = true) :
    ∀ j ≤ r, ∀ t < n ^ r, t / n ^ j = s / n ^ j → Nat.testBit (gseq n r α j) t = true := by
  intro j
  induction j with
  | zero => intro _ t _ h; simp at h; subst h; exact hbit
  | succ j ih =>
    intro hj t ht h
    obtain ⟨h1, h2⟩ := setDig_props n r j s t hn (by omega) hs h
    simp only [gseq, testBit_maskOf, ht, decide_true, Bool.true_and, List.any_eq_true,
      List.mem_range]
    refine ⟨dig n s (j+1), ?_, ih (by omega) _ h1 h2⟩
    unfold dig; exact Nat.mod_lt _ (by omega)

lemma testBit_high (x N t : ℕ) (hx : x < 2 ^ N) (ht : ¬ t < N) : Nat.testBit x t = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))

lemma finalOf_full (n r α β : ℕ) (hn : 1 ≤ n) (hα : α < 2 ^ (n ^ r)) (hβ : β < 2 ^ (n ^ r)) :
    (finalOf n r α β == 2 ^ (n ^ r) - 1) =
      ((α == 2 ^ (n ^ r) - 1) || (β == 2 ^ (n ^ r) - 1)) := by
  by_cases hA : α = 2 ^ (n ^ r) - 1
  · subst hA
    have : finalOf n r (2 ^ (n ^ r) - 1) β = 2 ^ (n ^ r) - 1 := by
      unfold finalOf; rw [gseq_full, Nat.xor_zero]
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
      by_cases ht : t < n ^ r
      · simp [ht]
      · simp [ht, testBit_high β _ t hβ ht]
    simp [this]
  · obtain ⟨s, hs, hsb⟩ : ∃ s < n ^ r, Nat.testBit α s = false := by
      by_contra hcon
      push_neg at hcon
      apply hA
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_two_pow_sub_one]
      by_cases ht : t < n ^ r
      · simpa [ht] using hcon t ht
      · simp [ht, testBit_high α _ t hα ht]
    have hbit : Nat.testBit (gseq n r α 0) s = true := by
      simp [gseq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hs, hsb]
    have hreach := gseq_reach n r α s hn hs hbit r le_rfl
    have hfull : gseq n r α r = 2 ^ (n ^ r) - 1 := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_two_pow_sub_one]
      by_cases ht : t < n ^ r
      · simp only [ht, decide_true]
        apply hreach t ht
        rw [Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hs]
      · simp [ht, testBit_high _ _ t (gseq_lt n r α hα r) ht]
    unfold finalOf; rw [hfull, Nat.xor_self, Nat.zero_or]
    simp [hA]

end PEqualNP.Outside.L_lib_24608

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24608 in
theorem PEqualNP.Outside.L_lib_24608 : (
  ∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r o A = true → PEqualNP.UniformTemplate.WellFormed r o B = true →
    let steady : ℕ → ℕ → List PEqualNP.UniformTemplate.Rule → Prop := fun n m T =>
      ∀ k : ℕ, T.length * n ^ r ≤ k →
        (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m T k (T.map fun _ => 0)) T.length == 2 ^ (n ^ r) - 1) = PEqualNP.UniformTemplate.answer n r m T;
    ∃ C : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r o C = true ∧ C.length ≤ A.length + B.length + r + 3 ∧
      ∀ n m : ℕ, 1 ≤ n → steady n m A → steady n m B →
        steady n m C ∧ PEqualNP.UniformTemplate.answer n r m C = (PEqualNP.UniformTemplate.answer n r m A || PEqualNP.UniformTemplate.answer n r m B)
  ) := by
  intro r o A B hA hB steady
  refine ⟨mkC r A B, wf_mkC r o A B hA hB, by rw [mkC_length], ?_⟩
  intro n m hn hsA hsB
  simp only [steady] at hsA hsB ⊢
  have hN : 1 ≤ n ^ r := Nat.one_le_pow _ _ hn
  have hCl := mkC_length r A B
  have hpos : 0 < 2 ^ (n ^ r) := Nat.two_pow_pos _
  have key : ∀ k, (mkC r A B).length * n ^ r ≤ k →
      (getRel (iter n r m (mkC r A B) k ((mkC r A B).map fun _ => 0)) (mkC r A B).length
        == 2 ^ (n ^ r) - 1) = (answer n r m A || answer n r m B) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (by rw [hCl]; exact Nat.mul_pos (by omega) (by omega)) hk
    obtain ⟨sG, _, he, hv⟩ := iter_C n r m o A B hA hB k
    have hlen : (iter n r m A k (A.map fun _ => 0) ++ iter n r m B k (B.map fun _ => 0)).length
        = A.length + B.length := by
      rw [List.length_append, iter_length _ _ _ _ _ (by simp), iter_length _ _ _ _ _ (by simp)]
    rw [he, hCl, show A.length + B.length + r + 3 = (r + 3) +
        (iter n r m A k (A.map fun _ => 0) ++ iter n r m B k (B.map fun _ => 0)).length by
          rw [hlen]; omega,
      getRel_append_right _ _ _ (by omega), hv hk1,
      finalOf_full n r _ _ hn (getRel_lt _ _ _ hpos (iter_lt n r m A k))
        (getRel_lt _ _ _ hpos (iter_lt n r m B k)),
      hsA k (le_trans (Nat.mul_le_mul_right _ (by rw [hCl]; omega)) hk),
      hsB k (le_trans (Nat.mul_le_mul_right _ (by rw [hCl]; omega)) hk)]
  exact ⟨fun k hk => by rw [key k hk]; exact (key _ le_rfl).symm, key _ le_rfl⟩

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24711

open PEqualNP.UniformTemplate

theorem heck_yeah : True := trivial

lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have hm : maskOf (N + 1) p = if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    rw [hm]
    rcases lt_trichotomy t N with h | rfl | h
    · split_ifs <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft, h, h.ne',
        show t < N + 1 by omega]
    · split_ifs with hp <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft, hp]
    · split_ifs <;> simp [Nat.testBit_or, ih, Nat.one_shiftLeft,
        show ¬ t < N by omega, show N ≠ t by omega] <;> intro h' <;> exact absurd h' (by omega)

lemma maskOf_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

lemma maskOf_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

lemma round_length (n r m : ℕ) (prv : List ℕ) (L : List Rule) :
    (round n r m L prv).length = L.length := by
  have : ∀ (c : List ℕ), (L.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) c).length =
      c.length + L.length := by
    induction L with
    | nil => intro c; simp
    | cons x xs ih => intro c; rw [List.foldl_cons, ih]; simp; omega
  simpa [PEqualNP.UniformTemplate.round] using this []

lemma round_append (n r m : ℕ) (prv : List ℕ) (L X : List Rule) :
    round n r m (L ++ X) prv =
      X.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) (round n r m L prv) := by
  simp [PEqualNP.UniformTemplate.round, List.foldl_append]

lemma getRel_snoc_last (c : List ℕ) (x : ℕ) : getRel (c ++ [x]) (c.length + 1) = x := by
  simp [getRel]

lemma getRel_snoc_at (c : List ℕ) (x j : ℕ) (h : j = c.length + 1) : getRel (c ++ [x]) j = x := by
  subst h; exact getRel_snoc_last c x

lemma getRel_snoc_old (c : List ℕ) (x j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ c.length) :
    getRel (c ++ [x]) j = getRel c j := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

def val (n : ℕ) (g : ℕ → ℕ) (s k : ℕ) : ℕ := (List.range' s k).foldl (fun acc j => acc * n + g j) 0

lemma foldl_shift (n : ℕ) (g : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun acc j => acc * n + g j) a = a * n ^ l.length + l.foldl (fun acc j => acc * n + g j) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * n + g x)]
    ring

lemma val_succ (n : ℕ) (g : ℕ → ℕ) (s k : ℕ) : val n g s (k + 1) = g s * n ^ k + val n g (s + 1) k := by
  unfold val
  rw [List.range'_succ, List.foldl_cons, foldl_shift, List.length_range']
  ring

lemma val_lt (n : ℕ) (g : ℕ → ℕ) (hg : ∀ j, g j < n) (s k : ℕ) : val n g s k < n ^ k := by
  induction k generalizing s with
  | zero => simp [val]
  | succ k ih =>
    rw [val_succ, pow_succ]
    have h1 := ih (s + 1)
    have h2 : g s + 1 ≤ n := hg s
    have h3 : (g s + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ h2
    nlinarith

lemma lex_lt (N a b x y : ℕ) (hx : x < N) (hy : y < N) :
    a * N + x < b * N + y ↔ a < b ∨ (a = b ∧ x < y) := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (b + 1) * N ≤ a * N := Nat.mul_le_mul_right _ hab
      nlinarith
  · rintro (hab | ⟨rfl, hxy⟩)
    · have : (a + 1) * N ≤ b * N := Nat.mul_le_mul_right _ hab
      nlinarith
    · omega

def dA (n t j : ℕ) : ℕ := n - 1 - dig n t (j + 1)
def dB (d n t j : ℕ) : ℕ := n - 1 - dig n t (d + j + 1)

def chain (d : ℕ) : ℕ → List Rule
  | 0 => [.lt (d + d) d]
  | k + 1 => chain d k ++ [.lt (d + (d - (k + 1))) (d - (k + 1)), .eq (d - (k + 1)) (d + (d - (k + 1))),
      .and ((chain d k).length + 2) (chain d k).length, .or ((chain d k).length + 1) ((chain d k).length + 3)]

lemma chain_length (d k : ℕ) : (chain d k).length = 4 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain, ih]; ring

lemma wfAux_append (r D : ℕ) (o : Bool) (L X : List Rule) (j : ℕ) :
    wfAux r D o j (L ++ X) = (wfAux r D o j L && wfAux r D o (j + L.length) X) := by
  induction L generalizing j with
  | nil => simp [wfAux]
  | cons x xs ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    rw [show j + 1 + xs.length = j + (xs.length + 1) by omega]

lemma chain_wf (d r D : ℕ) (hd : 1 ≤ d) (hdr : 2 * d ≤ r) :
    ∀ k, k < d → wfAux r D true 0 (chain d k) = true := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [chain, wfAux]
    omega
  | succ k ih =>
    intro hk
    rw [chain, wfAux_append, ih (by omega), chain_length]
    simp [wfAux]
    omega

lemma dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ (by omega)

lemma chain_sem (d r n m : ℕ) (prv : List ℕ) (hn : 1 ≤ n) :
    ∀ k, k < d → getRel (round n r m (chain d k) prv) (chain d k).length =
      maskOf (n ^ r) (fun t => decide (val n (dA n t) (d - (k + 1)) (k + 1) <
        val n (dB d n t) (d - (k + 1)) (k + 1))) := by
  have hA : ∀ t j, dA n t j < n := fun t j => by unfold dA; omega
  have hB : ∀ t j, dB d n t j < n := fun t j => by unfold dB; omega
  intro k
  induction k with
  | zero =>
    intro hd
    simp only [chain, PEqualNP.UniformTemplate.round, List.foldl_cons, List.foldl_nil, List.nil_append,
      List.length_singleton]
    simp only [getRel, Nat.sub_self, List.getD_cons_zero, evalRule]
    apply congrArg
    funext t
    simp only [Nat.zero_add]
    have e1 : val n (dA n t) (d - 1) 1 = dA n t (d - 1) := by simp [val]
    have e2 : val n (dB d n t) (d - 1) 1 = dB d n t (d - 1) := by simp [val]
    rw [e1, e2]
    unfold dA dB
    have h1 := dig_lt n t (d + d) hn
    have h2 := dig_lt n t d hn
    rw [show d - 1 + 1 = d by omega, show d + (d - 1) + 1 = d + d by omega]
    simp only [decide_eq_decide]
    omega
  | succ k ih =>
    intro hk
    have hS := ih (by omega)
    rw [chain, round_append]
    set c := round n r m (chain d k) prv with hc
    have hcl : c.length = (chain d k).length := round_length n r m prv _
    have hl1 : 1 ≤ (chain d k).length := by rw [chain_length]; omega
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_cons,
      List.length_nil]
    set i := d - (k + 1) with hi
    set l := (chain d k).length with hl
    set eL := evalRule n r m prv c (.lt (d + i) i) with heL
    set c1 := c ++ [eL] with hc1
    set eE := evalRule n r m prv c1 (.eq i (d + i)) with heE
    set c2 := c1 ++ [eE] with hc2
    set eA := evalRule n r m prv c2 (.and (l + 2) l) with heA
    set c3 := c2 ++ [eA] with hc3
    set eO := evalRule n r m prv c3 (.or (l + 1) (l + 3)) with heO
    have hlen1 : c1.length = l + 1 := by simp [c1, hcl]
    have hlen2 : c2.length = l + 2 := by simp [c2, hlen1]
    have hlen3 : c3.length = l + 3 := by simp [c3, hlen2]
    have gO : getRel (c3 ++ [eO]) (l + 4) = eO := getRel_snoc_at _ _ _ (by omega)
    have g31 : getRel c3 (l + 1) = eL := by
      show getRel (c2 ++ [eA]) (l + 1) = eL
      rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
      show getRel (c1 ++ [eE]) (l + 1) = eL
      rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
      show getRel (c ++ [eL]) (l + 1) = eL
      exact getRel_snoc_at _ _ _ (by omega)
    have g33 : getRel c3 (l + 3) = eA := by
      show getRel (c2 ++ [eA]) (l + 3) = eA
      exact getRel_snoc_at _ _ _ (by omega)
    have g22 : getRel c2 (l + 2) = eE := by
      show getRel (c1 ++ [eE]) (l + 2) = eE
      exact getRel_snoc_at _ _ _ (by omega)
    have g2l : getRel c2 l = getRel c l := by
      show getRel (c1 ++ [eE]) l = getRel c l
      rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
      show getRel (c ++ [eL]) l = getRel c l
      rw [getRel_snoc_old _ _ _ (by omega) (by omega)]
    show getRel (c3 ++ [eO]) (l + 4) = _
    rw [gO, heO]
    simp only [evalRule]
    rw [g31, g33, heA]
    simp only [evalRule]
    rw [g22, g2l, hS, heE, heL]
    simp only [evalRule]
    rw [maskOf_and, maskOf_or]
    apply congrArg
    funext t
    rw [show d - (k + 1 + 1) = d - (k + 2) by omega]
    have hv : ∀ g : ℕ → ℕ, val n g (d - (k + 2)) (k + 1 + 1) =
        g (d - (k + 2)) * n ^ (k + 1) + val n g i (k + 1) := by
      intro g
      rw [val_succ, show d - (k + 2) + 1 = i by omega]
    rw [hv, hv]
    have hx := val_lt n (dA n t) (hA t) i (k + 1)
    have hy := val_lt n (dB d n t) (hB t) i (k + 1)
    have hlex := lex_lt (n ^ (k + 1)) (dA n t (d - (k + 2))) (dB d n t (d - (k + 2)))
      (val n (dA n t) i (k + 1)) (val n (dB d n t) i (k + 1)) hx hy
    have hdA : dA n t (d - (k + 2)) = n - 1 - dig n t i := by
      unfold dA; rw [show d - (k + 2) + 1 = i by omega]
    have hdB : dB d n t (d - (k + 2)) = n - 1 - dig n t (d + i) := by
      unfold dB; rw [show d + (d - (k + 2)) + 1 = d + i by omega]
    have h1 := dig_lt n t i hn
    have h2 := dig_lt n t (d + i) hn
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [hlex, hdA, hdB]
    omega

lemma iter_eq_round (n r m : ℕ) (K : List Rule) :
    ∀ k s, ∃ prv, iter n r m K (k + 1) s = round n r m K prv := by
  intro k
  induction k with
  | zero => intro s; exact ⟨s, rfl⟩
  | succ k ih => intro s; exact ih (round n r m K s)

end PEqualNP.Outside.L_lib_24711

open PEqualNP.Outside.L_lib_24711 in
theorem PEqualNP.Outside.L_lib_24711 : (
  ∀ d r : ℕ, 1 ≤ d → 2 * d ≤ r →
    ∃ K : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed r true K = true ∧ K.length ≤ d * d + d ∧
    ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m K k (K.map fun _ => 0)) K.length =
        PEqualNP.UniformTemplate.maskOf (n ^ r) (fun t => decide ((List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (j + 1))) 0 < (List.range d).foldl (fun acc j => acc * n + (n - 1 - PEqualNP.UniformTemplate.dig n t (d + j + 1))) 0))
  ) := by
  intro d r hd hdr
  refine ⟨chain d (d - 1), ?_, ?_, ?_⟩
  · unfold PEqualNP.UniformTemplate.WellFormed
    rw [chain_wf d r _ hd hdr (d - 1) (by omega)]
    have hl := chain_length d (d - 1)
    cases h : chain d (d - 1) with
    | nil => rw [h] at hl; simp at hl
    | cons x xs => rfl
  · rw [chain_length]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · norm_num
    · nlinarith [Nat.mul_le_mul_left e he]
  · intro n m k hn hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨prv, hprv⟩ := iter_eq_round n r m (chain d (d - 1)) k' _
    rw [hprv, chain_sem d r n m prv hn (d - 1) (by omega)]
    apply congrArg
    funext t
    rw [show d - (d - 1 + 1) = 0 by omega, show d - 1 + 1 = d by omega]
    simp only [val, dA, dB, List.range_eq_range']
    rfl

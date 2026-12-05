import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25007

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]


theorem round_concat (n r m : ℕ) (prv : List ℕ) (xs : List Rule) (x : Rule) :
    UniformTemplate.round n r m (xs ++ [x]) prv =
      UniformTemplate.round n r m xs prv ++ [evalRule n r m prv (UniformTemplate.round n r m xs prv) x] := by
  unfold UniformTemplate.round
  rw [List.foldl_append]
  rfl

theorem foldl_length (n r m : ℕ) (prv : List ℕ) (ys : List Rule) :
    ∀ acc : List ℕ,
      (ys.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) acc).length
        = acc.length + ys.length := by
  induction ys with
  | nil => intro acc; simp
  | cons y ys ih => intro acc; simp only [List.foldl_cons, ih]; simp; omega

theorem round_length (n r m : ℕ) (prv : List ℕ) (xs : List Rule) :
    (UniformTemplate.round n r m xs prv).length = xs.length := by
  unfold UniformTemplate.round; rw [foldl_length]; simp

theorem setDig_lt (n r t a v : ℕ) (ht : t < n ^ r) (hv : v < n) (ha1 : 1 ≤ a) (har : a ≤ r) :
    setDig n t a v < n ^ r := by
  unfold setDig dig
  have hn : 0 < n := by omega
  set p := n ^ (a - 1) with hpdef
  have hp : 0 < p := Nat.pow_pos hn
  have e1 : t / p * p + t % p = t := Nat.div_add_mod' t p
  have e2 : t / p / n * n + t / p % n = t / p := Nat.div_add_mod' (t / p) n
  have hl : t % p < p := Nat.mod_lt _ hp
  have hpn : p * n = n ^ a := by
    rw [hpdef, ← pow_succ]; congr 1; omega
  have hq : t / p / n < n ^ (r - a) := by
    rw [Nat.div_div_eq_div_mul, hpn, Nat.div_lt_iff_lt_mul (Nat.pow_pos hn), ← pow_add]
    rwa [show r - a + a = r by omega]
  have hr : n ^ r = n ^ (r - a) * (p * n) := by
    rw [hpn, ← pow_add]; congr 1; omega
  set q := t / p / n
  set d := t / p % n
  set l := t % p
  have ht2 : t = q * n * p + d * p + l := by
    have : t / p * p = (q * n + d) * p := by rw [e2]
    nlinarith [this]
  have h3 : t - d * p + v * p = q * n * p + l + v * p := by
    rw [ht2]; omega
  rw [h3, hr]
  have h4 : (v + 1) * p ≤ n * p := Nat.mul_le_mul_right _ hv
  have h5 : (q + 1) * (p * n) ≤ n ^ (r - a) * (p * n) := Nat.mul_le_mul_right _ hq
  nlinarith [h4, h5]

theorem main : ∀ (n r m i a : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ), 1 ≤ i → i ≤ A.length → 1 ≤ a → a ≤ r →
  let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ [PEqualNP.UniformTemplate.Rule.not i, PEqualNP.UniformTemplate.Rule.ex a (A.length + 1), PEqualNP.UniformTemplate.Rule.not (A.length + 2)]) prv;
  ∀ t : ℕ, t < n ^ r →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 3)) t = true ↔
      ∀ v : ℕ, v < n → Nat.testBit (PEqualNP.UniformTemplate.getRel s i) (PEqualNP.UniformTemplate.setDig n t a v) = true) := by
  intro n r m i a A prv hi1 hiL ha1 har s t ht
  have hR : A ++ [Rule.not i, Rule.ex a (A.length + 1), Rule.not (A.length + 2)]
      = ((A ++ [Rule.not i]) ++ [Rule.ex a (A.length + 1)]) ++ [Rule.not (A.length + 2)] := by simp
  have hc0 := round_length n r m prv A
  set c0 := UniformTemplate.round n r m A prv with hc0def
  have hs : s = ((c0 ++ [evalRule n r m prv c0 (Rule.not i)]) ++
      [evalRule n r m prv (c0 ++ [evalRule n r m prv c0 (Rule.not i)]) (Rule.ex a (A.length + 1))]) ++
      [evalRule n r m prv ((c0 ++ [evalRule n r m prv c0 (Rule.not i)]) ++
      [evalRule n r m prv (c0 ++ [evalRule n r m prv c0 (Rule.not i)]) (Rule.ex a (A.length + 1))])
        (Rule.not (A.length + 2))] := by
    show UniformTemplate.round n r m _ prv = _
    rw [hR, round_concat, round_concat, round_concat]
  set x1 := evalRule n r m prv c0 (Rule.not i) with hx1
  set x2 := evalRule n r m prv (c0 ++ [x1]) (Rule.ex a (A.length + 1)) with hx2
  have g3 : getRel s (A.length + 3) = (2 ^ (n ^ r) - 1) ^^^ x2 := by
    have h2 : getRel ((c0 ++ [x1]) ++ [x2]) (A.length + 2) = x2 := by
      unfold getRel; rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp [hc0]
    rw [hs]
    simp only [evalRule]
    rw [h2]
    unfold getRel
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [hc0]
  have gi : getRel s i = getRel c0 i := by
    rw [hs]; unfold getRel
    rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  have gx1 : getRel (c0 ++ [x1]) (A.length + 1) = x1 := by
    unfold getRel; rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hc0]
  rw [g3, gi, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hx2]
  simp only [evalRule]
  rw [gx1, hx1]
  simp only [evalRule, testBit_maskOf, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [ht, decide_true, Bool.true_and, Bool.true_xor, Bool.not_eq_true', List.any_eq_false,
    List.mem_range]
  constructor
  · intro h v hv
    have h' := h v hv
    have hlt := setDig_lt n r t a v ht hv ha1 har
    simp [hlt] at h'
    exact h'
  · intro h v hv
    have hlt := setDig_lt n r t a v ht hv ha1 har
    simp [hlt, h v hv]

end PEqualNP.Outside.L_lib_25007

theorem PEqualNP.Outside.L_lib_25007 : ∀ (n r m i a : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ), 1 ≤ i → i ≤ A.length → 1 ≤ a → a ≤ r →
  let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ [PEqualNP.UniformTemplate.Rule.not i, PEqualNP.UniformTemplate.Rule.ex a (A.length + 1), PEqualNP.UniformTemplate.Rule.not (A.length + 2)]) prv;
  ∀ t : ℕ, t < n ^ r →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 3)) t = true ↔
      ∀ v : ℕ, v < n → Nat.testBit (PEqualNP.UniformTemplate.getRel s i) (PEqualNP.UniformTemplate.setDig n t a v) = true) :=
  PEqualNP.Outside.L_lib_25007.main

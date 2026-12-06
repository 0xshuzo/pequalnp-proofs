import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30888

inductive Tree where
  | L (a b : ℕ)
  | B (v : ℕ) (cs : List (ℕ × Tree))

def ok (n : ℕ) (Ms : List ℕ) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (Ms.getD u 0 &&& A) != 0 ||
    E.any (fun p => p.1 == u && p.2 < n && A.testBit p.2))

def maskOK (n : ℕ) (N : List (List ℕ)) (Ms : List ℕ) : Bool :=
  (List.range n).all (fun u => decide (Ms.getD u 0 < 2 ^ n) &&
    (List.range n).all (fun w => !(Ms.getD u 0).testBit w || decide (w ∈ N.getD u [])))

def lookup (w : ℕ) : List (ℕ × Tree) → Option Tree
  | [] => none
  | (k, t) :: rest => if k == w then some t else lookup w rest

def checkTree : ℕ → ℕ → List (List ℕ) → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → Tree → Bool
  | 0, _, _, _, _, _, _, _ => false
  | _ + 1, n, _, Ms, s0, t0, E, .L a b =>
    (a &&& b) == 0 && a.testBit s0 && b.testBit t0 &&
      decide (s0 < n) && decide (t0 < n) && ok n Ms E a && ok n Ms E b
  | fuel + 1, n, N, Ms, s0, t0, E, .B v cs =>
    decide (v < n) && decide ((N.getD v []).toFinset.card < 3) &&
      (List.range n).all (fun w =>
        decide (w = v) || decide (w ∈ N.getD v []) ||
          match lookup w cs with
          | none => false
          | some sub => checkTree fuel n N Ms s0 t0 ((v, w) :: E) sub)

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  have h1 : ∀ w ∈ L, w ∈ K := fun w hw => by
    by_contra hwk
    exact h ⟨w, hw, hwk⟩
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h1 x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem exists_bit_and {n m A : ℕ} (hm : m < 2 ^ n) (hne : (m &&& A) != 0) :
    ∃ w < n, m.testBit w = true ∧ A.testBit w = true := by
  have h0 : m &&& A ≠ 0 := by simpa using hne
  by_contra hall
  apply h0
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hw : w < n
  · cases hmw : m.testBit w with
    | false => rfl
    | true =>
      cases hAw : A.testBit w with
      | false => rfl
      | true => exact absurd ⟨w, hw, hmw, hAw⟩ hall
  · have : m.testBit w = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hw)))
    rw [this]; rfl

theorem walk (M N : List (List ℕ)) (Ms : List ℕ) (n : ℕ) (E : List (ℕ × ℕ)) (A s0 : ℕ)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hMs : maskOK n N Ms = true)
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hok : ok n Ms E A = true) (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  have step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
    intro u hu hA
    have h1 := hok
    simp only [ok, List.all_eq_true, List.mem_range] at h1
    have h2 := h1 u hu
    simp only [hA, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h2
    rcases h2 with hbit | hany
    · have hm1 := hMs
      simp only [maskOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm1
      obtain ⟨hlt, hmem⟩ := hm1 u hu
      obtain ⟨w, hw, hmw, hAw⟩ := exists_bit_and hlt hbit
      have h3 := hmem w hw
      simp only [hmw, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
      exact ⟨w, hw, hAw, hN u hu w h3⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hany
      obtain ⟨⟨a, b⟩, hab, ⟨ha, hb⟩, hAb⟩ := hany
      subst ha
      exact ⟨b, hb, hAb, hE a b hab⟩
  classical
  let f : ℕ → ℕ := fun u => if h : u < n ∧ A.testBit u = true then Classical.choose (step u h.1 h.2) else 0
  have hf' : ∀ u, u < n → A.testBit u = true → f u < n ∧ A.testBit (f u) = true ∧ f u ∈ M.getD u [] := by
    intro u hu hA
    have h3 := Classical.choose_spec (step u hu hA)
    have h4 : f u = Classical.choose (step u hu hA) := by simp only [f, hu, hA, and_self, ↓reduceDIte]
    rw [h4]
    exact h3
  have inv : ∀ i, f^[i] s0 < n ∧ A.testBit (f^[i] s0) = true := by
    intro i
    induction i with
    | zero => exact ⟨hs0, hs⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf' _ ih.1 ih.2).1, (hf' _ ih.1 ih.2).2.1⟩
  refine ⟨fun i => f^[i] s0, rfl, inv, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact (hf' _ (inv i).1 (inv i).2).2.2

theorem fin {M N : List (List ℕ)} {Ms : List ℕ} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hMs : maskOK n N Ms = true)
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : ((A &&& B) == 0 && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n) && ok n Ms E A && ok n Ms E B) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, hA⟩, hB⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M N Ms n E A s0 hN hMs hE hA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M N Ms n E B t0 hN hMs hE hB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  have hbit := congrArg (fun x => x.testBit (p i)) hd
  rw [Nat.testBit_and, Nat.zero_testBit, (hpA i).2, hij, (hqB j).2] at hbit
  exact Bool.noConfusion hbit

theorem tree_sound {M N : List (List ℕ)} {Ms : List ℕ} {n s0 t0 : ℕ}
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hMs : maskOK n N Ms = true)
    (fuel : ℕ) (T : Tree) (E : List (ℕ × ℕ))
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hchk : checkTree fuel n N Ms s0 t0 E T = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing T E with
  | zero => simp [checkTree] at hchk
  | succ fuel ih =>
    cases T with
    | L a b =>
      exact fin (fun v hv => (hM v hv).1) hMs hE a b hchk
    | B v cs =>
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
      obtain ⟨⟨hv, hdeg⟩, hall⟩ := hchk
      obtain ⟨w, hwM, hwK⟩ := ex (N.getD v []) (M.getD v []) (lt_of_lt_of_le hdeg (hM v hv).2.2)
      obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
      have h1 := hall w hwlt
      simp only [Bool.or_eq_true, decide_eq_true_eq, hwne, hwK, false_or] at h1
      cases hlu : lookup w cs with
      | none => simp [hlu] at h1
      | some sub =>
        simp only [hlu] at h1
        have hE' : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
          intro a b hm
          rcases List.mem_cons.mp hm with hEq | hm
          · cases hEq; exact hwM
          · exact hE a b hm
        exact ih sub ((v, w) :: E) hE' h1

def N0 : List (List ℕ) := [[1, 6], [2, 9], [5, 11], [0, 4], [0, 13], [10, 12], [1, 7], [2, 8], [1, 2], [2, 5], [3, 4], [5, 10], [3, 10], [0, 14], [0, 1]]
def Ms0 : List ℕ := [66, 516, 2080, 17, 8193, 5120, 130, 260, 6, 36, 24, 1056, 1032, 16385, 3]

def cert : Tree := (.B 14 [(2,(.L 4651 27668)),(3,(.B 12 [(0,(.L 4135 25624)),(1,(.L 4135 25624)),(2,(.L 4135 25624)),(4,(.L 29234 3277)),(5,(.L 4128 3087)),(6,(.L 4199 25624)),(7,(.L 4263 25624)),(8,(.L 4391 25624)),(9,(.L 4640 3087)),(11,(.L 6183 25624)),(13,(.L 29218 3277)),(14,(.L 21026 3277))])),(4,(.L 4143 25616)),(5,(.B 10 [(0,(.L 28728 3079)),(1,(.L 28728 3079)),(2,(.L 4651 3076)),(5,(.B 3 [(1,(.L 4650 3285)),(2,(.B 8 [(0,(.L 4585 27670)),(3,(.L 4585 27670)),(4,(.L 4142 1489)),(5,(.L 4585 27670)),(6,(.L 4585 27670)),(7,(.L 4585 27670)),(9,(.L 5097 27670)),(10,(.L 4142 1489)),(11,(.L 4142 3537)),(12,(.L 4585 27670)),(13,(.L 4142 9681)),(14,(.L 4142 17873))])),(5,(.L 4136 3095)),(6,(.B 0 [(2,(.L 4714 3093)),(3,(.L 4137 27670)),(4,(.L 4206 1041)),(5,(.L 4137 27670)),(7,(.L 4714 3221)),(8,(.L 4714 3349)),(9,(.L 4649 27734)),(10,(.L 4206 1041)),(11,(.L 4206 3089)),(12,(.L 4137 27670)),(13,(.L 4206 9233)),(14,(.L 4206 17425))])),(7,(.B 6 [(0,(.L 4201 27670)),(2,(.L 5034 3157)),(3,(.L 4201 27670)),(4,(.L 4270 1105)),(5,(.L 4201 27670)),(8,(.B 8 [(0,(.L 4585 27670)),(3,(.L 4585 27670)),(4,(.L 4270 1361)),(5,(.L 4585 27670)),(6,(.L 4585 27670)),(7,(.L 4585 27670)),(9,(.L 5097 27670)),(10,(.L 4270 1361)),(11,(.L 4270 3409)),(12,(.L 4585 27670)),(13,(.L 4270 9553)),(14,(.L 4270 17745))])),(9,(.L 4713 27798)),(10,(.L 4270 1105)),(11,(.L 4270 3153)),(12,(.L 4201 27670)),(13,(.L 4270 9297)),(14,(.L 4270 17489))])),(8,(.L 4906 3285)),(9,(.L 4648 3095)),(10,(.B 12 [(0,(.L 4135 1032)),(1,(.L 4134 1032)),(2,(.L 4132 1032)),(4,(.L 4151 1032)),(5,(.L 4128 1032)),(6,(.L 4198 1032)),(7,(.L 4260 1032)),(8,(.L 4390 1032)),(9,(.L 4640 1032)),(11,(.L 6176 1032)),(13,(.L 12327 1032)),(14,(.L 20512 1032))])),(11,(.B 8 [(0,(.L 4585 27670)),(3,(.L 4585 27670)),(4,(.L 6190 1489)),(5,(.L 4585 27670)),(6,(.L 4585 27670)),(7,(.L 4585 27670)),(9,(.L 5097 27670)),(10,(.L 6190 1489)),(11,(.B 12 [(0,(.L 4151 3080)),(1,(.L 4134 3529)),(2,(.L 4134 3529)),(4,(.L 4151 3080)),(5,(.L 4128 3087)),(6,(.L 4215 3080)),(7,(.L 4279 3080)),(8,(.L 4407 3080)),(9,(.L 4640 3087)),(11,(.B 2 [(0,(.L 6184 1047)),(1,(.L 6633 25622)),(3,(.L 6176 1039)),(4,(.L 6633 25622)),(6,(.L 6184 1111)),(7,(.L 6184 1175)),(8,(.L 6184 1303)),(9,(.L 6633 26134)),(10,(.L 6633 25622)),(12,(.B 5 [(0,(.L 55 3080)),(1,(.L 38 3529)),(2,(.L 38 3529)),(3,(.L 2537 29718)),(4,(.L 55 3080)),(6,(.L 119 3080)),(7,(.L 183 3080)),(8,(.L 311 3080)),(9,(.L 544 3087)),(11,(.L 2080 5135)),(13,(.L 8247 7176)),(14,(.L 16416 5135))])),(13,(.L 6633 25622)),(14,(.L 6633 25622))])),(13,(.L 12343 3080)),(14,(.L 20512 3087))])),(12,(.L 4585 27670)),(13,(.L 6190 9681)),(14,(.L 6190 17873))])),(12,(.L 4136 3095)),(13,(.L 28712 3095)),(14,(.L 20520 3095))])),(6,(.L 4667 3268)),(7,(.L 4667 3204)),(8,(.L 4667 3332)),(9,(.L 28728 3591)),(11,(.L 4159 3072)),(12,(.B 5 [(0,(.L 63 5120)),(1,(.L 63 5120)),(2,(.L 63 5120)),(3,(.L 63 5120)),(4,(.L 63 5120)),(6,(.L 127 5120)),(7,(.L 191 5120)),(8,(.L 319 5120)),(9,(.L 544 3087)),(11,(.L 2111 5120)),(13,(.L 8231 5120)),(14,(.L 16416 5120))])),(13,(.B 4 [(1,(.L 4666 11461)),(2,(.L 4651 3092)),(3,(.L 4152 11271)),(5,(.L 4152 11271)),(6,(.L 4651 3284)),(7,(.L 4651 3220)),(8,(.L 4651 3348)),(9,(.L 4664 11271)),(10,(.L 4143 1040)),(11,(.L 4143 3088)),(12,(.L 4152 11271)),(14,(.L 20536 11271))])),(14,(.B 13 [(1,(.L 12858 19653)),(2,(.L 4651 11284)),(3,(.L 12344 19463)),(4,(.L 4143 9232)),(5,(.L 12344 19463)),(6,(.L 4651 11476)),(7,(.L 4651 11412)),(8,(.L 4651 11540)),(9,(.L 12856 19463)),(10,(.L 4143 9232)),(11,(.L 4143 11280)),(12,(.L 12344 19463))]))])),(6,(.L 4651 27860)),(7,(.L 4651 27796)),(8,(.L 4651 27924)),(9,(.B 1 [(0,(.L 4139 28180)),(3,(.L 4139 28180)),(4,(.L 4333 25618)),(5,(.L 4139 28180)),(6,(.L 4203 28180)),(7,(.L 4523 28180)),(8,(.L 4395 28180)),(10,(.L 4333 25618)),(11,(.L 4845 27666)),(12,(.L 4139 28180)),(13,(.L 4333 25618)),(14,(.L 4333 25618))])),(10,(.L 4143 25616)),(11,(.L 4143 27664)),(12,(.B 5 [(0,(.L 39 29720)),(1,(.L 39 29720)),(2,(.L 39 29720)),(3,(.L 47 29712)),(4,(.L 25138 3277)),(6,(.L 103 29720)),(7,(.L 167 29720)),(8,(.L 295 29720)),(9,(.L 544 3087)),(11,(.L 2087 29720)),(13,(.L 25122 7373)),(14,(.L 16930 7373))])),(13,(.L 4143 25616))])

theorem ms_ok : maskOK 15 N0 Ms0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkTree 9 15 N0 Ms0 5 10 [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30888

theorem PEqualNP.Outside.L_lib_30888 :
  let N : List (List ℕ) := [[1, 6], [2, 9], [5, 11], [0, 4], [0, 13], [10, 12], [1, 7], [2, 8], [1, 2], [2, 5], [3, 4], [5, 10], [3, 10], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30888.tree_sound hM PEqualNP.Outside.L_lib_30888.ms_ok 9 PEqualNP.Outside.L_lib_30888.cert [] (by intro a b h; simp at h) PEqualNP.Outside.L_lib_30888.cert_ok

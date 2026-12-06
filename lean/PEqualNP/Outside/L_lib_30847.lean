import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30847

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

def N0 : List (List ℕ) := [[1, 9], [2, 10], [3, 11], [4, 12], [7, 13], [0, 8], [0, 1], [5, 8], [0, 6], [1, 2], [2, 3], [3, 4], [4, 7], [7, 8]]
def Ms0 : List ℕ := [514, 1028, 2056, 4112, 8320, 257, 3, 288, 65, 6, 12, 24, 144, 384]

def cert : Tree := (.B 6 [(2,(.L 5291 10580)),(3,(.B 10 [(0,(.L 1059 476)),(1,(.L 1059 476)),(4,(.L 4781 9554)),(5,(.L 1059 476)),(6,(.L 701 1090)),(7,(.L 1187 8540)),(8,(.L 701 1346)),(9,(.L 1571 476)),(11,(.L 4781 11602)),(12,(.L 5283 8540)),(13,(.L 701 9538))])),(4,(.L 4271 8528)),(5,(.B 9 [(0,(.L 545 478)),(3,(.L 4777 10582)),(4,(.B 11 [(0,(.L 2597 1498)),(1,(.L 697 2118)),(2,(.L 2597 1498)),(5,(.L 2597 1498)),(6,(.L 697 2118)),(7,(.L 2725 9562)),(8,(.L 697 2374)),(9,(.L 2597 1498)),(10,(.L 697 3142)),(12,(.L 6821 9562)),(13,(.L 697 10566))])),(5,(.L 545 478)),(6,(.B 8 [(1,(.L 446 577)),(2,(.L 446 577)),(3,(.L 446 577)),(4,(.L 446 577)),(5,(.L 446 577)),(7,(.L 446 577)),(9,(.B 5 [(1,(.L 190 577)),(2,(.L 190 577)),(3,(.L 190 577)),(4,(.L 190 577)),(6,(.B 10 [(0,(.L 956 1091)),(1,(.L 701 1090)),(4,(.L 4781 9554)),(5,(.B 12 [(0,(.L 2996 5195)),(1,(.L 2741 5194)),(2,(.B 0 [(2,(.L 1970 4173)),(3,(.L 4265 10582)),(4,(.L 177 4174)),(5,(.L 33 478)),(6,(.L 958 65)),(7,(.L 161 8542)),(8,(.L 433 4174)),(10,(.L 1057 990)),(11,(.L 2225 4686)),(12,(.L 4257 9054)),(13,(.L 8369 4686))])),(3,(.L 2741 5194)),(5,(.B 1 [(0,(.L 956 67)),(3,(.B 11 [(0,(.L 2597 474)),(1,(.B 0 [(2,(.B 7 [(0,(.L 4906 2261)),(1,(.L 10549 4298)),(2,(.L 4906 2261)),(3,(.L 10549 4298)),(4,(.L 4906 2261)),(6,(.L 10549 4298)),(9,(.L 10549 4810)),(10,(.L 10549 5322)),(11,(.L 4906 2261)),(12,(.L 10549 4298)),(13,(.L 4906 10453))])),(3,(.L 185 2118)),(4,(.L 185 2118)),(5,(.L 33 478)),(6,(.L 958 65)),(7,(.L 161 8542)),(8,(.L 441 2118)),(10,(.L 1057 990)),(11,(.B 2 [(0,(.L 549 474)),(1,(.L 2233 582)),(4,(.L 6185 982)),(5,(.L 549 474)),(6,(.L 2233 582)),(7,(.L 677 8538)),(8,(.L 2233 838)),(9,(.L 549 474)),(10,(.L 1573 474)),(12,(.L 4645 2522)),(13,(.L 2233 9030))])),(12,(.L 4129 990)),(13,(.L 8377 2630))])),(2,(.L 2597 474)),(5,(.L 2597 474)),(6,(.B 0 [(2,(.L 954 2117)),(3,(.L 185 2118)),(4,(.L 185 2118)),(5,(.L 33 478)),(6,(.L 958 65)),(7,(.L 161 8542)),(8,(.L 441 2118)),(10,(.L 1057 990)),(11,(.L 958 2113)),(12,(.L 4129 990)),(13,(.L 8377 2630))])),(7,(.L 2725 8538)),(8,(.B 13 [(0,(.L 10805 4554)),(1,(.L 2981 8282)),(2,(.L 10805 4554)),(3,(.L 2981 8282)),(4,(.L 10805 4554)),(5,(.L 10805 4554)),(6,(.L 2981 8282)),(9,(.L 10805 4554)),(10,(.L 11829 4554)),(11,(.L 10805 4554)),(12,(.L 2981 12378))])),(9,(.L 2597 474)),(10,(.L 3621 474)),(12,(.L 6693 474)),(13,(.B 4 [(0,(.L 2613 4554)),(1,(.L 10917 90)),(2,(.L 2613 4554)),(3,(.L 10917 90)),(5,(.L 2613 4554)),(6,(.L 10917 90)),(8,(.L 10917 346)),(9,(.L 2613 4554)),(10,(.L 3637 4554)),(11,(.L 2613 4554)),(12,(.L 10917 4186))]))])),(4,(.L 4653 466)),(5,(.B 0 [(2,(.B 7 [(0,(.L 802 221)),(1,(.L 10549 5322)),(2,(.L 802 221)),(3,(.L 10549 5322)),(4,(.L 802 221)),(6,(.L 10549 5322)),(9,(.L 10549 5834)),(10,(.L 10549 5322)),(11,(.L 802 2269)),(12,(.L 10549 5322)),(13,(.L 802 8413))])),(3,(.L 4137 2518)),(4,(.B 7 [(0,(.L 802 209)),(1,(.L 8497 4302)),(2,(.L 8497 4302)),(3,(.L 8497 4302)),(4,(.L 802 209)),(6,(.L 8497 4302)),(9,(.L 8497 4814)),(10,(.L 8497 5326)),(11,(.L 8497 6350)),(12,(.L 8497 4302)),(13,(.L 802 8401))])),(5,(.L 33 478)),(6,(.L 802 65)),(7,(.L 161 8542)),(8,(.B 7 [(0,(.L 11060 5323)),(1,(.L 289 222)),(2,(.L 289 222)),(3,(.L 289 222)),(4,(.L 289 222)),(6,(.L 289 222)),(9,(.L 289 734)),(10,(.L 289 1246)),(11,(.L 289 2270)),(12,(.L 289 4318)),(13,(.L 289 8414))])),(10,(.L 1057 990)),(11,(.B 2 [(0,(.L 549 1498)),(1,(.L 2233 582)),(4,(.L 6185 982)),(5,(.L 549 1498)),(6,(.L 2233 582)),(7,(.L 677 9562)),(8,(.L 2233 838)),(9,(.L 549 1498)),(10,(.L 2233 1606)),(12,(.L 4645 3546)),(13,(.L 2233 9030))])),(12,(.L 4129 990)),(13,(.B 4 [(0,(.L 2613 5578)),(1,(.L 8353 606)),(2,(.L 2613 5578)),(3,(.L 8353 606)),(5,(.L 2613 5578)),(6,(.L 8353 606)),(8,(.L 8353 862)),(9,(.L 2613 5578)),(10,(.L 8353 1630)),(11,(.L 2613 5578)),(12,(.L 8353 4702))]))])),(6,(.L 701 66)),(7,(.L 4653 466)),(8,(.L 701 322)),(9,(.B 0 [(2,(.L 189 578)),(3,(.L 189 578)),(4,(.L 189 578)),(5,(.L 33 478)),(6,(.L 802 65)),(7,(.L 161 8542)),(8,(.L 445 578)),(10,(.L 1057 578)),(11,(.L 2233 578)),(12,(.L 4129 578)),(13,(.L 8353 578))])),(11,(.L 5677 2514)),(12,(.B 3 [(0,(.L 1581 4562)),(1,(.L 2741 1098)),(2,(.L 1581 4562)),(5,(.L 1581 4562)),(6,(.L 2741 1098)),(7,(.L 1709 12626)),(8,(.L 2741 1354)),(9,(.L 1581 4562)),(10,(.L 1581 4562)),(11,(.L 3629 4562)),(13,(.L 6837 9546))])),(13,(.L 1725 8514))])),(6,(.L 2741 5194)),(8,(.L 2741 5450)),(9,(.B 0 [(2,(.L 2229 5706)),(3,(.L 4265 10582)),(4,(.L 177 4686)),(5,(.L 33 478)),(6,(.L 958 65)),(7,(.L 161 8542)),(8,(.L 433 4686)),(10,(.L 1057 990)),(11,(.L 2225 4686)),(12,(.L 4257 9054)),(13,(.L 8369 4686))])),(10,(.L 2741 5194)),(11,(.B 0 [(2,(.L 1970 6221)),(3,(.L 4265 10582)),(4,(.L 177 6222)),(5,(.L 33 478)),(6,(.L 958 65)),(7,(.L 161 8542)),(8,(.L 433 6222)),(10,(.L 1057 990)),(11,(.L 1970 6221)),(12,(.L 4257 9054)),(13,(.L 8369 6734))])),(13,(.L 2741 13642))])),(6,(.L 701 1090)),(7,(.B 12 [(0,(.L 4653 1490)),(1,(.L 2741 5194)),(2,(.L 4653 1490)),(3,(.L 4653 1490)),(5,(.L 4653 1490)),(6,(.L 2741 5194)),(8,(.L 2741 5450)),(9,(.L 4653 1490)),(10,(.L 2741 5194)),(11,(.L 6701 1490)),(13,(.L 2741 13642))])),(8,(.L 701 1346)),(9,(.B 0 [(2,(.L 189 1602)),(3,(.L 189 1602)),(4,(.L 189 1602)),(5,(.L 33 478)),(6,(.L 958 65)),(7,(.L 161 8542)),(8,(.L 445 1602)),(10,(.L 5289 11094)),(11,(.L 2237 1602)),(12,(.L 4285 1602)),(13,(.L 8381 1602))])),(11,(.L 4781 11602)),(12,(.B 3 [(0,(.L 557 5586)),(1,(.L 2741 1098)),(2,(.L 557 5586)),(5,(.L 557 5586)),(6,(.L 2741 1098)),(7,(.L 685 13650)),(8,(.L 2741 1354)),(9,(.L 557 5586)),(10,(.L 2741 1098)),(11,(.L 2605 5586)),(13,(.L 6837 9546))])),(13,(.L 701 9538))])),(7,(.L 160 8543)),(9,(.B 0 [(2,(.L 5802 10581)),(3,(.L 4265 10582)),(4,(.L 4782 8529)),(5,(.L 33 478)),(6,(.L 958 65)),(7,(.L 161 8542)),(8,(.L 702 321)),(10,(.L 5289 11094)),(11,(.L 4782 10577)),(12,(.L 4257 9054)),(13,(.L 702 8513))])),(10,(.L 1214 833)),(11,(.L 2238 833)),(12,(.L 4286 833)),(13,(.L 8382 833))])),(10,(.L 1470 577)),(11,(.L 2494 577)),(12,(.L 4542 577)),(13,(.L 8510 577))])),(7,(.L 673 8542)),(8,(.B 13 [(0,(.L 10805 5578)),(1,(.L 929 8286)),(2,(.L 10805 5578)),(3,(.L 929 8286)),(4,(.L 10805 5578)),(5,(.L 10805 5578)),(6,(.L 929 8286)),(9,(.L 10805 5578)),(10,(.L 929 9310)),(11,(.L 10805 5578)),(12,(.L 929 12382))])),(10,(.L 5801 10582)),(11,(.B 2 [(0,(.L 549 1498)),(1,(.L 2745 70)),(4,(.L 6825 8534)),(5,(.L 549 1498)),(6,(.L 2745 70)),(7,(.L 677 9562)),(8,(.L 2745 326)),(9,(.L 549 1498)),(10,(.L 2745 1094)),(12,(.L 4773 11610)),(13,(.L 2745 8518))])),(12,(.L 4769 8542)),(13,(.B 4 [(0,(.L 2613 5578)),(1,(.L 8865 94)),(2,(.L 2613 5578)),(3,(.L 8865 94)),(5,(.L 2613 5578)),(6,(.L 8865 94)),(8,(.L 8865 350)),(9,(.L 2613 5578)),(10,(.L 8865 1118)),(11,(.L 2613 5578)),(12,(.L 8865 4190))]))])),(7,(.B 12 [(0,(.L 4143 464)),(1,(.L 4143 464)),(2,(.L 4143 464)),(3,(.L 4143 464)),(5,(.L 4143 464)),(6,(.L 2741 5194)),(8,(.L 2741 5450)),(9,(.L 4655 464)),(10,(.L 5167 464)),(11,(.L 6191 464)),(13,(.L 2741 13642))])),(8,(.L 191 320)),(9,(.L 5291 11092)),(10,(.B 1 [(0,(.L 35 1500)),(3,(.L 4267 11604)),(4,(.L 4781 8530)),(5,(.L 35 1500)),(6,(.L 701 66)),(7,(.L 163 9564)),(8,(.L 701 322)),(9,(.L 547 1500)),(11,(.L 5805 10578)),(12,(.L 4259 9564)),(13,(.L 1725 8514))])),(11,(.L 4271 10576)),(12,(.B 3 [(0,(.L 47 4560)),(1,(.L 47 4560)),(2,(.L 47 4560)),(5,(.L 47 4560)),(6,(.L 2741 1098)),(7,(.L 175 12624)),(8,(.L 2741 1354)),(9,(.L 559 4560)),(10,(.L 1071 4560)),(11,(.L 2095 4560)),(13,(.L 6837 9546))])),(13,(.L 191 8512))])

theorem ms_ok : maskOK 14 N0 Ms0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkTree 12 14 N0 Ms0 5 6 [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30847

theorem PEqualNP.Outside.L_lib_30847 :
  let N : List (List ℕ) := [[1, 9], [2, 10], [3, 11], [4, 12], [7, 13], [0, 8], [0, 1], [5, 8], [0, 6], [1, 2], [2, 3], [3, 4], [4, 7], [7, 8]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30847.tree_sound hM PEqualNP.Outside.L_lib_30847.ms_ok 12 PEqualNP.Outside.L_lib_30847.cert [] (by intro a b h; simp at h) PEqualNP.Outside.L_lib_30847.cert_ok

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30890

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

def N0 : List (List ℕ) := [[1, 9], [2, 3], [3, 4], [4, 5], [5, 6], [6, 8], [8, 10], [0, 9], [10, 11], [1, 2], [11, 12], [12, 13], [13, 14], [7, 14], [0, 7]]
def Ms0 : List ℕ := [514, 12, 24, 48, 96, 320, 1280, 513, 3072, 6, 6144, 12288, 24576, 16512, 129]

def cert : Tree := (.B 7 [(1,(.L 10666 22101)),(2,(.B 1 [(0,(.L 15868 515)),(4,(.L 10668 22099)),(5,(.B 3 [(0,(.L 15860 523)),(1,(.L 15860 523)),(2,(.L 15843 524)),(6,(.L 10676 22091)),(7,(.L 140 32611)),(8,(.L 10636 22131)),(9,(.L 15843 524)),(10,(.L 10740 22027)),(11,(.L 10380 22387)),(12,(.L 11764 21003)),(13,(.L 8332 24435)),(14,(.L 15860 16907))])),(6,(.L 10684 22083)),(7,(.B 13 [(0,(.L 21716 11051)),(1,(.L 21716 11051)),(2,(.L 131 16252)),(3,(.L 131 16252)),(4,(.L 131 16252)),(5,(.L 131 16252)),(6,(.L 131 16252)),(8,(.L 131 16252)),(9,(.L 131 16252)),(10,(.L 131 16252)),(11,(.L 131 16252)),(12,(.L 131 16252))])),(8,(.B 5 [(0,(.L 15828 555)),(1,(.L 15828 555)),(2,(.L 15747 572)),(3,(.L 15747 572)),(4,(.L 15747 572)),(7,(.L 188 32515)),(9,(.L 15747 572)),(10,(.L 10708 22059)),(11,(.L 10428 22339)),(12,(.L 11732 21035)),(13,(.L 8380 24387)),(14,(.L 15828 16939))])),(9,(.L 15868 515)),(10,(.L 10748 22019)),(11,(.B 8 [(0,(.L 15572 811)),(1,(.L 15572 811)),(2,(.L 14467 892)),(3,(.L 14467 892)),(4,(.L 14467 892)),(5,(.L 14467 892)),(6,(.L 14467 892)),(7,(.L 508 31235)),(9,(.L 14467 892)),(12,(.L 11476 21291)),(13,(.L 8700 24067)),(14,(.L 15572 17195))])),(12,(.L 11772 20995)),(13,(.B 11 [(0,(.L 13524 2859)),(1,(.L 13524 2859)),(2,(.L 8323 3964)),(3,(.L 8323 3964)),(4,(.L 8323 3964)),(5,(.L 8323 3964)),(6,(.L 8323 3964)),(7,(.L 3580 25091)),(8,(.L 8323 3964)),(9,(.L 8323 3964)),(10,(.L 8323 3964)),(14,(.L 13524 19243))])),(14,(.L 15868 16899))])),(3,(.L 10664 22103)),(4,(.B 3 [(0,(.L 15856 527)),(1,(.L 15856 527)),(2,(.L 15856 527)),(6,(.L 10672 22095)),(7,(.B 13 [(0,(.L 21712 11055)),(1,(.L 21712 11055)),(2,(.L 139 16244)),(3,(.L 21712 11051)),(4,(.L 139 16244)),(5,(.L 139 16244)),(6,(.L 139 16244)),(8,(.L 139 16244)),(9,(.L 139 16244)),(10,(.L 139 16244)),(11,(.L 139 16244)),(12,(.L 139 16244))])),(8,(.B 5 [(0,(.L 15824 559)),(1,(.L 15824 559)),(2,(.L 15755 564)),(3,(.L 15824 555)),(4,(.L 15755 564)),(7,(.L 176 32527)),(9,(.L 15755 564)),(10,(.L 10704 22063)),(11,(.L 10416 22351)),(12,(.L 11728 21039)),(13,(.L 8368 24399)),(14,(.L 15824 16943))])),(9,(.L 15856 527)),(10,(.L 10736 22031)),(11,(.B 8 [(0,(.L 15568 815)),(1,(.L 15568 815)),(2,(.L 14475 884)),(3,(.L 15568 811)),(4,(.L 14475 884)),(5,(.L 14475 884)),(6,(.L 14475 884)),(7,(.L 496 31247)),(9,(.L 14475 884)),(12,(.L 11472 21295)),(13,(.L 8688 24079)),(14,(.L 15568 17199))])),(12,(.L 11760 21007)),(13,(.B 11 [(0,(.L 13520 2863)),(1,(.L 13520 2863)),(2,(.L 8331 3956)),(3,(.L 13520 2859)),(4,(.L 8331 3956)),(5,(.L 8331 3956)),(6,(.L 8331 3956)),(7,(.L 3568 25103)),(8,(.L 8331 3956)),(9,(.L 8331 3956)),(10,(.L 8331 3956)),(14,(.L 13520 19247))])),(14,(.L 15856 16911))])),(5,(.L 10656 22111)),(6,(.B 5 [(0,(.L 15808 575)),(1,(.L 15808 575)),(2,(.L 15808 575)),(3,(.L 15808 575)),(4,(.L 15808 575)),(7,(.B 13 [(0,(.L 21696 11071)),(1,(.L 21696 11071)),(2,(.L 171 16212)),(3,(.L 21696 11067)),(4,(.L 171 16212)),(5,(.L 21696 11055)),(6,(.L 171 16212)),(8,(.L 171 16212)),(9,(.L 171 16212)),(10,(.L 171 16212)),(11,(.L 171 16212)),(12,(.L 171 16212))])),(9,(.L 15808 575)),(10,(.L 10688 22079)),(11,(.B 8 [(0,(.L 15552 831)),(1,(.L 15552 831)),(2,(.L 14507 852)),(3,(.L 15552 827)),(4,(.L 14507 852)),(5,(.L 15552 815)),(6,(.L 14507 852)),(7,(.L 448 31295)),(9,(.L 14507 852)),(12,(.L 11456 21311)),(13,(.L 8640 24127)),(14,(.L 15552 17215))])),(12,(.L 11712 21055)),(13,(.B 11 [(0,(.L 13504 2879)),(1,(.L 13504 2879)),(2,(.L 8363 3924)),(3,(.L 13504 2875)),(4,(.L 8363 3924)),(5,(.L 13504 2863)),(6,(.L 8363 3924)),(7,(.L 3520 25151)),(8,(.L 8363 3924)),(9,(.L 8363 3924)),(10,(.L 8363 3924)),(14,(.L 13504 19263))])),(14,(.L 15808 16959))])),(8,(.L 10624 22143)),(10,(.B 8 [(0,(.L 15488 895)),(1,(.L 15488 895)),(2,(.L 15488 895)),(3,(.L 15488 895)),(4,(.L 15488 895)),(5,(.L 15488 895)),(6,(.L 15488 895)),(7,(.B 13 [(0,(.L 21632 11135)),(1,(.L 21632 11135)),(2,(.L 427 15956)),(3,(.L 21632 11131)),(4,(.L 427 15956)),(5,(.L 21632 11119)),(6,(.L 427 15956)),(8,(.L 21632 11071)),(9,(.L 427 15956)),(10,(.L 427 15956)),(11,(.L 427 15956)),(12,(.L 427 15956))])),(9,(.L 15488 895)),(12,(.L 11392 21375)),(13,(.B 11 [(0,(.L 13440 2943)),(1,(.L 13440 2943)),(2,(.L 8619 3668)),(3,(.L 13440 2939)),(4,(.L 8619 3668)),(5,(.L 13440 2927)),(6,(.L 8619 3668)),(7,(.L 3200 25471)),(8,(.L 13440 2879)),(9,(.L 8619 3668)),(10,(.L 8619 3668)),(14,(.L 13440 19327))])),(14,(.L 15488 17279))])),(11,(.L 10368 22399)),(12,(.B 11 [(0,(.L 12416 3967)),(1,(.L 12416 3967)),(2,(.L 12416 3967)),(3,(.L 12416 3967)),(4,(.L 12416 3967)),(5,(.L 12416 3967)),(6,(.L 12416 3967)),(7,(.B 13 [(0,(.L 20608 12159)),(1,(.L 20608 12159)),(2,(.L 2475 13908)),(3,(.L 20608 12155)),(4,(.L 2475 13908)),(5,(.L 20608 12143)),(6,(.L 2475 13908)),(8,(.L 20608 12095)),(9,(.L 2475 13908)),(10,(.L 2475 13908)),(11,(.L 20608 11135)),(12,(.L 2475 13908))])),(8,(.L 12416 3967)),(9,(.L 12416 3967)),(10,(.L 12416 3967)),(14,(.L 12416 20351))])),(13,(.L 8320 24447)),(14,(.B 13 [(0,(.L 16512 16255)),(1,(.L 16512 16255)),(2,(.L 16512 16255)),(3,(.L 16512 16255)),(4,(.L 16512 16255)),(5,(.L 16512 16255)),(6,(.L 16512 16255)),(8,(.L 16512 16255)),(9,(.L 16512 16255)),(10,(.L 16512 16255)),(11,(.L 16512 16255)),(12,(.L 16512 16255))]))])

theorem ms_ok : maskOK 15 N0 Ms0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkTree 5 15 N0 Ms0 7 9 [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30890

theorem PEqualNP.Outside.L_lib_30890 :
  let N : List (List ℕ) := [[1, 9], [2, 3], [3, 4], [4, 5], [5, 6], [6, 8], [8, 10], [0, 9], [10, 11], [1, 2], [11, 12], [12, 13], [13, 14], [7, 14], [0, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30890.tree_sound hM PEqualNP.Outside.L_lib_30890.ms_ok 5 PEqualNP.Outside.L_lib_30890.cert [] (by intro a b h; simp at h) PEqualNP.Outside.L_lib_30890.cert_ok

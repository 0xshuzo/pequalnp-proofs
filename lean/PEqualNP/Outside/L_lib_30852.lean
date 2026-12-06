import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30852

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

def N0 : List (List ℕ) := [[1, 9], [3, 10], [6, 11], [4, 12], [2, 5], [2, 13], [7, 11], [0, 8], [0, 11], [1, 3], [3, 4], [0, 1], [4, 5], [2, 11]]
def Ms0 : List ℕ := [514, 1032, 2112, 4112, 36, 8196, 2176, 257, 2049, 10, 24, 3, 48, 2052]

def cert : Tree := (.B 9 [(0,(.L 709 10298)),(2,(.L 709 10298)),(4,(.L 725 14378)),(5,(.B 12 [(0,(.L 4813 11314)),(1,(.L 757 6154)),(2,(.L 4813 11314)),(3,(.L 4813 11314)),(6,(.L 4813 11314)),(7,(.L 4813 11314)),(8,(.L 5069 11314)),(9,(.L 4813 11314)),(10,(.L 757 7178)),(11,(.L 757 6154)),(13,(.L 757 14346))])),(6,(.L 709 10298)),(7,(.L 709 10298)),(8,(.L 965 10298)),(10,(.L 1749 14378)),(11,(.B 8 [(1,(.L 478 2561)),(2,(.L 452 10299)),(3,(.L 478 2561)),(4,(.L 468 14379)),(5,(.L 510 2561)),(6,(.L 452 10299)),(7,(.L 452 10299)),(9,(.B 0 [(2,(.L 197 10298)),(3,(.L 2006 14377)),(4,(.L 213 14378)),(5,(.L 990 10273)),(6,(.L 197 10298)),(7,(.L 197 10298)),(8,(.L 453 10298)),(10,(.L 1237 14890)),(11,(.L 990 2049)),(12,(.L 990 14369)),(13,(.L 990 10241))])),(10,(.L 1502 2561)),(12,(.L 4574 2561)),(13,(.L 8670 2561))])),(12,(.B 3 [(0,(.L 717 11314)),(1,(.L 4821 2058)),(2,(.L 717 11314)),(5,(.L 4821 10282)),(6,(.L 717 11314)),(7,(.L 717 11314)),(8,(.L 973 11314)),(9,(.L 717 11314)),(10,(.L 4821 3082)),(11,(.L 4821 2058)),(13,(.L 4821 10250))])),(13,(.B 12 [(0,(.L 4813 11314)),(1,(.L 8917 6154)),(2,(.L 4813 11314)),(3,(.L 4813 11314)),(6,(.L 4813 11314)),(7,(.L 4813 11314)),(8,(.L 5069 11314)),(9,(.L 4813 11314)),(10,(.L 8949 7178)),(11,(.L 8917 6154)),(13,(.B 3 [(0,(.L 717 11314)),(1,(.L 8901 2058)),(2,(.L 717 11314)),(5,(.B 8 [(1,(.L 478 10753)),(2,(.L 452 10299)),(3,(.L 478 10753)),(4,(.L 468 10283)),(5,(.L 500 14347)),(6,(.L 452 10299)),(7,(.L 452 10299)),(9,(.B 0 [(2,(.L 197 10298)),(3,(.L 2006 10281)),(4,(.L 213 10282)),(5,(.L 245 14346)),(6,(.L 197 10298)),(7,(.L 197 10298)),(8,(.L 453 10298)),(10,(.L 1237 10794)),(11,(.L 990 2049)),(12,(.L 4309 10794)),(13,(.L 990 10241))])),(10,(.L 1502 10753)),(12,(.L 4564 10283)),(13,(.B 0 [(2,(.L 197 10298)),(3,(.B 4 [(0,(.L 8644 2075)),(1,(.L 237 3090)),(3,(.L 8901 2074)),(6,(.B 2 [(0,(.L 45 3154)),(1,(.L 30 10753)),(3,(.L 30 10753)),(4,(.L 20 10283)),(5,(.L 36 2139)),(7,(.L 173 3154)),(8,(.L 301 3154)),(9,(.L 1558 10345)),(10,(.L 1054 10817)),(12,(.L 4116 10347)),(13,(.L 8196 2139))])),(7,(.B 6 [(0,(.L 109 3474)),(1,(.L 94 10753)),(2,(.L 68 10299)),(3,(.L 94 10753)),(4,(.L 84 10283)),(5,(.L 100 2203)),(8,(.L 8516 2203)),(9,(.L 1622 10409)),(10,(.L 1118 10881)),(12,(.L 4180 10411)),(13,(.L 8260 2203))])),(8,(.L 237 3346)),(9,(.L 237 3602)),(10,(.L 237 3090)),(11,(.L 237 3090)),(12,(.L 237 7186)),(13,(.L 237 11282))])),(4,(.L 213 10282)),(5,(.L 245 14346)),(6,(.L 197 10298)),(7,(.L 197 10298)),(8,(.L 453 10298)),(10,(.L 1237 10794)),(11,(.L 8644 2049)),(12,(.L 4309 10794)),(13,(.B 4 [(0,(.L 8644 2075)),(1,(.L 749 3090)),(3,(.L 8901 2074)),(6,(.B 2 [(0,(.L 557 3154)),(1,(.L 30 10753)),(3,(.L 30 10753)),(4,(.L 20 10283)),(5,(.L 36 2139)),(7,(.L 685 3154)),(8,(.L 813 3154)),(9,(.L 542 10305)),(10,(.L 1054 10817)),(12,(.L 4116 10347)),(13,(.L 8196 2139))])),(7,(.B 6 [(0,(.L 621 3474)),(1,(.L 94 10753)),(2,(.L 68 10299)),(3,(.L 94 10753)),(4,(.L 84 10283)),(5,(.L 100 2203)),(8,(.L 8516 2203)),(9,(.L 606 10369)),(10,(.L 1118 10881)),(12,(.L 4180 10411)),(13,(.L 8260 2203))])),(8,(.L 749 3346)),(9,(.L 8389 2586)),(10,(.L 749 3090)),(11,(.L 749 3090)),(12,(.L 749 7186)),(13,(.L 749 11282))]))]))])),(6,(.L 717 11314)),(7,(.L 717 11314)),(8,(.L 973 11314)),(9,(.L 717 11314)),(10,(.L 8917 3082)),(11,(.L 8901 2058)),(13,(.B 8 [(1,(.L 478 10753)),(2,(.L 452 10299)),(3,(.L 478 10753)),(4,(.L 468 14379)),(5,(.L 500 14347)),(6,(.L 452 10299)),(7,(.L 452 10299)),(9,(.B 0 [(2,(.L 197 10298)),(3,(.L 2006 14377)),(4,(.L 213 14378)),(5,(.L 245 14346)),(6,(.L 197 10298)),(7,(.L 197 10298)),(8,(.L 453 10298)),(10,(.L 1237 14890)),(11,(.L 990 2049)),(12,(.L 4309 10762)),(13,(.L 990 10241))])),(10,(.L 1502 10753)),(12,(.L 4564 10251)),(13,(.B 0 [(2,(.L 197 10298)),(3,(.B 4 [(0,(.L 8644 2075)),(1,(.L 4333 3090)),(3,(.L 8901 2074)),(6,(.B 2 [(0,(.L 4141 3154)),(1,(.L 30 10753)),(3,(.L 30 10753)),(4,(.L 20 14379)),(5,(.L 36 2139)),(7,(.L 4269 3154)),(8,(.L 4397 3154)),(9,(.L 1558 14441)),(10,(.L 1054 10817)),(12,(.L 4116 10315)),(13,(.L 8196 2139))])),(7,(.B 6 [(0,(.L 4205 3474)),(1,(.L 94 10753)),(2,(.L 68 10299)),(3,(.L 94 10753)),(4,(.L 84 14379)),(5,(.L 100 2203)),(8,(.L 8516 2203)),(9,(.L 1622 14505)),(10,(.L 1118 10881)),(12,(.L 4180 10379)),(13,(.L 8260 2203))])),(8,(.L 4333 3346)),(9,(.L 4333 3602)),(10,(.L 4333 3090)),(11,(.L 4333 3090)),(12,(.L 8397 7186)),(13,(.L 4333 11282))])),(4,(.L 213 14378)),(5,(.L 245 14346)),(6,(.L 197 10298)),(7,(.L 197 10298)),(8,(.L 453 10298)),(10,(.L 1237 14890)),(11,(.L 8644 2049)),(12,(.L 4309 10762)),(13,(.B 4 [(0,(.L 8644 2075)),(1,(.L 4845 3090)),(3,(.L 8901 2074)),(6,(.B 2 [(0,(.L 4653 3154)),(1,(.L 30 10753)),(3,(.L 30 10753)),(4,(.L 20 14379)),(5,(.L 36 2139)),(7,(.L 4781 3154)),(8,(.L 4909 3154)),(9,(.L 542 10305)),(10,(.L 1054 10817)),(12,(.L 4116 10315)),(13,(.L 8196 2139))])),(7,(.B 6 [(0,(.L 4717 3474)),(1,(.L 94 10753)),(2,(.L 68 10299)),(3,(.L 94 10753)),(4,(.L 84 14379)),(5,(.L 100 2203)),(8,(.L 8516 2203)),(9,(.L 606 10369)),(10,(.L 1118 10881)),(12,(.L 4180 10379)),(13,(.L 8260 2203))])),(8,(.L 4845 3346)),(9,(.L 8389 2586)),(10,(.L 4845 3090)),(11,(.L 4845 3090)),(12,(.L 8909 7186)),(13,(.L 4845 11282))]))]))]))]))]))])

theorem ms_ok : maskOK 14 N0 Ms0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkTree 9 14 N0 Ms0 2 11 [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30852

theorem PEqualNP.Outside.L_lib_30852 :
  let N : List (List ℕ) := [[1, 9], [3, 10], [6, 11], [4, 12], [2, 5], [2, 13], [7, 11], [0, 8], [0, 11], [1, 3], [3, 4], [0, 1], [4, 5], [2, 11]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30852.tree_sound hM PEqualNP.Outside.L_lib_30852.ms_ok 9 PEqualNP.Outside.L_lib_30852.cert [] (by intro a b h; simp at h) PEqualNP.Outside.L_lib_30852.cert_ok

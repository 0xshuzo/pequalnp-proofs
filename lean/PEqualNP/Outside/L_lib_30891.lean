import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30891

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

def N0 : List (List ℕ) := [[1, 7], [2, 10], [3, 12], [4, 5], [6, 13], [4, 9], [0, 1], [1, 8], [1, 2], [4, 6], [2, 11], [2, 3], [3, 5], [0, 6]]
def Ms0 : List ℕ := [130, 1028, 4104, 48, 8256, 528, 3, 258, 6, 80, 2052, 12, 40, 65]

def cert : Tree := (.B 8 [(0,(.L 8593 622)),(3,(.L 8601 4710)),(4,(.L 8593 622)),(5,(.B 12 [(0,(.L 12693 3690)),(1,(.L 8633 4678)),(2,(.L 12693 3690)),(4,(.L 12693 3690)),(6,(.L 8633 4678)),(7,(.L 12693 3690)),(8,(.L 12693 3690)),(9,(.L 8633 4678)),(10,(.L 8633 5702)),(11,(.L 8633 6726)),(13,(.L 12693 3690))])),(6,(.B 9 [(0,(.L 3162 5029)),(1,(.L 465 558)),(2,(.L 3163 4644)),(3,(.L 465 558)),(5,(.L 95 544)),(7,(.L 3163 5028)),(8,(.L 3163 4900)),(10,(.L 465 1582)),(11,(.L 465 2606)),(12,(.L 95 4640)),(13,(.L 3162 13221))])),(7,(.L 8593 622)),(9,(.B 13 [(1,(.L 8222 961)),(2,(.L 8222 961)),(3,(.L 8216 4711)),(4,(.L 8208 623)),(5,(.L 8254 961)),(7,(.B 0 [(2,(.L 11418 4709)),(3,(.L 8217 4710)),(4,(.L 8209 622)),(5,(.L 8350 609)),(6,(.L 8350 577)),(8,(.L 8350 833)),(9,(.L 8350 577)),(10,(.L 11289 4838)),(11,(.L 10265 4838)),(12,(.L 8350 4705)),(13,(.L 8209 622))])),(8,(.B 7 [(0,(.L 8337 622)),(2,(.L 11546 4837)),(3,(.L 8345 4710)),(4,(.L 8337 622)),(5,(.L 8478 737)),(6,(.L 8478 705)),(9,(.L 8478 705)),(10,(.L 11417 4966)),(11,(.L 10393 4966)),(12,(.L 8478 4833)),(13,(.L 8337 622))])),(9,(.B 4 [(0,(.B 6 [(2,(.L 3099 4708)),(3,(.B 11 [(0,(.L 3091 620)),(1,(.L 3091 620)),(4,(.L 3091 620)),(5,(.L 413 3682)),(6,(.L 413 3650)),(7,(.L 3219 620)),(8,(.L 3347 620)),(9,(.L 413 3650)),(10,(.L 3091 620)),(12,(.L 413 7778)),(13,(.L 11283 620))])),(4,(.B 9 [(0,(.L 80 559)),(1,(.L 80 559)),(2,(.L 3099 4644)),(3,(.L 80 559)),(5,(.L 31 544)),(7,(.L 95 896)),(8,(.L 95 768)),(10,(.L 80 1583)),(11,(.L 80 2607)),(12,(.L 95 4640)),(13,(.L 95 8704))])),(5,(.L 31 608)),(7,(.L 31 960)),(8,(.L 31 832)),(9,(.L 31 576)),(10,(.B 1 [(0,(.L 19 1644)),(3,(.L 27 5732)),(4,(.L 19 1644)),(5,(.L 413 610)),(6,(.L 413 578)),(7,(.L 147 1644)),(8,(.L 275 1644)),(9,(.L 413 578)),(11,(.L 2075 5732)),(12,(.L 1437 4706)),(13,(.L 8211 1644))])),(11,(.B 10 [(0,(.L 1043 2668)),(1,(.L 1043 2668)),(3,(.L 1051 6756)),(4,(.L 1043 2668)),(5,(.L 413 1634)),(6,(.L 413 1602)),(7,(.L 1171 2668)),(8,(.L 1299 2668)),(9,(.L 413 1602)),(12,(.L 2461 5730)),(13,(.L 9235 2668))])),(12,(.L 31 4704)),(13,(.L 31 8768))])),(1,(.L 30 961)),(2,(.L 30 961)),(3,(.L 24 4711)),(5,(.L 62 961)),(7,(.B 0 [(2,(.L 3226 4709)),(3,(.L 8217 4838)),(4,(.L 8209 750)),(5,(.L 158 609)),(6,(.L 158 577)),(8,(.L 158 833)),(9,(.L 158 577)),(10,(.L 11289 4838)),(11,(.L 10265 4838)),(12,(.L 158 4705)),(13,(.L 158 8769))])),(8,(.B 7 [(0,(.L 286 705)),(2,(.L 3354 4837)),(3,(.L 8345 4966)),(4,(.L 8337 878)),(5,(.L 286 737)),(6,(.L 286 705)),(9,(.L 286 705)),(10,(.L 11417 4966)),(11,(.L 10393 4966)),(12,(.L 286 4833)),(13,(.L 286 8897))])),(9,(.B 9 [(0,(.L 94 897)),(1,(.B 6 [(2,(.L 11291 4708)),(3,(.L 88 4647)),(4,(.L 80 558)),(5,(.L 8223 608)),(7,(.L 8223 960)),(8,(.L 8223 832)),(9,(.L 8223 576)),(10,(.L 3160 4647)),(11,(.L 2136 4647)),(12,(.L 8223 4704)),(13,(.L 8272 559))])),(2,(.L 3163 4644)),(3,(.B 11 [(0,(.L 3155 556)),(1,(.L 3155 556)),(4,(.L 3155 556)),(5,(.L 8605 3682)),(6,(.L 3155 556)),(7,(.L 3283 556)),(8,(.L 3411 556)),(9,(.L 8605 3650)),(10,(.L 3155 556)),(12,(.L 8605 7778)),(13,(.L 11347 556))])),(5,(.L 95 544)),(7,(.L 95 896)),(8,(.L 95 768)),(10,(.B 1 [(0,(.L 83 1580)),(3,(.L 91 5668)),(4,(.L 83 1580)),(5,(.L 8605 610)),(6,(.L 83 1580)),(7,(.L 211 1580)),(8,(.L 339 1580)),(9,(.L 8605 578)),(11,(.L 2139 5668)),(12,(.L 9629 4706)),(13,(.L 8275 1580))])),(11,(.B 10 [(0,(.L 1107 2604)),(1,(.L 1107 2604)),(3,(.L 1115 6692)),(4,(.L 1107 2604)),(5,(.L 8605 1634)),(6,(.L 1107 2604)),(7,(.L 1235 2604)),(8,(.L 1363 2604)),(9,(.L 8605 1602)),(12,(.L 10653 5730)),(13,(.L 9299 2604))])),(12,(.L 95 4640)),(13,(.L 95 8704))])),(10,(.L 1054 961)),(11,(.L 2078 961)),(12,(.L 4126 961))])),(10,(.L 9246 961)),(11,(.L 10270 961)),(12,(.L 12318 961))])),(10,(.L 11673 4710)),(11,(.L 10649 4710)),(12,(.B 2 [(0,(.L 8597 3690)),(1,(.L 12697 582)),(4,(.L 8597 3690)),(5,(.L 12697 614)),(6,(.L 12697 582)),(7,(.L 8597 3690)),(8,(.L 8597 3690)),(9,(.L 12697 582)),(10,(.L 12697 1606)),(11,(.L 12697 2630)),(13,(.L 8597 3690))])),(13,(.L 8593 622))])

theorem ms_ok : maskOK 14 N0 Ms0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert_ok : checkTree 7 14 N0 Ms0 4 9 [] cert = true := by decide +kernel

end PEqualNP.Outside.L_lib_30891

theorem PEqualNP.Outside.L_lib_30891 :
  let N : List (List ℕ) := [[1, 7], [2, 10], [3, 12], [4, 5], [6, 13], [4, 9], [0, 1], [1, 8], [1, 2], [4, 6], [2, 11], [2, 3], [3, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30891.tree_sound hM PEqualNP.Outside.L_lib_30891.ms_ok 7 PEqualNP.Outside.L_lib_30891.cert [] (by intro a b h; simp at h) PEqualNP.Outside.L_lib_30891.cert_ok

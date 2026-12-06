import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29350

def ok (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

def dj (n A B : ℕ) : Bool := (List.range n).all (fun u => !(A.testBit u && B.testBit u))

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem consE {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (hw : w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
  intro a b h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact hw
  · exact hE a b h

theorem walk (M N : List (List ℕ)) (n : ℕ) (E : List (ℕ × ℕ)) (A s0 : ℕ)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a [])
    (hok : ok n N E A = true) (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  have step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
    intro u hu hA
    have h1 := hok
    simp only [ok, List.all_eq_true, List.mem_range] at h1
    have h2 := h1 u hu
    simp only [hA, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at h2
    obtain ⟨w, hw, hAw, hm⟩ := h2
    exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩
  classical
  let f : ℕ → ℕ := fun u => if h : u < n ∧ A.testBit u = true then Classical.choose (step u h.1 h.2) else 0
  have hf : ∀ u, u < n → A.testBit u = true → f u < n ∧ A.testBit (f u) = true ∧ f u ∈ M.getD u [] := by
    intro u hu hA
    have h3 := Classical.choose_spec (step u hu hA)
    simp only [f, dif_pos (And.intro hu hA)]
    exact h3
  have inv : ∀ i, f^[i] s0 < n ∧ A.testBit (f^[i] s0) = true := by
    intro i
    induction i with
    | zero => exact ⟨hs0, hs⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hf _ ih.1 ih.2).1, (hf _ ih.1 ih.2).2.1⟩
  refine ⟨fun i => f^[i] s0, rfl, inv, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact (hf _ (inv i).1 (inv i).2).2.2

theorem fin {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : (ok n N E A && ok n N E B && dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n)) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨⟨⟨hA, hB⟩, hd⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M N n E A s0 hN hE hA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M N n E B t0 hN hE hB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  simp only [dj, List.all_eq_true, List.mem_range] at hd
  have h5 := hd (p i) (hpA i).1
  have h6 := (hpA i).2
  have h7 := (hqB j).2
  rw [hij] at h5 h6
  simp [h6, h7] at h5

end PEqualNP.Outside.L_lib_29350

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29350 : (let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [15, 16], [17, 18], [6, 19], [7, 8], [0, 8], [0, 20], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5, 16], [4, 5], [5, 6, 18], [5, 6], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 21 → ∀ w ∈ ([[9, 10], [11, 12], [13, 14], [15, 16], [17, 18], [6, 19], [7, 8], [0, 8], [0, 20], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5, 16], [4, 5], [5, 6, 18], [5, 6], [6, 7], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([0, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([0, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
  interval_cases w
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 142677 1921706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([6, 19] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 19] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1084715 663764 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987570 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 101386 1991637 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987571 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 101386 1991637 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 140341 1952714 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 140340 1952715 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987058 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 101386 1991637 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 101386 1991637 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991637 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109578 1983445 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 117770 1975253 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 101386 1991637 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 271412 1805003 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 173109 1919434 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 173109 1919434 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 173109 1919434 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 52780 2044370 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 75308 2021842 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1316178 567981 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987506 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 101386 1995733 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987251 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987506 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 171058 1909453 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 173108 1903563 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1986994 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987506 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987506 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 103434 1993397 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987506 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 117773 1979314 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987506 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 269362 1778381 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 173109 1903562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 173109 1903562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 173109 1903562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 175165 1840066 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 175165 1840066 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 175165 1840066 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 175165 1840066 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1326418 574125 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1332562 567981 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1219922 598701 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1252690 565933 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 273460 1708739 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1025 2096126 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 36009 2061142 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 132433 1878702 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1185 2095966 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1345 2095806 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1153 2095998 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1281 2095870 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1537 2095614 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 36009 2061142 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 38057 2059094 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44201 2052950 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 50857 2042198 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 36009 2061142 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 66721 2018138 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 173225 1919830 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 402769 1624750 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([9, 10] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44716 2052435 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109709 1987442 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 101386 1991509 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110220 1986931 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991509 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 117900 1979251 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 271541 1805130 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987538 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 101386 1991509 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 142517 1937738 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([6, 7] : List ℕ) (M.getD 19 []) (by have h3 := (hM 19 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 19 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 206036 1869867 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1872426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 69067 700980 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1872426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1117642 668213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1572831 524320 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 206037 1870122 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 206165 1870378 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([0, 1] : List ℕ) (M.getD 20 []) (by have h3 := (hM 20 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 20 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 1056130 664181 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([0, 20] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 20] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 7554 2089597 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175964 1904803 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 40362 2056789 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175964 1904803 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 7586 2089565 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 241500 1839267 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1572479 524672 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175964 1904803 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 7554 2089597 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 7554 2089597 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1568383 528768 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 48554 2048597 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 56746 2040405 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 40354 2056797 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1506943 590208 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175964 1904803 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 438100 1577091 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1572479 524672 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 1191252 561323 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 5251 2091900 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 44715 2052436 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 206165 1869866 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1872426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 216405 1880618 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1888810 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1540063 557088 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1507295 589856 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1441759 655392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1310687 786464 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1871914 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987027 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991637 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 117772 1979347 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 271541 1805130 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 52908 2044243 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44716 2052435 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 75436 2021715 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44716 2052435 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44716 2052435 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44716 2052435 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44716 2052435 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44716 2052435 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109709 1987442 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 101898 1990997 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110220 1986930 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 105994 1990997 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 117900 1979251 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 271541 1805130 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987538 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 101898 1990997 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 143029 1937738 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([6, 7] : List ℕ) (M.getD 19 []) (by have h3 := (hM 19 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 19 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 206036 1870379 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1872426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 69067 700980 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1872426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1117642 668213 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1572831 524320 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 206549 1870122 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 206165 1870378 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([0, 1] : List ℕ) (M.getD 20 []) (by have h3 := (hM 20 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 20 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 523903 1573248 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29350.fin hN hE 1056130 664181 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([0, 20] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 20] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 7554 2089597 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175452 1905315 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 40362 2056789 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175452 1905315 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 7586 2089565 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 240988 1839779 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1572479 524672 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 8066 2089085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 7554 2089597 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 7554 2089597 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1568383 528768 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 48554 2048597 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 57258 2039893 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 40354 2056797 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1506943 590208 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175452 1905315 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 437588 1577603 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1572479 524672 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 1191252 561835 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 5251 2091900 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 44715 2052436 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29350.fin hN hE 7299 2089852 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 206677 1869866 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1872426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 216405 1880618 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1888810 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1540063 557088 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1507295 589856 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1441759 655392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 1310687 786464 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
                exact PEqualNP.Outside.L_lib_29350.fin hN hE 208213 1872426 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987026 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 105994 1991125 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 117772 1979347 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987539 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 271541 1805130 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 173237 1919818 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7682 2089469 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 52396 2044755 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 74924 2022227 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44204 2052947 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1193302 559273 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1224030 524449 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1224030 524417 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1193302 559273 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1191254 561321 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 52910 2040145 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 77486 2015569 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44718 2048337 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1180993 797364 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1084714 668373 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1085226 663764 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 39978 2057173 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 44074 2053077 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 52266 2044885 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 101418 1995733 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 166954 1930197 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 298026 1712853 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1084714 663764 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 142677 1921706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 19461 2077690 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 20295 733368 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 19972 2077178 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1215834 545445 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 19781 2077370 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 19589 2077562 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 19717 2077434 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 19973 2077178 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 19972 2077178 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 19972 2077178 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 22020 2075130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 28164 2068986 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1248602 574117 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1215834 610981 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 150853 1913530 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 281925 1782458 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1215850 553605 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1068358 733368 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 173397 1903274 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([5, 6] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304149 1641386 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 306198 725224 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304148 1772203 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 298779 590048 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304148 1772203 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304277 1772394 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304405 1641194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304917 1771754 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304148 1641131 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 306196 1774251 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 308244 1772203 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304148 1772203 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 312340 1772203 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 304148 1772203 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 336916 1739435 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 435220 1641131 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1084778 995989 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1347355 721120 (by decide +kernel)
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 173397 1903274 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([6, 7] : List ℕ) (M.getD 19 []) (by have h3 := (hM 19 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 19 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 173268 1903403 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 173780 1902890 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 171219 598572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 171218 1909293 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 74765 2022386 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 76812 2019826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 72906 2024245 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 72842 2024277 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 136418 1649421 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 75276 2021874 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 80906 2016213 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 89098 2008021 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991637 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 236746 1843765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 335050 1712693 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 171250 1647117 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 171250 1647117 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7362 2089789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7298 2089853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 171347 598572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 171730 598060 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 179410 1917485 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 187602 1909293 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 171218 1909549 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 203986 1876525 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 171218 1909293 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 433362 1647149 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([6, 19] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 19] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 175156 1839811 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36010 2061141 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1084714 733909 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44589 2052562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 39978 2057173 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44074 2053077 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 52266 2044885 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 101418 1995733 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 166954 1930197 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 306228 1577603 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1215530 799573 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1219794 598573 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175316 1905195 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 19461 2077690 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 20295 733240 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 19972 2077178 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1215834 549541 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 20164 2076986 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 20100 2077050 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 19909 2077242 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 19973 2077178 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 19972 2077178 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 19972 2077178 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 22020 2075130 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 28164 2068986 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1248602 582309 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1215834 606885 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 151236 1913146 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 281796 1782331 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1215850 553605 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1068358 733240 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1572831 524320 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 173780 1902890 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 173268 1903402 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([6, 19] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 19] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([0, 1] : List ℕ) (M.getD 20 []) (by have h3 := (hM 20 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 20 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 1092972 529027 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 5123 2092028 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 35883 2061268 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7171 2089980 (by decide +kernel)
          · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987570 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991637 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987571 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987571 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 144437 1952586 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1987443 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 144437 1919946 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 110093 1987058 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987571 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987571 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991637 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987571 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 117772 1979379 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987571 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 275509 1805130 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177205 1903434 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177205 1903434 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177205 1903434 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7298 2089853 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 52269 2044882 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 76845 2020306 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44077 2053074 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109581 1987058 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991637 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987058 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987058 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 144436 1952459 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109708 1986930 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 144564 1952587 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987058 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987058 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987058 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991637 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987058 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 117772 1978866 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 109580 1987058 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 308276 1772235 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177204 1903307 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177204 1903307 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177204 1903307 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7298 2089853 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44076 2053075 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 52780 2044370 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 75308 2021842 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1318226 565933 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 74765 2022386 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 76812 2019826 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 144436 1903307 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 72842 2024277 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 144436 1903563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 75276 2021874 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 72714 2024405 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 80906 2016213 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 89098 2008021 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 105482 1991637 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 275508 1772235 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177204 1903307 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177204 1903307 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 177204 1903307 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7298 2089853 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1840067 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1326418 574125 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1334610 565933 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1219922 598701 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1252690 565933 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 273460 1708739 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 175164 1839811 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 36010 2061141 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1117482 701141 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([9, 10] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([4, 5] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110093 1987058 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 113674 1983445 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987059 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987059 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 144948 1951947 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110220 1986931 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 145076 1952075 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987059 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987059 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987059 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 113674 1983445 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987059 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 126476 1970675 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 110092 1987059 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 276020 1804491 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 177716 1902795 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 177716 1902795 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 177716 1902795 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7298 2089853 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29350.ex ([0, 1] : List ℕ) (M.getD 20 []) (by have h3 := (hM 20 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 20 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 1193812 575659 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 1191252 529027 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 5635 2091516 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060756 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
              exact PEqualNP.Outside.L_lib_29350.fin hN hE 7683 2089468 (by decide +kernel)
            · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 7170 2089981 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 52780 2044371 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 77356 2019795 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
            exact PEqualNP.Outside.L_lib_29350.fin hN hE 44588 2052563 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1224022 589993 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 1322326 557225 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 38442 2058709 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 77356 2015697 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
          exact PEqualNP.Outside.L_lib_29350.fin hN hE 36394 2060757 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 39978 2057173 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 44074 2053077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 52266 2044885 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 35882 2061269 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 101418 1995733 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 166954 1930197 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 298026 1712853 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
        exact PEqualNP.Outside.L_lib_29350.fin hN hE 1084714 664277 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 173780 1902890 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175316 1905195 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 183508 1913387 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 175316 1921579 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1540063 557088 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1507295 589856 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1441759 655392 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 1310687 786464 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
      exact PEqualNP.Outside.L_lib_29350.fin hN hE 173780 1902890 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 173397 1907370 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 175445 1921706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 183637 1913514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 175445 1921706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 142677 1954474 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 173397 1903274 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 304469 1772202 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 173397 1903274 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 1572735 524416 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29350.consE hwM hE
    exact PEqualNP.Outside.L_lib_29350.fin hN hE 142677 1921706 (by decide +kernel)

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29463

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

end PEqualNP.Outside.L_lib_29463

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29463 : (let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 15], [10, 16], [0, 17], [1, 2, 12], [1, 2], [2, 3], [3, 4], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 18 → ∀ w ∈ ([[11, 12], [2, 13], [3, 14], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 15], [10, 16], [0, 17], [1, 2, 12], [1, 2], [2, 3], [3, 4], [9, 10], [0, 10], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 206506 51541 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 181592 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76419 181624 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198316 63827 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198316 63827 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 78507 183636 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 206504 55638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198316 63827 (by decide +kernel)
      · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 206506 55637 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 49496 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 76419 49520 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 227927 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 228439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 15] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 173738 84309 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 8618 248917 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 428 261715 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 424 261719 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 416 261727 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 384 261759 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 140714 117333 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 2476 259667 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 4524 256595 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 8616 252503 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 143018 86357 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 141738 119381 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 78499 51548 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 53596 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 70317 183634 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 140970 117077 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 17] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 17] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 9898 248149 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1708 260435 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 3756 258387 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 5804 256339 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 9896 252247 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 67244 194899 (by decide +kernel)
      · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 206506 51541 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 181592 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 132776 63830 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 132776 63830 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 132776 63830 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 78507 183636 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 206496 55638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198312 63830 (by decide +kernel)
      · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 206506 55637 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 206498 51549 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68227 57712 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 193876 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80547 181592 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 16394 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([3, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3719 188776 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 68277 185674 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 68261 185690 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 198346 51509 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3787 192820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192818 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 173514 84533 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 68293 193834 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 5829 190762 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 165322 88629 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3973 192618 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 7813 188778 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 11909 184682 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 36485 159850 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 69253 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 199301 49520 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 3723 192884 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 36235 159860 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227855 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 228367 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 36235 159860 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 227927 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 228439 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 15] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 175778 86357 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 426 261717 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 109219 16724 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 424 261719 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 416 261727 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 384 261759 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 132520 117335 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 2474 259669 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 4522 256597 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 8608 252511 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 165544 84311 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 131488 64603 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 132736 129395 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198272 55671 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 70315 183636 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 193876 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 193876 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198272 63859 (by decide +kernel)
        · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 193876 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 193884 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 16398 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([3, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3719 188776 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 68277 193866 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 68261 193866 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 206538 51509 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 11979 184628 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192818 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 173514 84533 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 68293 193834 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 5829 190762 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 173514 88629 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29463.fin hN hE 3781 192810 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3973 192618 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 3717 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 7813 188778 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 11909 184682 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 36485 159850 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 69253 192874 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
                exact PEqualNP.Outside.L_lib_29463.fin hN hE 199301 61802 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 3725 192882 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 36237 159858 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227855 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 228367 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 36237 159858 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 33264 227343 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 227927 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 228439 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 15] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 175786 86357 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 418 261725 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 109219 16724 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 424 261719 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 416 261727 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 384 261759 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 132520 117335 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 2466 259677 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 4514 256605 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 8608 252511 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 165544 84311 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
              exact PEqualNP.Outside.L_lib_29463.fin hN hE 131488 64603 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 33184 227423 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 132736 129395 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198272 63859 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 70315 191828 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 193876 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 193876 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198272 63859 (by decide +kernel)
        · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198274 59765 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198274 51573 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 70317 183634 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68227 61812 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 227927 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 228439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 15] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 175786 20821 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 8618 248917 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 46755 18772 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 424 261719 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 416 261727 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 384 261759 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 140714 117333 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 10666 251477 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 12714 248405 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 8608 252511 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 143010 86357 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 141738 119381 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 78507 51540 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 53588 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 70317 183634 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 140970 117077 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 17] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 17] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 9898 248149 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 50516 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 11946 250197 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 13994 248149 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 9896 252247 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 67200 194930 (by decide +kernel)
      · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 206498 51549 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 181592 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76419 181624 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 78507 183636 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 206504 55638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
      · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 208554 53589 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 206498 51549 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 206466 51573 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 227927 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 228439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 15] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 175786 20821 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 8578 248957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 46763 18772 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 424 261719 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 416 261727 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 384 261759 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 140706 117341 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 10666 251477 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 12714 248405 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 8576 252543 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 143010 86365 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 141730 119389 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 78499 51548 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 53596 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 70317 183634 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 140970 117077 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 17] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 17] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 9898 248149 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 50516 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 11938 250205 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 13986 248157 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 9896 252247 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 67232 194906 (by decide +kernel)
      · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 2221 259922 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 8362 249173 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 172 261971 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 168 261975 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 24618 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 16428 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 206466 16432 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 156714 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 20524 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 24616 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 222250 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 155690 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 160 261983 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 16432 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 16432 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 140458 117589 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 2220 259923 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 4268 256851 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 8360 252759 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 206498 51549 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 181592 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76419 181624 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 78507 183636 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 206504 55638 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
        · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208554 53589 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 206498 51549 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 206466 51573 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 227927 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 228439 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 15] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 2477 259666 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 8618 248917 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 428 261715 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 424 261719 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 416 261727 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 384 261759 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 142762 119381 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 2476 259667 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 4524 256595 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 8616 252503 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 68013 194130 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 139690 52309 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 78499 51548 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 53596 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 70317 183634 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 140970 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 17] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 17] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 9898 248149 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 50516 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 11938 250205 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 13986 248157 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 9896 252247 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 67232 194906 (by decide +kernel)
        · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 175274 86869 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 67757 194386 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 139434 84821 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 70317 191826 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)
  · exact (hwne rfl).elim
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 2221 259922 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 8362 249173 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 172 261971 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 168 261975 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 24618 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 16428 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76483 16432 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 156714 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 20524 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 24616 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 261935 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 222250 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208 155690 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 160 261983 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 16432 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 16432 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 192 261951 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 140458 117589 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 2220 259923 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 4268 256851 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 8360 252759 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 206498 51549 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76451 181592 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76419 181624 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 78507 183636 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 76459 185684 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 206504 55638 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 80559 181584 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 198304 63834 (by decide +kernel)
        · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208554 53589 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 208546 53597 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 76419 53628 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 227927 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33192 228439 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 245679 16464 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([9, 15] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 2477 259666 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 8618 248917 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 428 261715 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 424 261719 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 416 261727 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 384 261759 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 140714 117333 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 2476 259667 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 4524 256595 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 8616 252503 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 245423 16720 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 143018 86357 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
            exact PEqualNP.Outside.L_lib_29463.fin hN hE 139690 52309 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 33152 227455 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 140970 51540 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 140970 53588 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68267 61780 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 70317 183634 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68259 57688 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 185682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 212655 49488 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 143018 119125 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([0, 17] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 17] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 9898 248149 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1708 260435 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 1704 260439 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 3756 258387 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 5804 256339 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 9896 252247 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 211631 50512 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
          exact PEqualNP.Outside.L_lib_29463.fin hN hE 67232 194906 (by decide +kernel)
        · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 175274 86869 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29463.ex ([10, 16] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 2733 259410 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 8874 249173 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 684 261459 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 680 261463 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 67757 17232 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 680 261463 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 67757 17232 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 680 261463 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 67757 17232 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 2732 259411 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 4780 257363 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 8872 253271 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 67757 50000 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 67757 50000 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
        exact PEqualNP.Outside.L_lib_29463.fin hN hE 141994 54613 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
      exact PEqualNP.Outside.L_lib_29463.fin hN hE 139434 84821 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29463.consE hwM hE
    exact PEqualNP.Outside.L_lib_29463.fin hN hE 68269 193874 (by decide +kernel)

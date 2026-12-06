import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29390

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

end PEqualNP.Outside.L_lib_29390

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29390 : (let N : List (List ℕ) := [[11, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 13], [9, 14], [10, 15], [0, 16], [1, 2, 12], [1, 2], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 17 → ∀ w ∈ ([[11, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 13], [9, 14], [10, 15], [0, 16], [1, 2, 12], [1, 2], [8, 9], [9, 10], [0, 10], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 43690 87381 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41644 85331 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41656 85315 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 50008 67587 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41896 84995 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 43690 87381 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 45738 85333 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 58024 68611 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 1] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 47787 83284 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 16810 100437 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65529 65542 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 124 130947 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 26026 100949 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 27050 103509 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 2140 127395 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 4188 125347 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 16810 109141 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100693 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 426 130645 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 444 130627 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 1450 129621 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 8616 120918 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 11946 102741 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 11946 102741 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 11946 102485 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 19882 102485 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 47791 83280 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23903 107168 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 47807 83264 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23935 107136 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 47871 83200 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 32255 98816 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 64511 66560 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 45739 85332 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 43691 87380 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24063 107008 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 48127 82944 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 32767 98304 (by decide +kernel)
          · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 121173 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24924 100355 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 121173 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 25020 100355 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 25020 100355 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 121173 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 121173 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24924 100355 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 9948 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 18364 104451 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 19900 102403 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 21948 100355 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26044 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 104451 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 50620 71683 (by decide +kernel)
    · exact (hwK (by decide)).elim
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    exact PEqualNP.Outside.L_lib_29390.fin hN hE 47789 83282 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2061 129010 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 10 131061 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 12 131059 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2141 128930 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 74 130997 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 72 130999 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 130967 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43597 87474 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 18765 112306 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 101973 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 110243 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 110243 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16716 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 101973 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 27050 104021 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 29098 101973 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 51549 79522 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 36429 94642 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2140 128931 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4188 126371 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43597 87474 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 330 130741 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 328 130743 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 426 130645 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 328 130743 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 424 130647 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 51805 71074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8618 117845 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 35165 79522 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19549 70050 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 34909 71586 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 100437 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 104535 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17832 104535 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17740 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 104535 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 10154 100437 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 104535 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19882 102485 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 21930 100437 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 104535 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26280 104535 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 58792 71766 (by decide +kernel)
        · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 43661 87410 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2141 128930 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19725 65650 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19725 65634 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43613 87458 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43917 87154 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2140 128931 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4188 126371 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43613 87458 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43917 87154 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 34909 87458 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19853 69746 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 43533 87410 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 18781 112290 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 11917 82290 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35853 82274 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 44557 82418 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 18780 111267 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 20828 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35853 90530 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 51549 79522 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 11789 86386 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2058 129013 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 4106 126453 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 43533 87410 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19469 65906 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19469 65970 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19469 74146 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 51725 71026 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19469 74146 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35165 95906 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19469 70002 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 34829 87410 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2077 128994 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 69633 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21849 67590 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21849 67590 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 102401 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 69633 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43677 87394 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2141 128930 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 83222 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 104 83222 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 43613 87458 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 43933 87138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2140 128931 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 4188 126371 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 43613 87458 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 35613 87138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 34909 87458 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19741 69730 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43549 87394 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 18781 112290 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 101909 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106006 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106006 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24936 106006 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106006 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106006 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 27050 103957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 29098 101909 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106006 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 51549 79522 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 35869 94626 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2076 128995 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4124 126435 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43549 87458 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 426 130581 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 424 130583 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 424 130583 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 424 130583 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 51741 71010 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2474 128533 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 4522 126485 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8616 121879 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 35165 79522 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19485 69986 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 34845 71522 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 104469 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17832 104471 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17832 104471 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9962 100373 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17832 104471 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17770 100373 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 18344 104471 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19882 102421 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 21930 100373 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26024 104471 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17832 104471 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 50600 71702 (by decide +kernel)
        · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    exact PEqualNP.Outside.L_lib_29390.fin hN hE 47805 83266 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2109 128962 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 42 131029 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23933 107138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 49980 75907 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 49976 75907 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19757 111314 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19805 111266 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19773 111298 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23933 107138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 49976 75907 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23933 107138 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 21885 109186 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19837 111234 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23933 107138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 49976 75907 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23933 107138 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 57213 73858 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 121857 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23849 73942 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8366 120145 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8414 120097 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 122177 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 47785 83286 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 122177 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 120321 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 121857 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 121857 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 83286 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 121857 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 121857 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8382 121857 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19757 73938 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19757 73938 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 57213 73858 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 56189 74882 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 55165 75906 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 53117 77954 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 39805 91266 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 810 130261 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8874 118101 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8874 118101 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23421 107650 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19773 78466 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 57213 73858 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 43581 87426 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 18781 112290 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 11821 82386 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16744 110211 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16764 109187 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16744 110211 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 11821 82386 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16744 110211 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 18796 112259 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 20844 110211 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35885 90498 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 51549 79522 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35901 94594 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2108 128963 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 4156 126403 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 43581 87426 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19517 65922 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19501 74114 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 51773 71042 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19501 74114 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35165 79490 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19517 70018 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 34877 87426 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2141 128930 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 21849 67590 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 21849 67590 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 124 130947 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43613 87458 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 18781 112290 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 101973 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16744 110211 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 27050 104021 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 29098 101973 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 51549 79522 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 36445 94626 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2140 128931 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4188 126371 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 43613 87458 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 426 130645 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 426 130645 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 51805 71074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8618 117845 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 35165 79522 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19549 70050 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 34909 87458 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 100437 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 1960 65622 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 1960 65622 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17768 109187 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 1960 65622 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 1960 65622 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 1960 65622 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19882 102485 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 21930 100437 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 26026 100437 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 100437 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 58792 71766 (by decide +kernel)
        · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    exact PEqualNP.Outside.L_lib_29390.fin hN hE 47869 83202 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 18877 103938 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 10429 120322 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8362 117589 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8380 117251 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 118101 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8380 117251 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 121175 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8424 117507 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 121175 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9386 117589 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 10428 119299 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 12476 117251 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25770 101205 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 45277 69122 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 1] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 47787 83284 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 2109 128706 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 42 131029 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 16682 108757 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 17962 108757 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 1066 130005 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 2108 127683 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 4156 125635 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 13] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 2237 128514 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 170 130901 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 188 130883 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 188 130883 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 188 130883 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 188 130883 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 220 130851 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 25898 101077 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 1194 129877 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 2236 127491 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 4284 125443 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 17578 101205 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 9770 100565 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 25898 101077 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 17962 108757 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 34861 75394 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 2061 128754 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 10 131061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 12 131059 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16842 108597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16778 112693 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16778 112693 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 9738 104501 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 1034 130037 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 2060 127731 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 4108 125683 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 25994 100917 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 25994 100917 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 34829 75458 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 2141 128674 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 65622 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 23993 65606 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 124 130947 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26026 100949 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 101973 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 2140 127651 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 4188 125603 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 16810 108629 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 426 130645 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 444 130627 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 1450 129621 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 127651 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 125603 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 8616 120919 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100693 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100693 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100437 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 16810 108629 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 47791 83280 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57183 73888 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 47807 83264 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57215 73856 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 47871 83200 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 16730 108192 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 64511 66560 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 45739 85332 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 43691 87380 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57343 73728 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 48127 82944 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31231 99840 (by decide +kernel)
          · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26044 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26040 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26072 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26044 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 28092 102915 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30140 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17752 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 42664 84311 (by decide +kernel)
      · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 16828 100867 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24924 100867 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 16828 100867 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25020 100867 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25052 100867 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25020 100867 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25020 100867 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 18876 102915 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 20924 100867 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24924 100867 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 51645 71170 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26044 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26044 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26076 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26044 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 11946 119125 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 13994 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26044 100867 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 42666 84309 (by decide +kernel)
      · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    exact PEqualNP.Outside.L_lib_29390.fin hN hE 64509 66562 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    exact PEqualNP.Outside.L_lib_29390.fin hN hE 63485 67586 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    exact PEqualNP.Outside.L_lib_29390.fin hN hE 61437 69634 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 13] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2237 128834 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 170 130901 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 188 130883 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 168 67414 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 188 130883 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 168 67414 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 220 130819 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 35517 95490 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 18781 112290 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 3245 90450 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16728 110243 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16732 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16808 110083 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16744 110211 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16828 109059 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16728 110243 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 18860 112131 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 20908 110083 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 3757 90450 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 51549 79522 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 36029 94530 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2236 128835 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 4284 126467 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19629 74066 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 444 130563 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 51901 79106 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 51885 75010 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35165 79362 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19645 78146 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 35005 79362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 18877 112130 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2109 128962 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 42 131029 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 40 65750 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16682 100565 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3629 90450 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 35885 90450 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2108 128963 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 4156 125379 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24874 100565 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 16426 100565 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 36397 90450 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 2061 129010 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 10 131061 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 12 131059 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 16842 100405 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 16778 104501 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 16778 104501 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 35341 90450 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 35853 90450 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 2058 129013 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 4108 125427 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24970 100405 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 16394 104693 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 36365 90450 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 1] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
              interval_cases w
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 47787 83284 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 2141 128674 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 65622 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 21945 67654 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30 131041 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 26 131045 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 106 130965 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 124 130947 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 26026 100949 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 16810 110165 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 2140 127395 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 4188 125347 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 109141 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 426 130645 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 444 130627 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 1450 129621 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 8616 120919 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100693 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100693 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100437 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 16810 100437 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 47791 83280 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 65503 65568 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 47807 83264 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 65407 65664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 47871 83200 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16858 99872 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 64511 66560 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 45739 85332 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43691 87380 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16858 108064 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 48127 82944 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 31231 99840 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 17884 109091 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 17880 109091 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 17880 109091 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 17880 109091 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 19932 111139 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 21980 109091 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 121175 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 17880 109091 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 42664 84311 (by decide +kernel)
            · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16828 109059 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16728 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16828 109059 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16808 110082 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16744 110210 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16828 109059 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 16728 109219 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 18780 111267 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 20828 109219 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2109 128962 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 42 131029 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 40 65750 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 60 131011 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24872 65750 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3629 90450 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3117 90370 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 2108 128963 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 4156 125379 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24872 65750 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24872 65750 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 34861 75474 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 2061 129010 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 10 131061 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 12 131059 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24904 65590 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 25034 100405 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24840 65750 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 5645 92610 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 36365 90562 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 2058 129013 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 4106 125429 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24840 65750 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24840 65750 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 36877 77506 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 2141 128930 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 100439 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 92 130979 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 124 130947 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 100949 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 106070 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 2140 128931 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 4188 125347 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 1] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
              interval_cases w
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43691 83284 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 2077 128994 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 100375 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 28 131043 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 24938 100501 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45753 85318 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23977 107094 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83206 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19885 107090 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83206 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19885 107074 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83206 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 75843 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76867 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8286 121761 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83206 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8286 121761 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83206 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8286 121761 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83206 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 938 130133 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 83206 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 76374 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 104961 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 105473 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2333 128738 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 286 130785 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 284 130787 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 284 130787 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 284 130787 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 412 130659 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 62121 68950 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2332 128739 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4380 126691 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35245 91730 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30377 67926 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 100869 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 101382 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2333 128738 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 282 130789 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 284 130787 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 280 130791 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 280 130791 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 376 130695 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 344 130727 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 408 130663 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 62121 68950 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 7449 123622 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 58024 68950 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3501 127570 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3357 127714 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3357 127714 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3357 127714 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76867 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8300 119697 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 118614 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 73814 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8296 121750 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8296 121750 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 121686 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                            interval_cases w
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 794 130277 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · exact (hwne rfl).elim
                            · exact (hwK (by decide)).elim
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 120145 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · exact (hwK (by decide)).elim
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 21933 76354 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 7677 123394 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 7449 123622 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 58026 68949 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3501 127570 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3357 127714 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3357 127714 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3357 127714 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 75843 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8284 121761 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8362 122689 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8286 119713 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8296 121750 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8296 121750 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 121686 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                            interval_cases w
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 794 130277 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · exact (hwne rfl).elim
                            · exact (hwK (by decide)).elim
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 120129 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · exact (hwK (by decide)).elim
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 76354 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 7677 123394 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 105985 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 62121 68950 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 62121 68950 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2330 128741 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 4378 126693 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 83286 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23993 107078 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83222 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 19885 107090 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83222 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 19885 107090 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83222 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76887 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76887 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8366 121681 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83222 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 37805 92242 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83222 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8426 117525 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83222 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 794 130277 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 83222 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21933 76354 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 109142 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83222 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 109142 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83222 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 109142 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83222 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76887 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76887 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8366 121681 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83222 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8378 121665 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83222 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8426 117525 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83222 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 794 130277 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 83222 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 76354 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8618 120321 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 83286 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 35245 91730 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100693 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17692 109283 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 109141 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17692 109283 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 109141 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9834 100757 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 109141 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 109141 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26282 100693 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 11946 102741 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 13994 100693 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26282 100693 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 109141 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 59048 67926 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 46009 84998 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 37801 84998 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 104961 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 105473 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2333 128738 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 282 130789 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 284 130787 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 280 130791 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 280 130791 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 376 130695 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 344 130727 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 408 130663 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 62121 68950 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2330 128741 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4378 126693 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8472 122087 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 37293 77378 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30377 67926 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 24938 101013 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 24936 106134 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 2076 128995 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 4124 125411 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45753 85318 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23977 107094 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83206 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19885 107090 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83206 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19885 107074 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83206 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 75843 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76867 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8222 121825 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83206 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8222 121825 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83206 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8286 121761 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83206 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 874 130197 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 83206 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 76374 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 104961 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 105473 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 350 130721 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 444 130627 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 62121 68950 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 35245 91730 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30377 67926 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 100869 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 25000 101382 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 346 130725 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 344 130727 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 344 130727 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 376 130695 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 344 130727 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 440 130631 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 7513 123558 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 66902 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3437 127634 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 66902 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3517 127554 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 66902 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76867 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8364 119633 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 118614 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50094 78929 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 121686 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50092 76882 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 121686 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                            interval_cases w
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 858 130213 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · exact (hwne rfl).elim
                            · exact (hwK (by decide)).elim
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 66902 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · exact (hwK (by decide)).elim
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 21933 76354 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 7677 123394 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 7513 123558 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 66902 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3437 127634 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 66902 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 3517 127554 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 66902 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 75843 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8284 121761 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8362 122689 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8286 119713 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 121686 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8298 121729 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 121686 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                            interval_cases w
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 858 130213 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · exact (hwne rfl).elim
                            · exact (hwK (by decide)).elim
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 66902 (by decide +kernel)
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                            · exact (hwK (by decide)).elim
                            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                              exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 76354 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 7677 123394 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 105985 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 62121 68950 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 105185 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 2394 128677 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 4442 126629 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 83286 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23993 107078 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 19885 107090 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 19885 107090 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76887 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76887 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8366 121681 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 35757 90194 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 35757 90194 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 858 130213 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 83286 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21933 76354 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 109142 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 109142 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 109142 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76887 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 22013 109058 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 19965 111106 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76887 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 24061 107010 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8366 121681 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8378 121665 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8426 121601 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 56317 74754 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 55293 75778 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 53245 77826 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 40957 90114 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 858 130213 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 83286 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 23549 107522 (by decide +kernel)
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29390.fin hN hE 21929 76354 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29390.fin hN hE 57341 73730 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8618 120321 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 83286 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8478 122081 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 35245 91730 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 100693 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 109219 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 65878 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17756 109219 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 65878 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17768 109207 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 65878 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17834 109141 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 65878 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 11946 102741 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 13994 100693 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9896 65878 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26280 65878 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 59048 67926 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 46009 84998 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 37801 84998 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 104961 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 105473 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 45737 85334 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 346 130725 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 344 130727 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 344 130727 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 376 130695 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 344 130727 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 440 130631 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 62121 68950 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 2394 128677 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 4442 126629 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 8472 122087 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 37213 77442 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29390.fin hN hE 30377 67926 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29390.fin hN hE 24862 104673 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24856 104679 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 362 130709 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 444 130627 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 51741 75074 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 8554 117909 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 35245 75346 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 19485 74050 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 24938 100501 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 24938 100501 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43691 83280 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 65503 65568 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43707 83264 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 65407 65664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 47871 83200 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 25050 99872 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 64511 66560 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 45739 85332 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43691 87380 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 19933 107042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 21931 109140 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 21931 109140 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 21931 109140 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 75861 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24063 107008 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 21931 109140 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 19883 111188 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24063 107008 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 50088 76885 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 24063 107008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 8362 117589 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 37803 93268 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 37803 93268 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 35755 91220 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 8360 83286 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 56319 74752 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 10410 119637 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 12458 117589 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 40959 90112 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 8872 83286 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 23551 107520 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29390.fin hN hE 19883 74324 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29390.fin hN hE 57343 73728 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 48127 82944 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 31231 99840 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 14] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 2397 128674 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 426 130645 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 380 130691 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 348 130723 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 444 130627 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 51821 75010 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 2396 128675 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 4444 126627 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 8618 117845 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 35245 91730 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 19565 73986 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 100437 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 25002 100437 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 51645 79362 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 109059 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 109059 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17768 109187 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17752 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 11946 119125 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 13994 117077 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 17752 109219 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 42664 84309 (by decide +kernel)
        · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    exact PEqualNP.Outside.L_lib_29390.fin hN hE 48125 82946 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([10, 15] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([10, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 8874 118101 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      exact PEqualNP.Outside.L_lib_29390.fin hN hE 31741 99330 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 16] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8362 118101 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 9386 117589 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 25770 101205 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 42154 84821 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 32765 98306 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 41646 89425 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 41644 89409 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 41644 89345 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 41644 89425 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 9914 102401 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16810 110593 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 11949 119122 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 11965 119106 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 11965 119106 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 82262 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30717 100354 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 28669 102402 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 24573 106498 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 16381 114690 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 32765 98306 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 9898 117077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9916 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17852 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9916 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 17884 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9916 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 10172 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9916 104451 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 19900 102403 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 21948 100355 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 9916 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        exact PEqualNP.Outside.L_lib_29390.fin hN hE 26300 104451 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([8, 9] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 8362 118101 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 42152 66390 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 14589 116482 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 58536 66390 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          exact PEqualNP.Outside.L_lib_29390.fin hN hE 42152 66390 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([9, 10] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 42664 84311 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 31229 99842 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([0, 10] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 32765 98306 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29390.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43692 87377 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43708 87361 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43694 87377 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 16041 115030 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 43694 87377 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 47785 83286 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
                exact PEqualNP.Outside.L_lib_29390.fin hN hE 58808 69633 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 11949 119122 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 11965 119106 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 11965 119106 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 41640 83286 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 30717 100354 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 28669 102402 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 24573 106498 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 16381 114690 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
              exact PEqualNP.Outside.L_lib_29390.fin hN hE 32765 98306 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
            exact PEqualNP.Outside.L_lib_29390.fin hN hE 42664 84309 (by decide +kernel)
      · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29390.consE hwM hE
    exact PEqualNP.Outside.L_lib_29390.fin hN hE 65533 65538 (by decide +kernel)

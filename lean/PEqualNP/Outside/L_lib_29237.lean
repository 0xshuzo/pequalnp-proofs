import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29237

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

end PEqualNP.Outside.L_lib_29237

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29237 : (let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 5], [5, 6], [6, 15], [7, 8], [0, 8], [0, 16], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [6, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 17 → ∀ w ∈ ([[9, 10], [11, 12], [13, 14], [4, 5], [5, 6], [6, 15], [7, 8], [0, 8], [0, 16], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [6, 7], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([0, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([0, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
  interval_cases w
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 36010 90965 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 44587 20692 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 44074 86997 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 11787 20724 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2058 129013 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([0, 1] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 44715 86356 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 3627 20692 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([0, 16] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28167 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28230 102840 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28294 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 27398 99513 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116209 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 29446 101561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 27398 103609 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 18958 107985 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 32262 98776 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 60934 70104 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 125446 1273 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116209 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 127494 3321 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 125446 5369 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 18958 107985 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28199 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28262 102808 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28582 69656 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 32294 98776 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 60966 70104 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 126631 24 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 4202 126869 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 122863 8208 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 114671 16400 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28167 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 27462 99513 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116209 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 29510 101561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 27462 103609 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 18958 107985 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28294 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28550 102488 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 32262 98776 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 60934 70104 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 126599 120 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 130991 80 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 44687 16496 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 35754 87125 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 38314 84565 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 122799 8272 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 114607 16464 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 98223 32848 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 36523 20820 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28167 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28230 102840 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28294 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 125702 1273 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116209 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 127750 3321 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 125702 5369 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 18958 107985 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 32262 98776 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 60934 70104 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 126599 376 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28167 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28198 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 92998 33977 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116209 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 95046 36025 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 92998 38073 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 18958 107985 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10254 116689 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28294 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28551 102488 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 32262 98776 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28166 102872 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 60934 70104 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 126599 120 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 130991 80 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 44687 16496 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 35754 87125 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 38314 84565 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 122799 8272 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 114607 16464 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 98223 32848 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 36266 86613 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 130735 336 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 44687 16752 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 130735 336 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 44591 16848 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 36011 21332 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 35499 21844 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 38571 18772 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 36523 20820 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 122543 8528 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 114351 16720 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 97967 33104 (by decide +kernel)
            · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 131023 48 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([0, 16] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([0, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28327 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28230 102840 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 27398 99513 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10894 116081 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116177 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 29446 101561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 27398 103609 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 19118 107857 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 32422 98648 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 61094 69976 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 125446 1209 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10894 116081 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116177 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 127494 3257 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 125446 5305 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 19118 107857 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28327 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28262 102808 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28582 69656 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 32422 98648 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 61094 69976 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 126503 24 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 4202 126741 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 122863 8208 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 114671 16400 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 2154 128917 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28327 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 27462 99513 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10894 116081 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116177 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 29510 101561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 27462 103609 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 19118 107857 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28582 102488 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 32422 98648 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 61094 69976 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 126471 120 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 130991 80 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 44559 16496 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 4522 126549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 122799 8272 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 114607 16464 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 98223 32848 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 36523 20820 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28327 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28230 102840 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 125702 1209 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10894 116081 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116177 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 127750 3257 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 125702 5305 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 19118 107857 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 32422 98648 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 61094 69976 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 126471 440 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28327 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 92998 33977 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10894 116081 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10766 116177 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 95046 36025 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 92998 38073 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 19118 107857 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29237.fin hN hE 10414 116561 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28583 102488 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 32422 98648 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 28326 102744 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 61094 69976 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29237.fin hN hE 126471 440 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 130991 80 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 44559 16496 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 4522 126549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 122799 8272 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 114607 16464 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 98223 32848 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
                exact PEqualNP.Outside.L_lib_29237.fin hN hE 2474 128597 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 130735 336 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 44559 16752 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 130735 336 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 44591 16848 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 36011 21332 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 35499 21844 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 38571 18772 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 36523 20820 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 122543 8528 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 114351 16720 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
              exact PEqualNP.Outside.L_lib_29237.fin hN hE 97967 33104 (by decide +kernel)
            · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 68906 21205 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 2602 128469 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 3114 127957 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 6186 124885 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 122831 8240 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 114639 16432 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
            exact PEqualNP.Outside.L_lib_29237.fin hN hE 69162 20692 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 65199 65872 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 11791 115184 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 65199 65872 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 11791 115152 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 65199 65872 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 44203 86868 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 43691 87380 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 38571 84308 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 36523 86356 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 57007 74064 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 48815 82256 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 11791 115152 (by decide +kernel)
        · exact (hwne rfl).elim
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 12107 53428 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 11915 53300 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 77578 20724 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2570 128501 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 3082 127989 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2058 129013 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 6154 124917 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 10250 120821 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 19466 111605 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 11819 20692 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 44683 20532 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 131023 48 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 44875 20660 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 12075 20692 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 2602 128469 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 3114 127957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 6186 124885 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 122831 8240 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 114639 16432 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 77355 20692 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 77578 20724 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 44074 86997 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 11819 20692 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 44683 20532 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 131023 48 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 44875 20660 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 12075 20692 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 2602 128469 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 3114 127957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 2090 128981 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 6186 124885 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 122831 8240 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 114639 16432 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 77355 20692 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 98255 32816 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 44074 86997 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 110378 20692 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 43562 87509 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 44074 86997 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 44074 86997 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 48170 82901 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 44074 86997 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 52266 78805 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 110122 20692 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 36010 90965 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2571 62676 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2058 129013 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 11790 49392 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2763 62516 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2699 62516 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2827 29940 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2570 128501 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 3082 127989 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2058 129013 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 6154 124917 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 10250 120821 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 18442 112629 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 35467 29748 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 35659 29876 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 67594 63445 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 36010 90965 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 11791 16592 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2058 129013 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 11919 49200 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2250 128821 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2250 128821 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 12047 16592 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2570 128469 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 3082 127957 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 2058 129013 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 6154 124885 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 10250 120789 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 19466 107477 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29237.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 36042 90933 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 101706 25269 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
          exact PEqualNP.Outside.L_lib_29237.fin hN hE 98095 32976 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
        exact PEqualNP.Outside.L_lib_29237.fin hN hE 77327 16592 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
      exact PEqualNP.Outside.L_lib_29237.fin hN hE 130863 208 (by decide +kernel)
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 35498 95573 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 36010 95061 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 36010 90965 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 39082 91989 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 44202 82773 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 51370 79701 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 34986 96085 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29237.consE hwM hE
    exact PEqualNP.Outside.L_lib_29237.fin hN hE 100522 30549 (by decide +kernel)

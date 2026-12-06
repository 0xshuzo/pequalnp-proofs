import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29281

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

end PEqualNP.Outside.L_lib_29281

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29281 : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 19 → ∀ w ∈ ([[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    exact PEqualNP.Outside.L_lib_29281.fin hN hE 21 524266 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([17, 18] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([17, 18] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([15, 16] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([15, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 341 523946 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 85 524202 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([0, 18] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 18] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 349525 174762 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 5 106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([1, 2] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 349529 174758 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 349521 174764 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([0, 1] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                        interval_cases w
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 524284 (by decide +kernel)
                        · exact (hwne rfl).elim
                        · exact (hwK (by decide)).elim
                        · exact (hwK (by decide)).elim
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 19 524268 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                          interval_cases w
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 13 98 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 11 524276 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 13 98 (by decide +kernel)
                          · exact (hwne rfl).elim
                          · exact (hwK (by decide)).elim
                          · exact (hwK (by decide)).elim
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 75 524212 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 174731 349556 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 331 523956 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 174603 349556 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 1355 522932 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 174091 349556 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 5451 518836 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 172043 349556 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 21835 502452 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 163851 349556 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 196621 98 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 131085 98 (by decide +kernel)
                          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                            exact PEqualNP.Outside.L_lib_29281.fin hN hE 262157 98 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 83 524204 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 174739 349548 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 339 523948 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 174611 349548 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 1363 522924 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 174099 349548 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 5459 518828 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 172051 349548 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 21843 502444 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 163859 349548 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 87379 436908 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 152915 371372 (by decide +kernel)
                        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                          exact PEqualNP.Outside.L_lib_29281.fin hN hE 349267 175020 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 7 524280 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 7 524280 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 7 524280 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 7 524280 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 7 524280 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 7 524280 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 7 524280 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 7 524280 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                      · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 349505 174772 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174721 349562 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174977 349290 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174593 349674 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 175873 348266 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174081 350122 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 179457 344170 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 172033 352170 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 193793 327786 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 163841 360362 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 196609 102 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131073 102 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 262145 102 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 87387 174756 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 87323 174820 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174725 349562 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 349445 106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174597 349674 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 175877 348266 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174085 350122 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 179461 344170 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 172037 351914 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 193541 328106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 163845 360106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 196613 106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 131077 106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 262149 106 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 349525 174760 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 5 106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 87367 174776 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([0, 1] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 27 524260 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 23 524264 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 11 524276 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 11 524276 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 15 524272 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 75 524212 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 174735 349552 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 335 523952 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 174607 349552 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 1359 522928 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 174095 349552 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 5455 518832 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 172047 349552 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 21839 502448 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 163855 349552 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 87375 436912 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 131085 349552 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29281.fin hN hE 262157 240304 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 23 524264 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 23 524264 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 23 524264 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 23 524264 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 23 524264 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 23 524264 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87391 436896 (by decide +kernel)
                    · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 349509 174768 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174725 349562 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174981 349290 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174597 349674 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 175877 348266 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174085 350122 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 179461 344170 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 172037 351914 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 193541 328106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 163845 360106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 196613 106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 131077 106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29281.fin hN hE 262149 106 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 87319 174824 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 87063 175016 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 86039 175784 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 82007 178856 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 65623 191144 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29281.fin hN hE 343 240296 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 85 524202 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 524183 104 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 85 524202 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 524191 96 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 174677 349610 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 349269 426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 174165 349866 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 179285 344490 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 172117 351914 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 192597 329386 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 163925 359082 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 249941 263850 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 131157 391850 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
                exact PEqualNP.Outside.L_lib_29281.fin hN hE 480341 426 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 341 523946 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 218135 360 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 341 523946 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 218135 360 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 341 523946 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 218135 488 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 174421 349866 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 348501 1706 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 172373 350890 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 192853 329386 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 164181 359082 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 246101 268970 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 131413 391850 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
              exact PEqualNP.Outside.L_lib_29281.fin hN hE 479573 1706 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 217111 1384 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 217111 1384 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 217111 1512 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 217111 1768 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 173397 350890 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 345429 6826 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 165205 354986 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 247125 268970 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 132437 387754 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
            exact PEqualNP.Outside.L_lib_29281.fin hN hE 476501 6826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 213015 5480 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 213015 5480 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 213015 5608 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 213015 5864 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 213015 6888 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 169301 354986 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 333141 27306 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 136533 371370 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 464213 27306 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 196631 21864 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 196631 21864 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 196631 21992 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 196631 22248 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 196631 23272 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 196631 27368 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 152917 371370 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 283989 109226 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131095 109288 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131095 109288 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131095 109288 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131095 109288 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131095 109288 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131095 109288 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131095 109288 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    exact PEqualNP.Outside.L_lib_29281.fin hN hE 21 524266 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([0, 18] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 18] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349525 174762 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 174764 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349525 174760 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 174776 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 174824 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 175016 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 175784 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 178856 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 191144 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 3 240296 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([0, 18] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 18] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349525 174762 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349523 174764 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349525 174760 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 13 524274 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 11 218480 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 13 524274 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 349515 174768 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 174733 349554 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 349453 174834 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 174605 349554 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 349453 174834 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 174093 349554 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 349453 174834 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 172045 349554 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 349453 174834 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 163853 349554 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 327691 185712 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 131085 349554 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
          exact PEqualNP.Outside.L_lib_29281.fin hN hE 262155 218480 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 218464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 218464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 218464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 218464 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 191200 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 349535 174752 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
        exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 240288 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 29 524258 (by decide +kernel)
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174741 349546 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 85 524202 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 349461 106 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 85 524202 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 524183 104 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 85 524202 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 524191 96 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174677 349610 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174997 349290 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174165 350122 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174997 349290 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 172117 352170 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174997 349290 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 163925 360362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174997 349290 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131157 393130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174997 349290 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174613 349610 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 341 523946 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 175637 348522 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 341 523946 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 175637 348522 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 341 523946 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 349205 416 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 341 523946 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 349205 416 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 174421 349866 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 175637 348522 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 172373 351914 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 175637 348522 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 164181 360106 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 175637 348522 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 131413 392874 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 175637 348522 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    exact PEqualNP.Outside.L_lib_29281.fin hN hE 174101 350122 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([11, 12] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 178197 345514 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 178197 345514 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 348181 1696 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 348181 1696 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 1365 522922 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 348181 1696 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 173397 350890 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 178197 345514 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 165205 359082 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 178197 345514 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 132437 391850 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 178197 345514 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    exact PEqualNP.Outside.L_lib_29281.fin hN hE 172053 351914 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([13, 14] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 188437 333226 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 188437 333226 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 344085 6816 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 344085 6816 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 344085 6816 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 5461 518826 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 344085 6816 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 169301 354986 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 188437 333226 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 136533 387754 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 188437 333226 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    exact PEqualNP.Outside.L_lib_29281.fin hN hE 163861 360106 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([15, 16] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([15, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 229397 284074 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 229397 284074 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 327701 27296 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 327701 27296 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 327701 27296 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 327701 27296 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 21845 502442 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 327701 27296 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 152917 371370 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 229397 284074 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    exact PEqualNP.Outside.L_lib_29281.fin hN hE 131093 392874 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29281.ex ([17, 18] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([17, 18] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 393237 109290 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 393237 109290 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 262165 109216 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 262165 109216 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 262165 109216 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 262165 109216 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 262165 109216 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 87381 436906 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29281.consE hwM hE
      exact PEqualNP.Outside.L_lib_29281.fin hN hE 262165 109216 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29290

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

end PEqualNP.Outside.L_lib_29290

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29290 : (let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 6], [6, 7], [7, 17], [18, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [7, 8], [8, 9, 19], [8, 9], [0, 10, 21], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 22 → ∀ w ∈ ([[11, 12], [13, 14], [15, 16], [4, 5], [5, 6], [6, 7], [7, 17], [18, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [7, 8], [8, 9, 19], [8, 9], [0, 10, 21], [0, 10]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([0, 10] : List ℕ) (M.getD 21 []) (by have h3 := (hM 21 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 21 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3453610 724309 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3420842 691541 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3453610 724309 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 13355 4180948 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 19499 4174804 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 11307 4182996 (by decide +kernel)
    · exact (hwne rfl).elim
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8234 4186069 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([0, 10] : List ℕ) (M.getD 21 []) (by have h3 := (hM 21 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 21 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3977898 216405 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([8, 9] : List ℕ) (M.getD 19 []) (by have h3 := (hM 19 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 19 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1358507 2835796 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 11275 4183028 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8202 4186101 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([2, 3] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 26627 4167676 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 24578 4169725 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1342131 2819404 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1342115 2819416 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([9, 10] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1324714 2804053 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([3, 4] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 112679 4081624 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 16410 4177893 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 833687 3360616 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 47383 4146920 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 1096215 2508264 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 43022 4151281 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 43022 4151281 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 52246 4142057 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 75822 4118481 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 63511 4130792 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 112663 4081640 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 178455 4015848 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 309527 3884776 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 571671 3557096 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 1095703 2770792 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 2930839 1197928 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1324714 2804053 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 43031 4151272 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 40982 4153321 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([3, 4] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 112679 4081624 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 16410 4177893 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 833687 3360616 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42262 4152041 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 1125910 2544105 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 43030 4151273 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 40982 4153321 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 57366 4136937 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 40982 4153321 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 112663 4081640 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 175382 4018921 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 306454 3887849 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 601366 3592937 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 1125398 2806633 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 2140182 1725289 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([13, 14] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([13, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 2051 131416 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 34830 4159473 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 34830 4159473 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 34870 4093889 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 34862 4159441 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 51222 4143081 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([3, 4] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                      obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                      interval_cases w
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 116774 4077529 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · exact (hwK (by decide)).elim
                      · exact (hwK (by decide)).elim
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 16410 4177893 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · exact (hwne rfl).elim
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 4186085 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 837782 3356521 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 52502 4141801 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1134102 2535913 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 52246 4142057 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 63511 4130792 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 47127 4147176 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 116758 4077545 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 183574 4010729 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 314646 3879657 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 609558 3584745 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1133590 2798441 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29290.fin hN hE 2412182 655720 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 854190 3307329 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 1282 4193021 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 1050114 131416 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 1026 131416 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 2050 131416 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 4098 131416 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 32782 4161521 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 100398 4093905 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 232758 3961537 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 363830 3830465 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 1574402 131416 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 1049602 131416 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29290.fin hN hE 2098178 131416 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 75822 4118481 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29290.fin hN hE 40974 4153329 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1324714 2836821 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1359502 672096 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 4062911 131392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1358383 672192 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1324714 2804053 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1322666 2806101 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1332906 2795861 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 4046527 147776 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1324714 2804053 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1324714 2836821 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 4062911 131392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 3800767 393536 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 3538623 655680 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 2373290 1755477 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1324714 2804053 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1342115 2819416 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 25858 4168445 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1342115 2819416 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 25602 4168701 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 26626 4167677 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 28674 4165629 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 24578 4169725 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1899187 2295116 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1931955 2262348 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 161026 4000493 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 292098 3869421 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 554242 3574517 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1342115 2819416 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 2126850 1739637 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 9482 4184821 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 9226 4185077 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 10250 4184053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 12298 4182005 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8202 4186101 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 24586 4169717 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 48139 4129748 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4147144 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 47151 4130768 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 10251 132448 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8202 132448 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 47119 4130800 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 43054 4134865 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 10267 132448 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 132448 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 40982 4153321 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 132448 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 899223 3295080 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 42262 4152041 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1424027 2753888 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 42006 4152297 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 10266 132448 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 12314 132448 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 132448 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 57366 4136937 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 40982 4153321 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 112663 4081640 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 240918 3953385 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 371990 3822313 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 634138 3543777 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 1424027 2753888 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
                exact PEqualNP.Outside.L_lib_29290.fin hN hE 2206746 1446625 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 51254 4143049 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 75830 4118473 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 41014 4153289 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 899215 3278688 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 9482 4184821 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 1424011 2753904 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 9226 4185077 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 10250 132448 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 12298 132448 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8202 132448 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 24586 4169717 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 48139 4129748 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 112655 4065248 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 212234 3982068 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 343306 3850964 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 605451 3588852 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 1424011 2753904 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 2176010 1755989 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 4061887 132416 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 47151 4130768 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 4061887 132416 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 47151 4130768 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1356459 2837844 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1354411 2839892 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1333931 2794836 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1325739 2803028 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 79919 4098000 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 47151 4130768 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 4061887 132416 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 3799743 394560 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 3537599 656704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 3013311 1180992 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1964735 2229568 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 1391151 688336 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 1358383 721104 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 851115 3343188 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 867499 3326804 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 1358383 721104 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 834731 3359572 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 1881258 2313045 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 2667690 1526613 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3453610 740693 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3486378 707925 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3451562 742741 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3453610 740693 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3469994 724309 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3469994 724309 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 80943 4096976 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 48175 4129744 (by decide +kernel)
    · exact (hwne rfl).elim
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8234 4186069 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1325739 2803028 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([3, 4] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 112647 4081640 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 1419943 2753880 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 16442 4177861 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1358511 2753872 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 10251 132448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8202 132448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 47119 4130800 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([2, 3] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 26627 4167668 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 24578 4169717 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 24626 4169677 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 24626 4169677 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([3, 4] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 112647 4081640 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 10267 132448 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 132448 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 40982 4147168 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 132448 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1354399 2770272 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 9498 4184805 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1845915 2344292 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 9242 4185061 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 10266 132448 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 12314 132448 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 8218 132448 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 24602 4169701 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 40982 4147168 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 106518 4081632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 140570 4016869 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 271642 3885797 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 533786 3656421 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 1845915 2344292 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
              exact PEqualNP.Outside.L_lib_29290.fin hN hE 3945115 249188 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 16442 4177861 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
            exact PEqualNP.Outside.L_lib_29290.fin hN hE 8250 4186053 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1333891 2753888 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 25858 4168437 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1856131 2262380 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 25602 4168693 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 26626 4167669 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 28674 4165621 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 24578 4169717 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 49202 4136909 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 86066 4100045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 152882 3967693 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 283954 3836621 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 546098 3574477 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 1856131 2262380 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
          exact PEqualNP.Outside.L_lib_29290.fin hN hE 3953283 167276 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 1358479 2753888 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 9482 4184821 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 1847947 2262388 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 9226 4185077 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 10250 132448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 12298 132448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 8202 132448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 24586 4169717 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 45066 4132821 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 112655 4065248 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 144650 3967701 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 275722 3836629 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 537866 3574485 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 1847947 2262388 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
        exact PEqualNP.Outside.L_lib_29290.fin hN hE 3945099 167284 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 4061887 132416 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4065216 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 4061887 132416 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 47159 4065216 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1323691 2805076 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1321643 2807124 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1333931 2794836 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1325739 2803028 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1391279 2786640 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1323691 2852176 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 4061887 132416 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3799743 394560 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3537599 656704 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 3013311 1180992 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1964735 2229568 (by decide +kernel)
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 9514 4184789 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29290.ex ([8, 9] : List ℕ) (M.getD 19 []) (by have h3 := (hM 19 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 19 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1324586 690389 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 799914 1215317 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1326635 688340 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 798890 167253 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1326890 655568 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 799914 1215317 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1062442 2787541 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1359415 655552 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 799914 1215317 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 796842 169301 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 798890 167253 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 798890 167253 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 815274 167253 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 831658 200021 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 864426 167253 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1062442 2787541 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1097271 917696 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1586346 2280277 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
      exact PEqualNP.Outside.L_lib_29290.fin hN hE 1062442 2803925 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 9258 4185045 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 10282 4184021 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 12330 4181973 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 8234 4186069 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 24618 4169685 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 46122 4131797 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 78890 4099029 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 144682 3984085 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 275754 3836629 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 537898 3590869 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 1061930 2788181 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29290.consE hwM hE
    exact PEqualNP.Outside.L_lib_29290.fin hN hE 2110506 1215317 (by decide +kernel)

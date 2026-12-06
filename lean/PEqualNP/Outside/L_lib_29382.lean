import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29382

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

end PEqualNP.Outside.L_lib_29382

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29382 : (let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [14, 15], [5, 6], [6, 7], [7, 8], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5, 15], [4, 5], [9, 10, 17], [9, 10]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 18 → ∀ w ∈ ([[11, 12], [2, 13], [3, 4], [14, 15], [5, 6], [6, 7], [7, 8], [8, 9], [16, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5, 15], [4, 5], [9, 10, 17], [9, 10]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([8, 9] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66388 195755 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66384 195759 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 672 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66384 195759 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261503 640 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66384 195759 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68436 193707 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 195967 66176 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 130431 131712 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 68437 193706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 72529 189614 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 72529 189614 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 72529 189614 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 204113 49324 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 72529 189614 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 68437 193706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 70993 189100 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 70993 189100 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 70993 189100 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 70993 189100 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 70993 189100 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 2133 260010 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 14931 247212 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70992 191149 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 86 1696 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70992 158381 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 12883 249260 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 10835 251308 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 84 262059 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16476 245667 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 80 262063 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16508 212867 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 592 261551 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 209233 50862 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 254380 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 135504 60077 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 135504 27309 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 256428 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 2132 260011 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 4176 257967 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 14929 247214 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16464 245679 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 32848 229295 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 66128 196015 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 137808 124334 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 79186 182957 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 79186 182957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 2133 260010 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70996 158379 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70992 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 86 1696 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70992 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 68948 160427 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70992 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 84 262059 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16476 245667 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 80 262063 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 95578 133797 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2069 260074 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 29722 232421 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 20 262123 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 16408 1734 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 31289 198086 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 29754 199621 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([4, 5] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 112 262031 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 262091 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 16440 1734 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 48 1734 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 95546 133829 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 31289 198086 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 29754 199621 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 6192 1734 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 4144 1734 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 8240 1734 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 16432 1734 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 32816 1734 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 96825 132550 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 154160 67014 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 111898 150245 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 528 261615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 29722 232421 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 6160 1734 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4112 1734 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 24600 1734 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 16400 1734 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 32784 1734 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 96793 132550 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 131600 75170 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 111962 150181 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 95578 166565 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16504 212871 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 592 261551 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 201041 26282 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 254380 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 9890 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 9890 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 256428 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 2132 260011 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 4176 257967 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70994 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 1698 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70994 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16464 245679 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 32848 229295 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 66128 196015 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 131664 75170 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 79186 182957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 2133 260010 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70996 191147 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70992 191149 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 86 1696 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70992 158381 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 68948 193195 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70992 191149 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 6231 255912 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 84 262059 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16476 245667 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 80 262063 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16508 212867 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 592 261551 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 201041 50862 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 254380 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 9858 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 9858 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 256428 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 2132 260011 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 4176 257967 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70994 182957 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 1698 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 70994 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8276 253867 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16464 245679 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 32848 229295 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 66128 196015 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 131664 75138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 79186 182957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 2133 260010 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 12882 249261 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 84 262059 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16476 245667 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 80 262063 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16508 212867 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 592 261551 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 9810 248237 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 254380 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 9858 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 9858 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 256428 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
            · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 2132 260011 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 4176 257967 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 8786 253357 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 16464 245679 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 32848 229295 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 66128 196015 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 137808 124334 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 79186 182957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 77138 185005 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 79186 182957 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 95570 166573 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 111954 150189 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 79186 182957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 210258 51885 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 2069 260074 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 22 262121 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 20 262123 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 24606 237537 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              interval_cases w
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59455 202688 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59455 202688 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59455 202688 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59455 202688 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 101716 160427 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59455 202688 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 128380 133763 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 111956 150187 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 103762 158381 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 128348 133795 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 1730 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 1666 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 59453 202690 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 1666 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 1666 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 62013 200130 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 59453 202690 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 111960 150179 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 103762 158381 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 59453 202690 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29382.fin hN hE 59453 202690 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59455 202688 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59455 202688 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 111954 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([4, 5] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 79218 182925 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 75122 166541 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4149 257994 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 2101 260042 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53309 208834 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 95570 166573 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 111954 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 51261 210882 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 57406 204737 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 57406 204737 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 57406 204737 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 57406 204737 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 93498 135873 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 57918 204225 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 58430 203713 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 59454 202689 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 111954 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([4, 5] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 12338 249805 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 75122 187021 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 4148 257995 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 111954 150189 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 95570 166573 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 111954 150189 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 53308 208835 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 57406 204737 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 57406 204737 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 57406 204737 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 123454 138689 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 181558 72385 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 66838 195305 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 528 261615 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 1046 261097 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 2068 260075 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 4116 258027 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 8214 253929 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 16400 245743 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 32784 229359 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 66064 196079 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 164368 83374 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 2133 260010 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 86 262057 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 84 262059 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 24670 237473 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 80 262063 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 24702 204673 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 592 261551 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 1110 261033 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 2132 260011 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 4180 257963 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 8278 253865 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 16464 245679 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 32848 229295 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 66128 196015 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 131664 124334 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 2133 260010 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 86 262057 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 84 262059 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 24670 237473 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 80 262063 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 24702 204673 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 592 261551 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 198997 59050 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 254380 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 60077 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 27309 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 5713 256428 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
          · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 2132 260011 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 4180 257963 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 8278 253865 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 16464 245679 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 32848 229295 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 66128 196015 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 131664 124334 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 159066 103073 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 195241 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 66902 672 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 2069 260074 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 22 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 20 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 16408 704 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 64575 197568 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 54 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 52 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 16440 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 48 704 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 66870 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 64063 198080 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 64063 198080 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 64063 198080 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 50748 211395 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 260479 1664 (by decide +kernel)
              · exact (hwne rfl).elim
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 118140 144003 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 124284 137859 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 111956 150187 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 103762 158381 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 128348 133795 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59965 202178 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59965 202178 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59965 202178 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 128380 133763 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59965 202178 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 62013 200130 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59965 202178 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 107864 150179 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 103762 158381 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59965 202178 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 59965 202178 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 120188 141955 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 64063 198080 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 64063 198080 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 51773 210370 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 111954 150189 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([4, 5] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 79218 182925 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 91506 166541 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 79218 182925 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 4661 257482 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2613 259530 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 51773 210370 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 51773 210370 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 51773 210370 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2133 260010 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 12882 249261 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 84 262059 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16476 245667 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 80 262063 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16508 212867 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 592 261551 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 9810 248237 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 9810 248237 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 9858 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 131408 9858 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 130687 131456 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 5717 256426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
                exact PEqualNP.Outside.L_lib_29382.fin hN hE 3669 258474 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 2132 260011 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 4180 257963 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 8786 253357 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 16464 245679 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 32848 229295 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 111186 150957 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
              exact PEqualNP.Outside.L_lib_29382.fin hN hE 164432 85421 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 51773 210370 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 53821 208322 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 51773 210370 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 95570 166573 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 111954 150189 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 51773 210370 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
            exact PEqualNP.Outside.L_lib_29382.fin hN hE 51773 210370 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 1078 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 64575 197568 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 64575 197568 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 8244 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 16432 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 32816 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 66614 704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
          exact PEqualNP.Outside.L_lib_29382.fin hN hE 132150 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66838 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 2581 259562 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 1046 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 2068 260075 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 4116 258027 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 8212 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 16400 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 32784 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 66582 704 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 132118 704 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261503 640 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 2133 260010 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 7255 254888 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 84 262059 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 31839 230304 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 80 262063 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 31871 197504 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 2645 259498 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 3157 258986 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 2132 260011 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 4180 257963 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 15447 246696 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 16464 245679 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 32848 229295 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 68693 193450 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
        exact PEqualNP.Outside.L_lib_29382.fin hN hE 156762 99232 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 70997 191146 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 68949 193194 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 195967 66176 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 130431 131712 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 261983 160 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29382.ex ([6, 7] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
      exact PEqualNP.Outside.L_lib_29382.fin hN hE 261951 192 (by decide +kernel)
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 68437 193706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 70485 191658 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 68437 193706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 68437 193706 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 245599 16544 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 229215 32928 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 133973 124074 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29382.consE hwM hE
    exact PEqualNP.Outside.L_lib_29382.fin hN hE 68437 193706 (by decide +kernel)

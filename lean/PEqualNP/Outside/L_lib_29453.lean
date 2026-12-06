import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29453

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

end PEqualNP.Outside.L_lib_29453

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29453 : (let N : List (List ℕ) := [[9, 10], [11, 12], [3, 4], [4, 5], [5, 6], [6, 13], [14, 15], [8, 16], [0, 17], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [6, 7], [7, 8, 15], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 18 → ∀ w ∈ ([[9, 10], [11, 12], [3, 4], [4, 5], [5, 6], [6, 13], [14, 15], [8, 16], [0, 17], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [6, 7], [7, 8, 15], [7, 8], [0, 8], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([0, 8] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
  interval_cases w
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 240298 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1025 261118 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 74921 150358 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 17745 244398 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 74913 150366 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 17729 244398 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 66689 150362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1281 260862 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1537 260606 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 76969 152406 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 79017 150358 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 91265 166762 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 17729 240302 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 34049 215766 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 66561 150362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 99540 158507 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 5122 257021 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 5130 257013 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 71349 158026 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 83157 133930 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1589 260554 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 5162 256981 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 83637 174410 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 91861 166186 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 67125 158026 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 26453 133162 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 1029 261114 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 77483 147796 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 130815 131328 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 76971 148308 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([9, 10] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7170 254973 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 7178 254965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 66740 158027 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 91349 133930 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1588 260555 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7210 254933 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 107732 149803 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 99508 158027 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 66613 158538 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 25941 133674 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7682 254461 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248523 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 7690 254453 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 66740 158539 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 91349 133930 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1589 260554 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7722 254421 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 108245 149802 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 100021 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 67125 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 26453 133162 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 5126 256505 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 5638 256504 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 114431 147712 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 98047 164096 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 15935 246208 (by decide +kernel)
          · exact (hwne rfl).elim
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 75429 149850 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11322 250693 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 13370 246725 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 13370 246725 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 1541 260602 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 1028 261115 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3076 259067 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 5637 256506 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 75397 149866 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11322 250693 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11322 250693 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11322 250693 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11322 250693 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 99541 142122 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 50517 141866 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 15402 246613 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 100053 157994 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 83669 174378 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 17621 240426 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 18133 239914 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 18133 239914 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 18133 239914 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 18133 239914 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 15530 246613 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 27818 234325 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 34004 211499 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 83285 174762 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 141866 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 19797 242346 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1029 261114 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1025 261118 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 28073 135686 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 26041 133638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 26017 135686 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 17729 242366 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 18369 133126 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1281 260862 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1537 260606 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 28073 135686 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 30121 133638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 26025 133638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 17665 234206 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 50497 209594 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 91561 133638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 76971 148308 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 130815 131328 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 76971 148308 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([9, 10] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 99540 158507 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7170 254973 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 7178 254965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 66741 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 83156 133931 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1588 260555 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7210 254933 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 83125 174410 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 83156 166699 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 66613 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 25941 133162 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7170 254973 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 7178 254965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 68788 160075 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 93396 135979 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1588 260555 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7210 254933 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 107733 150314 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 99509 158538 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 66613 158538 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 25941 133674 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248139 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 99540 157995 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 50517 141866 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250837 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 15402 246613 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 99541 158506 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 83157 174890 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 17621 240426 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 17620 239915 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 17620 239915 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 17620 240427 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 18132 239915 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 15530 246613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 27818 234325 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 54484 207403 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 141994 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 83156 141867 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 101588 160555 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 252747 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7682 254461 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 252619 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9781 252362 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 7690 254453 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 67253 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 83156 133931 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1589 260554 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7722 254421 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 83637 174410 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 91348 166699 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 67125 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 26453 133162 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248651 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7682 254461 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248523 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250827 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 7690 254453 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 67253 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 83157 135978 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1589 260554 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7722 254421 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 108245 149802 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 100021 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 67125 158026 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 26453 133162 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 101588 160555 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 15914 246229 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 99540 158507 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 83669 174378 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 18133 239914 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 18132 239914 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 18132 239914 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 18132 239914 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 16042 246101 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 28330 233813 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 52436 209451 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 18261 141482 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 83156 141867 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 5126 256505 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 5638 256504 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 114431 147712 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 98047 164096 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · exact (hwne rfl).elim
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 74917 150362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 19781 242362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 70789 150378 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1285 260858 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1541 260602 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1028 261115 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 3076 259067 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 5637 256506 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 74885 150378 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 19781 242362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 52485 209594 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 66565 141738 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 95418 133637 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 19797 242346 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1029 261114 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([1, 2] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1025 261118 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 28073 135686 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 26041 133638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 26017 135686 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 83152 133895 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 26529 133126 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1281 260862 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1537 260606 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 28073 135686 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 30121 133638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 25985 135686 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 17665 234206 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 34049 217822 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 91553 133638 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([0, 1] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 76971 148308 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 130815 131328 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 76971 148308 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([9, 10] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1045 261098 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 115924 141867 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 250709 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 7170 254965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7178 254965 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3114 259029 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 66741 158026 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1333 260810 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1588 260555 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3124 258507 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 7210 254933 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 19765 242378 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 36149 225994 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 101557 160586 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 95434 133685 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 246613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250307 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7186 254957 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1037 261106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3082 259061 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 13364 248267 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1293 260850 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1548 260595 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3596 258547 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 7178 254965 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 76941 152418 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248267 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250307 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250307 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250307 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 252867 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7186 254957 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7186 254957 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 15378 246765 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250307 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250307 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250307 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 246741 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 115925 142122 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 50517 141866 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 246741 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11306 246613 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 13354 246613 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 99541 158506 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 85204 176939 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 17621 240426 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 250709 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 17620 239915 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 246613 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 19668 241963 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 246613 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 17620 240427 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 18132 239915 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 246613 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 246613 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 13482 246613 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11434 246613 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 27818 230229 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 52436 209451 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 141994 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 85204 143915 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1044 261099 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 74925 154450 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 7170 254965 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 83093 166762 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1301 260842 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1556 260587 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1044 261099 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3604 258539 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 5140 257003 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 74901 150378 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 19733 234218 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 36117 217834 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 74901 150378 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 85226 135957 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1045 261098 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 7] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 99540 158507 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 7682 254453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 248779 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7690 254453 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1077 261066 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 67253 158026 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1333 260810 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1589 260554 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1076 261067 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3626 258517 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 7722 254421 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 18229 239818 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 34613 223434 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 67253 158026 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 93898 131125 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9780 248138 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250819 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7698 254445 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1037 261106 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3594 258549 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 15922 246221 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 13876 248266 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1293 260850 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1549 260594 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 1036 261107 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 3596 258546 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 7690 254453 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 75405 153970 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 15922 246221 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 15922 246221 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 15922 246221 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29453.fin hN hE 15922 246221 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250819 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250819 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250819 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7698 254445 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7698 254445 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 7698 254445 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 15890 246253 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250819 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250819 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 9268 250819 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 117972 144171 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 11818 250325 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 13866 246229 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 100053 157994 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 85204 176939 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 18133 239914 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 18132 239914 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 18132 239914 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 18132 239914 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 13994 246101 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 11946 250197 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 28330 233813 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 50388 207403 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29453.fin hN hE 18261 141482 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 85204 143915 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1044 261099 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 74925 153938 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 7682 254453 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 1052 261091 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
                exact PEqualNP.Outside.L_lib_29453.fin hN hE 126973 135170 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 83605 166250 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1301 260842 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1557 260586 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 1044 261099 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 3604 258538 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 5652 256490 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 75413 149866 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 20245 233706 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 36629 217322 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 75413 149866 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
              exact PEqualNP.Outside.L_lib_29453.fin hN hE 85738 131349 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 5126 256505 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
            exact PEqualNP.Outside.L_lib_29453.fin hN hE 3590 258553 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 5638 256504 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 114431 147712 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 98047 164096 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
          exact PEqualNP.Outside.L_lib_29453.fin hN hE 3591 258552 (by decide +kernel)
        · exact (hwne rfl).elim
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 74917 150362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29453.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1045 261098 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 3098 259045 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1044 261099 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 3098 259045 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 70805 150378 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1301 260842 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1557 260586 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 1044 261099 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 3092 259051 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 5653 256490 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 74901 150378 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 19733 234218 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 36117 217834 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 74901 150378 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
        exact PEqualNP.Outside.L_lib_29453.fin hN hE 93412 135707 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 95397 166746 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1285 260858 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1541 260602 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 1028 261115 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 3076 259067 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 5637 256506 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 74885 150378 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 19717 234202 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 36101 217818 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 74917 150362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
      exact PEqualNP.Outside.L_lib_29453.fin hN hE 87258 133893 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 240298 (by decide +kernel)
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 240298 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 76970 148309 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 240298 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 19797 242346 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 240298 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 34133 223914 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 240298 (by decide +kernel)
  · exact (hwne rfl).elim
  · have hE := PEqualNP.Outside.L_lib_29453.consE hwM hE
    exact PEqualNP.Outside.L_lib_29453.fin hN hE 17749 240298 (by decide +kernel)

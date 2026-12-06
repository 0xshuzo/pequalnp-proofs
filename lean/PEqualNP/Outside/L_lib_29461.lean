import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29461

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

end PEqualNP.Outside.L_lib_29461

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29461 : (let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 6], [14, 15], [7, 8], [8, 16], [9, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [6, 7, 15], [6, 7], [8, 9], [9, 10]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 18 → ∀ w ∈ ([[11, 12], [2, 13], [3, 4], [4, 5], [5, 6], [14, 15], [7, 8], [8, 16], [9, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [6, 7, 15], [6, 7], [8, 9], [9, 10]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 9] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130219 131924 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130223 131920 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130239 131904 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 128171 133972 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 257195 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 21332 240811 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 37716 224427 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
    interval_cases w
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4097 258046 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 103081 157014 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4945 257198 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 94889 132438 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4929 257214 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 70273 140630 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4865 257278 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4609 257534 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 5121 256686 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 6144 131924 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 94889 132438 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 21313 230582 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 37713 214190 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 70145 157098 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 15363 246780 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 15363 246780 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 15363 246780 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 15363 246780 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 15363 246780 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 142667 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 206474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 53301 206474 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 191275 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 53812 208267 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 119348 142731 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 173098 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 142667 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 69845 141066 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 103092 159051 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 86196 175947 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 20661 239434 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 20661 239434 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 20725 206346 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 21172 240971 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 156842 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130223 131920 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 111274 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130239 131904 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4097 258046 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 103081 159062 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4945 257198 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 94889 134486 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4929 257214 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 70273 140630 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4865 257278 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4609 257534 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 5121 256682 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 6993 255150 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 94889 132438 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 21313 232630 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 105088 157034 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 70145 157098 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 13315 248828 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 13315 248828 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 13315 248828 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 13315 248828 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140290 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 142666 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 208523 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 53300 208523 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 70357 175402 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 53813 208266 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 55860 206218 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 119349 142730 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 173098 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 142666 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 143114 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 142090 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 159050 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 86196 175947 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 20661 239434 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 20661 239434 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 20725 206346 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 240970 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 22709 239434 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 37717 156842 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140298 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 110775 148288 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 111274 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4101 258042 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 132436 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255672 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255720 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255912 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 111275 150868 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 4097 258046 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 127705 134150 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 127705 134150 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 54129 142342 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 4929 257210 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 111273 134486 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 4865 257274 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 4609 257450 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 5120 133973 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 6145 255658 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 78553 134150 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 21313 240826 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 37697 216246 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 70145 159146 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([11, 12] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 111274 150869 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 133461 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12290 249021 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 140619 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 206475 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53300 206475 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 173355 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53813 205194 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 102964 140683 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21460 173099 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 70356 140555 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 140811 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 102580 159051 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 173387 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 237898 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 237898 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20724 205323 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21172 238923 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37717 155818 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 139274 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 131412 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130735 131408 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130751 131392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130815 131328 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 133461 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 142338 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12291 246444 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 140619 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 206475 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53300 206475 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 173355 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53813 206218 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 102964 140683 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 173098 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 70357 140554 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 140811 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 102580 157003 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 173387 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20660 238411 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20660 238411 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20724 205323 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21172 238923 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37717 156842 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130239 131904 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 133461 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12290 249021 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 159050 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 208523 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 208523 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 70357 175402 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53813 208330 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 55348 206539 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 102965 159178 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 175659 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 143115 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 142859 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 70357 141322 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 102580 159051 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86196 175435 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 239946 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 239946 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20725 207370 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 239946 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 22708 238411 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 157866 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 141322 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 131412 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130735 131408 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130751 131392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130815 131328 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 133460 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140290 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140290 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12291 248492 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140290 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 159050 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 208523 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 208523 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 70357 175402 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53813 208330 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 55348 206539 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 102965 159178 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 173098 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 143115 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 142859 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 70357 142346 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248820 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 102580 159051 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86196 175435 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20661 240458 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20661 240458 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21237 208138 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 240970 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 23221 238922 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62635 199508 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 158890 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140298 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 111274 148821 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 131413 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12290 246973 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 142667 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 208523 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53300 208523 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 175403 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53813 205194 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 102964 142731 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21460 175147 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 70356 142603 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 142859 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 102580 159051 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 175435 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 237898 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21173 237898 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20725 206346 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21172 240971 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37717 155818 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 139274 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 131413 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130735 131408 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130751 131392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130815 131328 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 133461 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 142338 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12291 246444 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 142667 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 208523 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53300 208523 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 175403 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 53813 206218 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 102964 142731 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 173098 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 70357 140554 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 142859 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 15371 246772 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 102580 159051 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 175435 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([8, 16] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20661 239434 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20661 239434 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20725 206346 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21172 240971 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64683 197460 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37717 156842 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4935 254136 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130239 131904 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 96938 132437 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 132437 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 254649 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 254697 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 254889 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 130047 132096 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 103077 157018 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4933 257210 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 70277 142682 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4869 257274 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4613 257514 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 78042 134149 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 6149 255658 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4100 258043 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 248491 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 13125 249018 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 13125 249018 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 13061 249082 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 13061 249082 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12805 249338 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249771 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 5122 256685 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 248491 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4098 258045 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 21317 238778 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 37701 224442 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 103045 159082 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 127194 134149 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([3, 4] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4101 258042 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([0, 1] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 132436 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255672 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255720 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255912 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 134484 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 4097 258046 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 21417 140294 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 21433 140294 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 29609 132102 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 29545 132102 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 70273 140634 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 4865 257274 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 4609 257450 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 5120 133973 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 6145 255658 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 29609 134150 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 119641 142342 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 103041 159082 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          exact PEqualNP.Outside.L_lib_29461.fin hN hE 70401 142342 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([11, 12] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([11, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 133461 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 249077 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12290 249069 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 139594 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 205451 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 205451 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37684 222411 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37684 222411 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 119348 140683 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 78026 183605 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86772 140555 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86260 140811 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 14347 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 249077 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 249077 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 155978 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86708 173387 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4181 257962 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 237642 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 237642 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21109 237962 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4692 257451 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 5204 205066 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6228 255659 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 237642 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21109 237962 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21428 238667 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21428 238667 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21428 238667 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 21365 140298 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 131412 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130735 131408 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130751 131392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130815 131328 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 133461 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 142338 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12291 246444 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 140618 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 205451 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36916 205451 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37685 222410 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37685 222410 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 119349 142730 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 173098 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86772 140555 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86260 140811 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 142346 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 157002 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 173386 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4181 257962 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20596 238475 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4692 206090 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 5204 256683 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6228 255659 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20596 238475 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254648 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 133461 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 248500 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 249077 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12290 249069 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 141642 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 207498 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 207498 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 54069 208074 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37429 224458 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 38964 221835 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 102965 159178 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 94410 167221 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86773 142602 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 142859 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 248500 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 141322 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 249077 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 249077 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 159050 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 175434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4181 257962 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 239690 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 239690 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20597 240266 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4693 257450 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 5204 256683 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6228 255659 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 239690 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21077 240042 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 239690 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 239690 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 239690 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 141322 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 131412 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130735 131408 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130751 131392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130815 131328 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 94891 133460 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 248500 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140290 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140290 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12291 248492 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140290 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 142666 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 207498 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 207498 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 54069 208074 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37429 224458 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 38964 221835 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 62507 199636 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 102965 159178 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 173098 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86773 142602 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 69844 142859 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 142346 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 248500 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 159050 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 175434 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4181 257962 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 240714 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 240714 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20597 240266 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6740 206090 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 5204 207370 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6228 255659 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 240714 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20565 240298 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 240714 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 240714 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 240714 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 6996 140298 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 134485 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 132437 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([9, 10] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([9, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 131413 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 247029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12290 247021 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 139594 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 206474 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 206474 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37684 224459 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37684 224459 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 119348 142731 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 78026 181557 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86772 142603 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86260 142859 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 13323 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 14346 247029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 247029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12298 247029 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 155978 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 173386 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4181 257962 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 237642 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 237642 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21109 237962 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4692 257451 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 5204 205066 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6229 255658 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 237642 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21109 237962 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21428 240715 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21428 240715 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21428 240715 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 21365 140298 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 131413 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130735 131408 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130751 131392 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 130815 131328 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 95914 133461 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 3] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 142338 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 12291 246444 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4108 258035 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140290 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 140618 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([6, 7] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 206474 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 36917 206474 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37685 222410 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 37685 222410 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 64555 197588 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 119349 140682 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 173098 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86772 142603 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86260 142859 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 142346 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 12299 246452 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 103093 157002 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 86709 173386 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4181 257962 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20597 239498 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4692 206090 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 5204 207371 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 6229 255658 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4180 257963 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 20597 239498 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29461.fin hN hE 21429 238666 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29461.fin hN hE 4948 140298 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
                exact PEqualNP.Outside.L_lib_29461.fin hN hE 4871 254184 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254648 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 96938 132437 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 94890 132437 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 254632 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 15367 246776 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
              exact PEqualNP.Outside.L_lib_29461.fin hN hE 130303 131840 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255673 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 254697 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 254889 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
            exact PEqualNP.Outside.L_lib_29461.fin hN hE 4102 255657 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4103 255656 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 130047 132096 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 86693 140634 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4117 258026 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12314 248549 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4116 258027 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12314 248549 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 103061 159082 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4885 257258 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4629 257514 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 13338 248549 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 6933 255210 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4116 258027 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12314 248549 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 86677 173418 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 103061 157034 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 70165 157098 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 21349 142362 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 70277 159082 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4869 257258 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4613 257514 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94442 134661 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 6149 255658 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 4100 258043 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29461.ex ([2, 13] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 248491 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249531 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 13061 249082 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 13061 249082 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12805 249338 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249771 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 5122 256685 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 248491 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 4098 258045 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
        exact PEqualNP.Outside.L_lib_29461.fin hN hE 12292 249515 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 119429 140634 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 103045 157034 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 103077 159066 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
      exact PEqualNP.Outside.L_lib_29461.fin hN hE 94442 134405 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 94378 133973 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)
  · exact (hwne rfl).elim
  · have hE := PEqualNP.Outside.L_lib_29461.consE hwM hE
    exact PEqualNP.Outside.L_lib_29461.fin hN hE 4949 257194 (by decide +kernel)

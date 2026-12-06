import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29476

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

end PEqualNP.Outside.L_lib_29476

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29476 : (let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [16, 17], [6, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 23 → ∀ w ∈ ([[11, 12], [2, 13], [3, 14], [4, 15], [16, 17], [6, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
  interval_cases w
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 830122 7558485 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 793249 7595358 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 823977 7554390 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 793249 7595358 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 793249 7595358 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 793249 7595358 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 793249 7595358 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 834217 7554390 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 823977 7554390 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 793249 7595358 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 793249 7595358 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821932 7558481 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 819880 7566678 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 805541 7583066 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 805541 7583066 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 805541 7583066 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 805541 7583066 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 805541 7583066 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 805541 7583066 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 809637 7578970 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 838309 7550298 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 903845 7484762 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 805541 7583066 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 805541 7583066 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852656 7503174 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 950944 7408989 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([3, 4] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 969381 7415130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([8, 9] : List ℕ) (M.getD 19 []) (by have h3 := (hM 19 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 19 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 968877 1114960 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028282 7360325 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 1034420 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 819368 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 852144 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 786592 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([3, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([8, 19] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 19] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 4631723 1114960 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 499898 7888709 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 499902 7888705 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 295080 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 327856 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 262304 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([4, 5] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 871093 7513418 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([6, 7] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 460853 7927754 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 516158 7872321 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 499774 7888705 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294952 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327728 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 262176 1049408 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([5, 6] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 6241 8382366 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 61546 8327061 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 16484 8372123 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 32872 8355735 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 65648 8322959 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 96 8388511 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 608 8387999 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5088362 1182613 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 6241 8382366 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 4192 8384415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 63592 8325014 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 16480 8372127 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 32864 8355743 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 65632 8322975 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 196720 8191887 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 475248 7901069 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 1003632 7376781 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 2034293 6350218 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 3082869 5301642 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5087850 1183125 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 461365 7923146 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 461877 7922634 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 518206 7870273 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 503866 7884613 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 516154 7872321 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 311336 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294944 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327712 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 393248 1049408 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 985653 7398858 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 1968693 6415818 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 3017269 5367242 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 4589621 3269578 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 936629 7447882 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 871093 7513418 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([6, 7] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294952 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327728 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 262176 1049408 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 311336 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294944 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327712 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 393248 1049408 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([4, 5] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 461493 7927114 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([6, 7] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 460853 7927242 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 516158 7871809 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 491580 7888193 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294952 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327728 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 262176 1049408 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([5, 6] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 6241 8382366 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 61546 8327061 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 16484 8372123 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 32872 8355735 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 65648 8322959 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 96 8388511 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 608 8387999 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5088362 1182613 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 6241 8382366 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 4192 8384415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 63592 8325014 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 16480 8372127 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 32864 8355743 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 65632 8322975 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 196720 8191887 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 465521 7914894 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 985717 7398794 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 2032244 6335883 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 3080820 5287307 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5087850 1183125 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 903397 7481114 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 395829 7992778 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 461877 7922634 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 518206 7869761 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 503866 7884101 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 516154 7871809 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 311336 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294944 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327712 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 393248 1049408 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 920117 7464394 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 1968693 6415818 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 3017269 5367242 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 4589621 3793866 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 936165 7382794 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 414389 7974218 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 332469 8039754 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([6, 7] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294952 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327728 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 262176 1049408 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 721140 7646987 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 311336 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294944 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327712 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 393248 1049408 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 437419 1114960 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 501946 7886661 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 503994 7884613 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 499896 7888711 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 311464 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 295072 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 327840 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 393376 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 262304 1049408 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 5672118 2179904 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 6720694 1131328 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 4622517 1131328 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1030841 7357766 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 973481 7415126 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028793 7359814 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 952997 7431514 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([1, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([8, 19] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([8, 19] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 4650171 1051460 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 499898 7888709 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 499902 7888705 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 295080 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 327856 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 262304 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([4, 5] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 871093 7513418 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([6, 7] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 477237 7907274 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 516154 7872325 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 499774 7888705 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294952 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327728 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 262176 1049408 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([5, 6] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 2149 8386458 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 45162 8343445 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 100 8388507 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 32872 8355735 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 65648 8322959 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 96 8388511 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 608 8387999 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5088362 1198997 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 2148 8386459 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 4192 8384415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 47208 8341398 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 16480 8372127 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 32864 8355743 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 65632 8322975 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 196720 8191887 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 475248 7911309 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 1003632 7376781 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 1952357 6432154 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 3000933 5383578 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5087850 1199509 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 224 8388383 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 477749 7906762 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 478261 7906250 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 518202 7870277 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 520250 7868229 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 516152 7872327 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 311336 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294944 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327712 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 393248 1049408 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 1002037 7382474 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 2050613 6333898 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 3099189 5285322 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 4671541 1090506 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 936629 7447882 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 871093 7513418 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([6, 7] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294952 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327728 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 262176 1049408 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 311336 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294944 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327712 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 393248 1049408 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 8191759 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 196848 7929615 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([4, 5] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 477877 7910730 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([6, 7] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 477237 7906762 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 516154 7871813 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 491580 7888193 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294952 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327728 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 262176 1049408 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([5, 6] : List ℕ) (M.getD 17 []) (by have h3 := (hM 17 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 17 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([7, 8] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([7, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
                    obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                    interval_cases w
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 2149 8386458 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 45162 8343445 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 100 8388507 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 32872 8355735 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 65648 8322959 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 96 8388511 (by decide +kernel)
                    · exact (hwne rfl).elim
                    · exact (hwK (by decide)).elim
                    · exact (hwK (by decide)).elim
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 608 8387999 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5088362 1198997 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 2148 8386459 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 4192 8384415 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 47208 8341398 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 16480 8372127 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 32864 8355743 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 65632 8322975 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 196720 8191887 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 461429 7923082 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 903781 7480730 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 1950308 6434203 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 2998884 5385627 (by decide +kernel)
                    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5087850 1199509 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 903397 7481114 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29476.fin hN hE 736 8387871 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 477749 7910858 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 478261 7906250 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 518202 7869765 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 520250 7867717 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 516152 7871815 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 311336 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294944 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327712 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 393248 1049408 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 1002037 7382474 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 2050613 6333898 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 3099189 5285322 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 4671541 3711946 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 936165 7382794 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 414389 7974218 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 348853 8039754 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([6, 7] : List ℕ) (M.getD 18 []) (by have h3 := (hM 18 (by norm_num)).2.2; have h4 : ([6, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 18 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294952 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327728 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 262176 1049408 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 737524 7646987 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 311336 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 294944 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 327712 1049408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 393248 1049408 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 8191247 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
                exact PEqualNP.Outside.L_lib_29476.fin hN hE 197360 7929103 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 511159 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 501946 7886661 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 503994 7884613 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 499896 7888711 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 311464 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 295072 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 327840 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 393376 1049408 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 262304 1049408 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 1494189 2163536 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 2542765 1114960 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
              exact PEqualNP.Outside.L_lib_29476.fin hN hE 4628650 1114960 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 1045177 7343430 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
            exact PEqualNP.Outside.L_lib_29476.fin hN hE 778494 7347969 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 952997 7431514 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 952997 7431514 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 887461 7497050 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 952997 7431514 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 952997 7431514 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 952997 7431514 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
          exact PEqualNP.Outside.L_lib_29476.fin hN hE 770296 7356167 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 786592 1049408 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 969901 1114960 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 1026234 7361861 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028282 7360325 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 1028282 7360325 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 835752 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 819360 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 852128 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 917664 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 786592 1049408 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 6278326 2097984 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 3132597 1049408 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
        exact PEqualNP.Outside.L_lib_29476.fin hN hE 5152938 1114960 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 969381 7415130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 969381 7415130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 969381 7415130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 903845 7480666 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 969381 7415130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 969381 7415130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 969381 7415130 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 754424 7372039 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 950944 7408989 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([8, 9] : List ℕ) (M.getD 19 []) (by have h3 := (hM 19 (by norm_num)).2.2; have h4 : ([8, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 19 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 870581 1180480 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 829610 7558485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 884908 1180496 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 819368 7558485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 852144 1180480 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 950432 7409501 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 950496 1049344 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 950432 7409501 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 871605 1180480 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 829610 7558485 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 831658 7556437 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 827560 7558486 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 911531 1180496 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 950432 7409501 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 884896 7482714 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 950432 7409501 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 950432 7408989 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 1920181 2229056 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 2968757 1180480 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 5015725 1262416 (by decide +kernel)
  · exact (hwne rfl).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 830122 7558485 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 832170 7556437 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 828072 7558486 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29476.ex ([3, 14] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 789157 7599450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · exact (hwne rfl).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 789157 7599450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 789157 7599450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 789157 7599450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 789157 7599450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 793253 7595354 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7552342 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 821925 7566682 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 789157 7599450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 789157 7599450 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
      exact PEqualNP.Outside.L_lib_29476.fin hN hE 836264 7550294 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 950944 7408989 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 885408 7482714 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 950944 7408989 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 950944 7408989 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 950944 7408989 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 1999520 6372698 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 3048096 5324122 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29476.consE hwM hE
    exact PEqualNP.Outside.L_lib_29476.fin hN hE 5022378 1264981 (by decide +kernel)

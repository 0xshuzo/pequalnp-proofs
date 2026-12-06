import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29233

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

end PEqualNP.Outside.L_lib_29233

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_29233 : (let N : List (List ℕ) := [[7, 8], [10, 11], [3, 13], [4, 14], [5, 15], [6, 16], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3, 11, 12], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 17 → ∀ w ∈ ([[7, 8], [10, 11], [3, 13], [4, 14], [5, 15], [6, 16], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3, 11, 12], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
  interval_cases w
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)
  · exact (hwK (by decide)).elim
  · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5379 125692 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 6275 124796 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9351 121720 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117753 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117753 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 75687 55384 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13382 117689 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13446 117625 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13574 117497 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 10118 120952 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117753 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 15366 115705 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117753 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 92071 39000 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46406 84665 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 22632 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5122 125949 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 37970 93101 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71459 51420 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71587 51292 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71459 51420 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71331 51548 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71075 51804 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 48023 83048 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71587 59480 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 70947 51288 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 6242 124829 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 55320 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117721 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117721 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9318 121753 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13382 117689 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13446 117593 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13574 117465 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 55320 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117721 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 15366 115673 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117721 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25958 105113 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46406 84665 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 75559 55320 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5186 125885 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5250 125821 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5378 125693 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5634 125437 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5122 125949 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 7170 123901 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 46930 84141 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 14] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 63314 67725 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 34908 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 34904 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87843 35036 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87715 35164 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87459 35416 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 48023 83048 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 43096 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 34904 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101273 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 23138 99741 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9607 55320 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9318 121753 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9286 121785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9350 121721 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9478 121593 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 10086 55320 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 11590 119481 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 13638 117433 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 25958 105113 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46342 68345 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 55320 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 108957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 13703 51224 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9318 121753 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9286 121785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9350 121721 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9478 121593 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 79655 51224 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 11590 119481 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 13638 117433 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 71655 51224 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 95526 35545 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30659 100412 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30663 100408 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30023 101048 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29895 101176 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30151 100920 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 40919 90152 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30663 100408 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 22018 109053 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 30022 101049 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 22338 108733 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 29830 101209 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 30022 101049 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 30466 100573 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 106487 24584 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 81911 49160 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 91462 6841 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25894 105177 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25894 105177 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 91462 38968 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25766 105305 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25894 105177 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30498 100573 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 106455 24616 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 87939 34872 (by decide +kernel)
                · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1126 129945 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1094 129977 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1862 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125945 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83238 39641 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 22403 100412 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17735 105144 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17607 105272 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17863 105016 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 112696 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 104504 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17734 105145 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17734 105145 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17734 105145 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17542 105305 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17734 105145 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 22274 100573 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 25862 105177 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 81911 49160 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 95558 35513 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29986 101081 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29990 101081 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 95302 34872 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29862 101209 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29986 101081 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30498 100573 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29986 101081 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83847 38968 (by decide +kernel)
                · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 34118 72377 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 66886 55961 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46406 68281 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 79751 51224 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 131059 12 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 63314 67757 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 54802 68045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101273 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 23138 99741 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 54802 68045 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 108957 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 54802 68045 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 67981 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 67981 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 130547 524 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 130039 1032 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 129015 2056 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 126967 4104 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 122867 8204 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 67741 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21858 67741 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 55138 67741 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30354 100685 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30546 100525 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 32082 98989 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 55138 67741 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 63314 67725 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 46930 84141 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112466 18605 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18540 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18536 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18552 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18536 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71427 18668 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71299 18796 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71043 19052 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 72579 33880 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18536 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9351 121720 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9254 121817 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9286 121785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9350 121721 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9478 121593 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 10119 120952 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 12167 118888 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 13574 117497 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 26535 104536 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42310 88761 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 22632 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 26728 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18536 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 34904 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9351 121720 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9254 121817 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9286 121785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9350 121721 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9478 121593 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 10119 120952 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 12167 118888 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 14215 116840 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 26535 104536 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42310 88761 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 112450 18573 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 55320 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 44951 86120 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 55320 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 107782 23289 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 75014 56025 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112402 18669 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 74886 56153 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 75014 56025 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 79618 51421 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 107782 23289 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 107782 23289 (by decide +kernel)
                · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 112450 18573 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 49079 81992 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 112450 18573 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 112322 18701 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 111938 19085 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 104258 26765 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 16311 114760 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 49079 81992 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112595 18476 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 104387 18488 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71490 18605 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71362 18733 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71043 18988 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 26664 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 34872 (by decide +kernel)
      · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5379 125692 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 6275 124796 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 6019 51224 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46230 84841 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46358 84713 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 42902 88168 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 48150 82921 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 6019 51224 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 108439 22632 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5122 125949 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 37970 93101 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 6242 124829 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5186 125885 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5250 125821 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5378 125693 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5634 125437 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5122 125949 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 7170 123901 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 46930 84141 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 22626 100253 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 46102 84969 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 109469 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 14] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 58646 72393 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 55138 67741 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 68509 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 13767 51224 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 13798 51224 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 13766 51224 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9350 121721 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9478 121593 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 14150 51224 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 11526 119529 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 13574 117481 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
              interval_cases w
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 91430 6873 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 91430 6873 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 26055 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 26566 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 26566 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 26054 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 26054 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 26054 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 26566 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 26566 104504 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 81911 49160 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 128322 2237 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9398 121673 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9526 121545 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 30498 100573 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 81879 49192 (by decide +kernel)
                  · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 91302 7001 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 91430 6873 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 96034 2269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 91430 6873 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 16343 114728 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
              interval_cases w
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 87842 2269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 128294 2777 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 47046 67640 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 128674 2397 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 87842 2269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 87842 2269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 128802 2269 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 16343 114728 (by decide +kernel)
              · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 79751 51224 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9366 121705 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9494 121577 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 68509 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 11286 119785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 13703 18456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 107943 22552 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 111975 18456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9350 121721 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9478 121593 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 46918 18456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 11270 119785 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117737 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 71655 18456 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 87842 35037 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 30659 100412 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 30663 100408 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 29955 101052 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 29827 101180 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 30083 100924 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 40919 90152 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 30663 100408 (by decide +kernel)
                  · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 21506 109561 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29702 101369 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 21570 109501 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29830 101209 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29958 101081 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30466 100541 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 106487 24584 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 81911 49160 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 95554 35005 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 1078 129993 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 1078 129993 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 1078 129993 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 1206 129865 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 1334 129737 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 30242 100829 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 106455 24616 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 38198 84681 (by decide +kernel)
                  · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 104359 18456 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 38854 18456 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 34630 22552 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125945 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 75062 23241 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 22403 100412 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 104504 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 21763 101052 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 21635 101180 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 21891 100924 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 112696 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 104504 (by decide +kernel)
                  · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17414 105465 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17414 105465 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 22338 100541 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17542 105305 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17670 105177 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 22274 100541 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25606 105433 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 81911 49160 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 87362 35005 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                  · exact (hwne rfl).elim
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9398 121673 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9526 121545 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 30498 100573 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42294 88777 (by decide +kernel)
                  · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 104231 18456 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 67463 22552 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 112551 18456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 79751 18456 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 68509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 68493 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 54290 68585 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 54290 68553 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 58646 72393 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 58518 72521 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 68493 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 130039 1032 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 129015 2056 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 126967 4104 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 76685 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 67741 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 55138 67741 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 100525 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9366 121705 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9494 121577 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 30546 100525 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 11286 119785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105417 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 55138 67741 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 58646 72393 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 101277 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 46930 84141 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112466 18605 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 70978 51357 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42006 89065 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42006 89065 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 34840 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42006 89065 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42134 88937 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42262 88809 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 71043 51740 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42006 89065 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 44310 86761 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46358 84713 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42006 89065 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 51224 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
            interval_cases w
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 107798 23273 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 107798 23273 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 107798 23273 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 107670 23401 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 107798 23273 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 112402 18669 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 107798 23273 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 107798 23273 (by decide +kernel)
            · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 114675 16396 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 114163 16908 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 106483 24588 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112594 18476 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 104386 18488 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112466 18605 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112338 18733 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71043 18988 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 26664 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 34872 (by decide +kernel)
      · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)
  · exact (hwne rfl).elim
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 43350 87721 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5379 125692 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 6275 124796 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1159 129912 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 37974 93097 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 67495 55384 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1094 129977 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1927 129144 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125945 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 83879 39000 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 38230 92841 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 67463 22632 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5122 125949 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 37970 93101 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71587 51292 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71587 51288 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71459 51420 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71331 51548 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71075 51804 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 48023 83048 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71459 59612 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 70947 51288 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 6242 124829 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 67495 55320 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 37910 93161 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1126 129945 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1094 129977 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 67367 55320 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125913 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 17766 113305 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 38230 92841 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 66918 64153 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5218 125853 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5186 125885 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5250 125821 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5378 125693 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5634 125437 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5122 125949 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 7170 123901 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 46930 84141 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 14] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 67725 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 34908 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 34904 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87843 35036 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87715 35164 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87459 35420 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 48023 83048 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 43096 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 34904 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 100765 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21858 101021 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 23394 99485 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1927 55320 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 37910 93161 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1126 129945 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1094 129977 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1798 55320 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125945 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 17766 113305 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 38150 76537 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 67463 55320 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 108701 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 6023 51224 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 37974 93097 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1126 129945 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1094 129977 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 5894 51224 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125945 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75047 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75047 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75047 55320 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75047 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75111 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75175 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75047 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75559 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75047 55320 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 77095 53272 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 79143 51224 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83238 47833 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 22403 100412 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 104504 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17735 113336 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17607 113464 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17863 113208 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 112696 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 18375 104504 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17734 113337 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17734 113337 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17734 113337 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17542 113497 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17734 113337 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 22274 108765 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 30018 101053 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 81911 49160 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83270 15033 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17702 113369 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17702 113369 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 91399 6200 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17574 113497 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17702 113369 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30498 100573 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29986 101085 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83847 38968 (by decide +kernel)
                · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 50534 80537 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 87971 34908 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 10135 120936 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83879 39000 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 10135 120936 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83239 47832 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83111 47960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83367 47704 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 11159 119912 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 10135 120936 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 10135 120936 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83879 47192 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 10135 120936 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 10135 120936 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 10135 120936 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 62818 67741 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 50534 80537 (by decide +kernel)
              · exact (hwne rfl).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83238 15065 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83238 15065 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42951 71736 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83110 15193 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 83238 15065 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 87842 35037 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 128802 2269 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 16343 114728 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17766 80537 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17510 80665 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17766 80537 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 18790 79513 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17766 80537 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17766 80537 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17766 80537 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42951 22552 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 50534 80537 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 75718 55320 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 38214 76473 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 71559 51224 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 131059 12 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 63314 67757 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 55058 67789 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22242 100637 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21858 101021 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 23394 99485 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 55058 67789 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 108701 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 55058 67789 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 100509 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 67725 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 22114 67981 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21858 68237 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 130039 1032 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 129015 2056 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 126967 4104 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 122867 8204 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 22370 67741 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21858 67741 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 55138 67741 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 29842 101197 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30546 100525 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 32082 98989 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 30034 101037 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 55138 67741 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 63314 67725 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 46418 84653 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71490 51373 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
        interval_cases w
        · exact (hwK (by decide)).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 51308 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18536 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 51320 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18536 (by decide +kernel)
        · exact (hwne rfl).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71427 51420 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71299 51548 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71043 51804 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 72579 33880 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18536 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1159 129912 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 37974 93097 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1062 130009 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1094 129977 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1927 129144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125945 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 18343 104536 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 34134 96937 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 67463 22632 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 59480 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18536 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 51304 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1159 129912 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
          · exact (hwne rfl).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 37974 93097 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1062 130009 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1094 129977 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1927 129144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125945 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 18343 104536 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 34134 96937 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 99670 31369 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 67463 55320 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 44951 86120 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 67463 55320 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 66822 64217 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 66822 64217 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 99606 31465 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 66694 64345 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 66822 64217 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 71426 35037 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112402 18669 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 99590 31481 (by decide +kernel)
                · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 104274 18573 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 49079 81992 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 105847 25224 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 105719 25352 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 105975 25096 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 106487 24584 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 16311 114760 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 49079 81992 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 51244 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 51256 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71491 51372 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71362 51501 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 70978 51885 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71490 59565 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 34872 (by decide +kernel)
      · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([2, 3] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    interval_cases w
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
      interval_cases w
      · exact (hwK (by decide)).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · exact (hwne rfl).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5379 125692 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 6275 124796 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 9367 121704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 38851 18456 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13398 117673 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13462 117609 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13590 117481 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 10135 120936 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 15382 115689 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 38851 18456 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 75671 22632 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5251 125820 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5122 125949 (by decide +kernel)
    · exact (hwK (by decide)).elim
    · exact (hwK (by decide)).elim
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 37970 93101 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 38754 84125 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 38754 84125 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13398 117673 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13462 117609 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13590 117481 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5474 84637 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 15382 115689 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 5986 84125 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 38754 84125 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5186 125885 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5250 125821 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5378 125693 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5634 125437 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 5122 125949 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 7170 123901 (by decide +kernel)
    · exact (hwne rfl).elim
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 46930 84141 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 68509 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 68509 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9302 121769 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9366 121705 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9494 121577 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 54370 68253 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 11286 119785 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 14] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105417 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
          interval_cases w
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 79015 18456 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 46182 18456 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9286 121785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9350 121705 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9478 121577 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 14182 18456 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 11270 119785 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117737 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 6119 18456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
            · exact (hwne rfl).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 70966 60105 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 21699 109372 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 21699 109368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 21827 109240 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 21699 109368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 21699 109368 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 40919 90152 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 21699 109368 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 21506 109561 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 29702 101369 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 21570 109497 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 21634 109401 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 21762 109273 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 22018 109021 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 106487 24584 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 54338 76733 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 96066 2237 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 1078 129993 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 1078 129993 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 1078 129993 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 1206 129865 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 1334 129737 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30498 100573 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 106455 24616 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 96007 34872 (by decide +kernel)
                · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 38886 18456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1094 129977 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1158 129913 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1286 129785 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 5990 18456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 1030 130041 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 3078 127993 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 5126 125945 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                interval_cases w
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 75062 56009 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 29891 101180 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25799 105272 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25927 105144 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25799 105272 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25799 105272 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 17607 113464 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 25799 105272 (by decide +kernel)
                · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17414 105465 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 17414 105465 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 25670 105401 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 25734 105305 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 25862 105177 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 30530 100541 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 25606 105433 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 63298 67773 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 128834 2237 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                · exact (hwne rfl).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 9398 121673 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 9526 121545 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 30498 100573 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 92039 38968 (by decide +kernel)
                · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 38758 18456 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 104294 18456 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 47047 18456 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 112583 18456 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21522 101325 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105449 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105449 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105417 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105417 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105417 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 130039 1032 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 129015 2056 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 126967 4104 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 21522 109513 (by decide +kernel)
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105417 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 25622 105417 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 21602 68509 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      exact PEqualNP.Outside.L_lib_29233.fin hN hE 46930 84141 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 15] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
      interval_cases w
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 104258 18589 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 104355 18456 (by decide +kernel)
      · exact (hwne rfl).elim
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9302 121769 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9366 121705 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9494 121577 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 103874 18972 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 11286 119785 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 13334 117737 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 9238 121833 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        exact PEqualNP.Outside.L_lib_29233.fin hN hE 71490 18589 (by decide +kernel)
      · exact (hwK (by decide)).elim
      · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([6, 16] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 16] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        interval_cases w
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 75094 55977 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          interval_cases w
          · exact (hwK (by decide)).elim
          · exact (hwK (by decide)).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 79763 18540 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75671 22632 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18552 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75671 22632 (by decide +kernel)
          · exact (hwne rfl).elim
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75031 56040 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 74903 56168 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75159 55912 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 76695 21608 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75671 22632 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75671 22632 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 71571 26728 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75671 22632 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            exact PEqualNP.Outside.L_lib_29233.fin hN hE 75671 55400 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([3, 4] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            interval_cases w
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9351 121704 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · exact (hwK (by decide)).elim
            · exact (hwK (by decide)).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9254 121817 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9286 121769 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9350 121705 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9478 121577 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 10119 120936 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 9222 121849 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 11270 119785 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 13318 117737 (by decide +kernel)
            · exact (hwne rfl).elim
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 25638 105433 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              exact PEqualNP.Outside.L_lib_29233.fin hN hE 42919 88152 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              interval_cases w
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 9270 121801 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([5, 6] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
                interval_cases w
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 55320 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · exact (hwK (by decide)).elim
                · exact (hwK (by decide)).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 44951 86120 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 46999 84072 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 42903 88168 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  exact PEqualNP.Outside.L_lib_29233.fin hN hE 75655 55320 (by decide +kernel)
                · exact (hwne rfl).elim
                · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_29233.ex ([0, 6] : List ℕ) (M.getD 16 []) (by have h3 := (hM 16 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 16 (by norm_num)).2.1 w hwM
                  interval_cases w
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 75030 56041 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 75030 56041 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 75030 56041 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · exact (hwK (by decide)).elim
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 74902 56169 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 75030 56041 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 79618 51421 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 48087 82984 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 47063 84008 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 45015 86056 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 75030 56041 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 49111 81960 (by decide +kernel)
                  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                    exact PEqualNP.Outside.L_lib_29233.fin hN hE 112402 18669 (by decide +kernel)
                  · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 112563 18444 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 114679 16392 (by decide +kernel)
              · exact (hwK (by decide)).elim
              · exact (hwK (by decide)).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 49079 81992 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 15671 115400 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 15543 115528 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 15799 115272 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 113655 17416 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 112631 18440 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 110583 20488 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 104371 26632 (by decide +kernel)
              · exact (hwne rfl).elim
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 16311 114760 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
                exact PEqualNP.Outside.L_lib_29233.fin hN hE 49079 81992 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 79763 18476 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71555 18488 (by decide +kernel)
        · exact (hwne rfl).elim
        · exact (hwK (by decide)).elim
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 81239 49832 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 81111 49960 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 81367 49704 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 113623 17448 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 112599 18472 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 110551 20520 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 71571 26664 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 114647 16424 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
          exact PEqualNP.Outside.L_lib_29233.fin hN hE 81879 49192 (by decide +kernel)
        · exact (hwK (by decide)).elim
  · have hE := PEqualNP.Outside.L_lib_29233.consE hwM hE
    exact PEqualNP.Outside.L_lib_29233.fin hN hE 42070 89001 (by decide +kernel)

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30140

def ok (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

def dj (n A B : ℕ) : Bool := (List.range n).all (fun u => !(A.testBit u && B.testBit u))

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem C {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (hw : w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) : ∀ a b, (a, b) ∈ (v, w) :: E → b ∈ M.getD a [] := by
  intro a b h
  rcases List.mem_cons.mp h with h | h
  · cases h; exact hw
  · exact hE a b h

def okv (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A v : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || u == v || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

theorem stepOk {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {A : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hok : ok n N E A = true) :
    ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
  intro u hu hA
  have h1 := hok
  simp only [ok, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 u hu
  simp only [hA, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h2
  obtain ⟨w, hw, hAw, hm⟩ := h2
  exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩

theorem stepOkv {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {A v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n)
    (hwA : A.testBit w = true) (hok : okv n N E A v = true) :
    ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [] := by
  intro u hu hA
  by_cases huv : u = v
  · subst huv; exact ⟨w, hwl, hwA, hw⟩
  have h1 := hok
  simp only [okv, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 u hu
  simp only [hA, Bool.not_true, Bool.false_or, beq_iff_eq, huv, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, false_or] at h2
  obtain ⟨w, hw, hAw, hm⟩ := h2
  exact ⟨w, hw, hAw, hm.elim (hN u hu w) (hE u w)⟩

theorem walk (M : List (List ℕ)) (n : ℕ) (A s0 : ℕ)
    (step : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [])
    (hs : A.testBit s0 = true) (hs0 : s0 < n) :
    ∃ p : ℕ → ℕ, p 0 = s0 ∧ (∀ i, p i < n ∧ A.testBit (p i) = true) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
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

theorem G {M : List (List ℕ)} {n : ℕ} {s0 t0 A B : ℕ}
    (sA : ∀ u, u < n → A.testBit u = true → ∃ w, w < n ∧ A.testBit w = true ∧ w ∈ M.getD u [])
    (sB : ∀ u, u < n → B.testBit u = true → ∃ w, w < n ∧ B.testBit w = true ∧ w ∈ M.getD u [])
    (hall : (dj n A B && A.testBit s0 && B.testBit t0 && decide (s0 < n) && decide (t0 < n)) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩ := hall
  obtain ⟨p, hp0, hpA, hpM⟩ := walk M n A s0 sA h1 h3
  obtain ⟨q, hq0, hqB, hqM⟩ := walk M n B t0 sB h2 h4
  refine ⟨p, q, hp0, hq0, fun i => ⟨hpM i, hqM i⟩, fun i j hij => ?_⟩
  simp only [dj, List.all_eq_true, List.mem_range] at hd
  have h5 := hd (p i) (hpA i).1
  have h6 := (hpA i).2
  have h7 := (hqB j).2
  rw [hij] at h5 h6
  simp [h6, h7] at h5

theorem F {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (A B : ℕ)
    (hall : (ok n N E A && ok n N E B && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOk hN hE hall.1.1) (stepOk hN hE hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

theorem FA {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n) (A B : ℕ)
    (hwA : A.testBit w = true)
    (hall : (okv n N E A v && ok n N E B && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOkv hN hE hw hwl hwA hall.1.1) (stepOk hN hE hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

theorem FB {M N : List (List ℕ)} {n : ℕ} {E : List (ℕ × ℕ)} {s0 t0 v w : ℕ}
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hE : ∀ a b, (a, b) ∈ E → b ∈ M.getD a []) (hw : w ∈ M.getD v []) (hwl : w < n) (A B : ℕ)
    (hwB : B.testBit w = true)
    (hall : (ok n N E A && okv n N E B v && (dj n A B && A.testBit s0 && B.testBit t0 &&
      decide (s0 < n) && decide (t0 < n))) = true) :
    ∃ p q : ℕ → ℕ, p 0 = s0 ∧ q 0 = t0 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [Bool.and_eq_true] at hall
  exact G (stepOk hN hE hall.1.1) (stepOkv hN hE hw hwl hwB hall.1.2) (by simpa only [Bool.and_eq_true] using hall.2)

end PEqualNP.Outside.L_lib_30140

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30140 : (let N : List (List ℕ) := [[2, 3], [0, 9], [3, 10], [4, 5], [5, 7], [6, 11], [8, 12], [5, 6], [1, 2], [0, 2, 3], [3, 4], [6, 8], [1, 8]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 13 → ∀ w ∈ ([[2, 3], [0, 9], [3, 10], [4, 5], [5, 7], [6, 11], [8, 12], [5, 6], [1, 2], [0, 2, 3], [3, 4], [6, 8], [1, 8]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([4, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 4810 w = true
  · exact PEqualNP.Outside.L_lib_30140.FB hN hE hwM hwlt 3381 4810 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 9 8182 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30140.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([1, 2] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 7664 w = true
    · exact PEqualNP.Outside.L_lib_30140.FB hN hE hwM hwlt 15 7664 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2345 5846 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2345 5846 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30140.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([0, 9] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([0, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 4290 w = true
      · exact PEqualNP.Outside.L_lib_30140.FB hN hE hwM hwlt 3901 4290 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2857 5334 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30140.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([2, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 3 8188 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2865 4302 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2849 4314 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 4163 4020 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30140.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([5, 7] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1045 w = true
          · exact PEqualNP.Outside.L_lib_30140.FA hN hE hwM hwlt 1045 7146 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 1047 7144 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30140.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([3, 4] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 8166 w = true
            · exact PEqualNP.Outside.L_lib_30140.FB hN hE hwM hwlt 25 8166 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 1029 6618 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 5207 2984 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 1301 6378 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 1557 6634 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 3349 4330 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 5143 1000 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 769 7418 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 515 7636 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 3889 4302 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2817 4314 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 4099 1524 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2857 4306 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 13 7666 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 13 7634 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2857 5330 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 13 7634 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30140.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([6, 8] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([6, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 2089 w = true
    · exact PEqualNP.Outside.L_lib_30140.FA hN hE hwM hwlt 2089 6102 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2091 6100 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 3125 5066 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 5967 2224 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 5967 2224 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 2601 5588 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 4943 3248 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 6187 2004 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30140.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 7126 w = true
    · exact PEqualNP.Outside.L_lib_30140.FB hN hE hwM hwlt 1033 7126 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 5 8186 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 1035 6580 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30140.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30140.ex ([6, 11] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 41 w = true
    · exact PEqualNP.Outside.L_lib_30140.FA hN hE hwM hwlt 41 8150 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 43 8148 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 1077 7114 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 8015 176 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 8015 176 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 1333 6858 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 555 7636 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 6991 1200 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30140.F hN (PEqualNP.Outside.L_lib_30140.C hwM hE) 4139 2004 (by decide +kernel)

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30175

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

end PEqualNP.Outside.L_lib_30175

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30175 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [5, 14], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 16 → ∀ w ∈ ([[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [5, 14], [4, 5], [0, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 60325 w = true
  · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5210 60325 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 52117 w = true
    · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 13418 52117 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 58277 w = true
      · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5210 58277 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12320 w = true
        · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12320 33882 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4176 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4176 32775 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30635 34900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32679 32856 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 51668 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 51540 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29867 35668 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31655 33880 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30639 34896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6047 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 58273 w = true
          · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5214 58273 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13350 50137 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13358 50129 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5150 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12326 51161 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13358 52177 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4176 w = true
            · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4176 32775 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 33795 w = true
              · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 4156 33795 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13292 50195 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15276 50259 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 32876 w = true
                · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 32659 32876 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5202 59821 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6228 59307 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5202 59821 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5202 59821 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5202 60333 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6228 58411 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5202 59821 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5202 59821 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5202 59821 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32679 32856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5080 60455 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4952 60583 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4696 60839 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31655 33880 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30639 34896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6047 57440 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4152 32775 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 32775 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 58273 w = true
          · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5214 58273 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5048 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5040 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5150 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6072 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7088 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5040 32775 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 58273 w = true
          · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5214 58273 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4920 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4912 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5150 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5944 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6960 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4912 32775 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5176 32775 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6192 32775 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28712 33815 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12320 w = true
        · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12320 33882 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4184 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4184 61351 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13483 49236 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 49620 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 49492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13483 49748 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31655 33880 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30639 34896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6047 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 49621 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 58273 w = true
          · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5214 58273 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15398 50137 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13358 50129 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5150 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14374 51161 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13358 52177 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4184 w = true
            · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4184 61351 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 61355 w = true
              · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 4180 61355 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 5138 w = true
                · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 5138 60397 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5202 59821 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4188 61347 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12340 33867 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5080 60455 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4952 60583 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4696 60839 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31655 33880 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30639 34896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6047 57440 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 49621 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28728 35847 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14249 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 14249 49238 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29616 35847 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5150 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15273 50262 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5214 58273 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5214 58273 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14249 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 14249 49238 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14136 35015 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5150 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15273 50262 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5214 58273 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5214 58273 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 49621 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 49621 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15914 49621 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28712 33815 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5658 57829 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 6170 w = true
        · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 6170 59365 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4176 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4176 32771 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31643 33892 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4184 61351 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4572 59939 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4444 60067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30875 34660 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5208 60327 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6232 59303 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 24479 41056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12386 34181 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4186 59301 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12384 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12384 32799 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31643 33892 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4184 61351 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4184 61351 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13280 w = true
            · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 13280 32799 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4190 58273 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5080 60455 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5080 60455 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6104 59431 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7128 58407 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7199 58336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31775 33760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4444 60067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30875 34660 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5208 60327 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6232 59303 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12320 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12320 33602 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 12384 w = true
            · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12384 32799 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31675 33860 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32679 32856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32687 32848 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 51668 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 51540 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29867 35668 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31655 33880 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30639 34896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 52181 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12332 50131 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 52181 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12344 34311 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 58273 w = true
            · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 4190 58273 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13225 50262 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29616 33862 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4126 58337 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14249 51286 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15273 50262 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13216 32799 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 58273 w = true
            · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 4190 58273 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13225 50262 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13233 33862 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4126 58337 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14249 51286 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15273 50262 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13088 32799 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 52181 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51157 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28712 34327 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4698 58789 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28690 34181 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28690 34181 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32701 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 32701 32834 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 29605 w = true
        · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 29605 35930 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28728 35847 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 15394 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 15394 49629 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31661 33874 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31677 33858 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31165 34370 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31677 33858 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4120 61415 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5144 60327 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4120 61415 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29720 34886 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 52117 w = true
    · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 13418 52117 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5146 60389 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4120 61415 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5144 60391 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4120 61415 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28688 35269 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 52117 w = true
    · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 13418 52117 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 58277 w = true
      · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5210 58277 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12320 w = true
        · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12320 33882 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4176 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4176 32775 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30635 34900 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32679 32856 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 51668 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 51540 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29867 35668 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29607 35928 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30639 34896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5146 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 51669 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4122 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4122 61413 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4156 32771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12394 36229 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32701 32834 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12332 49363 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12332 50067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32189 33346 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30637 34898 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28690 36229 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12332 50067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32701 32834 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4152 32775 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 32775 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 58273 w = true
          · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5210 58273 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5048 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5040 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4126 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6072 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7088 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5040 32775 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 58273 w = true
          · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5210 58273 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4920 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4912 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4126 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5944 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6960 32775 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4912 32775 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5176 32775 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6192 32775 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28712 32791 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12320 w = true
        · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12320 33882 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4184 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4184 61351 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13483 49236 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 49620 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 49492 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13483 49748 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13416 49175 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30639 34896 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5146 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 49621 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4122 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4122 61413 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4148 32771 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12410 36229 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32701 32834 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12332 49363 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12332 50067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32189 33346 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30637 34898 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28690 36229 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12332 50067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32701 32834 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 49621 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12336 35847 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14249 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 14249 49238 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29616 35910 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4126 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15273 50262 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4190 58273 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4190 58273 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 14249 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 14249 49238 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13233 35910 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4126 58337 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15273 50262 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4190 58273 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4190 58273 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 49621 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 49621 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15402 49621 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28704 33819 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5146 58341 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 4122 w = true
        · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4122 61413 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4176 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4176 32771 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4123 61412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4184 61349 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4123 61412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4123 61412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4123 61412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4123 61412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4123 61412 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 24479 41056 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12386 34181 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4186 61349 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12384 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12384 32799 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4250 61284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4184 61351 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4184 61351 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13280 w = true
            · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 13280 32799 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5210 58273 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5080 60455 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5080 60455 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14312 51223 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7128 58407 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7199 58336 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31775 33760 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4250 61284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4250 61284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4250 61284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4250 61284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12320 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12320 33602 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 12384 w = true
            · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12384 32799 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4890 60516 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32679 32856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32687 32848 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 52180 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13355 52052 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29867 35668 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4890 60516 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30639 34896 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8095 57440 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 52181 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12332 50067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12328 50067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 12344 34693 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 58273 w = true
            · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 4190 58273 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13224 50199 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15288 33799 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4126 58337 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14249 51286 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15272 50199 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13216 32799 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 58273 w = true
            · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 4190 58273 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13225 50262 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15160 33927 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4126 58337 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14249 51286 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15144 50327 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13088 32799 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13352 50067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 50067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28712 33683 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4698 60837 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6234 59301 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28690 34181 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 20506 34181 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 32701 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 32701 32834 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 51669 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 29605 w = true
        · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 29605 35930 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 51669 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 51669 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28720 35847 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13354 51669 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 15392 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 15392 32799 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31677 33858 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31661 33874 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31677 33858 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31165 34370 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14376 51155 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31677 33858 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4120 61415 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 4186 w = true
      · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4186 61349 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5916 57507 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32669 32866 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5144 57507 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5144 58210 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32157 33378 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([3, 11] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 32775 w = true
        · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 5144 32775 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14442 50581 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6234 59301 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5144 58343 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6234 59301 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6234 59301 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6234 59301 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6234 59301 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 34922 w = true
          · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 30613 34922 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5652 59563 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6226 58285 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5652 59563 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5140 60331 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5140 60331 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6738 58797 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5652 59563 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 5652 59563 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6234 59301 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6234 59301 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 24477 41058 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8093 57442 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32669 32866 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4120 61415 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28688 36229 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([6, 15] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 31653 w = true
    · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 31653 33882 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13866 51669 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13352 51415 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([4, 5] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 31621 w = true
      · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 31621 33914 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29706 35317 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 28680 35285 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30282 35253 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 29770 35253 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 33866 w = true
        · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 31669 33866 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 32783 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 32783 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 3] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 5202 w = true
          · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 5202 60333 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6200 59267 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([2, 10] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4178 w = true
            · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4178 61357 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 32771 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 31645 w = true
              · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 31645 33890 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 4176 w = true
                · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 4176 61359 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6228 59307 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32663 32872 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32671 32864 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6612 58411 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6484 59051 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6740 58539 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31647 33888 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6224 59311 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8127 57408 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 16319 49216 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7188 57515 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13418 51605 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 53149 w = true
              · exact PEqualNP.Outside.L_lib_30175.FB hN hE hwM hwlt 12386 53149 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30175.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30175.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 12384 w = true
                · exact PEqualNP.Outside.L_lib_30175.FA hN hE hwM hwlt 12384 32799 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6228 59307 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32663 32872 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4176 61359 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6612 58411 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6484 59051 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6740 58539 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31647 33888 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 14432 32799 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 16319 49216 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32703 32832 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4112 61423 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 30736 32931 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7224 58243 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 58115 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32189 33346 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6226 58285 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 8125 57410 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 16317 49218 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 32701 32834 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6200 59267 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 6200 59267 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31165 34370 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7250 58285 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7101 58434 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15293 50242 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31677 33858 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 61391 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 61391 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 31157 34378 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 4144 61391 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 7093 58442 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 15285 50250 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30175.F hN (PEqualNP.Outside.L_lib_30175.C hwM hE) 13352 51669 (by decide +kernel)

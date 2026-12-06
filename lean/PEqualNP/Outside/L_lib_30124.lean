import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30124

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

end PEqualNP.Outside.L_lib_30124

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30124 : (let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 14 → ∀ w ∈ ([[1, 7], [2, 3], [3, 10], [4, 12], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 5], [0, 6]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 1] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 3924 w = true
  · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 12459 3924 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 131 w = true
    · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 16173 w = true
      · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 210 16173 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16172 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 211 16172 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12458 3925 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 8012 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 8371 8012 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4235 12084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4234 12149 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4234 12149 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3892 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 12491 3892 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4266 12117 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4266 12117 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12458 3925 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16172 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 211 16172 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12458 3925 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 7948 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 211 7948 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4299 12084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4299 12084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4299 12084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4299 12084 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3892 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 12491 3892 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 178 16205 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4266 12117 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 178 16205 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4266 12117 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12458 3925 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8355 348 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 16181 w = true
      · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 194 16181 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 16189 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 12458 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 12458 3925 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 195 16180 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 195 16180 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 195 16180 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 195 16180 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 195 16180 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 195 16180 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3292 13091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3292 13091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1240 13091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 348 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4328 770 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3804 12579 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3804 12579 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3207 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 3207 12648 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11431 344 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3223 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 3223 12648 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3782 4376 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12971 3348 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3735 12648 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3302 4376 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11415 4456 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 218 3844 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3717 12664 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15527 344 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11399 4440 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 16045 338 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3804 12579 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15021 322 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 640 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15740 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 15655 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 728 15655 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12985 3398 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3207 13176 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4330 3844 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 348 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11415 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 11415 4968 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 705 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4840 3348 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4330 3860 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 705 4380 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 135 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 135 16248 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 16041 342 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1752 12583 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11953 326 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1752 12583 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3291 772 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13993 2390 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1752 12583 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1752 12583 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 13607 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 2776 13607 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15017 1366 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15017 1350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1159 15224 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2267 1796 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 348 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8833 4462 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12973 3410 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12973 3410 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3804 12579 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3804 12579 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1240 13091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2268 13091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 348 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12520 770 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 643 15740 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 3203 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 3203 13180 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 3844 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11427 348 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3219 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 3219 13164 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3266 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3266 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3266 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3731 12652 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3299 4892 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11411 4972 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 3844 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3715 12668 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15523 348 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11395 4956 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 3844 w = true
      · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 219 3844 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10403 348 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 2195 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 2195 14188 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2242 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2242 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2242 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2707 13676 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3219 13164 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2275 5916 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10387 5996 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 14499 348 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10371 5996 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12451 348 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 8060 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 4235 w = true
    · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4235 12148 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 131 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8371 5900 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 243 7948 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 243 7948 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3324 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3324 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 240 16143 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 770 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 640 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 752 15631 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15503 880 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3824 12559 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3824 12559 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7311 9072 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3312 13071 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2288 14095 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8416 770 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 643 15740 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11443 4876 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10419 5900 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3852 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 12451 3852 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4242 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4242 364 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4243 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 9580 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12435 3948 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4242 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4242 364 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4243 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 9580 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12435 1900 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8331 3956 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 3956 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11445 4938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8369 4938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 284 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 193 284 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 287 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 286 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16228 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4344 11527 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4344 11527 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 8508 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 193 8508 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 16182 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 12085 w = true
              · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4298 12085 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 770 w = true
                · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 15613 770 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 771 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 146 16237 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12450 3933 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 16189 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 130 16253 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3282 13101 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2258 13101 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4290 12093 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 8963 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12458 3925 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 138 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 138 16245 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 271 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 268 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8362 8021 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 202 16181 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 268 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 714 15669 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4336 9999 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4336 12047 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4336 9999 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 16180 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 16180 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 16180 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 16180 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 16159 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 16159 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 16159 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 16159 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 16159 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 640 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11953 4430 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 15519 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 15519 864 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 736 3348 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4298 3860 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11953 4430 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10929 4430 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 2398 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11441 4942 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10417 4938 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 8058 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3316 13067 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 240 16143 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 16143 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 640 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11511 4872 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 752 15631 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 736 15631 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3824 12559 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3824 12559 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11519 4864 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3312 13067 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2288 14091 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 8058 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4747 11636 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 131 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8371 5900 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 227 7948 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8387 5900 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3324 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5256 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 240 16143 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 770 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 640 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 752 15631 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15503 880 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 135 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 135 16248 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7306 9076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7818 8548 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7818 8548 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7818 8548 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7307 9060 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5768 10583 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 139 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 143 16240 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9897 4438 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11953 334 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7920 8463 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3722 12644 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7920 8463 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7818 8548 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2800 13583 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7311 9072 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7400 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2288 14091 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8416 770 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 643 15740 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3219 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 3219 13164 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12459 3860 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16228 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3202 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3202 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12459 3860 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3731 12652 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12132 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4251 12132 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13180 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13180 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13180 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7299 9084 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11411 4972 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10419 5900 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3852 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 12451 3852 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4242 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4242 364 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4243 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 9580 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12435 1900 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4242 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4242 364 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4243 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 9580 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12435 1900 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8331 3956 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 3956 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 131 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 211 7948 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 227 7948 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8387 7948 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3324 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6280 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 240 16143 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 224 770 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 640 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 752 15631 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15503 880 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 135 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 135 16248 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7306 9076 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7818 8548 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7818 8548 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7818 8548 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7307 9060 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13993 2390 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 139 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 143 16240 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9897 6486 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11953 334 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7920 8463 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3722 12644 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7920 8463 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7818 8548 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 9479 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 2800 9479 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6282 10100 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6792 9511 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6792 9575 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1159 15224 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6283 10100 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 139 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 143 16240 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10921 5462 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10929 334 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2800 9487 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1167 15216 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2696 13607 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2800 9487 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7311 9072 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7400 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2288 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8416 770 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 643 15740 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 10100 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 6283 10100 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3219 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 3219 13164 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5346 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5346 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5346 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3731 12652 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 12132 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4251 12132 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13180 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13180 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13180 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7299 9084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8347 5988 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3860 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4331 3860 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2195 13164 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2195 13164 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16228 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2178 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2178 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2195 13164 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12132 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4251 12132 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6275 10108 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10387 5996 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3852 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4307 3852 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4242 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4242 364 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4243 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 9580 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12435 3948 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4242 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4242 364 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4243 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 9580 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15507 876 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8331 3956 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 3956 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12427 3956 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3284 13099 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 208 16175 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 192 16191 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 640 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15742 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 720 15663 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 704 15679 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3792 12591 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2768 13615 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8833 4462 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3284 13099 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2256 14127 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 8030 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 139 w = true
    · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 130 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 130 268 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 131 268 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 211 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 226 268 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 268 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 268 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7380 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 140 16243 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5336 8995 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 225 268 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 268 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 640 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 7508 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11439 4944 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 737 268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 705 268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8367 8016 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9391 6992 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 143 16240 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3215 13168 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1165 15218 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2189 13170 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4316 8995 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 268 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 642 7508 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7379 780 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6355 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4307 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 268 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8363 8020 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 16181 w = true
      · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 202 16181 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 130 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 130 16253 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 131 16252 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 210 16173 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8355 8020 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 16189 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7380 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7404 8963 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4304 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 8963 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 770 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7892 259 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7892 258 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3286 12585 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 16045 338 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7892 8483 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13997 322 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 640 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 7508 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3286 13097 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8881 334 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3286 13097 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 11423 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 11423 4960 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4832 3348 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8427 3860 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7318 9065 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11953 334 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10929 334 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3286 13097 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3286 13097 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12973 3410 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13997 2386 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3286 12585 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7892 8451 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7376 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6352 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 8963 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12512 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 642 7508 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3282 13101 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2258 13101 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4242 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4242 333 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 285 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4754 9581 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 10013 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6290 10093 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 10013 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 8044 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 16180 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 203 16180 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12458 3925 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12458 3925 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12458 3925 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 130 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 130 268 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 131 268 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4307 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 226 268 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 268 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 268 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7380 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7388 8995 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4336 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 225 268 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 268 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 640 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 7508 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15607 776 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 8495 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 737 268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 705 268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6896 9487 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 8495 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8833 268 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7400 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6352 10027 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4304 12075 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 268 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 642 7508 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3283 780 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2259 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4307 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 268 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 650 7508 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 131 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2259 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8355 4956 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 195 3852 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7380 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1160 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4304 10031 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 770 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 640 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 7508 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11439 4944 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1163 15216 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 134 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 134 8016 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 263 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 8487 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 260 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1163 15220 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 8455 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9391 6992 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3215 13168 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7376 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3209 13170 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12512 770 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 642 7508 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3219 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 3219 13164 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4331 3860 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16228 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3202 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3202 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4331 3860 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3731 12652 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3203 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 3203 13180 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8379 3844 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11427 4956 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11491 4892 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8379 3844 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3715 12668 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12461 3922 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3922 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4240 12075 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 12043 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 12043 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 640 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11503 4880 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1163 15216 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1163 15216 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 16033 350 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1167 15216 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1167 15216 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3215 13168 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15521 858 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6288 10027 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4240 10059 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15521 862 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11395 4988 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11411 4972 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2259 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12467 1804 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 4972 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 131 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4339 2828 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8355 4956 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 195 2828 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7380 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2184 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6360 8995 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 770 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7892 259 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7892 258 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14071 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 14071 2312 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2186 13668 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11951 4432 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7892 8483 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3214 12640 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 640 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 7508 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11439 4944 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3211 13168 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 134 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 134 8016 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 263 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3210 13172 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 8487 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3210 13156 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 260 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2186 13156 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13993 2390 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3722 12644 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7888 8455 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1159 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 1159 15224 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2696 13623 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6864 9511 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2696 13671 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6864 1284 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2187 14180 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2696 13607 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6864 9479 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3215 13168 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12973 3410 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13997 2386 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3214 12640 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3727 12656 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7376 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6352 770 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12512 770 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 642 7508 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 14196 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 2187 14196 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3860 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4331 3860 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2195 13164 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2195 13164 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16228 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2178 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2178 284 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2195 13164 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3844 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 8379 3844 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10403 4956 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2275 4892 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12461 2898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 2898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4240 11114 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4336 11023 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 11023 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 640 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 15743 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11503 4880 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3211 13152 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3211 13152 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 16033 350 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15009 1374 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3215 13152 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3215 13168 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13481 2898 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 14497 1886 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4320 11019 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 14497 858 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10371 4988 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10387 4972 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12451 3852 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 4972 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8363 8020 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([6, 13] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([6, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 4267 w = true
    · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4267 12116 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 316 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 770 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 15613 770 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 771 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5292 9043 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4235 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4235 12148 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7308 8995 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 13131 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 4874 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 4874 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7308 8995 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7308 8995 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 13067 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 130 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4268 12115 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5292 11091 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 139 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 140 16243 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 172 16211 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 9035 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 778 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 778 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1164 15219 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3244 13139 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 8971 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 316 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 209 5932 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 316 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 640 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 11604 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7343 9040 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4271 12112 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5295 11088 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3281 4908 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3281 4910 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 316 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 4235 w = true
      · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4235 12148 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 130 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 130 316 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 131 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 316 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3260 8963 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 176 16207 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 316 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 640 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 11604 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 316 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 689 15692 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 4364 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3761 12620 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3248 13071 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3248 13071 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 642 11604 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3251 13132 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2227 13132 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12108 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4275 12108 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4243 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4243 9068 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 8556 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16149 w = true
              · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 234 16149 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4306 10029 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4306 10029 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 8362 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 8362 8021 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 316 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4299 3892 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 4874 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 176 16207 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 316 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 640 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 11604 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11511 4872 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 689 15692 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 4364 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3761 12620 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11519 4864 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3249 13130 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3253 13130 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 316 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4746 11604 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 130 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 130 316 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 131 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 316 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5256 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 176 16207 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 316 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 640 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 11604 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 316 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 689 15692 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 134 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 134 12112 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 263 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 183 16200 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 183 16200 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3760 8516 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 260 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 186 9028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2230 14152 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 139 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 268 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11945 4438 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4278 12104 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 268 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3210 13156 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6326 10056 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 186 9028 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2736 13583 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11472 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2224 14091 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 642 11604 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16196 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 187 16196 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3202 316 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 155 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3298 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3298 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 667 15716 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3219 13164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3219 13164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4251 12132 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16165 w = true
              · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 218 16165 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3298 13085 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3298 13085 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 11426 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 11426 349 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3283 13100 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3299 13084 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11938 349 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15522 349 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3202 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2227 14156 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12108 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4275 12108 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4243 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4243 9068 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 8556 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16149 w = true
              · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 234 16149 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4306 10029 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4306 10029 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 8362 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 8362 8021 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 316 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 130 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 130 316 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 131 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 179 16204 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 194 316 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6280 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 176 16207 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 316 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 640 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 11604 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 316 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 689 15692 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 134 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 134 12112 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 263 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 183 16200 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 183 16200 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3760 8516 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 260 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6282 9060 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13993 2390 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 139 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 268 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9897 6486 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3760 8524 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 268 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3210 13156 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6326 10056 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7306 9060 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1159 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 1159 15224 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1207 15176 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1207 15176 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2736 9540 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10960 1284 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6282 10084 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 139 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2736 268 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10921 5462 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5303 11080 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2736 268 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1163 15216 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2187 14180 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2736 9548 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2746 9540 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11472 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10448 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 642 11604 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1154 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 1154 316 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6283 10084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1203 15180 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1203 15180 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1218 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6283 10084 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1666 6412 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 16196 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 187 16196 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 316 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3202 316 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 155 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3298 284 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3298 284 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 667 15716 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3219 13164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3219 13164 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4251 12132 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 16165 w = true
                · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 218 16165 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3298 13085 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3298 13085 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 8346 w = true
                  · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 8346 8037 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3202 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9347 316 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16196 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 187 16196 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 316 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2178 316 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 155 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2274 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2274 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 667 15716 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3219 13164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2195 13164 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4251 12132 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16165 w = true
              · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 218 16165 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2274 13085 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2274 13085 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 10402 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 10402 349 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2259 13100 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2275 13084 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 219 16164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10914 349 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11426 349 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 14498 349 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2178 316 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 12108 w = true
          · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4275 12108 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4243 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4243 9068 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4322 284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4755 8556 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7315 9068 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6291 9068 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 7] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 16149 w = true
              · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 234 16149 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4306 10029 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4306 10029 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([0, 6] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 8362 w = true
                · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 8362 8021 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 235 16148 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 139 16244 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8323 316 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12427 3892 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 316 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 4906 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8401 4906 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 316 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 640 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 11604 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 316 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11479 4904 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 721 5420 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15583 800 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8896 3380 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 4396 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2769 4396 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11487 4896 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8896 3380 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3281 4906 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10449 4906 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 316 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4778 11604 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 10453 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 10453 5930 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 131 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7340 9043 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4874 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 11476 4874 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 4875 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3250 12620 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3250 12620 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4234 12116 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7308 9074 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7308 9074 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3250 12620 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7340 9027 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12461 3922 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5292 11090 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 139 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 140 16243 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1196 15187 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 9035 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 778 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 778 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1164 15219 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3244 13138 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7346 9036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3260 9026 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12453 858 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3258 9028 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3258 9028 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12453 3930 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 209 5932 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8385 5930 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 640 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 11604 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7343 9040 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 134 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 134 12112 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 263 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7338 9044 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 155 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 155 13156 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12971 3348 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12527 3856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12527 3856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12527 3856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12527 3856 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4762 8548 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9881 4454 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7850 8516 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 260 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3259 9028 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5800 10583 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 139 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 268 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1705 14676 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3760 8524 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 268 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3754 12628 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7856 8524 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7850 8516 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5295 11088 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 3876 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4315 3876 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3201 13162 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 131 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5293 9042 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3234 13148 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7336 9042 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11472 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11472 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13164 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3234 13148 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7330 9052 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 5288 11090 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 155 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3265 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3265 284 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 667 15716 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3217 13162 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3217 13162 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4250 12100 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11413 4970 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3232 13147 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7328 9051 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11393 894 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10449 5932 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 3892 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 8] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 129 16254 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 10052 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 6314 10052 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1157 15226 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 131 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7340 9042 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4235 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4235 12148 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3250 13132 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3250 13132 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 4874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 4874 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2226 14156 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6284 10098 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3250 13132 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 9026 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13485 2898 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 139 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 140 16243 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3244 13139 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 9035 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 778 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11476 778 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1164 15219 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3244 13139 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7346 9036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6316 10066 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6315 10068 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9381 4954 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1156 6954 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13477 2906 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12457 3926 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 209 7980 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8353 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 193 3892 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([1, 2] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 640 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 640 11604 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 641 15732 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12969 3414 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7343 9040 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8865 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 15615 768 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 1664 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 1664 6444 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1665 14716 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 10] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([3, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 134 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 134 12112 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 263 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6315 9044 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 1179 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 1179 13156 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12971 3348 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12527 3856 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12527 3856 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12527 3856 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7322 9060 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13977 358 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7856 8519 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 260 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2234 9028 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13993 2390 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 139 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 268 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3752 12631 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3760 8527 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11984 268 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1673 14708 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3752 12631 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6326 10056 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3258 9028 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6315 10068 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6827 9556 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9889 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6335 10048 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 14591 1792 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13985 350 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6335 10048 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 4235 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4235 12148 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3761 12620 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3761 12620 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3761 12620 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4747 11636 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2736 13583 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1159 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 1159 15224 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6282 10100 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6282 10084 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6282 10084 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10960 1284 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6330 10052 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 139 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2736 268 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2728 13655 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6832 9548 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2736 268 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1167 15216 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2696 13607 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7856 8524 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6792 9511 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3761 12620 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12961 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7359 9024 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 10052 w = true
        · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 6315 10052 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1153 15228 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 131 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7336 9043 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 4235 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4235 12148 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3248 13071 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 13131 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 13067 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 13067 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2226 14156 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7304 9011 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 13067 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3252 9027 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11472 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11472 770 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13481 2898 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 139 w = true
            · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3248 268 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3244 13139 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7347 9036 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3248 268 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1161 15218 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3244 13139 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7344 8975 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7340 8963 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6314 10068 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 9377 350 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1153 15228 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 13473 350 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 5] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([4, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 4235 w = true
        · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 4235 12148 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2225 14156 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2225 14156 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2225 14156 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2225 14156 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2225 14156 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([4, 12] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([4, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 139 w = true
          · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 139 16244 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2224 268 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14164 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 2219 14164 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2216 14167 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2217 14166 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6280 10039 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 131 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3245 13138 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7304 9075 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3245 13138 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10448 770 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10448 770 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 3860 w = true
                · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 4331 3860 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3219 13164 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3219 13164 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 16228 w = true
                  · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 155 16228 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13180 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3203 13180 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2179 14204 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2195 14188 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 7316 9066 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 11413 874 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3245 13138 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3245 13138 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6320 9035 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2224 268 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 651 15732 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2224 9995 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 11] : List ℕ) (M.getD 10 []) (by have h3 := (hM 10 (by norm_num)).2.2; have h4 : ([3, 11] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 10 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 14196 w = true
            · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 2187 14196 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2216 14167 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2217 14166 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([2, 3] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 131 w = true
              · exact PEqualNP.Outside.L_lib_30124.FA hN hE hwM hwlt 131 16252 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3213 13170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3213 13170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3213 13170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10448 770 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10448 770 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 1155 15228 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([3, 4] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([3, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 7972 w = true
                · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 219 7972 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3205 13178 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2211 14172 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30124.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30124.ex ([5, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([5, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 3860 w = true
                  · exact PEqualNP.Outside.L_lib_30124.FB hN hE hwM hwlt 12459 3860 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10432 287 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2241 286 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 155 16228 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 155 16228 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 4250 12132 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10385 5998 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3205 13178 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 10369 5998 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3213 13170 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 3213 13170 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 6320 9034 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 2225 14156 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 12449 350 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30124.F hN (PEqualNP.Outside.L_lib_30124.C hwM hE) 8321 3892 (by decide +kernel)

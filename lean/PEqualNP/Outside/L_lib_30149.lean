import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30149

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

end PEqualNP.Outside.L_lib_30149

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30149 : (let N : List (List ℕ) := [[1, 3], [2, 8], [0, 13], [1, 5], [1, 6], [2, 4], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 16 → ∀ w ∈ ([[1, 3], [2, 8], [0, 13], [1, 5], [1, 6], [2, 4], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 2] : List ℕ) (M.getD 12 []) (by have h3 := (hM 12 (by norm_num)).2.2; have h4 : ([0, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
  obtain ⟨hwlt, hwne⟩ := (hM 12 (by norm_num)).2.1 w hwM
  by_cases hwA : Nat.testBit 7168 w = true
  · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 58367 7168 hwA (by decide +kernel)
  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 45 65490 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 3585 w = true
    · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 61950 3585 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 37 65498 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 117 65418 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 37 65498 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 117 65418 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 245 65290 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24702 40705 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24702 40705 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8309 57098 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57461 7946 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24702 40705 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 45 65490 (by decide +kernel)
  · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
    obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 1] : List ℕ) (M.getD 15 []) (by have h3 := (hM 15 (by norm_num)).2.2; have h4 : ([0, 1] : List ℕ).toFinset.card = 2 := (by decide); omega)
    obtain ⟨hwlt, hwne⟩ := (hM 15 (by norm_num)).2.1 w hwM
    by_cases hwA : Nat.testBit 57460 w = true
    · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 57460 3979 hwA (by decide +kernel)
    interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57596 3843 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 827 64708 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 8] : List ℕ) (M.getD 1 []) (by have h3 := (hM 1 (by norm_num)).2.2; have h4 : ([2, 8] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 1 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 7819 w = true
      · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 57716 7819 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 59 65476 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 59 65476 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 251 65284 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 36 w = true
        · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 36 65499 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([1, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 65289 w = true
          · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 54 65289 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24626 35853 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 2] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 65497 w = true
            · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 38 65497 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 240 65291 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24626 35917 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24626 35981 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 44 65491 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 124 65411 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 116 65419 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 244 65291 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 500 65035 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8443 50948 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8955 50436 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8955 56580 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4604 60419 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8955 50436 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8955 50436 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 42244 w = true
        · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 17147 42244 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([1, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 52233 w = true
          · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 8694 52233 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24818 35853 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 2] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 52953 w = true
            · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 8486 52953 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 240 1031 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1017 64518 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4336 58628 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 36 w = true
              · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 36 65499 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 38 65497 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 44 65491 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 124 65411 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 116 65419 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 244 65291 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 500 65035 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8441 50948 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 56326 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4604 60419 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24754 35917 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24626 35981 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8438 53001 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52745 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 56329 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16626 42253 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16635 42756 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17147 48388 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 12796 52227 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 15] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 24692 w = true
        · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 24692 40843 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([1, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 39945 w = true
          · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 25078 39945 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57586 3853 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 3] : List ℕ) (M.getD 0 []) (by have h3 := (hM 0 (by norm_num)).2.2; have h4 : ([1, 3] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 0 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 3585 w = true
            · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 61950 3585 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57586 3845 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 4] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([2, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41 65494 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57378 3925 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 40 1031 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([1, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1045 w = true
                · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 32994 1045 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 56 1031 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 48 1031 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 7] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([2, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 35921 w = true
                  · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 25006 35921 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57450 3989 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 120 65411 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 112 65419 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 881 64654 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 881 64654 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4192 58628 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57450 3221 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49258 12181 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 817 64718 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 817 64718 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 6192 58628 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4144 58628 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49386 12049 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 33002 28437 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25070 35857 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57514 3925 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 809 64710 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 809 64710 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 2] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 36561 w = true
                · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 24878 36561 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 248 1031 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 240 1031 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1009 64526 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4336 58628 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 36 w = true
                  · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 36 65499 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 38 65497 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 44 65491 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 124 65411 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 116 65419 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 244 65291 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 500 65035 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8441 50948 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 56326 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4604 60419 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 41990 w = true
                  · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 17401 41990 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16633 42756 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17401 48134 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 12796 52227 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 6176 58628 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4128 58628 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57514 3157 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49194 12117 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57386 3925 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 4] : List ℕ) (M.getD 5 []) (by have h3 := (hM 5 (by norm_num)).2.2; have h4 : ([2, 4] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 5 (by norm_num)).2.1 w hwM
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | skip
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 33 65502 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57378 3933 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 40 1031 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 6] : List ℕ) (M.getD 4 []) (by have h3 := (hM 4 (by norm_num)).2.2; have h4 : ([1, 6] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 4 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1053 w = true
                · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 32994 1053 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 48 1031 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 7] : List ℕ) (M.getD 6 []) (by have h3 := (hM 6 (by norm_num)).2.2; have h4 : ([2, 7] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 6 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 35929 w = true
                  · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 24998 35929 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57442 3997 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 112 65419 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 881 64654 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 881 64654 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4192 58628 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57442 3229 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49250 12189 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 817 64718 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 817 64718 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 6192 58628 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4144 58628 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49378 12061 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 32994 28445 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25062 35865 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57506 3933 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 801 64718 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 809 64710 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 2] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 36569 w = true
                · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 24870 36569 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 240 1031 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1009 64526 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4336 58628 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 36 w = true
                  · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 36 65499 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 38 65497 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 44 65491 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 124 65411 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 116 65419 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 244 65291 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 500 65035 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8441 50948 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 56326 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4604 60419 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
                · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                  obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
                  obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
                  by_cases hwA : Nat.testBit 41990 w = true
                  · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 17401 41990 hwA (by decide +kernel)
                  interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8700 52227 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16625 42510 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17393 48134 (by decide +kernel)
                  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 12796 52227 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 6176 58628 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4128 58628 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57506 3165 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49186 12125 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57378 3933 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57530 3909 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57394 3973 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24830 36609 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25086 39937 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49394 12033 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 33010 20225 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25086 35841 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57522 3917 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57394 3981 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24822 36617 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25078 36361 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49394 12041 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 33010 20233 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25084 35843 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25084 35843 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25084 35843 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 33018 26372 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 33018 26372 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 33018 32516 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 29180 35843 (by decide +kernel)
    · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
      obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 2] : List ℕ) (M.getD 7 []) (by have h3 := (hM 7 (by norm_num)).2.2; have h4 : ([1, 2] : List ℕ).toFinset.card = 2 := (by decide); omega)
      obtain ⟨hwlt, hwne⟩ := (hM 7 (by norm_num)).2.1 w hwM
      by_cases hwA : Nat.testBit 240 w = true
      · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 240 1031 hwA (by decide +kernel)
      interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 249 65286 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 248 1031 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1017 64518 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 761 64774 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 5] : List ℕ) (M.getD 3 []) (by have h3 := (hM 3 (by norm_num)).2.2; have h4 : ([1, 5] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 3 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 39945 w = true
        · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 25078 39945 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 306 w = true
          · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 306 65229 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 499 65036 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 507 65028 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 498 65037 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 498 65037 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 1010 w = true
            · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 1010 64525 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58108 3331 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58108 3331 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 7154 58381 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 5106 60429 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25586 35853 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25586 35853 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58108 3331 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 2547 62988 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4594 60429 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25074 35853 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25074 35853 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57842 3085 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24870 36057 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24886 36041 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24950 35977 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24822 36617 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25078 36361 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 36 w = true
          · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 36 65499 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 38 65497 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 44 65491 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 54 65481 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 116 65419 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 244 65291 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 500 65033 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 306 w = true
            · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 306 65225 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 499 65036 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 507 65028 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 498 65033 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 498 65033 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 548 w = true
              · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 548 64987 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1010 64521 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 764 64771 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1010 64521 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1010 64521 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1010 64521 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1010 64521 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 7154 58381 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 5106 60429 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58100 3339 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17394 44045 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58100 3339 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 2547 62988 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4594 60425 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8699 50692 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16882 44553 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57850 1540 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25595 1028 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 25595 7172 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4598 60425 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16886 44041 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49654 11273 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 12] : List ℕ) (M.getD 11 []) (by have h3 := (hM 11 (by norm_num)).2.2; have h4 : ([0, 12] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 11 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 3072 w = true
          · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 62463 3072 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 253 61186 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 11268 w = true
            · exact PEqualNP.Outside.L_lib_30149.FB hN hE hwM hwlt 1019 11268 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8444 52995 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 306 w = true
              · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 306 65225 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 499 65036 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 507 65028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 498 65033 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 498 65033 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1010 w = true
                · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 1010 64521 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9206 52233 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8956 52483 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 7154 58381 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 5106 60425 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9206 52233 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58100 3339 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58100 3339 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 2547 62988 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4594 60425 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 36 w = true
                · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 36 65499 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 38 65497 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 44 65491 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 54 65481 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 116 65419 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 244 65291 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 500 65033 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8699 52740 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 52748 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 52748 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4598 60425 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 52748 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 52748 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16891 44548 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49658 11780 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 12790 52233 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 15] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 24828 w = true
              · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 24828 36611 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41462 19465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41206 20233 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41462 19977 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41462 19465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41462 19465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 28916 36619 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 12791 52744 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 62255 3280 (by decide +kernel)
          · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
            obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
            obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
            by_cases hwA : Nat.testBit 8228 w = true
            · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 8228 57307 hwA (by decide +kernel)
            interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8444 52995 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8694 52233 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([2, 9] : List ℕ) (M.getD 8 []) (by have h3 := (hM 8 (by norm_num)).2.2; have h4 : ([2, 9] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 8 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 306 w = true
              · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 306 65225 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 499 65036 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 507 65028 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 498 65033 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 498 65033 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 10] : List ℕ) (M.getD 9 []) (by have h3 := (hM 9 (by norm_num)).2.2; have h4 : ([0, 10] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 9 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 1010 w = true
                · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 1010 64521 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9206 52233 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8956 52483 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 3058 62477 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 5106 60425 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9206 52233 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58100 3339 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 58100 3339 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 2546 62477 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4594 60425 (by decide +kernel)
              · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
                obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
                obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
                by_cases hwA : Nat.testBit 36 w = true
                · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 36 65499 hwA (by decide +kernel)
                interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 38 65497 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 44 65491 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 54 65481 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 116 65419 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 244 65291 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 500 65033 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 50700 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 50700 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 56844 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4598 60425 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 50700 (by decide +kernel)
                · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8691 50700 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16891 42500 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49658 9732 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17403 9220 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17403 15364 (by decide +kernel)
            · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 12790 52233 (by decide +kernel)
            · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
              obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 15] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
              obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
              by_cases hwA : Nat.testBit 24828 w = true
              · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 24828 36611 hwA (by decide +kernel)
              interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41462 19465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41206 20233 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41462 19977 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41462 19465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 41462 19465 (by decide +kernel)
              · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 28916 36619 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 62271 3264 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 62335 3200 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 61695 3840 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 61951 3584 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4607 60928 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 12799 52736 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 29183 36352 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 6384 58884 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4336 58884 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 13] : List ℕ) (M.getD 2 []) (by have h3 := (hM 2 (by norm_num)).2.2; have h4 : ([0, 13] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 2 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 36 w = true
        · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 36 65499 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 44 65491 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 124 65411 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 116 65419 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 244 65291 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8441 50950 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8441 50950 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 56326 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 4348 61187 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 9209 50182 (by decide +kernel)
      · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
        obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([0, 14] : List ℕ) (M.getD 13 []) (by have h3 := (hM 13 (by norm_num)).2.2; have h4 : ([0, 14] : List ℕ).toFinset.card = 2 := (by decide); omega)
        obtain ⟨hwlt, hwne⟩ := (hM 13 (by norm_num)).2.1 w hwM
        by_cases hwA : Nat.testBit 8228 w = true
        · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 8228 57307 hwA (by decide +kernel)
        interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49401 9734 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8444 52995 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8444 52995 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8444 52995 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 8444 52995 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49401 9988 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 49401 9732 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17403 9220 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17403 15364 (by decide +kernel)
        · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 12540 52995 (by decide +kernel)
        · have hE := PEqualNP.Outside.L_lib_30149.C hwM hE
          obtain ⟨w, hwM, hwK⟩ := PEqualNP.Outside.L_lib_30149.ex ([1, 15] : List ℕ) (M.getD 14 []) (by have h3 := (hM 14 (by norm_num)).2.2; have h4 : ([1, 15] : List ℕ).toFinset.card = 2 := (by decide); omega)
          obtain ⟨hwlt, hwne⟩ := (hM 14 (by norm_num)).2.1 w hwM
          by_cases hwA : Nat.testBit 16624 w = true
          · exact PEqualNP.Outside.L_lib_30149.FA hN hE hwM hwlt 16624 1031 hwA (by decide +kernel)
          interval_cases w <;> first | exact (hwK (by decide)).elim | exact (hwne rfl).elim | exact (hwA (by decide)).elim | skip
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17401 41990 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24828 36611 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 16632 1031 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17401 41990 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 17145 41990 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1019 25604 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 22768 42500 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 20720 42500 (by decide +kernel)
          · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 24816 1031 (by decide +kernel)
      · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 33017 25862 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1019 64516 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1019 64516 (by decide +kernel)
    · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 1019 64516 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 45 65490 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 45 65490 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57599 7936 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 57855 7680 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 45 65490 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 45 65490 (by decide +kernel)
  · exact PEqualNP.Outside.L_lib_30149.F hN (PEqualNP.Outside.L_lib_30149.C hwM hE) 45 65490 (by decide +kernel)

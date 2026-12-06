import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30987

def ok (n : ℕ) (N : List (List ℕ)) (E : List (ℕ × ℕ)) (A : ℕ) : Bool :=
  (List.range n).all (fun u => !A.testBit u || (List.range n).any (fun w =>
    A.testBit w && (decide (w ∈ N.getD u []) || decide ((u, w) ∈ E))))

def dj (n A B : ℕ) : Bool := (List.range n).all (fun u => !(A.testBit u && B.testBit u))

theorem ex (K L : List ℕ) (hc : K.toFinset.card < L.toFinset.card) : ∃ w ∈ L, w ∉ K := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ K.toFinset := fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx))
  exact absurd (Finset.card_le_card hs) (by omega)

theorem X {M N : List (List ℕ)} {n v : ℕ} (K : List ℕ)
    (hv : (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) (hK : K.toFinset.card < 3) :
    ∃ w, w ∈ M.getD v [] ∧ w ∉ K ∧ w < n ∧ w ≠ v := by
  obtain ⟨w, hw, hk⟩ := ex K (M.getD v []) (by omega)
  exact ⟨w, hw, hk, hv.2.1 w hw⟩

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

end PEqualNP.Outside.L_lib_30987

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_30987 in
theorem PEqualNP.Outside.L_lib_30987 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 13], [4, 15], [5, 18], [6, 19], [0, 20], [1, 8], [2, 9], [1, 2], [2, 11], [3, 12], [2, 3], [3, 14], [3, 4], [4, 16], [5, 17], [4, 5], [5, 6], [0, 6], [0, 21, 23], [1, 22], [0, 1], [1, 22]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 24 → ∀ w ∈ ([[1, 7], [2, 10], [3, 13], [4, 15], [5, 18], [6, 19], [0, 20], [1, 8], [2, 9], [1, 2], [2, 11], [3, 12], [2, 3], [3, 14], [3, 4], [4, 16], [5, 17], [4, 5], [5, 6], [0, 6], [0, 21, 23], [1, 22], [0, 1], [1, 22]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, m, k, l, e⟩ := X [2, 3] (hM 12 (by norm_num)) (by decide)
  by_cases a0 : Nat.testBit 16153682 w = true
  · exact FB hN hE m l 623533 16153682 a0 (by decide +kernel)
  by_cases a1 : Nat.testBit 16154194 w = true
  · exact FB hN hE m l 623021 16154194 a1 (by decide +kernel)
  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 196608 w = true
    · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 229376 w = true
    · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 15961098 w = true
    · exact FB hN hE m l 816053 15961098 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 15961610 w = true
    · exact FB hN hE m l 815541 15961610 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 15965194 w = true
    · exact FB hN hE m l 811957 15965194 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 15961162 w = true
    · exact FB hN hE m l 816053 15961162 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16223306 w = true
    · exact FB hN hE m l 553909 16223306 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 237576 w = true
    · exact FB hN hE m l 3169523 237576 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 245768 w = true
    · exact FB hN hE m l 1580899 245768 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 237580 w = true
    · exact FB hN hE m l 1056739 237580 a9 (by decide +kernel)
    by_cases a10 : Nat.testBit 237836 w = true
    · exact FB hN hE m l 1580195 237836 a10 (by decide +kernel)
    by_cases a11 : Nat.testBit 237964 w = true
    · exact FB hN hE m l 1580067 237964 a11 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [0, 6] (hM 19 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 524320 w = true
      · exact FA hN hE m l 524320 16252895 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 524336 w = true
      · exact FA hN hE m l 524336 16252879 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 553012 w = true
      · exact FA hN hE m l 553012 16223435 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 553268 w = true
      · exact FA hN hE m l 553268 16223435 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 553524 w = true
      · exact FA hN hE m l 553524 16223435 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 553396 w = true
      · exact FA hN hE m l 553396 16223307 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 548920 w = true
      · exact FA hN hE m l 548920 16227523 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 581940 w = true
      · exact FA hN hE m l 581940 16194755 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 628776 w = true
      · exact FA hN hE m l 628776 16147925 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 629800 w = true
      · exact FA hN hE m l 629800 16146901 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 626218 w = true
      · exact FA hN hE m l 626218 16150997 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 786480 w = true
      · exact FA hN hE m l 786480 15990735 a11 (by decide +kernel)
      by_cases a12 : Nat.testBit 3771434 w = true
      · exact FA hN hE m l 3771434 13005781 a12 (by decide +kernel)
      by_cases a13 : Nat.testBit 9018410 w = true
      · exact FA hN hE m l 9018410 1466837 a13 (by decide +kernel)
      by_cases a14 : Nat.testBit 4820010 w = true
      · exact FA hN hE m l 4820010 418261 a14 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 7369204 w = true
        · exact FA hN hE m l 7369204 8621579 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 14024784 w = true
        · exact FB hN hE m l 2752431 14024784 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 16245596 w = true
        · exact FB hN hE m l 531619 16245596 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 7880816 w = true
        · exact FA hN hE m l 7880816 8627727 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [2, 10] (hM 1 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 9830482 w = true
          · exact FB hN hE m l 6946733 9830482 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 16147026 w = true
          · exact FB hN hE m l 630189 16147026 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 524323 w = true
          · exact FA hN hE m l 524323 16252892 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 524451 w = true
          · exact FA hN hE m l 524451 16252764 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 525219 w = true
          · exact FA hN hE m l 525219 16251996 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 528419 w = true
          · exact FA hN hE m l 528419 16248796 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 530467 w = true
          · exact FA hN hE m l 530467 16246748 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 589859 w = true
          · exact FA hN hE m l 589859 16187356 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 622635 w = true
          · exact FA hN hE m l 622635 16154580 a8 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16148050 w = true
          · exact FB hN hE m l 629165 16148050 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 525347 w = true
          · exact FA hN hE m l 525347 16251868 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 8521603 w = true
          · exact FB hN hE m l 7469172 8521603 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 529443 w = true
          · exact FA hN hE m l 529443 16247772 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 590883 w = true
          · exact FA hN hE m l 590883 16186332 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 623659 w = true
          · exact FA hN hE m l 623659 16153556 a5 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [6, 19] (hM 5 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 48 w = true
      · exact FA hN hE m l 48 16777167 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 28724 w = true
      · exact FA hN hE m l 28724 16748491 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 29236 w = true
      · exact FA hN hE m l 29236 16747722 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 28980 w = true
      · exact FA hN hE m l 28980 16748106 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 29108 w = true
      · exact FA hN hE m l 29108 16747595 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 25013 w = true
      · exact FA hN hE m l 25013 16747594 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 24632 w = true
      · exact FA hN hE m l 24632 16751811 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 32824 w = true
      · exact FA hN hE m l 32824 16719043 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 65568 w = true
      · exact FA hN hE m l 65568 393311 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 104488 w = true
      · exact FA hN hE m l 104488 16671959 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 105512 w = true
      · exact FA hN hE m l 105512 16670935 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 101418 w = true
      · exact FA hN hE m l 101418 16675797 a11 (by decide +kernel)
      by_cases a12 : Nat.testBit 262192 w = true
      · exact FA hN hE m l 262192 16515023 a12 (by decide +kernel)
      by_cases a13 : Nat.testBit 3247146 w = true
      · exact FA hN hE m l 3247146 13005781 a13 (by decide +kernel)
      by_cases a14 : Nat.testBit 4219829 w = true
      · exact FA hN hE m l 4219829 12557386 a14 (by decide +kernel)
      by_cases a15 : Nat.testBit 8490026 w = true
      · exact FA hN hE m l 8490026 8287189 a15 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 6] (hM 19 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 524320 w = true
        · exact FA hN hE m l 524320 393311 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 589856 w = true
        · exact FA hN hE m l 589856 16183134 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 622624 w = true
        · exact FA hN hE m l 622624 393311 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 629802 w = true
        · exact FA hN hE m l 629802 16147413 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 630314 w = true
        · exact FA hN hE m l 630314 16146901 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 622636 w = true
        · exact FA hN hE m l 622636 16153811 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 623404 w = true
        · exact FA hN hE m l 623404 16153811 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 623020 w = true
        · exact FA hN hE m l 623020 16154195 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 630828 w = true
        · exact FA hN hE m l 630828 16146387 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 647212 w = true
        · exact FA hN hE m l 647212 16130003 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 3771434 w = true
        · exact FA hN hE m l 3771434 13005781 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 9018410 w = true
        · exact FA hN hE m l 9018410 1467349 a11 (by decide +kernel)
        by_cases a12 : Nat.testBit 4820010 w = true
        · exact FA hN hE m l 4820010 1467349 a12 (by decide +kernel)
        by_cases a13 : Nat.testBit 655360 w = true
        · exact FB hN hE m l 16121855 655360 a13 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16245596 w = true
          · exact FB hN hE m l 531619 16245596 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 7365108 w = true
          · exact FA hN hE m l 7365108 9149963 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 7369204 w = true
          · exact FA hN hE m l 7369204 9145867 a2 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [2, 10] (hM 1 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16147026 w = true
            · exact FB hN hE m l 630189 16147026 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 524323 w = true
            · exact FA hN hE m l 524323 16252892 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 524451 w = true
            · exact FA hN hE m l 524451 16252764 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 525219 w = true
            · exact FA hN hE m l 525219 16251996 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 528419 w = true
            · exact FA hN hE m l 528419 16248796 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 530467 w = true
            · exact FA hN hE m l 530467 16246748 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 589859 w = true
            · exact FA hN hE m l 589859 16187356 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 622635 w = true
            · exact FA hN hE m l 622635 16154580 a7 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16148050 w = true
            · exact FB hN hE m l 629165 16148050 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 9045891 w = true
            · exact FB hN hE m l 7452780 9045891 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 525347 w = true
            · exact FA hN hE m l 525347 16251868 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 529443 w = true
            · exact FA hN hE m l 529443 16247772 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 590883 w = true
            · exact FA hN hE m l 590883 16186332 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 623659 w = true
            · exact FA hN hE m l 623659 16153556 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16769820 w = true
            · exact FB hN hE m l 7395 16769820 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 16769948 w = true
            · exact FB hN hE m l 7267 16769948 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 16675604 w = true
            · exact FB hN hE m l 101611 16675604 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 13525397 w = true
            · exact FB hN hE m l 3247210 13525397 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 8812566 w = true
            · exact FB hN hE m l 7962728 8812566 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 8805395 w = true
            · exact FB hN hE m l 7970924 8805395 a5 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 917504 w = true
          · exact FB hN hE m l 15859711 917504 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 983040 w = true
          · exact FB hN hE m l 15794175 983040 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 1015808 w = true
          · exact FB hN hE m l 15761407 1015808 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16748042 w = true
          · exact FB hN hE m l 25077 16748042 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16752138 w = true
          · exact FB hN hE m l 25077 16752138 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 13001109 w = true
          · exact FB hN hE m l 3775594 13001109 a5 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 196608 w = true
    · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 229376 w = true
    · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 15961098 w = true
    · exact FB hN hE m l 816053 15961098 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 15961610 w = true
    · exact FB hN hE m l 815541 15961610 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 15965194 w = true
    · exact FB hN hE m l 811957 15965194 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 15961162 w = true
    · exact FB hN hE m l 816053 15961162 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16223306 w = true
    · exact FB hN hE m l 553909 16223306 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 12812685 w = true
    · exact FB hN hE m l 3964530 12812685 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 13336973 w = true
    · exact FB hN hE m l 3440242 13336973 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 12829069 w = true
    · exact FB hN hE m l 3939954 12829069 a9 (by decide +kernel)
    by_cases a10 : Nat.testBit 12837261 w = true
    · exact FB hN hE m l 3677794 12837261 a10 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 196608 w = true
    · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 229376 w = true
    · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 15961098 w = true
    · exact FB hN hE m l 816053 15961098 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 15961610 w = true
    · exact FB hN hE m l 815541 15961610 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 15965194 w = true
    · exact FB hN hE m l 811957 15965194 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 15961162 w = true
    · exact FB hN hE m l 816053 15961162 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16223306 w = true
    · exact FB hN hE m l 553909 16223306 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 237576 w = true
    · exact FB hN hE m l 3169523 237576 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 245768 w = true
    · exact FB hN hE m l 1056755 245768 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 238348 w = true
    · exact FB hN hE m l 531619 238348 a9 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [0, 6] (hM 19 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 524320 w = true
      · exact FA hN hE m l 524320 16252895 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 524336 w = true
      · exact FA hN hE m l 524336 16252879 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 553396 w = true
      · exact FA hN hE m l 553396 16223819 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 549428 w = true
      · exact FA hN hE m l 549428 16227523 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 548924 w = true
      · exact FA hN hE m l 548924 16227523 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 581940 w = true
      · exact FA hN hE m l 581940 16194755 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 628776 w = true
      · exact FA hN hE m l 628776 16147925 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 629800 w = true
      · exact FA hN hE m l 629800 16146901 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 626218 w = true
      · exact FA hN hE m l 626218 16150997 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 786480 w = true
      · exact FA hN hE m l 786480 15990735 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 3771434 w = true
      · exact FA hN hE m l 3771434 13005781 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 9018410 w = true
      · exact FA hN hE m l 9018410 1466837 a11 (by decide +kernel)
      by_cases a12 : Nat.testBit 4820010 w = true
      · exact FA hN hE m l 4820010 418773 a12 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 7369204 w = true
        · exact FA hN hE m l 7369204 8621579 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 14024784 w = true
        · exact FB hN hE m l 2752431 14024784 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 16245596 w = true
        · exact FB hN hE m l 531619 16245596 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 7864416 w = true
        · exact FA hN hE m l 7864416 8627727 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 9 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16146384 w = true
          · exact FB hN hE m l 630831 16146384 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 525217 w = true
          · exact FA hN hE m l 525217 16251998 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 590753 w = true
          · exact FA hN hE m l 590753 16178270 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 626601 w = true
          · exact FA hN hE m l 626601 16146518 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 7372784 w = true
          · exact FA hN hE m l 7372784 8617999 a4 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 9 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16153552 w = true
          · exact FB hN hE m l 623663 16153552 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 525217 w = true
          · exact FA hN hE m l 525217 16251998 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 532385 w = true
          · exact FA hN hE m l 532385 16244830 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 590753 w = true
          · exact FA hN hE m l 590753 16186462 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 623529 w = true
          · exact FA hN hE m l 623529 16153686 a4 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 7] (hM 0 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 524321 w = true
      · exact FA hN hE m l 524321 16252894 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 524337 w = true
      · exact FA hN hE m l 524337 16252878 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 532537 w = true
      · exact FA hN hE m l 532537 16228290 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 540721 w = true
      · exact FA hN hE m l 540721 16232394 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 524349 w = true
      · exact FA hN hE m l 524349 16228290 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 524605 w = true
      · exact FA hN hE m l 524605 16228034 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 524861 w = true
      · exact FA hN hE m l 524861 16227522 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 553013 w = true
      · exact FA hN hE m l 553013 16224202 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 581681 w = true
      · exact FA hN hE m l 581681 16195522 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 628777 w = true
      · exact FA hN hE m l 628777 16148310 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 625705 w = true
      · exact FA hN hE m l 625705 16151510 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 786481 w = true
      · exact FA hN hE m l 786481 15990734 a11 (by decide +kernel)
      by_cases a12 : Nat.testBit 786545 w = true
      · exact FA hN hE m l 786545 15990670 a12 (by decide +kernel)
      by_cases a13 : Nat.testBit 1835121 w = true
      · exact FA hN hE m l 1835121 14942094 a13 (by decide +kernel)
      by_cases a14 : Nat.testBit 6815777 w = true
      · exact FA hN hE m l 6815777 9961438 a14 (by decide +kernel)
      by_cases a15 : Nat.testBit 13107233 w = true
      · exact FA hN hE m l 13107233 3669982 a15 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 6] (hM 19 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 524320 w = true
        · exact FA hN hE m l 524320 16252895 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 524336 w = true
        · exact FA hN hE m l 524336 16252879 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 531618 w = true
        · exact FA hN hE m l 531618 16245589 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 532386 w = true
        · exact FA hN hE m l 532386 16244821 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 524344 w = true
        · exact FA hN hE m l 524344 16228291 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 540720 w = true
        · exact FA hN hE m l 540720 16228291 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 524348 w = true
        · exact FA hN hE m l 524348 16228291 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 532540 w = true
        · exact FA hN hE m l 532540 16228291 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 581692 w = true
        · exact FA hN hE m l 581692 16195523 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 589856 w = true
        · exact FA hN hE m l 589856 16187359 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 786480 w = true
        · exact FA hN hE m l 786480 15990735 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 3771946 w = true
        · exact FA hN hE m l 3771946 13005269 a11 (by decide +kernel)
        by_cases a12 : Nat.testBit 8920226 w = true
        · exact FA hN hE m l 8920226 1540185 a12 (by decide +kernel)
        by_cases a13 : Nat.testBit 4725922 w = true
        · exact FA hN hE m l 4725922 1540185 a13 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 7369076 w = true
          · exact FA hN hE m l 7369076 8621706 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 14024784 w = true
          · exact FB hN hE m l 2752431 14024784 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 7369588 w = true
          · exact FA hN hE m l 7369588 8621194 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 7397748 w = true
          · exact FA hN hE m l 7397748 8593026 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 7463284 w = true
          · exact FA hN hE m l 7463284 8527490 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 7364728 w = true
          · exact FA hN hE m l 7364728 8625794 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 7880816 w = true
          · exact FA hN hE m l 7880816 8627854 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 16150996 w = true
          · exact FB hN hE m l 626219 16150996 a7 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [2, 10] (hM 1 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 9830482 w = true
            · exact FB hN hE m l 6946733 9830482 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 16147026 w = true
            · exact FB hN hE m l 630189 16147026 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 262259 w = true
            · exact FA hN hE m l 262259 16514956 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 787059 w = true
            · exact FA hN hE m l 787059 15961484 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 590371 w = true
            · exact FA hN hE m l 590371 16158172 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 627243 w = true
            · exact FA hN hE m l 627243 16147924 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 8624778 w = true
            · exact FB hN hE m l 7366004 8624778 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 525091 w = true
            · exact FA hN hE m l 525091 7734364 a7 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16139858 w = true
            · exact FB hN hE m l 635309 16139858 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 263283 w = true
            · exact FA hN hE m l 263283 16513932 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 288371 w = true
            · exact FA hN hE m l 288371 16484748 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 8521602 w = true
            · exact FB hN hE m l 7977068 8521602 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 788083 w = true
            · exact FA hN hE m l 788083 15964556 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 530083 w = true
            · exact FA hN hE m l 530083 16222556 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 591395 w = true
            · exact FA hN hE m l 591395 16160856 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 624171 w = true
            · exact FA hN hE m l 624171 16153044 a7 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [6, 19] (hM 5 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 48 w = true
      · exact FA hN hE m l 48 16777167 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 29108 w = true
      · exact FA hN hE m l 29108 16748106 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 29109 w = true
      · exact FA hN hE m l 29109 16748106 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 25140 w = true
      · exact FA hN hE m l 25140 16751811 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 24632 w = true
      · exact FA hN hE m l 24632 16751811 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 32824 w = true
      · exact FA hN hE m l 32824 16719043 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 65568 w = true
      · exact FA hN hE m l 65568 393311 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 104488 w = true
      · exact FA hN hE m l 104488 16671959 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 105512 w = true
      · exact FA hN hE m l 105512 16671191 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 101418 w = true
      · exact FA hN hE m l 101418 16675797 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 262192 w = true
      · exact FA hN hE m l 262192 16515023 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 3247146 w = true
      · exact FA hN hE m l 3247146 13005781 a11 (by decide +kernel)
      by_cases a12 : Nat.testBit 4219829 w = true
      · exact FA hN hE m l 4219829 12557386 a12 (by decide +kernel)
      by_cases a13 : Nat.testBit 8490026 w = true
      · exact FA hN hE m l 8490026 8287189 a13 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16245596 w = true
        · exact FB hN hE m l 531619 16245596 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 7365108 w = true
        · exact FA hN hE m l 7365108 9149963 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 7369204 w = true
        · exact FA hN hE m l 7369204 9145867 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 9 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16146384 w = true
          · exact FB hN hE m l 630831 16146384 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 525217 w = true
          · exact FA hN hE m l 525217 16251998 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 590753 w = true
          · exact FA hN hE m l 590753 16178270 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 626601 w = true
          · exact FA hN hE m l 626601 16146518 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 7372784 w = true
          · exact FA hN hE m l 7372784 9142287 a4 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 9 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16153552 w = true
          · exact FB hN hE m l 623663 16153552 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 525217 w = true
          · exact FA hN hE m l 525217 16251998 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 532385 w = true
          · exact FA hN hE m l 532385 16244830 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 590753 w = true
          · exact FA hN hE m l 590753 16186462 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 623529 w = true
          · exact FA hN hE m l 623529 16153686 a4 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 13525397 w = true
          · exact FB hN hE m l 3247210 13525397 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 13529493 w = true
          · exact FB hN hE m l 3247210 13529493 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 13525909 w = true
          · exact FB hN hE m l 3247210 13525909 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 8806807 w = true
          · exact FB hN hE m l 7965800 8806807 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 8807831 w = true
          · exact FB hN hE m l 7964776 8807831 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8812951 w = true
          · exact FB hN hE m l 7962728 8812951 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8872343 w = true
          · exact FB hN hE m l 7864416 8872343 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 8905111 w = true
          · exact FB hN hE m l 7864416 8905111 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8907167 w = true
          · exact FB hN hE m l 7864416 8907167 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 7233941 w = true
          · exact FB hN hE m l 9538666 7233941 a9 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 16777119 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 29172 w = true
            · exact FA hN hE m l 29172 16748043 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 516184 w = true
            · exact FB hN hE m l 531619 516184 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 892 w = true
            · exact FA hN hE m l 892 16751747 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 104552 w = true
            · exact FA hN hE m l 104552 16672151 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 105576 w = true
            · exact FA hN hE m l 105576 16671125 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16675221 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 16252831 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 2199146 w = true
            · exact FA hN hE m l 2199146 14578069 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 4718688 w = true
            · exact FA hN hE m l 4718688 12058527 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 13107296 w = true
            · exact FA hN hE m l 13107296 3546258 a11 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 14024784 w = true
    · exact FB hN hE m l 2752431 14024784 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 7733328 w = true
    · exact FB hN hE m l 9043887 7733328 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 14041168 w = true
    · exact FB hN hE m l 2736047 14041168 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 14049360 w = true
    · exact FB hN hE m l 2727855 14049360 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 16244828 w = true
    · exact FB hN hE m l 532387 16244828 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 16150612 w = true
    · exact FB hN hE m l 626603 16150612 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16146772 w = true
    · exact FB hN hE m l 630443 16146772 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 16146900 w = true
    · exact FB hN hE m l 630315 16146900 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 16147028 w = true
    · exact FB hN hE m l 629931 16147028 a8 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 196608 w = true
      · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 229376 w = true
      · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 15961610 w = true
      · exact FB hN hE m l 815541 15961610 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 15965706 w = true
      · exact FB hN hE m l 811445 15965706 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 15961674 w = true
      · exact FB hN hE m l 815541 15961674 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 16223818 w = true
      · exact FB hN hE m l 553397 16223818 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 8626575 w = true
      · exact FB hN hE m l 7864416 8626575 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 253964 w = true
      · exact FB hN hE m l 16523251 253964 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 9146767 w = true
      · exact FB hN hE m l 7626864 9146767 a8 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 9 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16154448 w = true
      · exact FB hN hE m l 622767 16154448 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 525217 w = true
      · exact FA hN hE m l 525217 3539038 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 590753 w = true
      · exact FA hN hE m l 590753 16186462 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 623521 w = true
      · exact FA hN hE m l 623521 3539038 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 623529 w = true
      · exact FA hN hE m l 623529 16153686 a4 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 2] (hM 9 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16153424 w = true
      · exact FB hN hE m l 623791 16153424 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 525217 w = true
      · exact FA hN hE m l 525217 3539038 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 532385 w = true
      · exact FA hN hE m l 532385 3539038 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 590753 w = true
      · exact FA hN hE m l 590753 16186462 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 623521 w = true
      · exact FA hN hE m l 623521 3539038 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 623529 w = true
      · exact FA hN hE m l 623529 16153686 a5 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 196608 w = true
      · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 229376 w = true
      · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 15961610 w = true
      · exact FB hN hE m l 815541 15961610 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 15965706 w = true
      · exact FB hN hE m l 811445 15965706 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 15961674 w = true
      · exact FB hN hE m l 815541 15961674 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 16223818 w = true
      · exact FB hN hE m l 553397 16223818 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 8626575 w = true
      · exact FB hN hE m l 7864416 8626575 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 8642959 w = true
      · exact FB hN hE m l 7864416 8642959 a7 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 19] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 2490303 w = true
        · exact FA hN hE m l 2490303 14286912 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 3247146 w = true
        · exact FA hN hE m l 3247146 13005781 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 4219317 w = true
        · exact FA hN hE m l 4219317 12553802 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 8781759 w = true
        · exact FA hN hE m l 8781759 7995456 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 13525397 w = true
          · exact FB hN hE m l 3247210 13525397 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 13529493 w = true
          · exact FB hN hE m l 3247210 13529493 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 13525909 w = true
          · exact FB hN hE m l 3247210 13525909 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 8806807 w = true
          · exact FB hN hE m l 7965800 8806807 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 8807831 w = true
          · exact FB hN hE m l 7964776 8807831 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8812951 w = true
          · exact FB hN hE m l 7962728 8812951 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8872343 w = true
          · exact FB hN hE m l 7864416 8872343 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 8905111 w = true
          · exact FB hN hE m l 7864416 8905111 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8907167 w = true
          · exact FB hN hE m l 7864416 8907167 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 7233941 w = true
          · exact FB hN hE m l 9538666 7233941 a9 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 16777119 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 29556 w = true
            · exact FA hN hE m l 29556 16747659 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 516184 w = true
            · exact FB hN hE m l 532387 516184 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 25588 w = true
            · exact FA hN hE m l 25588 16751627 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 104552 w = true
            · exact FA hN hE m l 104552 16672151 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 106090 w = true
            · exact FA hN hE m l 106090 16671125 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 16252831 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 2199146 w = true
            · exact FA hN hE m l 2199146 14578069 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 4718688 w = true
            · exact FA hN hE m l 4718688 12058527 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 13107296 w = true
            · exact FA hN hE m l 13107296 3546898 a10 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 14024784 w = true
    · exact FB hN hE m l 2752431 14024784 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 7733328 w = true
    · exact FB hN hE m l 9043887 7733328 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 14041168 w = true
    · exact FB hN hE m l 2736047 14041168 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 14049360 w = true
    · exact FB hN hE m l 2727855 14049360 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 16151380 w = true
    · exact FB hN hE m l 625835 16151380 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 16151508 w = true
    · exact FB hN hE m l 625707 16151508 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16147292 w = true
    · exact FB hN hE m l 629923 16147292 a6 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 196608 w = true
      · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 229376 w = true
      · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 233472 w = true
      · exact FB hN hE m l 16543743 233472 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 235520 w = true
      · exact FB hN hE m l 16541695 235520 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 236544 w = true
      · exact FB hN hE m l 16540671 236544 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 15965698 w = true
      · exact FB hN hE m l 786877 15965698 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 15965706 w = true
      · exact FB hN hE m l 811445 15965706 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 15965770 w = true
      · exact FB hN hE m l 811445 15965770 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 16227914 w = true
      · exact FB hN hE m l 549301 16227914 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 8626575 w = true
      · exact FB hN hE m l 7864416 8626575 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 9151375 w = true
      · exact FB hN hE m l 7340128 9151375 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 8642959 w = true
      · exact FB hN hE m l 7864416 8642959 a11 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 10] (hM 1 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 9830482 w = true
      · exact FB hN hE m l 6946733 9830482 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 16147026 w = true
      · exact FB hN hE m l 630189 16147026 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 524323 w = true
      · exact FA hN hE m l 524323 7734364 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 524451 w = true
      · exact FA hN hE m l 524451 7734364 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 525091 w = true
      · exact FA hN hE m l 525091 7734364 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 589859 w = true
      · exact FA hN hE m l 589859 16187356 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 622627 w = true
      · exact FA hN hE m l 622627 16154588 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 624683 w = true
      · exact FA hN hE m l 624683 16152532 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 626723 w = true
      · exact FA hN hE m l 626723 7734364 a8 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16147538 w = true
      · exact FB hN hE m l 623021 16147538 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 525347 w = true
      · exact FA hN hE m l 525347 16251868 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 525475 w = true
      · exact FA hN hE m l 525475 16251740 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 525859 w = true
      · exact FA hN hE m l 525859 16251356 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 526243 w = true
      · exact FA hN hE m l 526243 16250972 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 590883 w = true
      · exact FA hN hE m l 590883 16182236 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 627747 w = true
      · exact FA hN hE m l 627747 16149468 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 623659 w = true
      · exact FA hN hE m l 623659 16153556 a7 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [3, 12] (hM 11 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16150098 w = true
      · exact FB hN hE m l 623021 16150098 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 527523 w = true
      · exact FA hN hE m l 527523 16249692 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 528291 w = true
      · exact FA hN hE m l 528291 16248924 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 592931 w = true
      · exact FA hN hE m l 592931 16176092 a3 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16147538 w = true
        · exact FB hN hE m l 623021 16147538 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 525347 w = true
        · exact FA hN hE m l 525347 16251868 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 525475 w = true
        · exact FA hN hE m l 525475 16251740 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 525859 w = true
        · exact FA hN hE m l 525859 16251356 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 526243 w = true
        · exact FA hN hE m l 526243 16250972 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 590883 w = true
        · exact FA hN hE m l 590883 16182236 a5 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 393232 w = true
          · exact FB hN hE m l 16383983 393232 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 409616 w = true
          · exact FB hN hE m l 16367599 409616 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 417808 w = true
          · exact FB hN hE m l 16359407 417808 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 12992925 w = true
          · exact FB hN hE m l 3775586 12992925 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 13517213 w = true
          · exact FB hN hE m l 3251298 13517213 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 12993437 w = true
          · exact FB hN hE m l 3775586 12993437 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 13003157 w = true
          · exact FB hN hE m l 3773546 13003157 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 13005205 w = true
          · exact FB hN hE m l 3771498 13005205 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8798239 w = true
          · exact FB hN hE m l 7969888 8798239 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8799259 w = true
          · exact FB hN hE m l 7962720 8799259 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 2509850 w = true
          · exact FB hN hE m l 14254176 2509850 a10 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16351215 w = true
            · exact FA hN hE m l 16351215 426000 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 196608 w = true
              · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 16224256 w = true
              · exact FB hN hE m l 527551 16224256 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 235520 w = true
              · exact FB hN hE m l 16541695 235520 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 236544 w = true
              · exact FB hN hE m l 16540671 236544 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 16227330 w = true
              · exact FB hN hE m l 524733 16227330 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16227842 w = true
              · exact FB hN hE m l 524733 16227842 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 16227338 w = true
              · exact FB hN hE m l 549301 16227338 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16227394 w = true
              · exact FB hN hE m l 524733 16227394 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 12738957 w = true
              · exact FB hN hE m l 3775586 12738957 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 655375 w = true
              · exact FB hN hE m l 7372912 655375 a9 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 131088 w = true
              · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 15990290 w = true
              · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 15989012 w = true
              · exact FB hN hE m l 788139 15989012 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 15989140 w = true
              · exact FB hN hE m l 787499 15989140 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 15983444 w = true
              · exact FB hN hE m l 793771 15983444 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 12739485 w = true
              · exact FB hN hE m l 3775586 12739485 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 655391 w = true
              · exact FB hN hE m l 7438432 655391 a6 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 16] (hM 15 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16318447 w = true
            · exact FA hN hE m l 16318447 458768 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 169984 w = true
                · exact FB hN hE m l 16607231 169984 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 171008 w = true
                · exact FB hN hE m l 16606207 171008 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16227330 w = true
                · exact FB hN hE m l 524733 16227330 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16227842 w = true
                · exact FB hN hE m l 524733 16227842 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16227338 w = true
                · exact FB hN hE m l 549301 16227338 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16227394 w = true
                · exact FB hN hE m l 524733 16227394 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12738957 w = true
                · exact FB hN hE m l 3775586 12738957 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15989012 w = true
                · exact FB hN hE m l 788139 15989012 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15989140 w = true
                · exact FB hN hE m l 787499 15989140 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15983444 w = true
                · exact FB hN hE m l 793771 15983444 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 12739485 w = true
                · exact FB hN hE m l 3775586 12739485 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a6 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 16226304 w = true
                · exact FB hN hE m l 525503 16226304 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 16227328 w = true
                · exact FB hN hE m l 524479 16227328 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16227330 w = true
                · exact FB hN hE m l 524733 16227330 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16227842 w = true
                · exact FB hN hE m l 524733 16227842 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16227338 w = true
                · exact FB hN hE m l 549301 16227338 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16227394 w = true
                · exact FB hN hE m l 524733 16227394 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12804493 w = true
                · exact FB hN hE m l 3972194 12804493 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 196624 w = true
                · exact FB hN hE m l 16580591 196624 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15989012 w = true
                · exact FB hN hE m l 788139 15989012 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15989140 w = true
                · exact FB hN hE m l 788011 15989140 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15983444 w = true
                · exact FB hN hE m l 793771 15983444 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 12805021 w = true
                · exact FB hN hE m l 3972194 12805021 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1441823 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 65632 w = true
            · exact FA hN hE m l 65632 16711583 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 98400 w = true
            · exact FA hN hE m l 98400 16678815 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 98408 w = true
            · exact FA hN hE m l 98408 16678807 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 99434 w = true
            · exact FA hN hE m l 99434 16671125 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 99946 w = true
            · exact FA hN hE m l 99946 16671125 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16671125 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 102496 w = true
            · exact FA hN hE m l 102496 1441823 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 1441823 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 2202722 w = true
            · exact FA hN hE m l 2202722 14033309 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 4292704 w = true
            · exact FA hN hE m l 4292704 1441823 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 12681312 w = true
            · exact FA hN hE m l 12681312 1441823 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 409680 w = true
            · exact FB hN hE m l 16367535 409680 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 417872 w = true
            · exact FB hN hE m l 16359343 417872 a14 (by decide +kernel)
            by_cases a15 : Nat.testBit 418396 w = true
            · exact FB hN hE m l 629923 418396 a15 (by decide +kernel)
            by_cases a16 : Nat.testBit 418652 w = true
            · exact FB hN hE m l 629923 418652 a16 (by decide +kernel)
            by_cases a17 : Nat.testBit 393692 w = true
            · exact FB hN hE m l 629795 393692 a17 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 393232 w = true
          · exact FB hN hE m l 16383983 393232 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 409616 w = true
          · exact FB hN hE m l 16367599 409616 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 417808 w = true
          · exact FB hN hE m l 16359407 417808 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 12992925 w = true
          · exact FB hN hE m l 3773538 12992925 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 13517213 w = true
          · exact FB hN hE m l 3249250 13517213 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 12994973 w = true
          · exact FB hN hE m l 3773538 12994973 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 12993437 w = true
          · exact FB hN hE m l 3773538 12993437 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 13005205 w = true
          · exact FB hN hE m l 3771498 13005205 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8798239 w = true
          · exact FB hN hE m l 7967840 8798239 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8801307 w = true
          · exact FB hN hE m l 7962720 8801307 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 2509850 w = true
          · exact FB hN hE m l 14254176 2509850 a10 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16351215 w = true
            · exact FA hN hE m l 16351215 426000 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 196608 w = true
              · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 16220160 w = true
              · exact FB hN hE m l 529599 16220160 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 233472 w = true
              · exact FB hN hE m l 16543743 233472 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 235520 w = true
              · exact FB hN hE m l 16541695 235520 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 234496 w = true
              · exact FB hN hE m l 16542719 234496 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16225282 w = true
              · exact FB hN hE m l 524733 16225282 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 16225794 w = true
              · exact FB hN hE m l 524733 16225794 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16223242 w = true
              · exact FB hN hE m l 553397 16223242 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 16225346 w = true
              · exact FB hN hE m l 524733 16225346 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 12738957 w = true
              · exact FB hN hE m l 3773538 12738957 a9 (by decide +kernel)
              by_cases a10 : Nat.testBit 655375 w = true
              · exact FB hN hE m l 7372912 655375 a10 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 131088 w = true
              · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 15990290 w = true
              · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 15986708 w = true
              · exact FB hN hE m l 790443 15986708 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 15986964 w = true
              · exact FB hN hE m l 789675 15986964 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 15987092 w = true
              · exact FB hN hE m l 789547 15987092 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 15987540 w = true
              · exact FB hN hE m l 789675 15987540 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 12741533 w = true
              · exact FB hN hE m l 3773538 12741533 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 655391 w = true
              · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 16] (hM 15 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16318447 w = true
            · exact FA hN hE m l 16318447 458768 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16220160 w = true
                · exact FB hN hE m l 529599 16220160 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 167936 w = true
                · exact FB hN hE m l 16609279 167936 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 169984 w = true
                · exact FB hN hE m l 16607231 169984 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 168960 w = true
                · exact FB hN hE m l 16608255 168960 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16225282 w = true
                · exact FB hN hE m l 524733 16225282 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16225794 w = true
                · exact FB hN hE m l 524733 16225794 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16223242 w = true
                · exact FB hN hE m l 553397 16223242 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 16225346 w = true
                · exact FB hN hE m l 524733 16225346 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 12738957 w = true
                · exact FB hN hE m l 3773538 12738957 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a9 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15986708 w = true
                · exact FB hN hE m l 790443 15986708 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15986964 w = true
                · exact FB hN hE m l 789675 15986964 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15987092 w = true
                · exact FB hN hE m l 789547 15987092 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15987540 w = true
                · exact FB hN hE m l 789675 15987540 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 12741533 w = true
                · exact FB hN hE m l 3773538 12741533 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16220160 w = true
                · exact FB hN hE m l 529599 16220160 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 525503 16224256 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 16226304 w = true
                · exact FB hN hE m l 525503 16226304 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16225280 w = true
                · exact FB hN hE m l 524479 16225280 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16225282 w = true
                · exact FB hN hE m l 524733 16225282 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16225794 w = true
                · exact FB hN hE m l 524733 16225794 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16223242 w = true
                · exact FB hN hE m l 553397 16223242 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 16225346 w = true
                · exact FB hN hE m l 524733 16225346 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 12804493 w = true
                · exact FB hN hE m l 3970146 12804493 a8 (by decide +kernel)
                by_cases a9 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a9 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 196624 w = true
                · exact FB hN hE m l 16580591 196624 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15986708 w = true
                · exact FB hN hE m l 790443 15986708 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15986964 w = true
                · exact FB hN hE m l 790187 15986964 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15987092 w = true
                · exact FB hN hE m l 790059 15987092 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15987540 w = true
                · exact FB hN hE m l 789675 15987540 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12807069 w = true
                · exact FB hN hE m l 3970146 12807069 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1441823 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 65632 w = true
            · exact FA hN hE m l 65632 16711583 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 98400 w = true
            · exact FA hN hE m l 98400 16678815 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 98408 w = true
            · exact FA hN hE m l 98408 16678807 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 100456 w = true
            · exact FA hN hE m l 100456 16671125 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 101482 w = true
            · exact FA hN hE m l 101482 16671125 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 102496 w = true
            · exact FA hN hE m l 102496 1441823 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 1441823 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16671125 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 2200674 w = true
            · exact FA hN hE m l 2200674 14033309 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 4292704 w = true
            · exact FA hN hE m l 4292704 1441823 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 12681312 w = true
            · exact FA hN hE m l 12681312 1441823 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 409680 w = true
            · exact FB hN hE m l 16367535 409680 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 417872 w = true
            · exact FB hN hE m l 16359343 417872 a14 (by decide +kernel)
            by_cases a15 : Nat.testBit 422484 w = true
            · exact FB hN hE m l 625835 422484 a15 (by decide +kernel)
            by_cases a16 : Nat.testBit 422740 w = true
            · exact FB hN hE m l 625835 422740 a16 (by decide +kernel)
            by_cases a17 : Nat.testBit 422868 w = true
            · exact FB hN hE m l 3771435 422868 a17 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 393232 w = true
          · exact FB hN hE m l 16383983 393232 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 409616 w = true
          · exact FB hN hE m l 16367599 409616 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 417808 w = true
          · exact FB hN hE m l 16359407 417808 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 12994973 w = true
          · exact FB hN hE m l 3769442 12994973 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 13519261 w = true
          · exact FB hN hE m l 3245154 13519261 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 12999069 w = true
          · exact FB hN hE m l 3769442 12999069 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 12995485 w = true
          · exact FB hN hE m l 3769442 12995485 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 8800287 w = true
          · exact FB hN hE m l 7963744 8800287 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8801307 w = true
          · exact FB hN hE m l 7962720 8801307 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 2513946 w = true
          · exact FB hN hE m l 14254176 2513946 a9 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16351215 w = true
            · exact FA hN hE m l 16351215 426000 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 196608 w = true
              · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 16224256 w = true
              · exact FB hN hE m l 527551 16224256 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 235520 w = true
              · exact FB hN hE m l 16541695 235520 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 230400 w = true
              · exact FB hN hE m l 16546815 230400 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 16225282 w = true
              · exact FB hN hE m l 526781 16225282 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16225794 w = true
              · exact FB hN hE m l 526781 16225794 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 16225290 w = true
              · exact FB hN hE m l 551349 16225290 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15959106 w = true
              · exact FB hN hE m l 524733 15959106 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 12738957 w = true
              · exact FB hN hE m l 3775586 12738957 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 655375 w = true
              · exact FB hN hE m l 7372912 655375 a9 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 131088 w = true
              · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 15990290 w = true
              · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 15986708 w = true
              · exact FB hN hE m l 790443 15986708 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 15986964 w = true
              · exact FB hN hE m l 789675 15986964 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 15987092 w = true
              · exact FB hN hE m l 789547 15987092 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 15987540 w = true
              · exact FB hN hE m l 789675 15987540 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 12745629 w = true
              · exact FB hN hE m l 3769442 12745629 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 655391 w = true
              · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 16] (hM 15 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16318447 w = true
            · exact FA hN hE m l 16318447 458768 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 169984 w = true
                · exact FB hN hE m l 16607231 169984 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 164864 w = true
                · exact FB hN hE m l 16612351 164864 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16225282 w = true
                · exact FB hN hE m l 526781 16225282 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16225794 w = true
                · exact FB hN hE m l 526781 16225794 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16225290 w = true
                · exact FB hN hE m l 551349 16225290 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16221250 w = true
                · exact FB hN hE m l 524733 16221250 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12738957 w = true
                · exact FB hN hE m l 3769442 12738957 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15986708 w = true
                · exact FB hN hE m l 790443 15986708 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15986964 w = true
                · exact FB hN hE m l 789675 15986964 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15987092 w = true
                · exact FB hN hE m l 789547 15987092 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15987540 w = true
                · exact FB hN hE m l 789675 15987540 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 12745629 w = true
                · exact FB hN hE m l 3769442 12745629 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 16226304 w = true
                · exact FB hN hE m l 525503 16226304 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 16225280 w = true
                · exact FB hN hE m l 526527 16225280 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16225282 w = true
                · exact FB hN hE m l 526781 16225282 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16225794 w = true
                · exact FB hN hE m l 526781 16225794 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16225290 w = true
                · exact FB hN hE m l 551349 16225290 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16221250 w = true
                · exact FB hN hE m l 524733 16221250 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12804493 w = true
                · exact FB hN hE m l 3966050 12804493 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 196624 w = true
                · exact FB hN hE m l 16580591 196624 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15986708 w = true
                · exact FB hN hE m l 790443 15986708 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15986964 w = true
                · exact FB hN hE m l 790187 15986964 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15987092 w = true
                · exact FB hN hE m l 790059 15987092 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15987540 w = true
                · exact FB hN hE m l 789675 15987540 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12811165 w = true
                · exact FB hN hE m l 3966050 12811165 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1441823 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 65632 w = true
            · exact FA hN hE m l 65632 16711583 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 98400 w = true
            · exact FA hN hE m l 98400 16678815 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 98408 w = true
            · exact FA hN hE m l 98408 16678807 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 99434 w = true
            · exact FA hN hE m l 99434 16671125 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 99946 w = true
            · exact FA hN hE m l 99946 16671125 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16671125 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 102496 w = true
            · exact FA hN hE m l 102496 1441823 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 1441823 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 2196578 w = true
            · exact FA hN hE m l 2196578 14039453 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 4292704 w = true
            · exact FA hN hE m l 4292704 1441823 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 12681312 w = true
            · exact FA hN hE m l 12681312 1441823 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 409680 w = true
            · exact FB hN hE m l 16367535 409680 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 417872 w = true
            · exact FB hN hE m l 16359343 417872 a14 (by decide +kernel)
            by_cases a15 : Nat.testBit 424540 w = true
            · exact FB hN hE m l 623779 424540 a15 (by decide +kernel)
            by_cases a16 : Nat.testBit 424796 w = true
            · exact FB hN hE m l 623779 424796 a16 (by decide +kernel)
            by_cases a17 : Nat.testBit 424924 w = true
            · exact FB hN hE m l 3769379 424924 a17 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16147538 w = true
        · exact FB hN hE m l 623021 16147538 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 525347 w = true
        · exact FA hN hE m l 525347 16251868 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 525475 w = true
        · exact FA hN hE m l 525475 16251740 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 525859 w = true
        · exact FA hN hE m l 525859 16251356 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 526243 w = true
        · exact FA hN hE m l 526243 16250972 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 590883 w = true
        · exact FA hN hE m l 590883 16182236 a5 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 393232 w = true
          · exact FB hN hE m l 16383983 393232 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 409616 w = true
          · exact FB hN hE m l 16367599 409616 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 417808 w = true
          · exact FB hN hE m l 16359407 417808 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 12992925 w = true
          · exact FB hN hE m l 3771490 12992925 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 13517213 w = true
          · exact FB hN hE m l 3247202 13517213 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 12997021 w = true
          · exact FB hN hE m l 3771490 12997021 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 12993437 w = true
          · exact FB hN hE m l 3771490 12993437 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 13007253 w = true
          · exact FB hN hE m l 3769450 13007253 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8798239 w = true
          · exact FB hN hE m l 7965792 8798239 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8799259 w = true
          · exact FB hN hE m l 7964768 8799259 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 2507802 w = true
          · exact FB hN hE m l 14256224 2507802 a10 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16351215 w = true
            · exact FA hN hE m l 16351215 426000 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 196608 w = true
              · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 16224256 w = true
              · exact FB hN hE m l 527551 16224256 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 231424 w = true
              · exact FB hN hE m l 16545791 231424 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 232448 w = true
              · exact FB hN hE m l 16544767 232448 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 16227330 w = true
              · exact FB hN hE m l 524733 16227330 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16227842 w = true
              · exact FB hN hE m l 524733 16227842 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 16227338 w = true
              · exact FB hN hE m l 549301 16227338 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16223298 w = true
              · exact FB hN hE m l 524733 16223298 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 12738957 w = true
              · exact FB hN hE m l 3771490 12738957 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 655375 w = true
              · exact FB hN hE m l 7372912 655375 a9 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 131088 w = true
              · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 15990290 w = true
              · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 15989012 w = true
              · exact FB hN hE m l 788139 15989012 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 15989140 w = true
              · exact FB hN hE m l 787499 15989140 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 15983444 w = true
              · exact FB hN hE m l 793771 15983444 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 12743581 w = true
              · exact FB hN hE m l 3771490 12743581 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 655391 w = true
              · exact FB hN hE m l 7438432 655391 a6 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 16] (hM 15 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16318447 w = true
            · exact FA hN hE m l 16318447 458768 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 165888 w = true
                · exact FB hN hE m l 16611327 165888 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 166912 w = true
                · exact FB hN hE m l 16610303 166912 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16227330 w = true
                · exact FB hN hE m l 524733 16227330 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16227842 w = true
                · exact FB hN hE m l 524733 16227842 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16227338 w = true
                · exact FB hN hE m l 549301 16227338 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16223298 w = true
                · exact FB hN hE m l 524733 16223298 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12738957 w = true
                · exact FB hN hE m l 3771490 12738957 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15989012 w = true
                · exact FB hN hE m l 788139 15989012 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15989140 w = true
                · exact FB hN hE m l 787499 15989140 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15983444 w = true
                · exact FB hN hE m l 793771 15983444 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 12743581 w = true
                · exact FB hN hE m l 3771490 12743581 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a6 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 16226304 w = true
                · exact FB hN hE m l 525503 16226304 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 16227328 w = true
                · exact FB hN hE m l 524479 16227328 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16227330 w = true
                · exact FB hN hE m l 524733 16227330 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16227842 w = true
                · exact FB hN hE m l 524733 16227842 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16227338 w = true
                · exact FB hN hE m l 549301 16227338 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16223298 w = true
                · exact FB hN hE m l 524733 16223298 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12804493 w = true
                · exact FB hN hE m l 3968098 12804493 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 196624 w = true
                · exact FB hN hE m l 16580591 196624 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15989012 w = true
                · exact FB hN hE m l 788139 15989012 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15989140 w = true
                · exact FB hN hE m l 788011 15989140 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15983444 w = true
                · exact FB hN hE m l 793771 15983444 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 12809117 w = true
                · exact FB hN hE m l 3968098 12809117 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1441823 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 65632 w = true
            · exact FA hN hE m l 65632 16711583 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 98400 w = true
            · exact FA hN hE m l 98400 16678815 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 98408 w = true
            · exact FA hN hE m l 98408 16678807 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 99434 w = true
            · exact FA hN hE m l 99434 16671125 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 99946 w = true
            · exact FA hN hE m l 99946 16671125 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16671125 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 102496 w = true
            · exact FA hN hE m l 102496 1441823 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 1441823 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 2198626 w = true
            · exact FA hN hE m l 2198626 14033309 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 4292704 w = true
            · exact FA hN hE m l 4292704 1441823 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 12681312 w = true
            · exact FA hN hE m l 12681312 1441823 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 409680 w = true
            · exact FB hN hE m l 16367535 409680 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 417872 w = true
            · exact FB hN hE m l 16359343 417872 a14 (by decide +kernel)
            by_cases a15 : Nat.testBit 424532 w = true
            · exact FB hN hE m l 623787 424532 a15 (by decide +kernel)
            by_cases a16 : Nat.testBit 424788 w = true
            · exact FB hN hE m l 623787 424788 a16 (by decide +kernel)
            by_cases a17 : Nat.testBit 424916 w = true
            · exact FB hN hE m l 3769387 424916 a17 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 393232 w = true
          · exact FB hN hE m l 16383983 393232 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 409616 w = true
          · exact FB hN hE m l 16367599 409616 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 417808 w = true
          · exact FB hN hE m l 16359407 417808 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 12992925 w = true
          · exact FB hN hE m l 3771490 12992925 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 13517213 w = true
          · exact FB hN hE m l 3247202 13517213 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 12997021 w = true
          · exact FB hN hE m l 3771490 12997021 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 12993437 w = true
          · exact FB hN hE m l 3771490 12993437 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 12994973 w = true
          · exact FB hN hE m l 3773538 12994973 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8798239 w = true
          · exact FB hN hE m l 7965792 8798239 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8801307 w = true
          · exact FB hN hE m l 7962720 8801307 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 2509850 w = true
          · exact FB hN hE m l 14254176 2509850 a10 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16351215 w = true
            · exact FA hN hE m l 16351215 426000 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 196608 w = true
              · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 16222208 w = true
              · exact FB hN hE m l 554167 16222208 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 233472 w = true
              · exact FB hN hE m l 16543743 233472 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 234496 w = true
              · exact FB hN hE m l 16542719 234496 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 16222216 w = true
              · exact FB hN hE m l 554167 16222216 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16223234 w = true
              · exact FB hN hE m l 553397 16223234 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 16223746 w = true
              · exact FB hN hE m l 553397 16223746 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 16223298 w = true
              · exact FB hN hE m l 537021 16223298 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 12741005 w = true
              · exact FB hN hE m l 3773538 12741005 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 655375 w = true
              · exact FB hN hE m l 7372912 655375 a9 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 131088 w = true
              · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 15990290 w = true
              · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 15986708 w = true
              · exact FB hN hE m l 790443 15986708 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 15986964 w = true
              · exact FB hN hE m l 789675 15986964 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 15987092 w = true
              · exact FB hN hE m l 789547 15987092 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 15987540 w = true
              · exact FB hN hE m l 789675 15987540 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 12743581 w = true
              · exact FB hN hE m l 3771490 12743581 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 655391 w = true
              · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 16] (hM 15 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16318447 w = true
            · exact FA hN hE m l 16318447 458768 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16222208 w = true
                · exact FB hN hE m l 554167 16222208 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 167936 w = true
                · exact FB hN hE m l 16609279 167936 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 168960 w = true
                · exact FB hN hE m l 16608255 168960 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16222216 w = true
                · exact FB hN hE m l 554167 16222216 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16223234 w = true
                · exact FB hN hE m l 553397 16223234 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16223746 w = true
                · exact FB hN hE m l 553397 16223746 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16223298 w = true
                · exact FB hN hE m l 537021 16223298 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12741005 w = true
                · exact FB hN hE m l 3773538 12741005 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15986708 w = true
                · exact FB hN hE m l 790443 15986708 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15986964 w = true
                · exact FB hN hE m l 789675 15986964 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15987092 w = true
                · exact FB hN hE m l 789547 15987092 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15987540 w = true
                · exact FB hN hE m l 789675 15987540 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 12743581 w = true
                · exact FB hN hE m l 3771490 12743581 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16222208 w = true
                · exact FB hN hE m l 554167 16222208 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 16222216 w = true
                · exact FB hN hE m l 554167 16222216 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 16226304 w = true
                · exact FB hN hE m l 550071 16226304 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16223232 w = true
                · exact FB hN hE m l 553143 16223232 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16223234 w = true
                · exact FB hN hE m l 553397 16223234 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16223746 w = true
                · exact FB hN hE m l 553397 16223746 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16223298 w = true
                · exact FB hN hE m l 537021 16223298 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12806541 w = true
                · exact FB hN hE m l 3970146 12806541 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 196624 w = true
                · exact FB hN hE m l 16580591 196624 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15986708 w = true
                · exact FB hN hE m l 790443 15986708 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15986964 w = true
                · exact FB hN hE m l 790187 15986964 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15987092 w = true
                · exact FB hN hE m l 790059 15987092 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15987540 w = true
                · exact FB hN hE m l 789675 15987540 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12809117 w = true
                · exact FB hN hE m l 3968098 12809117 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1441823 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 65632 w = true
            · exact FA hN hE m l 65632 16711583 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 98400 w = true
            · exact FA hN hE m l 98400 16678815 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 98408 w = true
            · exact FA hN hE m l 98408 16678807 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 100456 w = true
            · exact FA hN hE m l 100456 16671125 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 101482 w = true
            · exact FA hN hE m l 101482 16671125 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 102496 w = true
            · exact FA hN hE m l 102496 1441823 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 1441823 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16671125 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 2198626 w = true
            · exact FA hN hE m l 2198626 14037405 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 4292704 w = true
            · exact FA hN hE m l 4292704 1441823 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 12681312 w = true
            · exact FA hN hE m l 12681312 1441823 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 409680 w = true
            · exact FB hN hE m l 16367535 409680 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 417872 w = true
            · exact FB hN hE m l 16359343 417872 a14 (by decide +kernel)
            by_cases a15 : Nat.testBit 422492 w = true
            · exact FB hN hE m l 625827 422492 a15 (by decide +kernel)
            by_cases a16 : Nat.testBit 422748 w = true
            · exact FB hN hE m l 625827 422748 a16 (by decide +kernel)
            by_cases a17 : Nat.testBit 422876 w = true
            · exact FB hN hE m l 3771427 422876 a17 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 393232 w = true
          · exact FB hN hE m l 16383983 393232 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 409616 w = true
          · exact FB hN hE m l 16367599 409616 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 417808 w = true
          · exact FB hN hE m l 16359407 417808 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 12992925 w = true
          · exact FB hN hE m l 3771490 12992925 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 13517213 w = true
          · exact FB hN hE m l 3247202 13517213 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 12997021 w = true
          · exact FB hN hE m l 3771490 12997021 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 12993437 w = true
          · exact FB hN hE m l 3771490 12993437 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 12994973 w = true
          · exact FB hN hE m l 3769442 12994973 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8798239 w = true
          · exact FB hN hE m l 7965792 8798239 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8799263 w = true
          · exact FB hN hE m l 7964768 8799263 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 2513946 w = true
          · exact FB hN hE m l 14254176 2513946 a10 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16351215 w = true
            · exact FA hN hE m l 16351215 426000 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 196608 w = true
              · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 16224256 w = true
              · exact FB hN hE m l 527551 16224256 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 231424 w = true
              · exact FB hN hE m l 16545791 231424 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 230400 w = true
              · exact FB hN hE m l 16546815 230400 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 16225282 w = true
              · exact FB hN hE m l 526781 16225282 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 16225794 w = true
              · exact FB hN hE m l 526781 16225794 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 16227338 w = true
              · exact FB hN hE m l 549301 16227338 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 15959106 w = true
              · exact FB hN hE m l 524733 15959106 a7 (by decide +kernel)
              by_cases a8 : Nat.testBit 12738957 w = true
              · exact FB hN hE m l 3771490 12738957 a8 (by decide +kernel)
              by_cases a9 : Nat.testBit 655375 w = true
              · exact FB hN hE m l 7372912 655375 a9 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 131088 w = true
              · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 15990290 w = true
              · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
              by_cases a2 : Nat.testBit 15986708 w = true
              · exact FB hN hE m l 790443 15986708 a2 (by decide +kernel)
              by_cases a3 : Nat.testBit 15986964 w = true
              · exact FB hN hE m l 789675 15986964 a3 (by decide +kernel)
              by_cases a4 : Nat.testBit 15987092 w = true
              · exact FB hN hE m l 789547 15987092 a4 (by decide +kernel)
              by_cases a5 : Nat.testBit 15987540 w = true
              · exact FB hN hE m l 789675 15987540 a5 (by decide +kernel)
              by_cases a6 : Nat.testBit 12743581 w = true
              · exact FB hN hE m l 3771490 12743581 a6 (by decide +kernel)
              by_cases a7 : Nat.testBit 655391 w = true
              · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [4, 16] (hM 15 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 16318447 w = true
            · exact FA hN hE m l 16318447 458768 a0 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 165888 w = true
                · exact FB hN hE m l 16611327 165888 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 164864 w = true
                · exact FB hN hE m l 16612351 164864 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16225282 w = true
                · exact FB hN hE m l 526781 16225282 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16225794 w = true
                · exact FB hN hE m l 526781 16225794 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16227338 w = true
                · exact FB hN hE m l 549301 16227338 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16221250 w = true
                · exact FB hN hE m l 524733 16221250 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12738957 w = true
                · exact FB hN hE m l 3771490 12738957 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15986708 w = true
                · exact FB hN hE m l 790443 15986708 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15986964 w = true
                · exact FB hN hE m l 789675 15986964 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15987092 w = true
                · exact FB hN hE m l 789547 15987092 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15987540 w = true
                · exact FB hN hE m l 789675 15987540 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 12743581 w = true
                · exact FB hN hE m l 3771490 12743581 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a7 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
            · have hE := C m hE
              obtain ⟨w, m, k, l, e⟩ := X [4, 15] (hM 3 (by norm_num)) (by decide)
              by_cases a0 : Nat.testBit 16285679 w = true
              · exact FA hN hE m l 16285679 491536 a0 (by decide +kernel)
              by_cases a1 : Nat.testBit 590253 w = true
              · exact FA hN hE m l 590253 16186962 a1 (by decide +kernel)
              interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 16224256 w = true
                · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 16226304 w = true
                · exact FB hN hE m l 525503 16226304 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 16225280 w = true
                · exact FB hN hE m l 526527 16225280 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 16225282 w = true
                · exact FB hN hE m l 526781 16225282 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 16225794 w = true
                · exact FB hN hE m l 526781 16225794 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 16227338 w = true
                · exact FB hN hE m l 549301 16227338 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 16221250 w = true
                · exact FB hN hE m l 524733 16221250 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12804493 w = true
                · exact FB hN hE m l 3968098 12804493 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655375 w = true
                · exact FB hN hE m l 7372912 655375 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
              · have hE := C m hE
                obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
                by_cases a0 : Nat.testBit 131088 w = true
                · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
                by_cases a1 : Nat.testBit 196624 w = true
                · exact FB hN hE m l 16580591 196624 a1 (by decide +kernel)
                by_cases a2 : Nat.testBit 15990290 w = true
                · exact FB hN hE m l 786861 15990290 a2 (by decide +kernel)
                by_cases a3 : Nat.testBit 15986708 w = true
                · exact FB hN hE m l 790443 15986708 a3 (by decide +kernel)
                by_cases a4 : Nat.testBit 15986964 w = true
                · exact FB hN hE m l 790187 15986964 a4 (by decide +kernel)
                by_cases a5 : Nat.testBit 15987092 w = true
                · exact FB hN hE m l 790059 15987092 a5 (by decide +kernel)
                by_cases a6 : Nat.testBit 15987540 w = true
                · exact FB hN hE m l 789675 15987540 a6 (by decide +kernel)
                by_cases a7 : Nat.testBit 12809117 w = true
                · exact FB hN hE m l 3968098 12809117 a7 (by decide +kernel)
                by_cases a8 : Nat.testBit 655391 w = true
                · exact FB hN hE m l 7438432 655391 a8 (by decide +kernel)
                interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 1441823 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 65632 w = true
            · exact FA hN hE m l 65632 16711583 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 98400 w = true
            · exact FA hN hE m l 98400 16678815 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 98408 w = true
            · exact FA hN hE m l 98408 16678807 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 99434 w = true
            · exact FA hN hE m l 99434 16671125 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 99946 w = true
            · exact FA hN hE m l 99946 16671125 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16671125 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 102496 w = true
            · exact FA hN hE m l 102496 1441823 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 1441823 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 2196578 w = true
            · exact FA hN hE m l 2196578 14035357 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 4292704 w = true
            · exact FA hN hE m l 4292704 1441823 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 12681312 w = true
            · exact FA hN hE m l 12681312 1441823 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 409680 w = true
            · exact FB hN hE m l 16367535 409680 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 417872 w = true
            · exact FB hN hE m l 16359343 417872 a14 (by decide +kernel)
            by_cases a15 : Nat.testBit 424540 w = true
            · exact FB hN hE m l 623779 424540 a15 (by decide +kernel)
            by_cases a16 : Nat.testBit 424796 w = true
            · exact FB hN hE m l 623779 424796 a16 (by decide +kernel)
            by_cases a17 : Nat.testBit 424924 w = true
            · exact FB hN hE m l 3769379 424924 a17 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 393232 w = true
      · exact FB hN hE m l 16383983 393232 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 409616 w = true
      · exact FB hN hE m l 16367599 409616 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 417808 w = true
      · exact FB hN hE m l 16359407 417808 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 12992925 w = true
      · exact FB hN hE m l 3775586 12992925 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 13517213 w = true
      · exact FB hN hE m l 3251298 13517213 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 12993437 w = true
      · exact FB hN hE m l 3775586 12993437 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 13005205 w = true
      · exact FB hN hE m l 3771498 13005205 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 8798238 w = true
      · exact FB hN hE m l 7969888 8798238 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 8799262 w = true
      · exact FB hN hE m l 7968864 8799262 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 8801306 w = true
      · exact FB hN hE m l 7962720 8801306 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 8838170 w = true
      · exact FB hN hE m l 7929952 8838170 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 2514967 w = true
      · exact FB hN hE m l 14254184 2514967 a11 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [4, 16] (hM 15 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16318447 w = true
        · exact FA hN hE m l 16318447 458768 a0 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16224256 w = true
          · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 169984 w = true
          · exact FB hN hE m l 16607231 169984 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 171008 w = true
          · exact FB hN hE m l 16606207 171008 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16227330 w = true
          · exact FB hN hE m l 524733 16227330 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16227842 w = true
          · exact FB hN hE m l 524733 16227842 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16227338 w = true
          · exact FB hN hE m l 549301 16227338 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16157770 w = true
          · exact FB hN hE m l 614837 16157770 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 9077135 w = true
          · exact FB hN hE m l 7430256 9077135 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8562831 w = true
          · exact FB hN hE m l 7946352 8562831 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 8580106 w = true
          · exact FB hN hE m l 7929952 8580106 a9 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 131088 w = true
          · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 15941648 w = true
          · exact FB hN hE m l 827821 15941648 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 155664 w = true
          · exact FB hN hE m l 16621551 155664 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 15949844 w = true
          · exact FB hN hE m l 823211 15949844 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 15950100 w = true
          · exact FB hN hE m l 822443 15950100 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 15950228 w = true
          · exact FB hN hE m l 822315 15950228 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 15950356 w = true
          · exact FB hN hE m l 822443 15950356 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 15953940 w = true
          · exact FB hN hE m l 823211 15953940 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 15949852 w = true
          · exact FB hN hE m l 826531 15949852 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 15949908 w = true
          · exact FB hN hE m l 822443 15949908 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 13328789 w = true
          · exact FB hN hE m l 3443818 13328789 a10 (by decide +kernel)
          by_cases a11 : Nat.testBit 8551446 w = true
          · exact FB hN hE m l 8224872 8551446 a11 (by decide +kernel)
          by_cases a12 : Nat.testBit 196511 w = true
          · exact FB hN hE m l 16580704 196511 a12 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 393296 w = true
        · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 96 w = true
        · exact FA hN hE m l 96 1441823 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 65632 w = true
        · exact FA hN hE m l 65632 16711583 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 98400 w = true
        · exact FA hN hE m l 98400 16678815 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 98408 w = true
        · exact FA hN hE m l 98408 16678807 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 100456 w = true
        · exact FA hN hE m l 100456 16671125 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 101482 w = true
        · exact FA hN hE m l 101482 16671125 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 102496 w = true
        · exact FA hN hE m l 102496 1441823 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 524384 w = true
        · exact FA hN hE m l 524384 1441823 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 101994 w = true
        · exact FA hN hE m l 101994 16671125 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 2202722 w = true
        · exact FA hN hE m l 2202722 14033309 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 4259936 w = true
        · exact FA hN hE m l 4259936 1441823 a11 (by decide +kernel)
        by_cases a12 : Nat.testBit 12648544 w = true
        · exact FA hN hE m l 12648544 3578898 a12 (by decide +kernel)
        by_cases a13 : Nat.testBit 409680 w = true
        · exact FB hN hE m l 16367535 409680 a13 (by decide +kernel)
        by_cases a14 : Nat.testBit 417872 w = true
        · exact FB hN hE m l 16359343 417872 a14 (by decide +kernel)
        by_cases a15 : Nat.testBit 422484 w = true
        · exact FB hN hE m l 625835 422484 a15 (by decide +kernel)
        by_cases a16 : Nat.testBit 422740 w = true
        · exact FB hN hE m l 625835 422740 a16 (by decide +kernel)
        by_cases a17 : Nat.testBit 393692 w = true
        · exact FB hN hE m l 629795 393692 a17 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 196608 w = true
      · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 229376 w = true
      · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 233472 w = true
      · exact FB hN hE m l 16543743 233472 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 235520 w = true
      · exact FB hN hE m l 16541695 235520 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 236544 w = true
      · exact FB hN hE m l 16540671 236544 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 15965698 w = true
      · exact FB hN hE m l 786877 15965698 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 15965706 w = true
      · exact FB hN hE m l 811445 15965706 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 15965770 w = true
      · exact FB hN hE m l 811445 15965770 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 16227914 w = true
      · exact FB hN hE m l 549301 16227914 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 8626575 w = true
      · exact FB hN hE m l 7864416 8626575 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 8637451 w = true
      · exact FB hN hE m l 7864432 8637451 a10 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 19] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 2490303 w = true
        · exact FA hN hE m l 2490303 14286912 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 3247146 w = true
        · exact FA hN hE m l 3247146 13005781 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 4194749 w = true
        · exact FA hN hE m l 4194749 12557890 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 8781759 w = true
        · exact FA hN hE m l 8781759 7995456 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 13525397 w = true
          · exact FB hN hE m l 3251306 13525397 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 13525909 w = true
          · exact FB hN hE m l 3251306 13525909 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 13529493 w = true
          · exact FB hN hE m l 3247210 13529493 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 13525405 w = true
          · exact FB hN hE m l 3251298 13525405 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 8806807 w = true
          · exact FB hN hE m l 7969888 8806807 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8807831 w = true
          · exact FB hN hE m l 7968864 8807831 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8812951 w = true
          · exact FB hN hE m l 7962720 8812951 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 8872343 w = true
          · exact FB hN hE m l 7864416 8872343 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 8909207 w = true
          · exact FB hN hE m l 7864416 8909207 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 7233941 w = true
          · exact FB hN hE m l 9542762 7233941 a9 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 16777119 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 8316 w = true
            · exact FA hN hE m l 8316 16751747 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 380 w = true
            · exact FA hN hE m l 380 16751747 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 636 w = true
            · exact FA hN hE m l 636 16751747 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 508 w = true
            · exact FA hN hE m l 508 16751619 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17276 w = true
            · exact FA hN hE m l 17276 16751747 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 29556 w = true
            · exact FA hN hE m l 29556 16747659 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 98400 w = true
            · exact FA hN hE m l 98400 16649371 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 104544 w = true
            · exact FA hN hE m l 104544 16647583 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 106082 w = true
            · exact FA hN hE m l 106082 16646557 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 16252831 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 2203234 w = true
            · exact FA hN hE m l 2203234 14557597 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 4718688 w = true
            · exact FA hN hE m l 4718688 12058527 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 13107296 w = true
            · exact FA hN hE m l 13107296 3578898 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 14024784 w = true
    · exact FB hN hE m l 2752431 14024784 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 7733328 w = true
    · exact FB hN hE m l 9043887 7733328 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 14041168 w = true
    · exact FB hN hE m l 2736047 14041168 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 14049360 w = true
    · exact FB hN hE m l 2727855 14049360 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 16151380 w = true
    · exact FB hN hE m l 625835 16151380 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 16151508 w = true
    · exact FB hN hE m l 625707 16151508 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16180052 w = true
    · exact FB hN hE m l 597155 16180052 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 16180060 w = true
    · exact FB hN hE m l 597155 16180060 a7 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 196608 w = true
      · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 229376 w = true
      · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 200704 w = true
      · exact FB hN hE m l 16576511 200704 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 202752 w = true
      · exact FB hN hE m l 16574463 202752 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 203776 w = true
      · exact FB hN hE m l 16573439 203776 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 15965698 w = true
      · exact FB hN hE m l 786877 15965698 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 15965706 w = true
      · exact FB hN hE m l 811445 15965706 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 15965770 w = true
      · exact FB hN hE m l 811445 15965770 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 16227914 w = true
      · exact FB hN hE m l 549301 16227914 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 8626575 w = true
      · exact FB hN hE m l 7864416 8626575 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 9151375 w = true
      · exact FB hN hE m l 7340128 9151375 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 8642959 w = true
      · exact FB hN hE m l 7864416 8642959 a11 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 10] (hM 1 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 9830482 w = true
      · exact FB hN hE m l 6946733 9830482 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 16147026 w = true
      · exact FB hN hE m l 630189 16147026 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 524323 w = true
      · exact FA hN hE m l 524323 7734364 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 524451 w = true
      · exact FA hN hE m l 524451 7734364 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 525091 w = true
      · exact FA hN hE m l 525091 7734364 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 589859 w = true
      · exact FA hN hE m l 589859 16187356 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 596003 w = true
      · exact FA hN hE m l 596003 16181212 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 622627 w = true
      · exact FA hN hE m l 622627 7734364 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 622635 w = true
      · exact FA hN hE m l 622635 16154580 a8 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 16147538 w = true
      · exact FB hN hE m l 623021 16147538 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 525347 w = true
      · exact FA hN hE m l 525347 16251868 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 525475 w = true
      · exact FA hN hE m l 525475 16251740 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 525859 w = true
      · exact FA hN hE m l 525859 16251356 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 526243 w = true
      · exact FA hN hE m l 526243 16250972 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 594979 w = true
      · exact FA hN hE m l 594979 16182236 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 623651 w = true
      · exact FA hN hE m l 623651 16153564 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 623659 w = true
      · exact FA hN hE m l 623659 16153556 a7 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 393232 w = true
      · exact FB hN hE m l 16383983 393232 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 409616 w = true
      · exact FB hN hE m l 16367599 409616 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 417808 w = true
      · exact FB hN hE m l 16359407 417808 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 13001117 w = true
      · exact FB hN hE m l 3775586 13001117 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 13525405 w = true
      · exact FB hN hE m l 3251298 13525405 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 13033885 w = true
      · exact FB hN hE m l 3742818 13033885 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 13001629 w = true
      · exact FB hN hE m l 3775586 13001629 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 13005717 w = true
      · exact FB hN hE m l 3771498 13005717 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 8807831 w = true
      · exact FB hN hE m l 7966824 8807831 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 8814106 w = true
      · exact FB hN hE m l 7962720 8814106 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 2515990 w = true
      · exact FB hN hE m l 14254184 2515990 a10 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [4, 16] (hM 15 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16318447 w = true
        · exact FA hN hE m l 16318447 458768 a0 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16224256 w = true
          · exact FB hN hE m l 527551 16224256 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 202752 w = true
          · exact FB hN hE m l 16574463 202752 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 203776 w = true
          · exact FB hN hE m l 16573439 203776 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 16227330 w = true
          · exact FB hN hE m l 524733 16227330 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 16227842 w = true
          · exact FB hN hE m l 524733 16227842 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 16227338 w = true
          · exact FB hN hE m l 549301 16227338 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 16194626 w = true
          · exact FB hN hE m l 557501 16194626 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 12747149 w = true
          · exact FB hN hE m l 3767410 12747149 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 12755341 w = true
          · exact FB hN hE m l 3742818 12755341 a8 (by decide +kernel)
          by_cases a9 : Nat.testBit 12771725 w = true
          · exact FB hN hE m l 3742818 12771725 a9 (by decide +kernel)
          by_cases a10 : Nat.testBit 13296013 w = true
          · exact FB hN hE m l 3219042 13296013 a10 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 18] (hM 4 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 131088 w = true
          · exact FB hN hE m l 16646127 131088 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 15957522 w = true
          · exact FB hN hE m l 819629 15957522 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 15953940 w = true
          · exact FB hN hE m l 823211 15953940 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 15954196 w = true
          · exact FB hN hE m l 822443 15954196 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 15954324 w = true
          · exact FB hN hE m l 822315 15954324 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 15950420 w = true
          · exact FB hN hE m l 822443 15950420 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 13328789 w = true
          · exact FB hN hE m l 3443818 13328789 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 12739485 w = true
          · exact FB hN hE m l 3775586 12739485 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 188444 w = true
          · exact FB hN hE m l 16588771 188444 a8 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 393296 w = true
        · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 96 w = true
        · exact FA hN hE m l 96 1441823 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 65632 w = true
        · exact FA hN hE m l 65632 16711583 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 69728 w = true
        · exact FA hN hE m l 69728 16707487 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 71776 w = true
        · exact FA hN hE m l 71776 16705439 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 72800 w = true
        · exact FA hN hE m l 72800 16704415 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 98400 w = true
        · exact FA hN hE m l 98400 1441823 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 524384 w = true
        · exact FA hN hE m l 524384 1441823 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 72802 w = true
        · exact FA hN hE m l 72802 16704413 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 73314 w = true
        · exact FA hN hE m l 73314 16703901 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 104552 w = true
        · exact FA hN hE m l 104552 16671895 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 2169954 w = true
        · exact FA hN hE m l 2169954 14049685 a11 (by decide +kernel)
        by_cases a12 : Nat.testBit 4259936 w = true
        · exact FA hN hE m l 4259936 1441823 a12 (by decide +kernel)
        by_cases a13 : Nat.testBit 12648544 w = true
        · exact FA hN hE m l 12648544 1441823 a13 (by decide +kernel)
        by_cases a14 : Nat.testBit 409680 w = true
        · exact FB hN hE m l 16367535 409680 a14 (by decide +kernel)
        by_cases a15 : Nat.testBit 417872 w = true
        · exact FB hN hE m l 16359343 417872 a15 (by decide +kernel)
        by_cases a16 : Nat.testBit 422484 w = true
        · exact FB hN hE m l 625835 422484 a16 (by decide +kernel)
        by_cases a17 : Nat.testBit 422740 w = true
        · exact FB hN hE m l 625835 422740 a17 (by decide +kernel)
        by_cases a18 : Nat.testBit 393692 w = true
        · exact FB hN hE m l 597027 393692 a18 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | exact (a17 (by decide)).elim | exact (a18 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 196608 w = true
      · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 229376 w = true
      · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 200704 w = true
      · exact FB hN hE m l 16576511 200704 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 202752 w = true
      · exact FB hN hE m l 16574463 202752 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 203776 w = true
      · exact FB hN hE m l 16573439 203776 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 15965698 w = true
      · exact FB hN hE m l 786877 15965698 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 15965706 w = true
      · exact FB hN hE m l 811445 15965706 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 15965770 w = true
      · exact FB hN hE m l 811445 15965770 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 16227914 w = true
      · exact FB hN hE m l 549301 16227914 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 8626575 w = true
      · exact FB hN hE m l 7864416 8626575 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 8637451 w = true
      · exact FB hN hE m l 7864416 8637451 a10 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [6, 19] (hM 5 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 2490303 w = true
        · exact FA hN hE m l 2490303 14286912 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 3218466 w = true
        · exact FA hN hE m l 3218466 13034461 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 4194749 w = true
        · exact FA hN hE m l 4194749 12557890 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 8781759 w = true
        · exact FA hN hE m l 8781759 7995456 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 13525397 w = true
          · exact FB hN hE m l 3251306 13525397 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 13525909 w = true
          · exact FB hN hE m l 3251306 13525909 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 13529493 w = true
          · exact FB hN hE m l 3247210 13529493 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 13558165 w = true
          · exact FB hN hE m l 3218530 13558165 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 13525405 w = true
          · exact FB hN hE m l 3251298 13525405 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 8905111 w = true
          · exact FB hN hE m l 7864416 8905111 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8887322 w = true
          · exact FB hN hE m l 7864416 8887322 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 7233941 w = true
          · exact FB hN hE m l 9542762 7233941 a7 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 16777119 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 8316 w = true
            · exact FA hN hE m l 8316 16751747 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 380 w = true
            · exact FA hN hE m l 380 16751747 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 636 w = true
            · exact FA hN hE m l 636 16751747 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 508 w = true
            · exact FA hN hE m l 508 16751619 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17276 w = true
            · exact FA hN hE m l 17276 16751747 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 29556 w = true
            · exact FA hN hE m l 29556 16747659 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 32888 w = true
            · exact FA hN hE m l 32888 16718979 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 100456 w = true
            · exact FA hN hE m l 100456 16676247 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16675221 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 16252831 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 2199146 w = true
            · exact FA hN hE m l 2199146 14578069 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 4718688 w = true
            · exact FA hN hE m l 4718688 12058527 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 13107296 w = true
            · exact FA hN hE m l 13107296 3611666 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [4, 5] (hM 17 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 196608 w = true
    · exact FB hN hE m l 16580607 196608 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 229376 w = true
    · exact FB hN hE m l 16547839 229376 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 15961098 w = true
    · exact FB hN hE m l 816053 15961098 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 15961610 w = true
    · exact FB hN hE m l 815541 15961610 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 15965194 w = true
    · exact FB hN hE m l 811957 15965194 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 15961162 w = true
    · exact FB hN hE m l 816053 15961162 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 16223306 w = true
    · exact FB hN hE m l 553909 16223306 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 12812685 w = true
    · exact FB hN hE m l 3964530 12812685 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 12829069 w = true
    · exact FB hN hE m l 3939954 12829069 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 12820877 w = true
    · exact FB hN hE m l 3677794 12820877 a9 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [6, 19] (hM 5 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 48 w = true
      · exact FA hN hE m l 48 16777167 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 8252 w = true
      · exact FA hN hE m l 8252 16751811 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 316 w = true
      · exact FA hN hE m l 316 16751811 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 572 w = true
      · exact FA hN hE m l 572 16751811 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 444 w = true
      · exact FA hN hE m l 444 16751683 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 445 w = true
      · exact FA hN hE m l 445 16751682 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 16432 w = true
      · exact FA hN hE m l 16432 16751811 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 29492 w = true
      · exact FA hN hE m l 29492 16747723 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 32824 w = true
      · exact FA hN hE m l 32824 16719043 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 65568 w = true
      · exact FA hN hE m l 65568 393311 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 104488 w = true
      · exact FA hN hE m l 104488 16671959 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 101416 w = true
      · exact FA hN hE m l 101416 16675031 a11 (by decide +kernel)
      by_cases a12 : Nat.testBit 101418 w = true
      · exact FA hN hE m l 101418 16675797 a12 (by decide +kernel)
      by_cases a13 : Nat.testBit 262192 w = true
      · exact FA hN hE m l 262192 16515023 a13 (by decide +kernel)
      by_cases a14 : Nat.testBit 3247146 w = true
      · exact FA hN hE m l 3247146 13005781 a14 (by decide +kernel)
      by_cases a15 : Nat.testBit 4195261 w = true
      · exact FA hN hE m l 4195261 12557378 a15 (by decide +kernel)
      by_cases a16 : Nat.testBit 8490026 w = true
      · exact FA hN hE m l 8490026 8287189 a16 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | exact (a15 (by decide)).elim | exact (a16 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 1] (hM 22 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 16245596 w = true
        · exact FB hN hE m l 531619 16245596 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 7365108 w = true
        · exact FA hN hE m l 7365108 9149963 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 7369204 w = true
        · exact FA hN hE m l 7369204 9145867 a2 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [2, 10] (hM 1 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16147026 w = true
          · exact FB hN hE m l 630189 16147026 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 524323 w = true
          · exact FA hN hE m l 524323 16252892 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 524451 w = true
          · exact FA hN hE m l 524451 16252764 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 525219 w = true
          · exact FA hN hE m l 525219 16251996 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 530467 w = true
          · exact FA hN hE m l 530467 16246748 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 589859 w = true
          · exact FA hN hE m l 589859 16187356 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 622635 w = true
          · exact FA hN hE m l 622635 16154580 a6 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 16148050 w = true
          · exact FB hN hE m l 629165 16148050 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 9045891 w = true
          · exact FB hN hE m l 7469172 9045891 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 525347 w = true
          · exact FA hN hE m l 525347 16251868 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 529443 w = true
          · exact FA hN hE m l 529443 16247772 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 590883 w = true
          · exact FA hN hE m l 590883 16186332 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 623659 w = true
          · exact FA hN hE m l 623659 16153556 a5 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
        · have hE := C m hE
          obtain ⟨w, m, k, l, e⟩ := X [5, 6] (hM 18 (by norm_num)) (by decide)
          by_cases a0 : Nat.testBit 13074845 w = true
          · exact FB hN hE m l 3677282 13074845 a0 (by decide +kernel)
          by_cases a1 : Nat.testBit 13083037 w = true
          · exact FB hN hE m l 3677282 13083037 a1 (by decide +kernel)
          by_cases a2 : Nat.testBit 13091229 w = true
          · exact FB hN hE m l 3677282 13091229 a2 (by decide +kernel)
          by_cases a3 : Nat.testBit 13075357 w = true
          · exact FB hN hE m l 3677282 13075357 a3 (by decide +kernel)
          by_cases a4 : Nat.testBit 13525397 w = true
          · exact FB hN hE m l 3251306 13525397 a4 (by decide +kernel)
          by_cases a5 : Nat.testBit 13529493 w = true
          · exact FB hN hE m l 3247210 13529493 a5 (by decide +kernel)
          by_cases a6 : Nat.testBit 8881183 w = true
          · exact FB hN hE m l 7868512 8881183 a6 (by decide +kernel)
          by_cases a7 : Nat.testBit 8887711 w = true
          · exact FB hN hE m l 7864416 8887711 a7 (by decide +kernel)
          by_cases a8 : Nat.testBit 2616858 w = true
          · exact FB hN hE m l 14159968 2616858 a8 (by decide +kernel)
          interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
          · have hE := C m hE
            obtain ⟨w, m, k, l, e⟩ := X [0, 20] (hM 6 (by norm_num)) (by decide)
            by_cases a0 : Nat.testBit 393296 w = true
            · exact FB hN hE m l 16383919 393296 a0 (by decide +kernel)
            by_cases a1 : Nat.testBit 96 w = true
            · exact FA hN hE m l 96 16777119 a1 (by decide +kernel)
            by_cases a2 : Nat.testBit 8316 w = true
            · exact FA hN hE m l 8316 16751747 a2 (by decide +kernel)
            by_cases a3 : Nat.testBit 380 w = true
            · exact FA hN hE m l 380 16751747 a3 (by decide +kernel)
            by_cases a4 : Nat.testBit 636 w = true
            · exact FA hN hE m l 636 16751747 a4 (by decide +kernel)
            by_cases a5 : Nat.testBit 508 w = true
            · exact FA hN hE m l 508 16751619 a5 (by decide +kernel)
            by_cases a6 : Nat.testBit 17276 w = true
            · exact FA hN hE m l 17276 16751747 a6 (by decide +kernel)
            by_cases a7 : Nat.testBit 516184 w = true
            · exact FB hN hE m l 532387 516184 a7 (by decide +kernel)
            by_cases a8 : Nat.testBit 29556 w = true
            · exact FA hN hE m l 29556 16747659 a8 (by decide +kernel)
            by_cases a9 : Nat.testBit 100456 w = true
            · exact FA hN hE m l 100456 16676247 a9 (by decide +kernel)
            by_cases a10 : Nat.testBit 101994 w = true
            · exact FA hN hE m l 101994 16675221 a10 (by decide +kernel)
            by_cases a11 : Nat.testBit 524384 w = true
            · exact FA hN hE m l 524384 16252831 a11 (by decide +kernel)
            by_cases a12 : Nat.testBit 2199146 w = true
            · exact FA hN hE m l 2199146 14578069 a12 (by decide +kernel)
            by_cases a13 : Nat.testBit 4718688 w = true
            · exact FA hN hE m l 4718688 12058527 a13 (by decide +kernel)
            by_cases a14 : Nat.testBit 8490602 w = true
            · exact FA hN hE m l 8490602 8286613 a14 (by decide +kernel)
            interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip

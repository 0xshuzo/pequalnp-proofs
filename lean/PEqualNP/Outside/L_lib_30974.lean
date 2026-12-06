import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30974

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

end PEqualNP.Outside.L_lib_30974

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_30974 in
theorem PEqualNP.Outside.L_lib_30974 : (let N : List (List ℕ) := [[2, 5], [0, 17], [3, 8], [4, 14], [1, 16], [2, 6], [3, 7], [2, 3], [3, 9], [4, 10], [3, 11], [4, 12], [3, 13], [3, 4], [4, 15], [1, 4], [0, 1], [0, 18], [0, 2]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 19 → ∀ w ∈ ([[2, 5], [0, 17], [3, 8], [4, 14], [1, 16], [2, 6], [3, 7], [2, 3], [3, 9], [4, 10], [3, 11], [4, 12], [3, 13], [3, 4], [4, 15], [1, 4], [0, 1], [0, 18], [0, 2]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, m, k, l, e⟩ := X [3, 4] (hM 13 (by norm_num)) (by decide)
  by_cases a0 : Nat.testBit 409350 w = true
  · exact FB hN hE m l 114937 409350 a0 (by decide +kernel)
  by_cases a1 : Nat.testBit 442118 w = true
  · exact FB hN hE m l 82169 442118 a1 (by decide +kernel)
  by_cases a2 : Nat.testBit 458502 w = true
  · exact FB hN hE m l 65785 458502 a2 (by decide +kernel)
  by_cases a3 : Nat.testBit 409478 w = true
  · exact FB hN hE m l 114809 409478 a3 (by decide +kernel)
  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 2] (hM 18 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 393218 w = true
    · exact FB hN hE m l 131069 393218 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 425986 w = true
    · exact FB hN hE m l 98301 425986 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 442370 w = true
    · exact FB hN hE m l 81917 442370 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 508122 w = true
    · exact FB hN hE m l 16165 508122 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 393338 w = true
    · exact FB hN hE m l 16133 393338 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 450762 w = true
    · exact FB hN hE m l 69429 450762 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 454858 w = true
    · exact FB hN hE m l 69429 454858 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 456906 w = true
    · exact FB hN hE m l 66357 456906 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 457930 w = true
    · exact FB hN hE m l 66357 457930 a8 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [3, 8] (hM 2 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 393222 w = true
      · exact FB hN hE m l 131065 393222 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 5 w = true
      · exact FA hN hE m l 5 393498 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 37 w = true
      · exact FA hN hE m l 37 393498 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 133 w = true
      · exact FA hN hE m l 133 524154 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 197 w = true
      · exact FA hN hE m l 197 393498 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 8197 w = true
      · exact FA hN hE m l 8197 516090 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 12293 w = true
      · exact FA hN hE m l 12293 511994 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 14341 w = true
      · exact FA hN hE m l 14341 509946 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 15877 w = true
      · exact FA hN hE m l 15877 508410 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 65541 w = true
      · exact FA hN hE m l 65541 393498 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 80117 w = true
      · exact FA hN hE m l 80117 444170 a10 (by decide +kernel)
      by_cases a11 : Nat.testBit 425990 w = true
      · exact FB hN hE m l 98297 425990 a11 (by decide +kernel)
      by_cases a12 : Nat.testBit 442374 w = true
      · exact FB hN hE m l 81913 442374 a12 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [3, 9] (hM 8 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 442630 w = true
      · exact FB hN hE m l 81017 442630 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 261 w = true
      · exact FA hN hE m l 261 524026 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 293 w = true
      · exact FA hN hE m l 293 523994 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 389 w = true
      · exact FA hN hE m l 389 523898 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 485 w = true
      · exact FA hN hE m l 485 523802 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 8453 w = true
      · exact FA hN hE m l 8453 515834 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 12549 w = true
      · exact FA hN hE m l 12549 511738 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 14597 w = true
      · exact FA hN hE m l 14597 509690 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 15621 w = true
      · exact FA hN hE m l 15621 508666 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 65797 w = true
      · exact FA hN hE m l 65797 458490 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 65813 w = true
      · exact FA hN hE m l 65813 458474 a10 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 2] (hM 18 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 393218 w = true
    · exact FB hN hE m l 131069 393218 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 425986 w = true
    · exact FB hN hE m l 98301 425986 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 442370 w = true
    · exact FB hN hE m l 81917 442370 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 508122 w = true
    · exact FB hN hE m l 16165 508122 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 443594 w = true
    · exact FB hN hE m l 80693 443594 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 446666 w = true
    · exact FB hN hE m l 77621 446666 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 448714 w = true
    · exact FB hN hE m l 74549 448714 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 450762 w = true
    · exact FB hN hE m l 69429 450762 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 450794 w = true
    · exact FB hN hE m l 69397 450794 a8 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 3] (hM 7 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 409570 w = true
      · exact FB hN hE m l 114717 409570 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 225 w = true
      · exact FA hN hE m l 225 393246 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 65761 w = true
      · exact FA hN hE m l 65761 393246 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 69617 w = true
      · exact FA hN hE m l 69617 442382 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 442338 w = true
      · exact FB hN hE m l 81949 442338 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 458722 w = true
      · exact FB hN hE m l 65565 458722 a5 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 3] (hM 7 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 409314 w = true
      · exact FB hN hE m l 114973 409314 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 225 w = true
      · exact FA hN hE m l 225 393246 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 16353 w = true
      · exact FA hN hE m l 16353 393246 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 65761 w = true
      · exact FA hN hE m l 65761 393246 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 69617 w = true
      · exact FA hN hE m l 69617 442382 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 442082 w = true
      · exact FB hN hE m l 82205 442082 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 458466 w = true
      · exact FB hN hE m l 65821 458466 a6 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 2] (hM 18 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 393218 w = true
    · exact FB hN hE m l 131069 393218 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 425986 w = true
    · exact FB hN hE m l 98301 425986 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 442370 w = true
    · exact FB hN hE m l 81917 442370 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 507930 w = true
    · exact FB hN hE m l 16357 507930 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 443402 w = true
    · exact FB hN hE m l 80885 443402 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 446474 w = true
    · exact FB hN hE m l 77813 446474 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 448522 w = true
    · exact FB hN hE m l 74741 448522 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 450570 w = true
    · exact FB hN hE m l 69621 450570 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 443466 w = true
    · exact FB hN hE m l 80821 443466 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 443498 w = true
    · exact FB hN hE m l 80789 443498 a9 (by decide +kernel)
    by_cases a10 : Nat.testBit 442570 w = true
    · exact FB hN hE m l 81717 442570 a10 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 3] (hM 7 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 409538 w = true
      · exact FB hN hE m l 114749 409538 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 225 w = true
      · exact FA hN hE m l 225 393246 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 65761 w = true
      · exact FA hN hE m l 65761 393246 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 81905 w = true
      · exact FA hN hE m l 81905 442382 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 442306 w = true
      · exact FB hN hE m l 81981 442306 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 458690 w = true
      · exact FB hN hE m l 65597 458690 a5 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 3] (hM 7 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 409282 w = true
      · exact FB hN hE m l 115005 409282 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 225 w = true
      · exact FA hN hE m l 225 393246 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 16353 w = true
      · exact FA hN hE m l 16353 393246 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 65761 w = true
      · exact FA hN hE m l 65761 393246 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 81905 w = true
      · exact FA hN hE m l 81905 442382 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 442050 w = true
      · exact FB hN hE m l 82237 442050 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 458434 w = true
      · exact FB hN hE m l 65853 458434 a6 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [0, 2] (hM 18 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 393218 w = true
    · exact FB hN hE m l 131069 393218 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 425986 w = true
    · exact FB hN hE m l 98301 425986 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 442370 w = true
    · exact FB hN hE m l 81917 442370 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 457930 w = true
    · exact FB hN hE m l 66357 457930 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 457962 w = true
    · exact FB hN hE m l 66325 457962 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 442586 w = true
    · exact FB hN hE m l 81701 442586 a5 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [3, 8] (hM 2 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 393222 w = true
      · exact FB hN hE m l 131065 393222 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 5 w = true
      · exact FA hN hE m l 5 474882 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 37 w = true
      · exact FA hN hE m l 37 393498 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 133 w = true
      · exact FA hN hE m l 133 524154 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 197 w = true
      · exact FA hN hE m l 197 393498 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 65541 w = true
      · exact FA hN hE m l 65541 458746 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 66069 w = true
      · exact FA hN hE m l 66069 458218 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 69269 w = true
      · exact FA hN hE m l 69269 455018 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 78053 w = true
      · exact FA hN hE m l 78053 446226 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 425990 w = true
      · exact FB hN hE m l 98297 425990 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 442374 w = true
      · exact FB hN hE m l 81913 442374 a10 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [3, 9] (hM 8 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 442630 w = true
      · exact FB hN hE m l 68729 442630 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 261 w = true
      · exact FA hN hE m l 261 524026 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 293 w = true
      · exact FA hN hE m l 293 523994 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 389 w = true
      · exact FA hN hE m l 389 523898 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 485 w = true
      · exact FA hN hE m l 485 523802 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 65797 w = true
      · exact FA hN hE m l 65797 458490 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 65813 w = true
      · exact FA hN hE m l 65813 458474 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 67893 w = true
      · exact FA hN hE m l 67893 456202 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 78117 w = true
      · exact FA hN hE m l 78117 445970 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 81381 w = true
      · exact FA hN hE m l 81381 442906 a9 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 16] (hM 4 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 65533 w = true
      · exact FA hN hE m l 65533 458754 a0 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 17] (hM 1 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 376710 w = true
        · exact FB hN hE m l 147577 376710 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 49154 w = true
        · exact FB hN hE m l 475133 49154 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 392202 w = true
        · exact FB hN hE m l 131893 392202 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 392394 w = true
        · exact FB hN hE m l 131893 392394 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 392426 w = true
        · exact FB hN hE m l 131861 392426 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 49178 w = true
        · exact FB hN hE m l 475109 49178 a5 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [0, 18] (hM 17 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 131074 w = true
        · exact FB hN hE m l 393213 131074 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 196610 w = true
        · exact FB hN hE m l 327677 196610 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 163842 w = true
        · exact FB hN hE m l 360445 163842 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 180226 w = true
        · exact FB hN hE m l 344061 180226 a3 (by decide +kernel)
        by_cases a4 : Nat.testBit 204802 w = true
        · exact FB hN hE m l 319485 204802 a4 (by decide +kernel)
        by_cases a5 : Nat.testBit 208898 w = true
        · exact FB hN hE m l 315389 208898 a5 (by decide +kernel)
        by_cases a6 : Nat.testBit 210946 w = true
        · exact FB hN hE m l 313341 210946 a6 (by decide +kernel)
        by_cases a7 : Nat.testBit 211970 w = true
        · exact FB hN hE m l 312317 211970 a7 (by decide +kernel)
        by_cases a8 : Nat.testBit 212482 w = true
        · exact FB hN hE m l 311805 212482 a8 (by decide +kernel)
        by_cases a9 : Nat.testBit 212738 w = true
        · exact FB hN hE m l 311549 212738 a9 (by decide +kernel)
        by_cases a10 : Nat.testBit 245638 w = true
        · exact FB hN hE m l 278649 245638 a10 (by decide +kernel)
        by_cases a11 : Nat.testBit 180242 w = true
        · exact FB hN hE m l 81701 180242 a11 (by decide +kernel)
        by_cases a12 : Nat.testBit 180378 w = true
        · exact FB hN hE m l 81701 180378 a12 (by decide +kernel)
        by_cases a13 : Nat.testBit 180442 w = true
        · exact FB hN hE m l 81701 180442 a13 (by decide +kernel)
        by_cases a14 : Nat.testBit 131194 w = true
        · exact FB hN hE m l 81669 131194 a14 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | exact (a11 (by decide)).elim | exact (a12 (by decide)).elim | exact (a13 (by decide)).elim | exact (a14 (by decide)).elim | skip

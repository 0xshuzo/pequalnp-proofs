import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30996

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

end PEqualNP.Outside.L_lib_30996

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open PEqualNP.Outside.L_lib_30996 in
theorem PEqualNP.Outside.L_lib_30996 : (let N : List (List ℕ) := [[3, 5], [2, 10], [4, 14], [1, 8], [0, 16], [3, 6], [1, 7], [1, 3], [1, 9], [1, 2], [2, 11], [4, 12], [2, 13], [2, 4], [4, 15], [0, 4], [0, 17], [3, 18], [0, 19], [0, 3]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 20 → ∀ w ∈ ([[3, 5], [2, 10], [4, 14], [1, 8], [0, 16], [3, 6], [1, 7], [1, 3], [1, 9], [1, 2], [2, 11], [4, 12], [2, 13], [2, 4], [4, 15], [0, 4], [0, 17], [3, 18], [0, 19], [0, 3]] : List (List ℕ)).getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ a b, (a, b) ∈ ([] : List (ℕ × ℕ)) → b ∈ M.getD a [] := by intro a b h; simp at h
  obtain ⟨w, m, k, l, e⟩ := X [0, 4] (hM 15 (by norm_num)) (by decide)
  by_cases a0 : Nat.testBit 49932 w = true
  · exact FB hN hE m l 998643 49932 a0 (by decide +kernel)
  by_cases a1 : Nat.testBit 574220 w = true
  · exact FB hN hE m l 474355 574220 a1 (by decide +kernel)
  by_cases a2 : Nat.testBit 1045260 w = true
  · exact FB hN hE m l 3315 1045260 a2 (by decide +kernel)
  by_cases a3 : Nat.testBit 50060 w = true
  · exact FB hN hE m l 998515 50060 a3 (by decide +kernel)
  interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [1, 3] (hM 7 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 225 w = true
    · exact FA hN hE m l 225 1048350 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 241 w = true
    · exact FA hN hE m l 241 1048334 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 3313 w = true
    · exact FA hN hE m l 3313 1045262 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 15601 w = true
    · exact FA hN hE m l 15601 1032974 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 32993 w = true
    · exact FA hN hE m l 32993 986394 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 53989 w = true
    · exact FA hN hE m l 53989 986394 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 62437 w = true
    · exact FA hN hE m l 62437 986138 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 65777 w = true
    · exact FA hN hE m l 65777 982798 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 458993 w = true
    · exact FA hN hE m l 458993 589582 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 786657 w = true
    · exact FA hN hE m l 786657 261918 a9 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [3, 5] (hM 0 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 998611 w = true
    · exact FA hN hE m l 998611 49964 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 49669 w = true
    · exact FA hN hE m l 49669 986618 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 58117 w = true
    · exact FA hN hE m l 58117 986362 a2 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [3, 6] (hM 5 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 998451 w = true
    · exact FA hN hE m l 998451 50124 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 53797 w = true
    · exact FA hN hE m l 53797 986586 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 54053 w = true
    · exact FA hN hE m l 54053 986202 a2 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [1, 3] (hM 7 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 161 w = true
      · exact FA hN hE m l 161 1048414 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 177 w = true
      · exact FA hN hE m l 177 1048398 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 225 w = true
      · exact FA hN hE m l 225 1048346 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 3249 w = true
      · exact FA hN hE m l 3249 1045326 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 15537 w = true
      · exact FA hN hE m l 15537 1033038 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 32929 w = true
      · exact FA hN hE m l 32929 986394 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 49829 w = true
      · exact FA hN hE m l 49829 986458 a6 (by decide +kernel)
      by_cases a7 : Nat.testBit 62373 w = true
      · exact FA hN hE m l 62373 986202 a7 (by decide +kernel)
      by_cases a8 : Nat.testBit 65713 w = true
      · exact FA hN hE m l 65713 982862 a8 (by decide +kernel)
      by_cases a9 : Nat.testBit 458929 w = true
      · exact FA hN hE m l 458929 589646 a9 (by decide +kernel)
      by_cases a10 : Nat.testBit 786593 w = true
      · exact FA hN hE m l 786593 261982 a10 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [1, 3] (hM 7 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 225 w = true
    · exact FA hN hE m l 225 50956 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 524513 w = true
    · exact FA hN hE m l 524513 50956 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 262369 w = true
    · exact FA hN hE m l 262369 50956 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 393441 w = true
    · exact FA hN hE m l 393441 50956 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 65761 w = true
    · exact FA hN hE m l 65761 50956 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 241 w = true
    · exact FA hN hE m l 241 1048334 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 2289 w = true
    · exact FA hN hE m l 2289 1046286 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 14577 w = true
    · exact FA hN hE m l 14577 1033998 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 50149 w = true
    · exact FA hN hE m l 50149 986138 a8 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 10] (hM 1 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 997619 w = true
      · exact FA hN hE m l 997619 50956 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 49251 w = true
      · exact FA hN hE m l 49251 999324 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 10 w = true
      · exact FB hN hE m l 1048565 10 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 266 w = true
      · exact FB hN hE m l 1269 266 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 778 w = true
      · exact FB hN hE m l 1047797 778 a4 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | skip
  · have hE := C m hE
    obtain ⟨w, m, k, l, e⟩ := X [1, 3] (hM 7 (by norm_num)) (by decide)
    by_cases a0 : Nat.testBit 225 w = true
    · exact FA hN hE m l 225 56076 a0 (by decide +kernel)
    by_cases a1 : Nat.testBit 524513 w = true
    · exact FA hN hE m l 524513 56076 a1 (by decide +kernel)
    by_cases a2 : Nat.testBit 262369 w = true
    · exact FA hN hE m l 262369 56076 a2 (by decide +kernel)
    by_cases a3 : Nat.testBit 393441 w = true
    · exact FA hN hE m l 393441 56076 a3 (by decide +kernel)
    by_cases a4 : Nat.testBit 65761 w = true
    · exact FA hN hE m l 65761 56076 a4 (by decide +kernel)
    by_cases a5 : Nat.testBit 241 w = true
    · exact FA hN hE m l 241 1048334 a5 (by decide +kernel)
    by_cases a6 : Nat.testBit 8433 w = true
    · exact FA hN hE m l 8433 1040142 a6 (by decide +kernel)
    by_cases a7 : Nat.testBit 49377 w = true
    · exact FA hN hE m l 49377 991006 a7 (by decide +kernel)
    by_cases a8 : Nat.testBit 49893 w = true
    · exact FA hN hE m l 49893 998682 a8 (by decide +kernel)
    by_cases a9 : Nat.testBit 50149 w = true
    · exact FA hN hE m l 50149 998426 a9 (by decide +kernel)
    by_cases a10 : Nat.testBit 62181 w = true
    · exact FA hN hE m l 62181 986394 a10 (by decide +kernel)
    interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | exact (a7 (by decide)).elim | exact (a8 (by decide)).elim | exact (a9 (by decide)).elim | exact (a10 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 10] (hM 1 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 991475 w = true
      · exact FA hN hE m l 991475 57100 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 49251 w = true
      · exact FA hN hE m l 49251 987036 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 10 w = true
      · exact FB hN hE m l 1048565 10 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 266 w = true
      · exact FB hN hE m l 1269 266 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 778 w = true
      · exact FB hN hE m l 1047797 778 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 985882 w = true
      · exact FB hN hE m l 50405 985882 a5 (by decide +kernel)
      by_cases a6 : Nat.testBit 210970 w = true
      · exact FB hN hE m l 837605 210970 a6 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | exact (a6 (by decide)).elim | skip
    · have hE := C m hE
      obtain ⟨w, m, k, l, e⟩ := X [2, 11] (hM 10 (by norm_num)) (by decide)
      by_cases a0 : Nat.testBit 992499 w = true
      · exact FA hN hE m l 992499 56076 a0 (by decide +kernel)
      by_cases a1 : Nat.testBit 34019 w = true
      · exact FA hN hE m l 34019 989980 a1 (by decide +kernel)
      by_cases a2 : Nat.testBit 50403 w = true
      · exact FA hN hE m l 50403 989980 a2 (by decide +kernel)
      by_cases a3 : Nat.testBit 1034 w = true
      · exact FB hN hE m l 2289 1034 a3 (by decide +kernel)
      by_cases a4 : Nat.testBit 1290 w = true
      · exact FB hN hE m l 2289 1290 a4 (by decide +kernel)
      by_cases a5 : Nat.testBit 1546 w = true
      · exact FB hN hE m l 2289 1546 a5 (by decide +kernel)
      interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | exact (a4 (by decide)).elim | exact (a5 (by decide)).elim | skip
      · have hE := C m hE
        obtain ⟨w, m, k, l, e⟩ := X [2, 4] (hM 13 (by norm_num)) (by decide)
        by_cases a0 : Nat.testBit 996618 w = true
        · exact FB hN hE m l 51441 996618 a0 (by decide +kernel)
        by_cases a1 : Nat.testBit 14561 w = true
        · exact FA hN hE m l 14561 1034014 a1 (by decide +kernel)
        by_cases a2 : Nat.testBit 63713 w = true
        · exact FA hN hE m l 63713 984350 a2 (by decide +kernel)
        by_cases a3 : Nat.testBit 13834 w = true
        · exact FB hN hE m l 2289 13834 a3 (by decide +kernel)
        interval_cases w <;> first | exact (k (by decide)).elim | exact (e rfl).elim | exact (a0 (by decide)).elim | exact (a1 (by decide)).elim | exact (a2 (by decide)).elim | exact (a3 (by decide)).elim | skip

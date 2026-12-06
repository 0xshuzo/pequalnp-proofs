import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.Outside.L_lib_28993

theorem extra (L : List ℕ) (n v : ℕ) (K : List ℕ) (d : ℕ) (hR : ∀ w ∈ L, w < n ∧ w ≠ v)
    (hd : K.length < d) (hC : d ≤ L.toFinset.card) : ∃ e ∈ L, e < n ∧ e ≠ v ∧ e ∉ K := by
  by_contra hc
  have hsub : L.toFinset ⊆ K.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    by_contra hxK
    exact hc ⟨x, hx, (hR x hx).1, (hR x hx).2, hxK⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le K
  omega

theorem enil (M : List (List ℕ)) : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by
  intro e he
  cases he

theorem econs {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (h : w ∈ M.getD v [])
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) : ∀ e ∈ (v, w) :: E, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact h
  · exact hE e he

theorem leaf (n a b : ℕ) (N M : List (List ℕ)) (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) (s P Q : List ℕ)
    (hc : a ∈ P ∧ b ∈ Q ∧ (∀ v ∈ P ++ Q, v < n ∧ (s.getD v 0 ∈ N.getD v [] ∨ (v, s.getD v 0) ∈ E)) ∧
      (∀ v ∈ P, s.getD v 0 ∈ P) ∧ (∀ v ∈ Q, s.getD v 0 ∈ Q) ∧ (∀ v ∈ P, v ∉ Q)) :
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨hPa, hQb, hA, hPc, hQc, hPQ⟩ := hc
  have arc : ∀ v ∈ P ++ Q, s.getD v 0 ∈ M.getD v [] := by
    intro v hv
    obtain ⟨hv, h | h⟩ := hA v hv
    · exact hN v hv _ h
    · exact hE _ h
  have hp : ∀ i, (fun v => s.getD v 0)^[i] a ∈ P := by
    intro i
    induction i with
    | zero => exact hPa
    | succ i ih => rw [Function.iterate_succ_apply']; exact hPc _ ih
  have hq : ∀ i, (fun v => s.getD v 0)^[i] b ∈ Q := by
    intro i
    induction i with
    | zero => exact hQb
    | succ i ih => rw [Function.iterate_succ_apply']; exact hQc _ ih
  refine ⟨fun i => (fun v => s.getD v 0)^[i] a, fun i => (fun v => s.getD v 0)^[i] b, rfl, rfl,
    fun i => ⟨?_, ?_⟩, fun i j h => hPQ _ (hp i) ?_⟩
  · show (fun v => s.getD v 0)^[i + 1] a ∈ M.getD ((fun v => s.getD v 0)^[i] a) []
    rw [Function.iterate_succ_apply']
    exact arc _ (List.mem_append_left _ (hp i))
  · show (fun v => s.getD v 0)^[i + 1] b ∈ M.getD ((fun v => s.getD v 0)^[i] b) []
    rw [Function.iterate_succ_apply']
    exact arc _ (List.mem_append_right _ (hq i))
  · have h' : (fun v => s.getD v 0)^[i] a = (fun v => s.getD v 0)^[j] b := h
    rw [h']
    exact hq j

end PEqualNP.Outside.L_lib_28993

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28993 : (
  let N : List (List ℕ) := [[6, 7], [3, 8], [4, 9], [2, 4], [0, 5], [0, 1], [1, 3, 7], [1, 3], [2, 3], [0, 4]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hN : ∀ v, v < 10 → ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hR : ∀ v, v < 10 → ∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v := fun v hv => (hM v hv).2.1
  have hC : ∀ v, v < 10 → 3 ≤ (M.getD v []).toFinset.card := fun v hv => (hM v hv).2.2
  obtain ⟨e1, he1, hl1, hv1, hk1⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 7 [1, 3] 3 (hR 7 (by decide)) (by decide) (hC 7 (by decide))
  have c1 : ∀ x : ℕ, x < 10 → x ≠ 7 ∧ x ∉ [1, 3] → x ∈ [0, 2, 4, 5, 6, 8, 9] := by decide
  have m1 := c1 e1 hl1 ⟨hv1, hk1⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at m1
  rcases m1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)) [7, 3, 9, 4, 5, 1, 1, 0, 3, 0] [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide)
  · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)) [7, 3, 9, 4, 5, 1, 1, 2, 3, 0] [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide)
  · obtain ⟨e2, he2, hl2, hv2, hk2⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 9 [0, 4] 3 (hR 9 (by decide)) (by decide) (hC 9 (by decide))
    have c2 : ∀ x : ℕ, x < 10 → x ≠ 9 ∧ x ∉ [0, 4] → x ∈ [1, 2, 3, 5, 6, 7, 8] := by decide
    have m2 := c2 e2 hl2 ⟨hv2, hk2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m2
    rcases m2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 8, 9, 4, 0, 0, 3, 3, 2, 1] [1, 2, 8, 9] [0, 3, 4, 5, 6, 7] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 3, 9, 4, 0, 0, 1, 1, 3, 2] [2, 9] [0, 1, 3, 4, 5, 6, 7, 8] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 3, 9, 2, 0, 0, 7, 4, 2, 3] [1, 2, 3, 8, 9] [0, 4, 5, 6, 7] (by decide)
    · obtain ⟨e3, he3, hl3, hv3, hk3⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 8 [2, 3] 3 (hR 8 (by decide)) (by decide) (hC 8 (by decide))
      have c3 : ∀ x : ℕ, x < 10 → x ≠ 8 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 9] := by decide
      have m3 := c3 e3 hl3 ⟨hv3, hk3⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m3
      rcases m3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e4, he4, hl4, hv4, hk4⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 1 [3, 8] 3 (hR 1 (by decide)) (by decide) (hC 1 (by decide))
        have c4 : ∀ x : ℕ, x < 10 → x ≠ 1 ∧ x ∉ [3, 8] → x ∈ [0, 2, 4, 5, 6, 7, 9] := by decide
        have m4 := c4 e4 hl4 ⟨hv4, hk4⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m4
        rcases m4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨e5, he5, hl5, hv5, hk5⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 5 [0, 1] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
          have c5 : ∀ x : ℕ, x < 10 → x ≠ 5 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 6, 7, 8, 9] := by decide
          have m5 := c5 e5 hl5 ⟨hv5, hk5⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m5
          rcases m5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨e6, he6, hl6, hv6, hk6⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 4 [0, 5] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
            have c6 : ∀ x : ℕ, x < 10 → x ≠ 4 ∧ x ∉ [0, 5] → x ∈ [1, 2, 3, 6, 7, 8, 9] := by decide
            have m6 := c6 e6 hl6 ⟨hv6, hk6⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m6
            rcases m6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · obtain ⟨e7, he7, hl7, hv7, hk7⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 3 [2, 4] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
              have c7 : ∀ x : ℕ, x < 10 → x ≠ 3 ∧ x ∉ [2, 4] → x ∈ [0, 1, 5, 6, 7, 8, 9] := by decide
              have m7 := c7 e7 hl7 ⟨hv7, hk7⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m7
              rcases m7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 8, 4, 0, 1, 0, 3, 3, 2, 0] [1, 2, 4, 8] [0, 3, 5, 6, 7, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 1, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 5, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 6, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 8, 4, 7, 1, 0, 3, 3, 2, 0] [1, 2, 4, 8] [0, 3, 5, 6, 7, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 8, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 9, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 8, 4, 2, 2, 0, 1, 1, 0, 0] [2, 3, 4] [0, 1, 5, 6, 7, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 8, 4, 2, 3, 0, 1, 1, 0, 0] [2, 3, 4] [0, 1, 5, 6, 7, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [7, 8, 4, 2, 6, 0, 3, 1, 0, 0] [2, 3, 4, 6] [0, 1, 5, 7, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 8, 4, 2, 7, 0, 1, 3, 0, 0] [2, 3, 4, 7] [0, 1, 5, 6, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 0, 4, 2, 8, 0, 1, 1, 2, 0] [2, 3, 4, 8] [0, 1, 5, 6, 7, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 8, 4, 2, 9, 0, 1, 1, 0, 4] [2, 3, 4, 9] [0, 1, 5, 6, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 0, 9, 4, 5, 3, 1, 3, 3, 0] [0, 1, 2, 6, 9] [3, 4, 5, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 0, 9, 4, 5, 4, 1, 3, 3, 0] [0, 1, 2, 6, 9] [3, 4, 5, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [7, 0, 9, 4, 5, 6, 3, 1, 3, 0] [0, 1, 2, 7, 9] [3, 4, 5, 6, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 0, 9, 4, 5, 7, 1, 3, 3, 0] [0, 1, 2, 6, 9] [3, 4, 5, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 0, 9, 4, 5, 8, 1, 3, 3, 0] [0, 1, 2, 6, 9] [3, 4, 5, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 3, 4, 2, 0, 9, 1, 1, 2, 5] [0, 1, 2, 3, 4, 6, 7, 8] [5, 9] (by decide)
        · obtain ⟨e5, he5, hl5, hv5, hk5⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 5 [0, 1] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
          have c5 : ∀ x : ℕ, x < 10 → x ≠ 5 ∧ x ∉ [0, 1] → x ∈ [2, 3, 4, 6, 7, 8, 9] := by decide
          have m5 := c5 e5 hl5 ⟨hv5, hk5⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at m5
          rcases m5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨e6, he6, hl6, hv6, hk6⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 4 [0, 5] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
            have c6 : ∀ x : ℕ, x < 10 → x ≠ 4 ∧ x ∉ [0, 5] → x ∈ [1, 2, 3, 6, 7, 8, 9] := by decide
            have m6 := c6 e6 hl6 ⟨hv6, hk6⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at m6
            rcases m6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · obtain ⟨e7, he7, hl7, hv7, hk7⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 3 [2, 4] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
              have c7 : ∀ x : ℕ, x < 10 → x ≠ 3 ∧ x ∉ [2, 4] → x ∈ [0, 1, 5, 6, 7, 8, 9] := by decide
              have m7 := c7 e7 hl7 ⟨hv7, hk7⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m7
              rcases m7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 2, 4, 0, 1, 0, 3, 3, 3, 0] [1, 2, 4] [0, 3, 5, 6, 7, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 1, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 2, 4, 5, 1, 0, 3, 3, 3, 0] [1, 2, 4] [0, 3, 5, 6, 7, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 2, 4, 6, 1, 0, 3, 3, 3, 0] [1, 2, 4] [0, 3, 5, 6, 7, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 2, 4, 7, 1, 0, 3, 3, 3, 0] [1, 2, 4] [0, 3, 5, 6, 7, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 2, 4, 8, 1, 0, 3, 3, 3, 0] [1, 2, 4] [0, 3, 5, 6, 7, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 2, 4, 9, 1, 0, 3, 3, 3, 0] [1, 2, 4] [0, 3, 5, 6, 7, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 8, 4, 2, 2, 0, 1, 1, 0, 0] [2, 3, 4] [0, 1, 5, 6, 7, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 8, 4, 2, 3, 0, 1, 1, 0, 0] [2, 3, 4] [0, 1, 5, 6, 7, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [7, 8, 4, 2, 6, 0, 3, 1, 0, 0] [2, 3, 4, 6] [0, 1, 5, 7, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 8, 4, 2, 7, 0, 1, 3, 0, 0] [2, 3, 4, 7] [0, 1, 5, 6, 8, 9] (by decide)
            · obtain ⟨e7, he7, hl7, hv7, hk7⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 3 [2, 4] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
              have c7 : ∀ x : ℕ, x < 10 → x ≠ 3 ∧ x ∉ [2, 4] → x ∈ [0, 1, 5, 6, 7, 8, 9] := by decide
              have m7 := c7 e7 hl7 ⟨hv7, hk7⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m7
              rcases m7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 3, 4, 0, 8, 0, 1, 1, 2, 0] [2, 4, 8] [0, 1, 3, 5, 6, 7, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 1, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 5, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 6, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [6, 3, 4, 7, 8, 0, 1, 1, 2, 0] [2, 4, 8] [0, 1, 3, 5, 6, 7, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 8, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
              · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he7 (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))))) [7, 3, 4, 9, 0, 1, 1, 4, 3, 5] [0, 2, 4, 7] [1, 3, 5, 6, 8, 9] (by decide)
            · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he6 (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))))) [6, 8, 4, 2, 9, 0, 1, 1, 0, 4] [2, 3, 4, 9] [0, 1, 5, 6, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 2, 9, 4, 5, 3, 1, 3, 3, 0] [0, 1, 2, 6, 9] [3, 4, 5, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 2, 9, 4, 5, 4, 1, 3, 3, 0] [0, 1, 2, 6, 9] [3, 4, 5, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [7, 2, 9, 4, 5, 6, 3, 1, 3, 0] [0, 1, 2, 7, 9] [3, 4, 5, 6, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 2, 9, 4, 5, 7, 1, 3, 3, 0] [0, 1, 2, 6, 9] [3, 4, 5, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 2, 9, 4, 5, 8, 1, 3, 3, 0] [0, 1, 2, 6, 9] [3, 4, 5, 7, 8] (by decide)
          · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he5 (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))))) [6, 3, 4, 2, 0, 9, 1, 1, 2, 5] [0, 1, 2, 3, 4, 6, 7, 8] [5, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 4, 9, 2, 5, 1, 3, 1, 2, 0] [0, 2, 3, 6, 8, 9] [1, 4, 5, 7] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 5, 4, 2, 0, 1, 3, 1, 2, 5] [0, 2, 3, 4, 6, 8] [1, 5, 7, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [7, 6, 4, 2, 0, 1, 1, 3, 2, 5] [0, 2, 3, 4, 7, 8] [1, 5, 6, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 7, 4, 2, 0, 1, 3, 1, 2, 5] [0, 2, 3, 4, 6, 8] [1, 5, 7, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 9, 4, 2, 0, 1, 3, 1, 2, 5] [0, 2, 3, 4, 6, 8] [1, 5, 7, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 4, 2, 0, 1, 3, 1, 1, 5] [0, 2, 3, 4, 6] [1, 5, 7, 8, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 9, 2, 5, 1, 3, 1, 4, 0] [0, 2, 3, 6, 9] [1, 4, 5, 7, 8] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 4, 2, 0, 1, 3, 1, 5, 5] [0, 2, 3, 4, 6] [1, 5, 7, 8, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [7, 8, 4, 2, 0, 1, 1, 3, 6, 5] [0, 2, 3, 4, 7] [1, 5, 6, 8, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 4, 2, 0, 1, 3, 1, 7, 5] [0, 2, 3, 4, 6] [1, 5, 7, 8, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 4, 2, 0, 1, 3, 1, 9, 5] [0, 2, 3, 4, 6] [1, 5, 7, 8, 9] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [7, 8, 9, 4, 0, 0, 1, 3, 2, 6] [1, 2, 6, 8, 9] [0, 3, 4, 5, 7] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 8, 9, 4, 0, 0, 3, 1, 2, 7] [1, 2, 7, 8, 9] [0, 3, 4, 5, 6] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 3, 9, 4, 0, 0, 1, 1, 2, 8] [2, 8, 9] [0, 1, 3, 4, 5, 6, 7] (by decide)
  · obtain ⟨e2, he2, hl2, hv2, hk2⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 9 [0, 4] 3 (hR 9 (by decide)) (by decide) (hC 9 (by decide))
    have c2 : ∀ x : ℕ, x < 10 → x ≠ 9 ∧ x ∉ [0, 4] → x ∈ [1, 2, 3, 5, 6, 7, 8] := by decide
    have m2 := c2 e2 hl2 ⟨hv2, hk2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m2
    rcases m2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 8, 9, 4, 0, 0, 3, 3, 2, 1] [1, 2, 8, 9] [0, 3, 4, 5, 6, 7] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 3, 9, 4, 0, 0, 1, 1, 3, 2] [2, 9] [0, 1, 3, 4, 5, 6, 7, 8] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 3, 9, 2, 0, 0, 7, 5, 2, 3] [1, 2, 3, 8, 9] [0, 4, 5, 6, 7] (by decide)
    · obtain ⟨e3, he3, hl3, hv3, hk3⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 8 [2, 3] 3 (hR 8 (by decide)) (by decide) (hC 8 (by decide))
      have c3 : ∀ x : ℕ, x < 10 → x ≠ 8 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 5, 6, 7, 9] := by decide
      have m3 := c3 e3 hl3 ⟨hv3, hk3⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m3
      rcases m3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e4, he4, hl4, hv4, hk4⟩ := PEqualNP.Outside.L_lib_28993.extra _ 10 4 [0, 5] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
        have c4 : ∀ x : ℕ, x < 10 → x ≠ 4 ∧ x ∉ [0, 5] → x ∈ [1, 2, 3, 6, 7, 8, 9] := by decide
        have m4 := c4 e4 hl4 ⟨hv4, hk4⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at m4
        rcases m4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 3, 4, 2, 1, 0, 7, 5, 0, 0] [1, 2, 3, 4] [0, 5, 6, 7, 8, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 8, 4, 2, 2, 0, 1, 1, 0, 0] [2, 3, 4] [0, 1, 5, 6, 7, 8, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 8, 4, 2, 3, 0, 1, 1, 0, 0] [2, 3, 4] [0, 1, 5, 6, 7, 8, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [7, 8, 4, 2, 6, 0, 3, 1, 0, 0] [2, 3, 4, 6] [0, 1, 5, 7, 8, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 8, 4, 2, 7, 0, 1, 3, 0, 0] [2, 3, 4, 7] [0, 1, 5, 6, 8, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 3, 4, 2, 8, 0, 7, 5, 2, 0] [1, 2, 3, 4, 8] [0, 5, 6, 7, 9] (by decide)
        · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he4 (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))))) [6, 8, 4, 2, 9, 0, 1, 1, 0, 4] [2, 3, 4, 9] [0, 1, 5, 6, 7, 8] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 4, 2, 0, 1, 3, 1, 1, 5] [0, 2, 3, 4, 6] [1, 5, 7, 8, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 9, 2, 5, 1, 3, 1, 4, 0] [0, 2, 3, 6, 9] [1, 4, 5, 7, 8] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 4, 2, 0, 1, 3, 1, 5, 5] [0, 2, 3, 4, 6] [1, 5, 7, 8, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [7, 8, 4, 2, 0, 1, 1, 3, 6, 5] [0, 2, 3, 4, 7] [1, 5, 6, 8, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 4, 2, 0, 1, 3, 1, 7, 5] [0, 2, 3, 4, 6] [1, 5, 7, 8, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he3 (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)))) [6, 8, 4, 2, 0, 1, 3, 1, 9, 5] [0, 2, 3, 4, 6] [1, 5, 7, 8, 9] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [7, 8, 9, 4, 0, 0, 1, 3, 2, 6] [1, 2, 6, 8, 9] [0, 3, 4, 5, 7] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 8, 9, 4, 0, 0, 3, 1, 2, 7] [1, 2, 7, 8, 9] [0, 3, 4, 5, 6] (by decide)
    · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he2 (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M))) [6, 3, 9, 4, 0, 0, 1, 1, 2, 8] [2, 8, 9] [0, 1, 3, 4, 5, 6, 7] (by decide)
  · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)) [6, 3, 9, 4, 5, 1, 7, 6, 3, 0] [0, 2, 6, 7, 9] [1, 3, 4, 5, 8] (by decide)
  · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)) [7, 3, 9, 4, 5, 1, 1, 8, 2, 0] [0, 2, 7, 8, 9] [1, 3, 4, 5, 6] (by decide)
  · exact PEqualNP.Outside.L_lib_28993.leaf 10 2 5 N M hN _ (PEqualNP.Outside.L_lib_28993.econs he1 (PEqualNP.Outside.L_lib_28993.enil M)) [7, 3, 9, 4, 5, 1, 1, 9, 3, 0] [0, 2, 7, 9] [1, 3, 4, 5, 6, 8] (by decide)

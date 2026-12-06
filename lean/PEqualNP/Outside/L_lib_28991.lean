import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate

namespace PEqualNP.Outside.L_lib_28991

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

end PEqualNP.Outside.L_lib_28991

theorem PEqualNP.Outside.L_lib_28991 : (
  let N : List (List ℕ) := [[4, 8], [5, 7], [3, 6], [0, 4], [1, 9], [2, 3], [0, 3], [2, 3, 5], [1, 4], [1, 2]]
  ∀ M : List (List ℕ), M.length = 10 →
    (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hN : ∀ v, v < 10 → ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hR : ∀ v, v < 10 → ∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v := fun v hv => (hM v hv).2.1
  have hC : ∀ v, v < 10 → 3 ≤ (M.getD v []).toFinset.card := fun v hv => (hM v hv).2.2
  obtain ⟨e1, he1, hl1, hv1, hk1⟩ := PEqualNP.Outside.L_lib_28991.extra _ 10 5 [2, 3] 3 (hR 5 (by decide)) (by decide) (hC 5 (by decide))
  have c1 : ∀ x : ℕ, x < 10 → x ≠ 5 ∧ x ∉ [2, 3] → x ∈ [0, 1, 4, 6, 7, 8, 9] := by decide
  have m1 := c1 e1 hl1 ⟨hv1, hk1⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at m1
  rcases m1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)) [8, 5, 3, 4, 9, 0, 0, 2, 1, 2] [0, 8, 1, 5] [7, 2, 3, 4, 9] (by decide)
  · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)) [4, 5, 3, 0, 9, 1, 0, 5, 0, 2] [0, 4, 9, 2, 3] [7, 5, 1] (by decide)
  · obtain ⟨e2, he2, hl2, hv2, hk2⟩ := PEqualNP.Outside.L_lib_28991.extra _ 10 3 [0, 4] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
    have c2 : ∀ x : ℕ, x < 10 → x ≠ 3 ∧ x ∉ [0, 4] → x ∈ [1, 2, 5, 6, 7, 8, 9] := by decide
    have m2 := c2 e2 hl2 ⟨hv2, hk2⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m2
    rcases m2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he2 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 7, 6, 1, 9, 0, 0, 3, 0, 2] [0, 4, 9, 2, 6] [7, 3, 1] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he2 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 5, 3, 2, 1, 4, 0, 2] [0, 4, 1, 5] [7, 2, 3] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he2 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 0, 6, 5, 9, 3, 0, 3, 0, 2] [0, 4, 9, 2, 6] [7, 3, 5] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he2 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 5, 0, 6, 1, 4, 3, 3] [0, 4, 1, 5] [7, 3, 6] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he2 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 5, 0, 7, 1, 4, 0, 3] [0, 4, 1, 5] [7, 3] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he2 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 7, 6, 8, 9, 0, 0, 3, 1, 2] [0, 4, 9, 2, 6] [7, 3, 8, 1] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he2 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 5, 3, 9, 1, 4, 0, 2, 0, 2] [0, 4, 1, 5] [7, 2, 3, 9] (by decide)
  · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)) [8, 5, 3, 4, 9, 6, 0, 2, 1, 2] [0, 8, 1, 5, 6] [7, 2, 3, 4, 9] (by decide)
  · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)) [4, 0, 3, 0, 9, 7, 0, 5, 0, 2] [0, 4, 9, 2, 3] [7, 5] (by decide)
  · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)) [4, 5, 3, 0, 9, 8, 0, 5, 1, 2] [0, 4, 9, 2, 3] [7, 5, 8, 1] (by decide)
  · obtain ⟨e3, he3, hl3, hv3, hk3⟩ := PEqualNP.Outside.L_lib_28991.extra _ 10 3 [0, 4] 3 (hR 3 (by decide)) (by decide) (hC 3 (by decide))
    have c3 : ∀ x : ℕ, x < 10 → x ≠ 3 ∧ x ∉ [0, 4] → x ∈ [1, 2, 5, 6, 7, 8, 9] := by decide
    have m3 := c3 e3 hl3 ⟨hv3, hk3⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m3
    rcases m3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 7, 6, 1, 9, 0, 0, 3, 0, 2] [0, 4, 9, 2, 6] [7, 3, 1] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 5, 3, 2, 1, 9, 0, 2, 0, 1] [0, 4, 1, 5, 9] [7, 2, 3] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 0, 6, 5, 9, 3, 0, 3, 0, 2] [0, 4, 9, 2, 6] [7, 3, 5] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 5, 0, 6, 1, 9, 3, 3, 0, 1] [0, 4, 1, 5, 9] [7, 3, 6] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 5, 0, 7, 1, 9, 0, 3, 0, 1] [0, 4, 1, 5, 9] [7, 3] (by decide)
    · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M))) [4, 7, 6, 8, 9, 0, 0, 3, 1, 2] [0, 4, 9, 2, 6] [7, 3, 8, 1] (by decide)
    · obtain ⟨e4, he4, hl4, hv4, hk4⟩ := PEqualNP.Outside.L_lib_28991.extra _ 10 4 [1, 9] 3 (hR 4 (by decide)) (by decide) (hC 4 (by decide))
      have c4 : ∀ x : ℕ, x < 10 → x ≠ 4 ∧ x ∉ [1, 9] → x ∈ [0, 2, 3, 5, 6, 7, 8] := by decide
      have m4 := c4 e4 hl4 ⟨hv4, hk4⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at m4
      rcases m4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he4 (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)))) [4, 0, 3, 9, 0, 0, 0, 2, 0, 2] [0, 4] [7, 2, 3, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he4 (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)))) [4, 5, 3, 0, 2, 9, 0, 5, 0, 1] [0, 4, 2, 3] [7, 5, 9, 1] (by decide)
      · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he4 (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)))) [4, 5, 0, 0, 3, 9, 0, 5, 0, 1] [0, 4, 3] [7, 5, 9, 1] (by decide)
      · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he4 (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)))) [4, 7, 6, 9, 5, 2, 0, 3, 0, 1] [0, 4, 5, 2, 6] [7, 3, 9, 1] (by decide)
      · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he4 (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)))) [4, 0, 3, 9, 6, 0, 0, 2, 0, 2] [0, 4, 6] [7, 2, 3, 9] (by decide)
      · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he4 (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)))) [8, 5, 0, 4, 7, 9, 0, 3, 1, 1] [0, 8, 1, 5, 9] [7, 3, 4] (by decide)
      · exact PEqualNP.Outside.L_lib_28991.leaf 10 0 7 N M hN _ (PEqualNP.Outside.L_lib_28991.econs he4 (PEqualNP.Outside.L_lib_28991.econs he3 (PEqualNP.Outside.L_lib_28991.econs he1 (PEqualNP.Outside.L_lib_28991.enil M)))) [4, 0, 3, 9, 8, 0, 0, 2, 4, 2] [0, 4, 8] [7, 2, 3, 9] (by decide)

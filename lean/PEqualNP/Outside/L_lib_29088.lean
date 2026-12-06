import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29088_aux

def N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [0, 6], [0, 12], [1, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 1]]

def n : ℕ := 13

inductive T where
  | leaf (A B : List ℕ) : T
  | split (v : ℕ) (C W : List ℕ) (yes no : T) : T

def free (v : ℕ) (X : List ℕ) : Bool :=
  decide ((N.getD v []).length ≤ 2) &&
    (List.range n).all (fun w => decide (w ∈ N.getD v []) || decide (w = v) || decide (w ∈ X))

def side (ext : List (ℕ × List ℕ)) (X : List ℕ) : Bool :=
  X.all (fun v => decide (v < n) &&
    (X.any (fun w => decide (w ∈ N.getD v [])) || free v X ||
      ext.any (fun x => decide (x.1 = v) && x.2.all (fun w => decide (w ∈ X)))))

def chk (s t : ℕ) : T → List (ℕ × List ℕ) → Bool
  | .leaf A B, ext =>
      decide (s ∈ A) && decide (t ∈ B) && A.all (fun x => B.all (fun y => decide (x ≠ y))) &&
        side ext A && side ext B
  | .split v C W yes no, ext =>
      decide (v < n) && (decide ((v, C) ∈ ext) || free v C) &&
        chk s t yes ((v, C.filter (fun w => decide (w ∈ W))) :: ext) &&
        chk s t no ((v, C.filter (fun w => !decide (w ∈ W))) :: ext)

theorem extra (M : List (List ℕ)) (v : ℕ) (hlen : (N.getD v []).length ≤ 2)
    (hbd : ∀ w ∈ M.getD v [], w < n ∧ w ≠ v) (hc : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w, w ∈ M.getD v [] ∧ w ∉ N.getD v [] ∧ w < n ∧ w ≠ v := by
  by_contra hno
  have hsub : (M.getD v []).toFinset ⊆ (N.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    exact hno ⟨w, hw, hn, (hbd w hw).1, (hbd w hw).2⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le (N.getD v [])
  omega

theorem free_spec (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (v : ℕ) (X : List ℕ) (hv : v < n) (h : free v X = true) : ∃ w ∈ X, w ∈ M.getD v [] := by
  simp only [free, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨w, hwM, hwN, hwn, hwv⟩ := extra M v hlen (hM v hv).2.1 (hM v hv).2.2
  rcases hall w hwn with (h1 | h1) | h1
  · exact absurd h1 hwN
  · exact absurd h1 hwv
  · exact ⟨w, h1, hwM⟩

theorem side_spec (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (ext : List (ℕ × List ℕ)) (X : List ℕ) (inv : ∀ x ∈ ext, ∃ w ∈ x.2, w ∈ M.getD x.1 [])
    (h : side ext X = true) : ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v [] := by
  intro v hvX
  simp only [side, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hv, h⟩ := h v hvX
  rcases h with (⟨w, hwX, hwN⟩ | hf) | ⟨x, hx, hxv, hxs⟩
  · exact ⟨w, hwX, (hM v hv).1 w hwN⟩
  · exact free_spec M hM v X hv hf
  · obtain ⟨w, hw, hwM⟩ := inv x hx
    subst hxv
    exact ⟨w, hxs w hw, hwM⟩

theorem walk (M : List (List ℕ)) (X : List ℕ) (a : ℕ) (ha : a ∈ X)
    (h : ∀ v ∈ X, ∃ w ∈ X, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ i : ℕ, p i ∈ X ∧ p (i + 1) ∈ M.getD (p i) [] := by
  choose! f hf using h
  have inv : ∀ i : ℕ, f^[i] a ∈ X := by
    intro i
    induction i with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hf _ ih).1
  refine ⟨fun i => f^[i] a, rfl, fun i => ⟨inv i, ?_⟩⟩
  show f^[i + 1] a ∈ M.getD (f^[i] a) []
  rw [Function.iterate_succ_apply']
  exact (hf _ (inv i)).2

theorem sound (M : List (List ℕ)) (s t : ℕ)
    (hM : ∀ v : ℕ, v < n → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∀ (tr : T) (ext : List (ℕ × List ℕ)), (∀ x ∈ ext, ∃ w ∈ x.2, w ∈ M.getD x.1 []) →
      chk s t tr ext = true →
      ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro tr
  induction tr with
  | leaf A B =>
    intro ext inv h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hs, ht⟩, hAB⟩, hA⟩, hB⟩ := h
    obtain ⟨p, hp0, hp⟩ := walk M A s hs (side_spec M hM ext A inv hA)
    obtain ⟨q, hq0, hq⟩ := walk M B t ht (side_spec M hM ext B inv hB)
    exact ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2, (hq i).2⟩, fun i j => hAB _ (hp i).1 _ (hq j).1⟩
  | split v C W yes no ihy ihn =>
    intro ext inv h
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv, hC⟩, hy⟩, hn⟩ := h
    have hex : ∃ w ∈ C, w ∈ M.getD v [] := by
      rcases hC with hC | hC
      · exact inv (v, C) hC
      · exact free_spec M hM v C hv hC
    obtain ⟨w, hwC, hwM⟩ := hex
    by_cases hw : w ∈ W
    · refine ihy _ (fun x hx => ?_) hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w, List.mem_filter.mpr ⟨hwC, by simpa using hw⟩, hwM⟩
      · exact inv x hx
    · refine ihn _ (fun x hx => ?_) hn
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w, List.mem_filter.mpr ⟨hwC, by simpa using hw⟩, hwM⟩
      · exact inv x hx

def tree : T :=
  (.split 3 [0, 1, 2, 5, 6, 7, 8, 9, 10, 12] [3, 10] (.leaf [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12] [3, 10]) (.split 10 [0, 1, 2, 5, 6, 7, 8, 9, 11, 12] [2, 8, 10] (.leaf [0, 1, 3, 4, 5, 6, 7, 9, 11, 12] [2, 8, 10]) (.split 10 [0, 1, 5, 6, 7, 9, 11, 12] [2, 7, 8, 10] (.leaf [0, 1, 3, 4, 5, 6, 9, 11, 12] [2, 7, 8, 10]) (.split 10 [0, 1, 5, 6, 9, 11, 12] [0, 2, 7, 8, 10] (.leaf [1, 3, 4, 5, 6, 9, 11, 12] [0, 2, 7, 8, 10]) (.split 5 [1, 2, 3, 4, 7, 8, 9, 10, 11, 12] [4, 5] (.leaf [4, 5] [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12]) (.split 0 [2, 3, 4, 5, 6, 8, 9, 10, 11, 12] [0, 4, 6] (.leaf [0, 4, 6] [1, 2, 3, 5, 7, 8, 9, 10, 11, 12]) (.split 10 [1, 5, 6, 9, 11, 12] [0, 2, 5, 7, 8, 10, 11] (.leaf [1, 3, 4, 6, 9, 12] [0, 2, 5, 7, 8, 10, 11]) (.split 9 [0, 1, 4, 5, 6, 7, 8, 10, 11, 12] [1, 6, 9, 10, 12] (.leaf [0, 2, 3, 4, 5, 7, 8, 11] [1, 6, 9, 10, 12]) (.split 3 [0, 1, 2, 5, 6, 7, 8, 9, 12] [2, 3, 10] (.leaf [0, 1, 4, 5, 6, 7, 8, 9, 11, 12] [2, 3, 10]) (.split 8 [0, 3, 4, 5, 6, 7, 9, 10, 11, 12] [0, 3, 4, 5, 7, 8, 11] (.leaf [0, 3, 4, 5, 7, 8, 11] [1, 2, 6, 9, 10, 12]) (.split 7 [0, 2, 3, 4, 5, 6, 9, 10, 11, 12] [0, 3, 4, 5, 7, 11] (.leaf [0, 3, 4, 5, 7, 11] [1, 2, 6, 8, 9, 10, 12]) (.split 0 [2, 3, 5, 8, 9, 10, 11, 12] [0, 3, 4, 5, 11] (.leaf [0, 3, 4, 5, 11] [1, 2, 6, 7, 8, 9, 10, 12]) (.split 5 [1, 2, 3, 7, 8, 9, 10, 11, 12] [3, 4, 5, 11] (.leaf [3, 4, 5, 11] [0, 1, 2, 6, 7, 8, 9, 10, 12]) (.split 9 [0, 4, 5, 7, 8, 11] [1, 4, 6, 9, 12] (.leaf [1, 4, 6, 9, 12] [0, 2, 3, 5, 7, 8, 10, 11]) (.split 1 [0, 3, 4, 5, 6, 7, 8, 10, 11, 12] [1, 4, 6, 12] (.leaf [1, 4, 6, 12] [0, 2, 3, 5, 7, 8, 9, 10, 11]) (.split 12 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [4, 6, 12] (.leaf [4, 6, 12] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11]) (.split 6 [1, 2, 3, 4, 5, 7, 8, 9, 10, 11] [4, 6] (.leaf [4, 6] [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12]) (.split 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12] [2, 3, 4] (.leaf [2, 3, 4] [0, 1, 5, 6, 7, 8, 9, 10, 11, 12]) (.split 4 [0, 1, 7, 8, 9, 10, 11, 12] [4, 11] (.leaf [4, 11] [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12]) (.split 10 [1, 6, 9, 12] [6, 10, 12] (.split 12 [2, 3, 5, 7, 8, 9, 10, 11] [6, 10, 12] (.leaf [0, 1, 2, 3, 4, 5, 7, 8, 9, 11] [6, 10, 12]) (.split 12 [2, 3, 5, 7, 8, 9, 11] [2, 6, 8, 10, 12] (.leaf [0, 1, 3, 4, 5, 7, 9, 11] [2, 6, 8, 10, 12]) (.split 12 [3, 5, 7, 9, 11] [2, 6, 7, 8, 10, 12] (.leaf [0, 1, 3, 4, 5, 9, 11] [2, 6, 7, 8, 10, 12]) (.split 1 [0, 3, 5, 7, 8, 10, 11] [1, 6, 10, 12] (.leaf [0, 2, 3, 4, 5, 7, 8, 9, 11] [1, 6, 10, 12]) (.split 12 [3, 5, 9, 11] [2, 6, 9, 10, 12] (.leaf [0, 1, 3, 4, 5, 7, 8, 11] [2, 6, 9, 10, 12]) (.split 8 [6, 9, 10, 12] [0, 3, 4, 5, 7, 8, 9, 11] (.leaf [0, 3, 4, 5, 7, 8, 9, 11] [1, 2, 6, 10, 12]) (.split 7 [2, 6, 9, 10, 12] [0, 3, 4, 5, 7, 9, 11] (.leaf [0, 3, 4, 5, 7, 9, 11] [1, 2, 6, 8, 10, 12]) (.split 0 [2, 8, 9, 10, 12] [0, 3, 4, 5, 9, 11] (.leaf [0, 3, 4, 5, 9, 11] [1, 2, 6, 7, 8, 10, 12]) (.split 5 [1, 2, 7, 8, 9, 10, 12] [1, 2, 3, 4, 5, 9, 11] (.leaf [1, 2, 3, 4, 5, 9, 11] [0, 6, 7, 8, 10, 12]) (.split 5 [7, 8, 10, 12] [1, 3, 4, 5, 7, 9, 11] (.leaf [1, 3, 4, 5, 7, 9, 11] [0, 2, 6, 8, 10, 12]) (.split 5 [8, 10, 12] [1, 3, 4, 5, 8, 9, 11] (.leaf [1, 3, 4, 5, 8, 9, 11] [0, 2, 6, 7, 10, 12]) (.split 2 [0, 1, 4, 5, 6, 7, 8, 9, 11, 12] [0, 1, 2, 4, 6, 7, 8, 9] (.leaf [0, 1, 2, 4, 6, 7, 8, 9] [3, 5, 10, 11, 12]) (.split 3 [0, 1, 5, 6, 7, 8, 9, 12] [3, 9, 10] (.leaf [0, 1, 2, 4, 5, 6, 7, 8, 11, 12] [3, 9, 10]) (.split 3 [0, 1, 5, 6, 7, 8, 12] [1, 3, 9, 10] (.leaf [0, 2, 4, 5, 6, 7, 8, 11, 12] [1, 3, 9, 10]) (.split 9 [0, 5, 7, 8, 11] [0, 1, 4, 6, 7, 8, 9] (.leaf [0, 1, 4, 6, 7, 8, 9] [2, 3, 5, 10, 11, 12]) (.split 3 [0, 5, 6, 7, 8, 12] [2, 3, 7, 8, 10] (.leaf [0, 1, 4, 5, 6, 9, 11, 12] [2, 3, 7, 8, 10]) (.split 3 [0, 5, 6, 12] [0, 2, 3, 7, 8, 10] (.leaf [1, 4, 5, 6, 9, 11, 12] [0, 2, 3, 7, 8, 10]) (.split 1 [0, 3, 5, 7, 8, 11] [0, 1, 4, 6, 7, 8] (.leaf [0, 1, 4, 6, 7, 8] [2, 3, 5, 9, 10, 11, 12]) (.split 10 [6, 12] [1, 5, 9, 10, 11, 12] (.leaf [0, 2, 3, 4, 6, 7, 8] [1, 5, 9, 10, 11, 12]) (.split 6 [1, 2, 3, 5, 7, 8, 9, 10, 11] [6, 10] (.leaf [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12] [6, 10]) (.split 6 [1, 2, 3, 5, 7, 8, 9, 11] [2, 6, 8, 10] (.leaf [0, 1, 3, 4, 5, 7, 9, 11, 12] [2, 6, 8, 10]) (.split 6 [1, 3, 5, 7, 9, 11] [2, 6, 7, 8, 10] (.leaf [0, 1, 3, 4, 5, 9, 11, 12] [2, 6, 7, 8, 10]) (.split 6 [1, 3, 5, 9, 11] [2, 6, 9, 10] (.leaf [0, 1, 3, 4, 5, 7, 8, 11, 12] [2, 6, 9, 10]) (.split 5 [10, 12] [1, 3, 4, 5, 9, 11, 12] (.leaf [1, 3, 4, 5, 9, 11, 12] [0, 2, 6, 7, 8, 10]) (.split 2 [5, 11, 12] [0, 1, 2, 4, 6, 7, 8, 9, 12] (.leaf [0, 1, 2, 4, 6, 7, 8, 9, 12] [3, 5, 10, 11]) (.split 3 [5, 6, 12] [1, 3, 6, 9, 10, 12] (.leaf [0, 2, 4, 5, 7, 8, 11] [1, 3, 6, 9, 10, 12]) (.split 2 [5, 11] [0, 1, 2, 4, 6, 7, 8, 9, 11, 12] (.leaf [0, 1, 2, 4, 6, 7, 8, 9, 11, 12] [3, 5, 10]) (.split 11 [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] [3, 9, 10, 11] (.leaf [0, 1, 2, 4, 5, 6, 7, 8, 12] [3, 9, 10, 11]) (.split 11 [0, 1, 2, 6, 7, 8, 12] [1, 3, 9, 10, 11, 12] (.leaf [0, 2, 4, 5, 6, 7, 8] [1, 3, 9, 10, 11, 12]) (.split 11 [0, 2, 6, 7, 8] [1, 3, 6, 9, 10, 11, 12] (.leaf [0, 2, 4, 5, 7, 8] [1, 3, 6, 9, 10, 11, 12]) (.split 9 [5, 11] [1, 4, 5, 6, 9, 12] (.leaf [1, 4, 5, 6, 9, 12] [0, 2, 3, 7, 8, 10, 11]) (.leaf [0, 1, 4, 6, 9, 11] [3, 5, 10])))))))))))))))))))))))))))))))) (.split 8 [6, 9, 10, 12] [0, 3, 4, 5, 6, 7, 8, 11, 12] (.leaf [0, 3, 4, 5, 6, 7, 8, 11, 12] [1, 2, 9, 10]) (.split 7 [2, 6, 9, 10, 12] [0, 3, 4, 5, 6, 7, 11, 12] (.leaf [0, 3, 4, 5, 6, 7, 11, 12] [1, 2, 8, 9, 10]) (.split 0 [2, 8, 9, 10, 12] [0, 3, 4, 5, 6, 11, 12] (.leaf [0, 3, 4, 5, 6, 11, 12] [1, 2, 7, 8, 9, 10]) (.split 12 [2, 3, 5, 7, 8, 9, 10, 11] [3, 4, 5, 6, 11, 12] (.leaf [3, 4, 5, 6, 11, 12] [0, 1, 2, 7, 8, 9, 10]) (.split 6 [1, 2, 3, 5, 7, 8, 9, 10, 11] [3, 4, 5, 6, 11] (.leaf [3, 4, 5, 6, 11] [0, 1, 2, 7, 8, 9, 10, 12]) (.split 10 [1, 9] [0, 5, 7, 8, 9, 10, 11] (.leaf [1, 2, 3, 4, 6, 12] [0, 5, 7, 8, 9, 10, 11]) (.split 1 [0, 3, 5, 7, 8, 10, 11] [1, 10] (.leaf [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12] [1, 10]) (.split 8 [9, 10] [0, 3, 4, 5, 6, 7, 8, 9, 11, 12] (.leaf [0, 3, 4, 5, 6, 7, 8, 9, 11, 12] [1, 2, 10]) (.split 7 [2, 9, 10] [0, 3, 4, 5, 6, 7, 9, 11, 12] (.leaf [0, 3, 4, 5, 6, 7, 9, 11, 12] [1, 2, 8, 10]) (.split 0 [2, 8, 9, 10] [0, 3, 4, 5, 6, 9, 11, 12] (.leaf [0, 3, 4, 5, 6, 9, 11, 12] [1, 2, 7, 8, 10]) (.split 12 [2, 7, 8, 9, 10] [3, 4, 5, 6, 9, 11, 12] (.leaf [3, 4, 5, 6, 9, 11, 12] [0, 1, 2, 7, 8, 10]) (.split 6 [1, 2, 7, 8, 9, 10] [3, 4, 5, 6, 9, 11] (.leaf [3, 4, 5, 6, 9, 11] [0, 1, 2, 7, 8, 10, 12]) (.split 5 [1, 2, 7, 8, 9, 10, 12] [3, 4, 5, 9, 11] (.leaf [3, 4, 5, 9, 11] [0, 1, 2, 6, 7, 8, 10, 12]) (.split 2 [0, 1, 4, 5, 6, 7, 8, 9, 11, 12] [1, 2, 4, 6, 9, 12] (.leaf [1, 2, 4, 6, 9, 12] [0, 3, 5, 7, 8, 10, 11]) (.split 3 [0, 1, 5, 6, 7, 8, 9, 12] [3, 9, 10] (.leaf [0, 1, 2, 4, 5, 6, 7, 8, 11, 12] [3, 9, 10]) (.split 3 [0, 1, 5, 6, 7, 8, 12] [1, 3, 9, 10, 12] (.leaf [0, 2, 4, 5, 6, 7, 8, 11] [1, 3, 9, 10, 12]) (.split 3 [0, 5, 6, 7, 8] [1, 3, 6, 9, 10, 12] (.leaf [0, 2, 4, 5, 7, 8, 11] [1, 3, 6, 9, 10, 12]) (.split 2 [0, 5, 7, 8, 11] [1, 2, 4, 6, 9, 11, 12] (.leaf [1, 2, 4, 6, 9, 11, 12] [0, 3, 5, 7, 8, 10]) (.split 11 [0, 1, 2, 3, 6, 7, 8, 9, 10, 12] [3, 9, 10, 11] (.leaf [0, 1, 2, 4, 5, 6, 7, 8, 12] [3, 9, 10, 11]) (.split 11 [0, 1, 2, 6, 7, 8, 12] [1, 3, 9, 10, 11, 12] (.leaf [0, 2, 4, 5, 6, 7, 8] [1, 3, 9, 10, 11, 12]) (.split 11 [0, 2, 6, 7, 8] [1, 3, 6, 9, 10, 11, 12] (.leaf [0, 2, 4, 5, 7, 8] [1, 3, 6, 9, 10, 11, 12]) (.split 9 [0, 5, 7, 8, 11] [1, 4, 5, 6, 9, 12] (.leaf [1, 4, 5, 6, 9, 12] [0, 2, 3, 7, 8, 10, 11]) (.split 1 [0, 3, 5, 7, 8, 11] [1, 4, 5, 6, 12] (.leaf [1, 4, 5, 6, 12] [0, 2, 3, 7, 8, 9, 10, 11]) (.split 9 [0, 7, 8, 11] [1, 4, 6, 7, 9, 12] (.leaf [1, 4, 6, 7, 9, 12] [0, 2, 3, 5, 8, 10, 11]) (.split 3 [0, 5, 7, 8] [2, 3, 7, 10] (.leaf [0, 1, 4, 5, 6, 8, 9, 11, 12] [2, 3, 7, 10]) (.split 9 [0, 8, 11] [1, 4, 6, 8, 9, 12] (.leaf [1, 4, 6, 8, 9, 12] [0, 2, 3, 5, 7, 10, 11]) (.split 3 [0, 5, 8] [2, 3, 8, 10] (.leaf [0, 1, 4, 5, 6, 7, 9, 11, 12] [2, 3, 8, 10]) (.split 9 [0, 11] [1, 4, 6, 9, 11, 12] (.leaf [1, 4, 6, 9, 11, 12] [0, 2, 3, 5, 7, 8, 10]) (.split 11 [0, 2, 7, 8] [2, 3, 8, 10, 11] (.leaf [0, 1, 4, 5, 6, 7, 9, 12] [2, 3, 8, 10, 11]) (.split 11 [0, 7] [2, 3, 7, 8, 10, 11] (.leaf [0, 1, 4, 5, 6, 9, 12] [2, 3, 7, 8, 10, 11]) (.split 2 [0, 5, 7, 8] [1, 2, 4, 5, 6, 9, 12] (.leaf [1, 2, 4, 5, 6, 9, 12] [0, 3, 7, 8, 10, 11]) (.split 1 [0, 3, 7, 8, 11] [1, 4, 5, 6, 7, 12] (.leaf [1, 4, 5, 6, 7, 12] [0, 2, 3, 8, 9, 10, 11]) (.split 1 [0, 3, 8, 11] [1, 4, 5, 6, 8, 12] (.leaf [1, 4, 5, 6, 8, 12] [0, 2, 3, 7, 9, 10, 11]) (.split 12 [2, 7, 8, 10] [2, 3, 4, 5, 6, 8, 11, 12] (.leaf [2, 3, 4, 5, 6, 8, 11, 12] [0, 1, 7, 9, 10]) (.split 12 [7, 10] [2, 3, 4, 5, 6, 7, 8, 11, 12] (.leaf [2, 3, 4, 5, 6, 7, 8, 11, 12] [0, 1, 9, 10]) (.split 6 [1, 2, 7, 8, 10] [2, 3, 4, 5, 6, 8, 11] (.leaf [2, 3, 4, 5, 6, 8, 11] [0, 1, 7, 9, 10, 12]) (.split 6 [1, 7, 10] [2, 3, 4, 5, 6, 7, 8, 11] (.leaf [2, 3, 4, 5, 6, 7, 8, 11] [0, 1, 9, 10, 12]) (.split 5 [1, 2, 7, 8, 10, 12] [2, 3, 4, 5, 8, 11] (.leaf [2, 3, 4, 5, 8, 11] [0, 1, 6, 7, 9, 10, 12]) (.split 5 [1, 7, 10, 12] [2, 3, 4, 5, 7, 8, 11] (.leaf [2, 3, 4, 5, 7, 8, 11] [0, 1, 6, 9, 10, 12]) (.leaf [0, 2, 4, 6, 7, 8] [1, 3, 5, 9, 10, 11, 12]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem tree_ok : chk 4 10 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_29088_aux

theorem PEqualNP.Outside.L_lib_29088 : (
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [0, 6], [0, 12], [1, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 1]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29088_aux.sound M 4 10 hM PEqualNP.Outside.L_lib_29088_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_29088_aux.tree_ok

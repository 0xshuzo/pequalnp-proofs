import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30116_aux

def N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [0, 6]]

def n : ℕ := 14

inductive T where
  | leaf (A B : List ℕ) : T
  | split (v : ℕ) (C W : List ℕ) (yes no : T) : T

def m (x : ℕ) : List ℕ := (List.range n).filter (fun v => x.testBit v)

def L (a b : ℕ) : T := .leaf (m a) (m b)

def S (v c w : ℕ) (yes no : T) : T := .split v (m c) (m w) yes no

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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
noncomputable def tree : T :=
  (S 13 8126 8224 (L 8224 8159) (S 13 8094 11304 (L 11304 5079) (S 13 5014 11816 (L 11816 4567) (S 13 4502 11818 (L 11818 4565) (S 8 16121 8577 (L 7806 8577) (S 2 16355 8581 (L 7802 8581) (S 12 12191 12693 (L 3690 12693) (S 5 8095 3626 (L 3626 12757) (S 6 16316 4564 (L 11819 4564) (S 0 16252 10281 (L 10281 6102) (S 0 5972 11305 (L 11305 5078) (S 12 3594 4503 (L 11880 4503) (S 1 15865 8291 (L 8291 8092) (S 4 12239 404 (L 15979 404) (S 4 11851 405 (L 15978 405) (S 4 11850 8597 (L 7786 8597) (S 13 4500 12320 (L 12320 4063) (S 5 4501 4128 (L 4128 12255) (S 6 11816 96 (L 96 16287) (S 0 4948 97 (L 97 16286) (S 7 15997 8321 (L 8062 8321) (S 5 405 48 (L 48 16335) (S 0 4884 12321 (L 12321 4062) (S 0 788 11817 (L 11817 4566) (S 2 7778 391 (L 15992 391) (S 4 3658 407 (L 15976 407) (S 6 11784 8288 (L 8288 8095) (S 9 14843 642 (L 15741 642) (S 3 14311 1674 (L 14709 1674) (S 10 15347 1666 (L 14717 1666) (S 11 14287 3722 (L 12661 3722) (S 1 7576 130 (L 16253 130) (S 1 7448 387 (L 15996 387) (S 11 12613 7818 (L 8565 7818) (S 2 7776 900 (L 15483 900) (S 1 7192 12323 (L 12323 4060) (S 11 8517 7882 (L 8501 7882) (S 1 3096 114 (L 114 16269) (S 10 14705 5746 (L 5746 10637) (S 9 14713 4722 (L 4722 11661) (S 2 7264 10629 (L 5754 10629) (S 3 12645 1738 (L 14645 1738) (S 3 12581 5834 (L 10549 5834) (S 12 3592 13205 (L 3178 13205) (S 9 10505 611 (L 611 15772) (S 9 10504 8802 (L 8802 7581) (S 4 3656 9109 (L 7274 9109) (S 6 3592 5076 (L 11307 5076) (S 9 2312 899 (L 15484 899) (S 2 5216 1412 (L 14971 1412) (S 4 3144 9621 (L 6762 9621) (S 12 3080 13717 (L 2666 13717) (S 6 3080 5588 (L 10795 5588) (S 10 10497 10115 (L 6268 10115) (S 4 2120 413 (L 15970 413) (S 3 8485 397 (L 15986 397) (S 13 404 8236 (L 8236 8147) (S 13 400 8492 (L 8492 7891) (S 3 8224 8589 (L 7794 8589) (S 12 2056 4509 (L 11874 4509) (L 9835 6548)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 5 7 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30116_aux

theorem PEqualNP.Outside.L_lib_30116 : (
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30116_aux.sound M 5 7 hM PEqualNP.Outside.L_lib_30116_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30116_aux.tree_ok

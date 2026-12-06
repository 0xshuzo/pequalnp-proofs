import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30107_aux

def N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]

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
  (S 12 12222 4128 (L 4128 12255) (S 12 12190 6176 (L 6176 10207) (S 5 12191 2080 (L 2080 14303) (S 13 8188 8256 (L 8127 8256) (S 13 8124 8272 (L 8111 8272) (S 13 8108 9556 (L 6827 9556) (S 13 6824 9428 (L 6955 9428) (S 6 8126 96 (L 96 16287) (S 5 10143 48 (L 48 16335) (S 5 10127 2088 (L 2088 14295) (S 5 10119 2600 (L 2600 13783) (S 5 9607 2602 (L 2602 13781) (S 5 9605 2730 (L 2730 13653) (S 5 9477 2858 (L 2858 13525) (S 12 10142 6184 (L 6184 10199) (S 12 10134 6696 (L 6696 9687) (S 0 15998 8193 (L 8190 8193) (S 9 15859 8706 (L 7677 8706) (S 12 9622 6954 (L 6954 9429) (S 12 9364 6826 (L 6826 9557) (S 0 7806 4129 (L 4129 12254) (S 0 3678 6177 (L 6177 10206) (S 0 1630 6185 (L 6185 10198) (S 0 1622 6697 (L 6697 9686) (S 8 16121 6441 (L 6441 9942) (S 8 9936 6569 (L 6569 9814) (S 8 9808 6953 (L 6953 9430) (S 5 9221 2734 (L 2734 13649) (S 9 7665 8834 (L 7549 8834) (S 1 15865 8322 (L 8061 8322) (S 1 7545 8450 (L 7933 8450) (S 9 7537 8962 (L 7421 8962) (S 12 9236 6830 (L 6830 9553) (S 1 7289 8258 (L 8125 8258) (S 9 7281 8770 (L 7613 8770) (S 9 7217 8786 (L 7597 8786) (S 1 7225 8274 (L 8109 8274) (S 9 7201 9810 (L 6573 9810) (S 13 6696 9564 (L 6819 9564) (S 11 14287 11018 (L 5365 11018) (S 2 15347 6565 (L 6565 9818) (S 5 9217 3112 (L 3112 13271) (S 8 9296 7465 (L 7465 8918) (S 12 9232 7208 (L 7208 9175) (S 3 14311 9034 (L 7349 9034) (S 13 6688 10576 (L 5807 10576) (S 3 5285 8842 (L 7541 8842) (S 11 5317 10890 (L 5493 10890) (S 0 1110 7209 (L 7209 9174) (S 11 5189 11082 (L 5301 11082) (S 6 8094 112 (L 112 16271) (S 1 7209 9298 (L 7085 9298) (S 13 4640 10068 (L 6315 10068) (S 10 15335 7333 (L 7333 9050) (S 0 86 6201 (L 6201 10182) (S 12 8208 6200 (L 6200 10183) (S 13 4128 12288 (L 4095 12288) (S 1 6185 12290 (L 4093 12290) (S 3 5157 12938 (L 3445 12938) (S 9 6177 12930 (L 3453 12930) (S 11 5125 14986 (L 1397 14986) (S 6 8078 4208 (L 4208 12175) (S 1 2089 10578 (L 5805 10578) (S 9 2081 10834 (L 5549 10834) (S 10 9026 5541 (L 5541 10842) (S 8 8272 6457 (L 6457 9926) (S 1 41 9562 (S 2 8786 6821 (L 6821 9562) (S 10 8770 5925 (L 5925 10458) (S 11 1029 11594 (S 2 8274 4789 (L 4789 11594) (S 2 8258 4853 (L 4853 11530) (S 8 8256 4977 (L 4977 11406) (S 0 70 4721 (L 4721 11662) (S 6 3982 7288 (L 7288 9095) (S 6 902 7800 (L 7800 8583) (S 6 390 7806 (L 7806 8577) (S 6 384 7934 (L 7934 8449) (S 9 33 8835 (L 7548 8835) (L 4978 11405)))))))))) (S 6 3982 1136 (L 1136 15247) (S 2 8274 6837 (S 3 1061 9546 (L 6837 9546) (S 4 16271 12570 (S 10 8258 3813 (L 3813 12570) (S 6 2958 6776 (L 6776 9607) (S 0 70 6777 (L 6777 9606) (S 8 8256 6649 (L 6649 9734) (S 6 390 3710 (L 3710 12673) (S 6 384 7934 (L 7934 8449) (S 3 37 9867 (L 6516 9867) (S 11 5 11915 (L 4468 11915) (S 9 33 4978 (L 4978 11405) (L 7548 8835)))))))))) (S 8 8256 7145 (S 4 3717 9238 (L 7145 9238) (S 10 8258 9350 (L 7033 9350) (S 6 2958 5476 (L 5476 10907) (S 11 5 11790 (L 4593 11790) (S 4 2689 8854 (L 7529 8854) (S 4 2049 8469 (L 7914 8469) (L 5349 11034))))))) (S 6 2958 7806 (L 7806 8577) (S 6 384 7934 (L 7934 8449) (S 3 37 8331 (L 8052 8331) (S 11 5 10379 (L 6004 10379) (S 9 33 8835 (L 7548 8835) (L 6002 10381))))))))) (S 9 33 9091 (S 6 2958 7292 (L 7292 9091) (S 6 898 7420 (L 7420 8963) (S 6 770 7548 (L 7548 8835) (S 2 8258 8453 (L 7930 8453) (S 8 8256 8577 (L 7806 8577) (S 11 5 10382 (L 6001 10382) (S 6 514 6004 (L 6004 10379) (S 4 16271 9374 (L 7009 9374) (S 4 6913 13470 (L 2913 13470) (S 10 8258 9350 (L 7033 9350) (S 4 2817 10394 (L 5989 10394) (L 6378 10005)))))))))))) (S 6 2958 4720 (L 4720 11663) (S 6 2446 4850 (L 4850 11533) (S 6 2316 4978 (L 4978 11405) (S 8 8256 8577 (L 7806 8577) (S 2 8258 8198 (L 8185 8198) (S 4 16271 9882 (L 6501 9882) (S 4 6405 13978 (L 2405 13978) (S 4 2309 11930 (L 4453 11930) (S 3 1061 9866 (L 6517 9866) (S 4 261 10010 (L 6373 10010) (S 10 8258 9350 (L 7033 9350) (S 4 5 9366 (L 7017 9366) (S 6 2060 7524 (L 7524 8859) (L 7018 9365)))))))))))))))))))) (S 4 16271 15902 (S 8 8256 481 (L 481 15902) (S 6 3982 3710 (L 3710 12673) (S 0 70 97 (L 97 16286) (S 6 384 7934 (L 7934 8449) (S 9 33 8835 (L 7548 8835) (L 4978 11405)))))) (S 6 3982 6248 (L 6248 10135) (S 6 1926 6760 (L 6760 9623) (S 6 1414 6762 (L 6762 9621) (S 3 1061 10058 (S 2 8786 6325 (L 6325 10058) (S 2 8770 6645 (L 6645 9738) (S 0 70 6257 (L 6257 10126) (S 6 1412 3176 (L 3176 13207) (S 8 8256 3577 (L 3577 12806) (S 6 388 1646 (L 1646 14737) (S 6 384 7934 (L 7934 8449) (S 11 1029 10891 (L 5492 10891) (S 1 33 370 (L 370 16013) (L 8060 8323)))))))))) (S 2 8786 4597 (S 11 1029 11786 (L 4597 11786) (S 6 1412 5232 (L 5232 11151) (S 11 5 11662 (S 0 70 4721 (L 4721 11662) (S 8 8256 4593 (L 4593 11790) (S 6 388 7806 (L 7806 8577) (S 6 384 7934 (L 7934 8449) (S 1 33 8323 (L 8060 8323) (L 4466 11917)))))) (S 0 70 10763 (L 5620 10763) (S 6 388 5236 (L 5236 11147) (S 6 384 5364 (L 5364 11019) (L 5492 10891))))))) (S 6 1412 7288 (L 7288 9095) (S 0 70 7289 (L 7289 9094) (S 8 8256 3577 (L 3577 12806) (S 6 388 3694 (L 3694 12689) (S 6 384 7934 (L 7934 8449) (S 9 33 8835 (L 7548 8835) (L 4978 11405))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 5 13 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30107_aux

theorem PEqualNP.Outside.L_lib_30107 : (
  let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30107_aux.sound M 5 13 hM PEqualNP.Outside.L_lib_30107_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30107_aux.tree_ok

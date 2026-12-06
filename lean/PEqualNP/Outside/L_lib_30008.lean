import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30008_aux

def N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [5, 6], [6, 15], [0, 6]]

def n : ℕ := 16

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
  (S 15 32702 49152 (L 16383 49152) (S 9 65011 514 (L 514 65021) (S 15 16318 49184 (L 16351 49184) (S 15 16286 53280 (L 12255 53280) (S 15 12190 53288 (L 12247 53288) (S 3 61415 586 (L 586 64949) (S 9 65009 578 (L 578 64957) (S 2 64499 516 (L 516 65019) (S 3 60837 1544 (L 1544 63991) (S 5 49055 4650 (L 4650 60885) (S 13 57247 60821 (L 4714 60821) (S 12 61391 4618 (L 4618 60917) (S 12 60869 4682 (L 4682 60853) (S 10 62455 50661 (L 14874 50661) (S 6 65468 16448 (L 49087 16448) (S 6 49084 16480 (L 49055 16480) (S 6 49052 49248 (L 16287 49248) (S 0 65404 49249 (L 16286 49249) (S 14 16319 20520 (L 45015 20520) (S 1 65017 16450 (L 49085 16450) (S 10 12818 54693 (L 10842 54693) (S 15 12182 55336 (L 10199 55336) (S 8 65273 49569 (L 15966 49569) (S 7 65149 49313 (L 16222 49313) (S 1 48569 49187 (L 16348 49187) (S 0 16156 53281 (L 12254 53281) (S 0 12060 53289 (L 12246 53289) (S 0 12052 55337 (L 10198 55337) (S 7 15964 53409 (L 12126 53409) (S 7 11868 53417 (L 12118 53417) (S 7 11860 55465 (L 10070 55465) (S 8 15960 53665 (L 11870 53665) (S 8 11864 53673 (L 11862 53673) (S 8 11856 55721 (L 9814 55721) (S 14 12183 22568 (L 42967 22568) (S 11 63463 56741 (L 8794 56741) (S 15 10134 53304 (L 12231 53304) (S 12 60805 12874 (L 12874 52661) (S 3 59813 8778 (L 8778 56757) (S 4 57295 52629 (L 12906 52629) (S 15 10118 57376 (L 8159 57376) (S 11 8770 60837 (L 4698 60837) (S 10 8722 58789 (L 6746 58789) (S 11 578 52709 (L 12826 52709) (S 9 64945 8818 (L 8818 56717) (S 9 56705 10834 (L 10834 54701) (S 9 54657 12882 (L 12882 52653) (S 7 9812 49377 (L 16158 49377) (S 7 9748 61689 (L 3846 61689) (S 0 10004 61561 (L 3974 61561) (S 8 9808 49633 (L 15902 49633) (S 8 9744 61945 (L 3590 61945) (S 6 16284 28792 (L 36743 28792) (S 14 10135 24608 (L 40927 24608) (S 9 50561 3586 (L 3586 61949) (S 2 63987 49637 (L 15898 49637) (S 2 14354 57765 (L 7770 57765) (S 1 15768 53283 (L 12252 53283) (S 2 6162 53669 (L 11866 53669) (S 15 1926 54312 (L 11223 54312) (S 5 44437 5672 (L 5672 59863) (S 12 52613 5640 (L 5640 59895) (S 3 51621 1929 (L 1929 63606) (S 3 51236 34697 (L 34697 30838) (S 12 51589 6025 (L 6025 59510) (S 12 51204 38793 (L 38793 26742) (S 5 43413 6057 (L 6057 59478) (S 5 43028 38825 (L 38825 26710) (S 1 11672 53291 (L 12244 53291) (S 5 10260 4652 (L 4652 60883) (S 14 1943 28728 (L 36807 28728) (S 14 1927 21544 (L 43991 21544) (S 0 1796 54313 (L 11222 54313) (S 8 1536 54697 (L 10838 54697) (S 9 49537 768 (L 768 64767) (S 9 49281 896 (L 896 64639) (S 3 18468 524 (L 524 65011) (S 12 18436 4620 (L 4620 60915) (S 1 11664 49603 (L 15932 49603) (S 9 49153 897 (L 897 64638) (S 9 49152 33665 (L 33665 31870) (S 10 530 50246 (L 15289 50246) (S 2 2066 49223 (L 16312 49223) (S 7 1540 54441 (L 11094 54441) (S 1 11280 55338 (S 15 902 55338 (L 10197 55338) (S 15 900 51370 (L 14165 51370) (S 15 772 51498 (L 14037 51498) (S 10 528 1925 (L 1925 63610) (S 3 18464 2634 (L 2634 62901) (S 12 18432 6664 (L 6664 58871) (S 6 3972 54344 (L 11191 54344) (S 5 10256 39849 (L 39849 25686) (L 10164 55371))))))))) (S 1 9232 54314 (S 15 902 54314 (L 11221 54314) (S 15 900 54442 (L 11093 54442) (S 15 772 54570 (L 10965 54570) (S 6 3972 11220 (L 11220 54315) (S 2 2064 2951 (L 2951 62584) (S 3 18464 3658 (L 3658 61877) (S 12 18432 7688 (L 7688 57847) (L 11191 54344)))))))) (S 5 10256 8109 (L 8109 57426) (S 6 3972 55368 (L 10167 55368) (S 11 514 3973 (L 3973 61562) (L 12856 52679))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 9 14 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30008_aux

theorem PEqualNP.Outside.L_lib_30008 : (
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [5, 6], [6, 15], [0, 6]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30008_aux.sound M 9 14 hM PEqualNP.Outside.L_lib_30008_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30008_aux.tree_ok

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30290_aux

def N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [4, 5], [5, 6], [0, 1]]

def n : ℕ := 15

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
  (S 12 28623 6144 (L 26623 6144) (S 14 16380 16448 (L 16448 16319) (S 14 16316 24640 (L 24640 8127) (S 6 16318 8256 (L 8256 24511) (S 14 8124 24656 (L 24656 8111) (S 14 8108 25680 (L 25680 7087) (S 14 7084 25684 (L 25684 7083) (S 14 7080 25940 (L 25940 6827) (S 14 6824 26452 (L 26452 6315) (S 14 6312 26068 (L 26068 6699) (S 6 8126 8272 (L 8272 24495) (S 6 8110 9296 (L 9296 23471) (S 6 7086 9684 (L 9684 23083) (S 6 6698 10068 (L 10068 22699) (S 6 6186 96 (L 96 32671) (S 0 32636 65 (L 65 32702) (S 12 26575 23050 (L 9717 23050) (S 5 32670 23082 (L 9685 23082) (S 1 32753 16962 (L 16962 15805) (S 1 15793 25154 (L 25154 7613) (S 0 32572 6185 (L 26582 6185) (S 1 7601 16963 (L 16963 15804) (S 0 26388 16449 (L 16449 16318) (S 1 7600 16578 (L 16578 16189) (S 1 7472 24658 (L 24658 8109) (S 1 7456 25682 (L 25682 7085) (S 14 6184 25692 (L 25692 7075) (S 8 31995 4513 (L 28254 4513) (S 7 32381 4257 (L 28510 4257) (S 9 32249 5025 (L 27742 5025) (S 6 6154 9308 (L 9308 23459) (S 8 27738 6561 (L 26206 6561) (S 7 28252 6305 (L 26462 6305) (S 9 27736 7073 (L 25694 7073) (S 10 31719 6053 (L 26714 6053) (S 2 31731 7077 (L 25690 7077) (S 10 26690 8101 (L 24666 8101) (S 8 25690 6569 (L 26198 6569) (S 8 25682 7593 (L 25174 7593) (S 9 25688 7081 (L 25686 7081) (S 9 25680 8105 (L 24662 8105) (S 7 26204 6313 (L 26454 6313) (S 7 26196 7337 (L 25430 7337) (S 0 10004 7209 (L 25558 7209) (S 5 9620 7208 (L 25559 7208) (S 12 9669 7176 (L 25591 7176) (S 5 8596 6190 (L 26577 6190) (S 4 24527 4112 (L 28655 4112) (S 5 8592 12320 (L 20447 12320) (S 12 8645 22666 (L 10101 22666) (S 12 8517 6158 (L 26609 6158) (S 5 400 22698 (L 10069 22698) (S 7 25172 16577 (L 16577 16190) (S 4 20431 6168 (L 26599 6168) (S 8 24658 6456 (L 26311 6456) (S 9 24656 6968 (L 25799 6968) (S 5 272 6200 (L 26567 6200) (S 11 26607 18506 (L 18506 14261) (S 3 30695 16458 (L 16458 16309) (S 0 8980 6201 (L 26566 6201) (S 7 8724 6329 (L 26438 6329) (S 8 24642 6434 (L 26333 6434) (S 11 10149 19147 (L 19147 13620) (S 11 9508 27339 (L 27339 5428) (S 2 24658 22820 (L 9947 22820) (S 10 24642 23844 (L 8923 23844) (S 0 8964 25693 (L 25693 7074) (S 7 8708 25821 (L 25821 6946) (L 25297 7470)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 6 12 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30290_aux

theorem PEqualNP.Outside.L_lib_30290 : (
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [4, 5], [5, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30290_aux.sound M 6 12 hM PEqualNP.Outside.L_lib_30290_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30290_aux.tree_ok

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30245_aux

def N : List (List ℕ) := [[1, 3], [2, 12], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [0, 2], [0, 1]]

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
  (S 0 65524 32769 (L 32766 32769) (S 11 63481 4032 (L 4032 61503) (S 15 32764 32772 (L 32763 32772) (S 15 32760 32796 (L 32739 32796) (S 15 32736 33028 (L 32507 33028) (S 15 32480 34564 (L 30971 34564) (S 15 30944 36612 (L 28923 36612) (S 15 28896 52228 (L 13307 52228) (S 9 63997 29689 (L 29689 35846) (S 10 62459 30713 (L 30713 34822) (S 8 64763 29177 (L 29177 36358) (S 7 65149 28921 (L 28921 36614) (S 13 40958 12514 (L 12514 53021) (S 1 61433 226 (L 226 65309) (S 1 61209 738 (L 738 64797) (S 1 60697 994 (L 994 64541) (S 1 60441 2274 (L 2274 63261) (S 1 58393 3810 (L 3810 61725) (S 11 61497 4064 (L 4064 61471) (S 11 61465 4080 (L 4080 61455) (S 11 61449 4088 (L 4088 61447) (S 11 61441 4089 (L 4089 61446) (S 6 65339 96 (L 96 65439) (S 6 65307 112 (L 112 65423) (S 6 65291 120 (L 120 65415) (S 6 65283 121 (L 121 65414) (S 12 53243 4322 (L 4322 61213) (S 14 49146 29666 (L 29666 35869) (S 12 53017 5090 (L 5090 60445) (S 12 52249 7138 (L 7138 58397) (S 12 50201 8162 (L 8162 57373) (S 14 35864 31714 (L 31714 33821) (S 14 33816 32738 (L 32738 32797) (S 13 36636 13282 (L 13282 52253) (S 13 35868 15330 (L 15330 50205) (S 13 33820 16354 (L 16354 49181) (S 11 61440 32761 (L 32761 32774) (S 15 12512 36736 (L 28799 36736) (S 6 65282 24697 (L 24697 40838) (S 2 32762 68 (L 68 65467) (S 2 32698 84 (L 84 65451) (S 2 32682 116 (L 116 65419) (S 2 32650 92 (L 92 65443) (S 2 32642 16452 (L 16452 49083) (S 0 32756 69 (L 69 65466) (S 14 32792 65410 (L 125 65410) (S 6 40706 28792 (L 28792 36743) (S 12 49177 40834 (L 24701 40834) (S 0 32688 35845 (L 29690 35845) (S 0 29616 36101 (L 29434 36101) (S 0 29360 36613 (L 28922 36613) (S 2 16258 4164 (L 4164 61371) (S 2 12162 1140 (L 1140 64395) (S 2 11138 2164 (L 2164 63371) (S 2 9090 372 (L 372 65163) (S 2 8834 1908 (L 1908 63627) (S 2 8322 500 (L 500 65035) (S 0 28848 453 (L 453 65082) (S 13 32796 49026 (L 16509 49026) (S 1 57369 36770 (L 28765 36770) (S 15 12384 39940 (L 25595 39940) (S 1 24601 36362 (L 29173 36362) (S 4 65483 36377 (L 29158 36377) (S 4 29122 36633 (L 28902 36633) (S 4 28866 36761 (L 28774 36761) (S 5 65437 36409 (L 29126 36409) (S 5 29060 36665 (L 28870 36665) (S 5 28804 36793 (L 28742 36793) (S 0 28720 52225 (L 13310 52225) (S 3 65509 35849 (L 29686 35849) (S 3 29668 36361 (L 29174 36361) (S 3 29156 36617 (L 28918 36617) (S 3 28900 36745 (L 28790 36745) (S 15 8288 53176 (S 5 28676 53176 (L 12359 53176) (S 5 12292 35876 (L 29659 35876) (L 4039 61496))) (S 15 8256 44036 (S 13 28 44036 (L 21499 44036) (S 5 28676 61368 (L 4167 61368) (S 4 28738 65432 (L 103 65432) (S 5 4100 65464 (L 71 65464) (S 1 24593 251 (L 251 65284) (S 0 12336 4165 (L 4165 61370) (S 12 16409 40842 (L 24693 40842) (S 0 8240 36645 (L 28890 36645) (S 1 24576 16611 (L 16611 48924) (S 12 16401 4331 (L 4331 61204) (S 0 8208 10181 (L 10181 55354) (S 14 24 59434 (L 6101 59434) (S 13 24 12522 (L 12522 53013) (S 3 28772 10189 (L 10189 55346) (L 9170 56365))))))))))))))) (S 12 16409 57217 (S 0 12336 57217 (L 8318 57217) (S 2 8194 8284 (L 8284 57251) (S 0 8240 49025 (L 16510 49025) (S 13 28 49034 (L 16501 49034) (S 14 24 65418 (L 117 65418) (S 3 28772 461 (L 461 65074) (S 3 28704 44937 (L 20598 44937) (S 3 20512 53129 (L 12406 53129) (S 3 4128 49033 (L 16502 49033) (S 5 28676 35885 (L 29650 35885) (L 966 64569))))))))))) (S 0 12336 60421 (L 5114 60421) (S 2 8194 24644 (L 24644 40891) (S 0 4144 49025 (L 16510 49025) (S 13 28 49034 (L 16501 49034) (S 12 24 40842 (L 24693 40842) (S 3 28772 60429 (L 5106 60429) (S 14 24 65418 (L 117 65418) (S 3 4192 25037 (L 25037 40498) (S 3 4128 49033 (L 16502 49033) (S 5 28676 35885 (L 29650 35885) (L 974 64561)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 6 15 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30245_aux

theorem PEqualNP.Outside.L_lib_30245 : (
  let N : List (List ℕ) := [[1, 3], [2, 12], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [0, 2], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30245_aux.sound M 6 15 hM PEqualNP.Outside.L_lib_30245_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30245_aux.tree_ok

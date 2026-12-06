import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30764_aux

def N : List (List ℕ) := [[2, 3], [0, 3], [4, 5], [2, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [1, 16], [0, 1]]

def n : ℕ := 17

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
  (S 1 131060 65538 (L 65538 65533) (S 1 65524 32770 (L 32770 98301) (S 2 131019 5 (L 131066 5) (S 2 131018 12 (L 131059 12) (S 2 131010 65541 (L 65530 65541) (S 12 102399 5466 (L 5466 125605) (S 0 131058 3 (L 3 131068) (S 1 32756 43522 (L 43522 87549) (S 1 22004 43650 (L 43650 87421) (S 1 21876 43682 (L 43682 87389) (S 14 16383 21850 (L 21850 109221) (S 15 32765 43685 (L 87386 43685) (S 0 131056 65539 (L 65539 65532) (S 13 73727 76453 (L 54618 76453) (S 11 116735 68261 (L 62810 68261) (S 9 127487 66213 (L 64858 66213) (S 5 130847 65573 (L 65498 65573) (S 7 130175 65701 (L 65370 65701) (S 5 65306 87333 (L 43738 87333) (S 2 65474 87301 (L 43770 87301) (S 2 43714 114693 (L 16378 114693) (S 6 130623 32858 (L 32858 98213) (S 6 97829 98394 (L 98394 32677) (S 4 130959 20 (L 131051 20) (S 10 123903 99674 (L 99674 31397) (S 6 32293 100 (L 130971 100) (S 8 129279 346 (L 346 130725) (S 8 129189 420 (L 130651 420) (S 6 32257 41050 (L 41050 90021) (S 6 24065 43610 (L 43610 87461) (S 1 21844 43906 (L 43906 87165) (S 3 131043 43690 (L 43690 87381) (S 13 5466 10932 (L 120139 10932) (S 13 5450 11172 (L 119899 11172) (S 10 25253 1700 (L 129371 1700) (S 11 50522 2980 (L 128091 2980) (S 9 61786 932 (L 130139 932) (S 12 101029 6820 (L 124251 6820) (S 5 43546 52 (L 131019 52) (S 7 64602 180 (L 130891 180) (S 9 61530 692 (L 130379 692) (S 11 50266 2740 (L 128331 2740) (S 3 87361 43914 (L 43914 87157) (S 9 61514 82597 (L 48474 82597) (S 11 50250 84645 (L 46426 84645) (S 7 64586 82085 (L 48986 82085) (S 12 98305 103770 (L 103770 27301) (S 16 65532 92836 (L 38235 92836) (S 16 38232 125604 (L 5467 125604) (S 11 33866 117413 (L 13658 117413) (S 7 48202 114853 (L 16218 114853) (S 5 43530 114725 (L 16346 114725) (S 5 10762 127013 (L 4058 127013) (S 7 15434 127141 (L 3930 127141) (S 8 129025 33114 (L 33114 97957) (S 8 96257 98650 (L 98650 32421) (S 7 3146 87205 (L 43866 87205) (S 5 2570 5925 (L 125146 5925) (S 10 24577 124250 (L 124250 6821) (S 16 5464 88740 (L 42331 88740) (S 9 45130 115365 (L 15706 115365) (S 9 12362 127653 (L 3418 127653) (S 8 30721 129370 (L 129370 1701) (S 16 1368 89764 (L 41307 89764) (S 7 2122 7333 (L 123738 7333) (S 5 2058 130085 (L 986 130085) (S 4 130955 43930 (L 43930 87141) (S 4 87041 65050 (L 65050 66021) (S 4 65537 130586 (L 130586 485) (S 16 344 87396 (L 43675 87396) (S 3 87105 129674 (L 129674 1397) (S 16 24 88756 (L 42315 88756) (S 0 65520 43683 (L 43683 87388) (S 0 21840 43667 (L 43667 87404) (S 0 21824 43331 (L 43331 87740) (S 1 21588 131042 (L 131042 29) (S 3 1089 131050 (L 131050 21) (S 0 21504 42243 (L 42243 88828) (S 7 74 252 (L 130819 252) (S 5 10 60 (L 131011 60) (S 2 10946 5893 (L 125178 5893) (S 2 10434 7173 (L 123898 7173) (S 2 8386 94213 (L 36858 94213) (S 13 5194 12124 (L 118947 12124) (S 14 10917 20643 (L 20643 110428) (L 103771 27300))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 1 2 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30764_aux

theorem PEqualNP.Outside.L_lib_30764 : (
  let N : List (List ℕ) := [[2, 3], [0, 3], [4, 5], [2, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [1, 16], [0, 1]]
  ∀ M : List (List ℕ), M.length = 17 →
    (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30764_aux.sound M 1 2 hM PEqualNP.Outside.L_lib_30764_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30764_aux.tree_ok

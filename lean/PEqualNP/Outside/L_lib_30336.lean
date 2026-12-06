import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30336_aux

def N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 12], [5, 6], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 13], [5, 14], [4, 5], [0, 1]]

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
  (S 14 49103 24576 (L 40959 24576) (S 14 40911 28672 (L 36863 28672) (S 4 65423 4112 (L 4112 61423) (S 4 61327 2064 (L 2064 63471) (S 4 59279 3088 (L 3088 62447) (S 0 65404 24609 (L 40926 24609) (S 15 32764 36692 (L 36692 28843) (S 15 28840 36308 (L 36308 29227) (S 0 40796 28705 (L 36830 28705) (S 7 65149 28833 (L 36702 28833) (S 2 64499 29093 (L 36442 29093) (S 10 62455 30117 (L 35418 30117) (S 11 63463 32165 (L 33370 32165) (S 2 35410 29605 (L 35930 29605) (S 10 33362 30629 (L 34906 30629) (S 11 33346 32677 (L 32858 32677) (S 9 65017 29601 (L 35934 29601) (S 8 64763 29089 (L 36446 29089) (S 5 65438 28704 (L 36831 28704) (S 4 58255 24 (L 24 65511) (S 6 32702 80 (L 80 65455) (S 6 32686 2128 (L 2128 63407) (S 6 30638 3152 (L 3152 62383) (S 1 65521 32850 (L 32850 32685) (S 4 58247 28 (L 28 65507) (S 6 29614 3156 (L 3156 62379) (S 6 29610 3412 (L 3412 62123) (S 6 29354 3540 (L 3540 61995) (S 4 58243 3348 (L 3348 62187) (S 4 57987 3476 (L 3476 62059) (S 5 36766 61994 (L 3541 61994) (S 4 57859 3860 (L 3860 61675) (S 6 29226 3924 (L 3924 61611) (S 8 35930 29097 (L 36438 29097) (S 8 35922 30121 (L 35414 30121) (S 8 34898 31145 (L 34390 31145) (S 7 36444 28841 (L 36694 28841) (S 7 36436 29865 (L 35670 29865) (S 7 35412 30889 (L 34646 30889) (S 0 36700 28713 (L 36822 28713) (S 4 57347 3477 (L 3477 62058) (S 4 57346 3991 (L 3991 61544) (S 5 3476 28842 (L 36693 28842) (S 5 3348 29736 (L 35799 29736) (S 5 2324 30760 (L 34775 30760) (S 9 35928 29609 (L 35926 29609) (S 5 276 28718 (L 36817 28718) (S 1 32673 36434 (L 36434 29101) (S 15 28712 35932 (L 35932 29603) (S 9 35920 30633 (L 34902 30633) (S 9 34896 31657 (L 33878 31657) (S 14 36815 31758 (L 33777 31758) (S 5 272 56 (L 56 65479) (S 0 36692 30761 (L 34774 30761) (S 0 34644 29737 (L 35798 29737) (S 2 34898 61860 (L 3675 61860) (S 8 32850 61856 (L 3679 61856) (S 9 32848 62376 (L 3159 62376) (S 1 29089 36435 (L 36435 29100) (S 1 29088 36563 (L 36563 28972) (S 10 32850 62756 (L 2779 62756) (S 11 32834 64804 (L 731 64804) (S 7 33364 3285 (L 3285 62250) (L 35537 29998))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 4 14 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30336_aux

theorem PEqualNP.Outside.L_lib_30336 : (
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 12], [5, 6], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 13], [5, 14], [4, 5], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30336_aux.sound M 4 14 hM PEqualNP.Outside.L_lib_30336_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30336_aux.tree_ok

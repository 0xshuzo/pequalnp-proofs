import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30172_aux

def N : List (List ℕ) := [[1, 3], [2, 10], [4, 11], [1, 8], [5, 15], [6, 12], [0, 7], [0, 13], [2, 9], [1, 2], [2, 4], [4, 5], [6, 7], [0, 14], [0, 1], [5, 6]]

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
  (S 9 65017 777 (L 777 64758) (S 15 32671 32784 (L 32751 32784) (S 15 32655 33810 (L 31725 33810) (S 15 31629 34322 (L 31213 34322) (S 15 31117 58898 (L 6637 58898) (S 15 6541 58514 (L 7021 58514) (S 15 6413 62610 (L 2925 62610) (S 8 64763 264 (L 264 65271) (S 9 64752 841 (L 841 64694) (S 8 64755 265 (L 265 65270) (S 8 64754 329 (L 329 65206) (S 3 65269 9 (L 9 65526) (S 3 65268 73 (L 73 65462) (S 1 64505 10 (L 10 65525) (S 2 63467 781 (L 781 64754) (S 2 62690 845 (L 845 64690) (S 13 40958 15276 (L 15276 50259) (S 9 64688 17161 (L 17161 48374) (S 8 64690 16649 (L 16649 48886) (S 3 65204 16393 (L 16393 49142) (S 2 62626 16653 (L 16653 48882) (S 5 61343 32800 (L 32735 32800) (S 6 65342 32832 (L 32703 32832) (S 6 32574 36928 (L 28607 36928) (S 0 65524 32833 (L 32702 32833) (S 6 28478 32848 (L 32687 32848) (S 6 28462 33872 (L 31663 33872) (S 0 32692 32849 (L 32686 32849) (S 0 32676 33873 (L 31662 33873) (S 10 64491 1034 (L 1034 64501) (S 4 32719 1050 (L 1050 64485) (S 11 63439 2317 (L 2317 63218) (S 11 63170 19213 (L 19213 46322) (S 14 49148 31148 (L 31148 34387) (S 2 46242 271 (L 271 65264) (S 1 64497 11 (L 11 65524) (S 11 46274 2381 (L 2381 63154) (S 14 34384 31660 (L 31660 33875) (S 1 64496 779 (L 779 64756) (S 2 46240 1805 (L 1805 63730) (S 12 61247 6959 (L 6959 58576) (S 2 45216 973 (L 973 64562) (S 9 48304 969 (L 969 64566) (S 8 48306 457 (L 457 65078) (S 3 48820 201 (L 201 65334) (S 5 28575 2349 (L 2349 63186) (S 2 45088 4429 (L 4429 61106) (S 8 48178 4425 (L 4425 61110) (S 3 48692 4169 (L 4169 61366) (S 6 27438 33874 (L 31661 33874) (S 6 27436 50258 (L 15277 50258) (S 6 11052 42066 (L 23469 42066) (S 15 2317 58515 (L 7020 58515) (S 5 26258 2860 (L 2860 62675) (S 9 48176 4937 (L 4937 60598) (S 5 25746 19245 (L 19245 46290) (S 7 57214 7084 (L 7084 58451) (S 2 40992 8973 (L 8973 56562) (S 9 44080 8969 (L 8969 56566) (S 8 44082 8457 (L 8457 57078) (S 3 44596 8201 (L 8201 57334) (S 6 2860 58962 (L 6573 58962) (S 5 9362 10541 (L 10541 54994) (S 12 58384 14637 (L 14637 50898) (S 12 50192 22829 (L 22829 42706) (S 1 63728 25547 (L 25547 39988) (S 11 46210 11021 (L 11021 54514) (S 11 38018 6989 (L 6989 58546) (S 5 1170 2863 (L 2863 62672) (S 11 33922 2831 (L 2831 62704) (S 0 31652 36929 (L 28606 36929) (S 11 33920 27599 (L 27599 37936) (S 11 33792 34816 (S 15 2316 34816 (L 30719 34816) (S 15 268 34820 (L 30715 34820) (S 15 264 35588 (L 29947 35588) (S 6 2348 34880 (L 30655 34880) (S 0 27556 38977 (L 26558 38977) (S 0 25508 34885 (L 30650 34885) (S 0 25504 39237 (L 26298 39237) (S 0 25248 39749 (L 25786 39749) (S 6 300 34884 (L 30651 34884) (S 6 296 35140 (L 30395 35140) (S 4 31685 1818 (L 1818 63717) (S 4 30917 1822 (L 1822 63713) (S 10 64481 1802 (L 1802 63733) (S 4 30913 3866 (L 3866 61669) (S 12 33808 32575 (S 7 50258 32960 (L 32575 32960) (S 1 38960 59587 (L 5948 59587) (S 3 36404 5176 (L 5176 60359) (S 8 35890 5432 (L 5432 60103) (S 9 35888 5945 (L 5945 59590) (S 4 28865 5146 (L 5146 60389) (S 0 24736 47941 (L 17594 47941) (S 0 16544 60357 (L 5178 60357) (S 4 24769 18334 (L 18334 47201) (S 10 63713 26506 (L 26506 39029) (S 4 8257 26522 (L 26522 39013) (S 10 39009 64674 (L 861 64674) (S 7 17426 39092 (L 26443 39092) (S 13 33874 47284 (L 18251 47284) (S 14 33872 63668 (L 1867 63668) (S 12 1040 6460 (L 6460 59075) (S 13 1090 43200 (L 22335 43200) (S 14 1088 59584 (L 5951 59584) (S 1 4144 29578 (L 29578 35957) (S 1 48 25563 (L 25563 39972) (L 3933 61602))))))))))))))))))))) (S 4 28865 25819 (L 25819 39716) (S 10 63713 26571 (L 26571 38964) (S 6 40 34916 (L 30619 34916) (S 0 24736 34913 (L 30622 34913) (S 5 1168 1854 (L 1854 63681) (L 8030 57505))))))))))))))))))))) (S 1 38960 61683 (L 3852 61683) (S 15 2316 37908 (L 27627 37908) (S 15 2312 38164 (L 27371 38164) (S 5 1168 32816 (L 32719 32816) (S 14 33872 61680 (L 3855 61680) (S 2 32800 30636 (L 30636 34899) (S 6 2348 34644 (L 30891 34644) (S 0 27556 34645 (L 30890 34645) (S 10 64481 1802 (L 1802 63733) (S 4 31685 1818 (L 1818 63717) (S 8 35890 28088 (L 28088 37447) (S 9 35888 28600 (L 28600 36935) (S 4 30917 284 (L 284 65251) (S 4 30913 1309 (L 1309 64226) (S 4 30912 1373 (L 1373 64162) (S 4 30848 26012 (L 26012 39523) (L 6235 59300))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 3 15 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30172_aux

theorem PEqualNP.Outside.L_lib_30172 : (
  let N : List (List ℕ) := [[1, 3], [2, 10], [4, 11], [1, 8], [5, 15], [6, 12], [0, 7], [0, 13], [2, 9], [1, 2], [2, 4], [4, 5], [6, 7], [0, 14], [0, 1], [5, 6]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 15 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30172_aux.sound M 3 15 hM PEqualNP.Outside.L_lib_30172_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30172_aux.tree_ok

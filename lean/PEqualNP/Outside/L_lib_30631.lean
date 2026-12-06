import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30631_aux

def N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 6], [6, 17], [7, 18], [19, 20], [9, 10], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [6, 7], [7, 8], [8, 9, 20], [8, 9], [0, 10, 22], [0, 10], [0, 1]]

def n : ℕ := 24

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
  (S 16 16711655 98304 (L 16678911 98304) (S 14 16760819 24576 (L 24576 16752639) (S 23 8388604 13940052 (L 13940052 2837163) (S 23 2837160 11865428 (L 4911787 11865428) (S 23 672424 13415764 (L 13415764 3361451) (S 23 148136 12932436 (L 3844779 12932436) (S 6 16514879 41044 (L 41044 16736171) (S 6 16473899 4241495 (L 4241495 12535720) (S 6 12273448 2140245 (L 2140245 14636970) (S 10 8387582 4500820 (L 4500820 12276395) (S 6 10176296 12626005 (L 12626005 4151210) (S 18 16514687 12888149 (L 12888149 3889066) (S 2 16678907 8196 (L 8196 16769019) (S 2 16670715 10244 (L 10244 16766971) (S 2 16668667 10245 (L 10245 16766970) (S 2 16668666 2107397 (L 2107397 14669818) (S 2 14571514 4204549 (L 4204549 12572666) (S 2 10377210 12593157 (L 12593157 4184058) (S 2 1988602 12292 (L 12292 16764923) (S 2 1984506 4208647 (L 4208647 12568568) (S 2 1984504 4225031 (L 4225031 12552184) (S 14 16752627 12612610 (L 12612610 4164605) (S 14 4164593 10515458 (L 10515458 6261757) (S 14 2067441 12610562 (L 12610562 4166653) (S 14 2065393 4225027 (L 4225027 12552188) (S 14 2065392 13661442 (L 13661442 3115773) (S 14 1016560 13137154 (L 13137154 3640061) (S 14 492272 12875010 (L 12875010 3902205) (S 4 16777103 4241431 (L 4241431 12535784) (S 4 12535688 4257815 (L 4257815 12519400) (S 4 12519304 12625941 (L 12625941 4151274) (S 4 4130696 2144279 (L 2144279 14632936) (S 14 230128 12875074 (L 12875074 3902141) (S 14 230064 12875090 (L 12875090 3902125) (S 14 230048 12907858 (L 12907858 3869357) (S 8 16775423 4520279 (L 4520279 12256936) (S 17 16645951 12776490 (L 12776490 4000725) (S 2 1968120 2112005 (L 2112005 14665210) (S 2 1967608 2636293 (L 2636293 14140922) (S 2 1443320 3160581 (L 3160581 13616634) (S 4 2033544 4241941 (L 4241941 12535274) (S 4 2033032 4766229 (L 4766229 12010986) (S 4 1508744 5290517 (L 5290517 11486698) (S 18 3888682 307284 (L 307284 16469931) (S 18 3884586 2406485 (L 2406485 14370730) (S 18 1787434 309335 (L 309335 16467880) (S 18 1787432 4520023 (L 4520023 12257192) (S 9 10485247 1786536 (L 14990679 1786536) (S 22 12581886 5980840 (L 10796375 5980840) (S 1 16752637 12916050 (L 3861165 12916050) (S 1 3836589 13440338 (L 3336877 13440338) (S 1 3312301 13964626 (L 2812589 13964626) (S 1 2263725 12914002 (L 3863213 12914002) (S 1 2261677 10818898 (L 5958317 10818898) (S 5 16646047 12932394 (L 3844821 12932394) (S 5 3713685 13456682 (L 3320533 13456682) (S 5 3189397 13980970 (L 2796245 13980970) (S 5 2140821 12930346 (L 3846869 12930346) (S 5 2138773 10835242 (L 5941973 10835242) (S 4 460168 3844757 (L 3844757 12932458) (S 2 394744 3811973 (L 3811973 12965242) (S 17 4000533 8605738 (L 8171477 8605738) (S 17 3934997 8603690 (L 8173525 8603690) (S 17 3932949 10703914 (L 6073301 10703914) (S 17 1835797 8607018 (L 8170197 8607018) (S 17 1835541 9131306 (L 7645909 9131306) (S 17 1311253 9655594 (L 7121621 9655594) (S 17 262677 13063466 (L 3713749 13063466) (S 3 16777159 13981002 (L 2796213 13981002) (S 23 131752 9766256 (L 7010959 9766256) (S 3 2796165 83978 (L 16693237 83978) (S 3 2794117 12629002 (L 12629002 4148213) (S 18 1771048 344148 (L 16433067 344148) (S 8 12255400 1392980 (L 15384235 1392980) (S 10 3887786 5588308 (L 11188907 5588308) (S 10 2757290 5592404 (L 11184811 5592404) (S 0 16771070 2794153 (L 2794153 13983062) (S 7 15204223 172200 (L 172200 16605015) (S 10 2753194 1377648 (L 15399567 1377648) (S 1 164525 9766258 (L 7010957 9766258) (S 14 197280 9782642 (L 6994573 9782642) (S 23 131720 9798940 (L 6978275 9798940) (S 4 328968 3787413 (L 12989802 3787413) (S 16 16678887 3787397 (L 12989818 3787397) (S 16 12989794 3789445 (L 12987770 3789445) (S 16 12985698 5884549 (L 10892666 5884549) (S 2 263544 2767589 (L 2767589 14009626) (S 5 41621 65584 (L 16711631 65584) (S 23 131712 8848720 (L 7928495 8848720) (S 3 2753157 12404170 (L 4373045 12404170) (S 6 1787688 4242005 (L 4242005 12535210) (S 6 1787176 4766293 (L 4766293 12010922) (S 6 1262888 5290581 (L 5290581 11486634) (S 18 1705512 4504149 (L 4504149 12273066) (S 18 1705000 5028437 (L 5028437 11748778) (S 18 1180712 5552725 (L 5552725 11224490) (S 7 15032151 196776 (L 16580439 196776) (S 9 8699223 9073282 (L 9073282 7703933) (S 9 298325 1206914 (L 1206914 15570301) (S 22 10795350 5403298 (L 5403298 11373917) (S 4 263432 5868437 (L 10908778 5868437) (S 7 14966615 8602794 (L 8174421 8602794) (S 7 6560597 12797098 (L 3980117 12797098) (S 7 2366293 10699946 (L 6077269 10699946) (S 7 269141 8604842 (L 8172373 8604842) (S 7 267093 8606890 (L 8170325 8606890) (S 20 15727871 9655466 (L 7121749 9655466) (S 20 7120981 10179754 (L 6597461 10179754) (S 20 6596693 11752618 (L 5024597 11752618) (S 20 4499541 9653418 (L 7123797 9653418) (S 20 4497493 13849770 (L 2927445 13849770) (S 22 10783060 4934314 (L 11842901 4934314) (S 22 10781012 13304488 (L 3472727 13304488) (S 7 262997 8604843 (L 8172372 8604843) (S 20 303189 9653419 (L 7123796 9653419) (S 0 13976918 4915881 (L 11861334 4915881) (S 0 9717078 5440169 (L 11337046 5440169) (S 0 8668502 4932265 (L 11844950 4932265) (S 12 16773113 4919977 (L 11857238 4919977) (S 12 11857232 5444265 (L 11332950 5444265) (S 12 10808656 4936361 (L 11840854 4936361) (S 12 10792272 4922025 (L 11855190 4922025) (S 12 10790224 7017129 (L 9760086 7017129) (S 22 2392404 7013032 (L 9764183 7013032) (S 10 2753162 3454292 (L 3454292 13322923) (S 8 11141288 3455317 (L 3455317 13321898) (S 17 533 216107 (L 16561108 216107) (S 5 41605 85035 (L 16692180 85035) (S 3 131589 4278283 (L 12498932 4278283) (S 14 131712 13399490 (L 13399490 3377725) (S 20 303188 14349482 (L 14349482 2427733) (S 16 8791394 3738501 (L 13038714 3738501) (S 16 8791138 3869317 (L 12907898 3869317) (S 16 8660066 3869349 (L 12907866 3869349) (S 6 214312 3213909 (L 13563306 3213909) (S 4 263176 4000405 (L 12776810 4000405) (S 16 8660034 4000389 (L 12776826 4000389) (S 6 148776 3230293 (L 13546922 3230293) (S 5 41604 12907818 (L 12907818 3869397) (S 14 131584 13038930 (L 13038930 3738285) (L 11040514 5736701)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 13 16 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30631_aux

theorem PEqualNP.Outside.L_lib_30631 : (
  let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 6], [6, 17], [7, 18], [19, 20], [9, 10], [21, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [6, 7], [7, 8], [8, 9, 20], [8, 9], [0, 10, 22], [0, 10], [0, 1]]
  ∀ M : List (List ℕ), M.length = 24 →
    (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 16 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30631_aux.sound M 13 16 hM PEqualNP.Outside.L_lib_30631_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30631_aux.tree_ok

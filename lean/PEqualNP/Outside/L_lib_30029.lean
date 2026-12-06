import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30029_aux

def N : List (List ℕ) := [[5, 11], [2, 6], [3, 9], [0, 4], [0, 10], [13, 14], [2, 7], [3, 8], [2, 3], [3, 4], [0, 5], [5, 12], [5, 13], [1, 2], [13, 15], [1, 13]]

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
  (S 13 57337 40960 (L 24575 40960) (S 13 24569 24576 (L 40959 24576) (S 13 8185 12288 (L 53247 12288) (S 13 4089 14336 (L 51199 14336) (S 12 53215 6537 (L 6537 58998) (S 12 50774 6601 (L 6601 58934) (S 12 50710 6603 (L 6603 58932) (S 12 50708 39371 (L 39371 26164) (S 0 63454 457 (L 457 65078) (S 0 62998 459 (L 459 65076) (S 0 62996 33227 (L 33227 32308) (S 11 59359 2505 (L 2505 63030) (S 11 58902 2507 (L 2507 63028) (S 11 58900 35275 (L 35275 30260) (S 0 30228 1025 (L 1025 64510) (S 5 40927 33 (L 33 65502) (S 0 29204 17 (L 17 65518) (S 0 29188 49355 (L 49355 16180) (S 10 64478 16148 (L 49387 16148) (S 5 40926 6177 (L 6177 59358) (S 12 17940 55499 (L 55499 10036) (S 1 65465 57378 (L 8157 57378) (S 13 2041 57376 (L 8159 57376) (S 6 65339 57442 (L 8093 57442) (S 7 65143 57570 (L 7965 57570) (S 8 65267 57826 (L 7709 57826) (S 3 65510 57578 (L 7957 57578) (S 3 7940 57834 (L 7701 57834) (S 5 34782 49 (L 49 65486) (S 3 7684 8204 (L 57331 8204) (S 2 65011 8196 (L 57339 8196) (S 11 26132 51403 (L 51403 14132) (S 4 64494 8980 (L 56555 8980) (S 4 55530 13076 (L 52459 13076) (S 9 64999 8708 (L 56827 8708) (S 4 51434 14868 (L 50667 14868) (S 12 1556 7169 (L 7169 58366) (S 13 2009 9248 (L 56287 9248) (S 11 9748 3073 (L 3073 62462) (S 7 7701 58594 (L 6941 58594) (S 6 7961 58466 (L 7069 58466) (S 1 8089 58402 (L 7133 58402) (S 8 7697 58850 (L 6685 58850) (S 3 7680 58602 (L 6933 58602) (S 15 24573 50225 (L 50225 15310) (S 14 8191 17457 (L 17457 48078) (S 1 7065 50227 (L 50227 15308) (S 5 34766 1073 (L 1073 64462) (S 6 6937 50291 (L 50291 15244) (S 7 6677 50419 (L 50419 15116) (S 8 6673 50675 (L 50675 14860) (S 4 49386 8220 (L 57315 8220) (S 2 56819 8452 (L 57083 8452) (S 2 56563 8260 (L 57275 8260) (S 2 56499 12548 (L 52987 12548) (S 2 52403 14596 (L 50939 14596) (S 9 56803 8964 (L 56571 8964) (S 9 56547 13060 (L 52475 13060) (S 9 52451 15108 (L 50427 15108) (S 0 12804 1037 (L 1037 64498) (S 13 985 14856 (L 50679 14856) (S 8 6656 12544 (S 13 465 12544 (L 52991 12544) (S 13 209 12672 (L 52863 12672) (S 13 81 12736 (L 52799 12736) (S 15 7116 52797 (L 52797 12738) (S 2 50355 8198 (L 57337 8198) (S 9 50403 8710 (L 56825 8710) (S 3 6656 8718 (L 56817 8718) (S 15 4544 50997 (L 50997 14538) (S 7 6660 50931 (L 50931 14604) (S 5 33742 1845 (L 1845 63690) (S 10 49354 30228 (L 35307 30228) (S 4 49378 29204 (L 36331 29204) (S 10 32970 11804 (L 53731 11804) (S 2 50353 24836 (L 40699 24836) (S 9 50401 25348 (L 40187 25348) (S 6 6920 50803 (L 50803 14732) (S 1 7048 50739 (L 50739 14796) (S 15 4288 50805 (L 50805 14730) (S 14 7118 18989 (L 18989 46546) (S 11 8724 3597 (L 3597 61938) (S 11 8208 3613 (L 3613 61922) (S 5 32970 1597 (L 1597 63938) (S 0 12800 525 (L 525 65010) (S 5 32962 1653 (L 1653 63882) (S 14 4546 18037 (L 18037 47498) (S 14 4482 18229 (L 18229 47306) (S 6 6408 10306 (L 55229 10306) (S 1 6536 10242 (L 55293 10242) (S 9 34017 41732 (L 23803 41732) (S 9 1249 9030 (L 56505 9030) (S 2 33969 41220 (L 24315 41220) (S 10 32962 44564 (L 20971 44564) (S 15 4224 55329 (L 55329 10206) (S 14 4226 22817 (L 22817 42718) (S 4 32994 41500 (L 24035 41500) (S 4 226 41556 (L 23979 41556) (S 10 194 42580 (L 22955 42580) (S 4 162 8726 (L 56809 8726) (S 10 130 9750 (L 55785 9750) (S 13 17 13712 (L 51823 13712) (S 1 4488 49451 (L 49451 16084) (S 6 4360 49515 (L 49515 16020) (L 55403 10132))))))))))))))))))))))))))))))))))))))))))) (S 3 6656 12300 (L 53235 12300) (S 8 2560 14592 (S 13 465 14592 (L 50943 14592) (S 13 209 14720 (L 50815 14720) (S 13 81 14784 (L 50751 14784) (S 15 7116 50749 (L 50749 14786) (S 5 33742 2337 (L 2337 63198) (S 5 33486 1597 (L 1597 63938) (S 10 49354 30228 (L 35307 30228) (S 14 7118 20513 (L 20513 45022) (S 3 2560 12812 (L 52723 12812) (S 15 6592 50997 (L 50997 14538) (S 14 3022 17969 (L 17969 47566) (S 0 12800 1553 (L 1553 63982) (S 14 2510 17973 (L 17973 47562) (S 14 2506 18229 (L 18229 47306) (S 14 2250 17981 (L 17981 47554) (S 1 7048 50739 (L 50739 14796) (S 15 6336 50805 (L 50805 14730) (S 4 49378 31508 (L 34027 31508) (S 9 50403 31492 (L 34043 31492) (S 2 50355 30980 (L 34555 30980) (S 7 6660 50931 (L 50931 14604) (S 6 6920 50803 (L 50803 14732) (S 14 2242 18037 (L 18037 47498) (S 0 12288 4629 (L 4629 60906) (S 5 32962 1653 (L 1653 63882) (S 9 34019 9030 (L 56505 9030) (S 2 33971 8518 (L 57017 8518) (S 14 2178 22561 (L 22561 42974) (S 10 32970 48916 (L 16619 48916) (S 15 6272 51489 (L 51489 14046) (S 15 4224 55585 (L 55585 9950) (S 4 32994 41500 (L 24035 41500) (S 4 226 41556 (L 23979 41556) (S 10 202 42524 (L 23011 42524) (S 10 194 42580 (L 22955 42580) (S 2 33969 40964 (L 24571 40964) (S 9 33953 41476 (L 24059 41476) (S 4 162 8726 (L 56809 8726) (S 10 130 9750 (L 55785 9750) (S 13 17 15760 (L 49775 15760) (S 1 6536 49451 (L 49451 16084) (S 6 6408 49515 (L 49515 16020) (L 55403 10132))))))))))))))))))))))))))))))))))))))))))) (S 3 2560 14348 (L 51187 14348) (S 15 7116 56369 (L 56369 9166) (S 14 7118 23601 (L 23601 41934) (S 1 7048 56371 (L 56371 9164) (S 6 6920 56435 (L 56435 9100) (S 7 6660 56563 (L 56563 8972) (S 11 8724 3089 (L 3089 62446) (S 12 532 7185 (L 7185 58350) (S 11 8708 3085 (L 3085 62450) (S 12 516 7181 (L 7181 58354) (S 9 50403 56259 (L 56259 9276) (S 2 50355 8228 (L 57307 8228) (S 2 50323 24612 (L 40923 24612) (S 2 33939 57380 (L 8155 57380) (S 2 1171 57382 (L 8153 57382) (S 2 1169 57830 (L 7705 57830) (S 15 972 56629 (L 56629 8906) (S 15 712 52341 (L 52341 13194) (S 2 1041 9524 (L 56011 9524) (S 9 1056 7681 (L 7681 57854) (S 10 49354 9244 (L 56291 9244) (S 5 33742 297 (L 297 65238) (S 5 33478 545 (L 545 64990) (S 5 32966 37 (L 37 65498) (S 13 465 25648 (L 39887 25648) (S 4 49378 24604 (L 40931 24604) (S 10 49346 25628 (L 39907 25628) (S 14 974 23073 (L 23073 42462) (S 14 462 23077 (L 23077 42458) (S 14 458 23329 (L 23329 42206) (S 5 32962 7285 (L 7285 58250) (S 13 449 15240 (L 50295 15240) (S 13 65 15304 (L 50231 15304) (S 14 202 17525 (L 17525 48010) (S 4 32994 47636 (L 17899 47636) (S 10 32962 48916 (L 16619 48916) (S 15 648 51245 (L 51245 14290) (S 15 640 51749 (L 51749 13786) (S 6 776 12874 (L 52661 12874) (S 1 904 12810 (L 52725 12810) (S 7 516 52405 (L 52405 13130) (S 10 194 15706 (L 49829 15706) (L 56163 9372)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 0 13 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30029_aux

theorem PEqualNP.Outside.L_lib_30029 : (
  let N : List (List ℕ) := [[5, 11], [2, 6], [3, 9], [0, 4], [0, 10], [13, 14], [2, 7], [3, 8], [2, 3], [3, 4], [0, 5], [5, 12], [5, 13], [1, 2], [13, 15], [1, 13]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30029_aux.sound M 0 13 hM PEqualNP.Outside.L_lib_30029_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30029_aux.tree_ok

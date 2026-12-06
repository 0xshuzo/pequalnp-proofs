import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30593_aux

def N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [0, 22], [0, 1]]

def n : ℕ := 23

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
  (S 0 8388600 4194305 (L 4194305 4194302) (S 0 4194296 2097153 (L 2097153 6291454) (S 22 4194300 5592400 (L 2796207 5592400) (S 22 2796204 5592404 (L 2796203 5592404) (S 1 8388593 5592402 (L 2796205 5592402) (S 22 2796200 5592412 (L 2796195 5592412) (S 5 8388383 48 (L 8388559 48) (S 0 2097144 2796193 (L 2796193 5592414) (S 2 8388579 2796197 (L 2796197 5592410) (S 5 8388367 56 (L 8388551 56) (S 4 8388495 24 (L 8388583 24) (S 4 8388487 28 (L 8388579 28) (S 6 8388159 80 (L 8388527 80) (S 6 8388143 84 (L 8388523 84) (S 6 8388139 92 (L 8388515 92) (S 8 8386815 336 (L 8388271 336) (S 8 8386735 340 (L 8388267 340) (S 8 8386731 348 (L 8388259 348) (S 10 8381439 1360 (L 8387247 1360) (S 10 8381103 1364 (L 8387243 1364) (S 10 8381099 1372 (L 8387235 1372) (S 12 8359935 5456 (L 8383151 5456) (S 12 8358575 5460 (L 8383147 5460) (S 12 8358571 5468 (L 8383139 5468) (S 14 8273919 21840 (L 8366767 21840) (S 14 8268463 21844 (L 8366763 21844) (S 14 8268459 21852 (L 8366755 21852) (S 16 7929855 87376 (L 8301231 87376) (S 16 7908015 87380 (L 8301227 87380) (S 16 7908011 87388 (L 8301219 87388) (S 18 6553599 349520 (L 8039087 349520) (S 18 6466223 349524 (L 8039083 349524) (S 18 6466219 349532 (L 8039075 349532) (S 20 1048575 1398096 (L 6990511 1398096) (S 20 699055 1398100 (L 6990507 1398100) (S 20 699051 1398108 (L 6990499 1398108) (S 13 8331263 10936 (L 8377671 10936) (S 11 8374271 2744 (L 8385863 2744) (S 9 8385023 696 (L 8387911 696) (S 15 8159231 43704 (L 8344903 43704) (S 17 7471103 174776 (L 8213831 174776) (S 19 4718591 699064 (L 7689543 699064) (S 2 5592386 7 (L 7 8388600) (S 4 8388483 26 (L 8388581 26) (S 0 1398104 2796201 (L 2796201 5592406) (S 7 8387711 208 (L 8388399 208) (S 9 8384839 848 (L 8387759 848) (S 11 8373575 3408 (L 8385199 3408) (S 13 8328519 13648 (L 8374959 13648) (S 15 8148295 54608 (L 8333999 54608) (S 17 7427399 218448 (L 8170159 218448) (S 19 4543815 873808 (L 7514799 873808) (S 5 8388359 58 (L 8388549 58) (S 7 8387631 186 (L 8388421 186) (S 21 2097150 3495248 (L 4893359 3495248) (S 0 1398096 5242881 (L 5242881 3145726) (S 0 349520 5505025 (L 5505025 2883582) (S 0 87376 5570561 (L 5570561 2818046) (S 0 21840 5586945 (L 5586945 2801662) (S 0 5456 5591041 (L 5591041 2797566) (S 0 1360 5592065 (L 5592065 2796542) (S 0 336 5592321 (L 5592321 2796286) (S 0 80 5592385 (L 5592385 2796222) (S 3 8388551 11 (L 11 8388596) (S 3 8388548 15 (L 15 8388592) (S 5 8388357 52 (L 8388555 52) (S 1 2796193 3 (L 3 8388604) (S 9 8384519 698 (L 8387909 698) (S 11 8372231 2746 (L 8385861 2746) (S 13 8323079 10938 (L 8377669 10938) (S 15 8126471 43706 (L 8344901 43706) (S 19 4194311 699066 (L 7689541 699066) (S 17 7340039 174778 (L 8213829 174778) (S 21 699054 2796216 (L 5592391 2796216) (S 21 6 2796218 (L 5592389 2796218) (S 3 8388544 4194315 (L 4194315 4194292) (S 3 4194240 5592395 (L 5592395 2796212) (S 22 2796192 5592432 (L 2796175 5592432) (S 4 8388481 2796180 (L 5592427 2796180) (S 5 8388353 5592363 (L 5592363 2796244) (S 22 2796160 5592528 (L 2796079 5592528) (S 1 2796192 5592515 (L 5592515 2796092) (S 3 2796160 5592523 (L 5592523 2796084) (S 6 8388131 2796116 (L 5592491 2796116) (S 7 8387589 5592235 (L 5592235 2796372) (S 22 2796032 5592912 (L 2795695 5592912) (S 1 2796064 5592835 (L 5592835 2795772) (S 3 2796032 5592907 (L 5592907 2795700) (S 8 8386723 2795860 (L 5592747 2795860) (S 4 5592321 2796436 (L 5592171 2796436) (S 5 2796032 5592875 (L 5592875 2795732) (S 9 8384517 5591723 (L 5591723 2796884) (S 22 2795520 5594448 (L 2794159 5594448) (S 1 2795552 5594115 (L 5594115 2794492) (S 3 2795520 5594123 (L 5594123 2794484) (S 7 2795524 5594283 (L 5594283 2794324) (S 10 8381091 2794836 (L 5593771 2794836) (S 6 5592099 2797140 (L 5591467 2797140) (S 4 5592065 2797076 (L 5591531 2797076) (S 6 5591075 2799700 (L 5588907 2799700) (S 4 5591041 2799636 (L 5588971 2799636) (S 5 2795520 5594923 (L 5594923 2793684) (S 9 2793476 687 (L 687 8387920) (S 7 2793476 175 (L 175 8388432) (S 6 5586979 116 (L 8388491 116) (S 11 8372229 5589675 (L 5589675 2798932) (S 22 2793472 5600592 (L 2788015 5600592) (S 1 2793504 5600259 (L 5600259 2788348) (S 3 2793472 5600267 (L 5600267 2788340) (S 12 8358563 2790740 (L 5597867 2790740) (S 9 2793472 5599915 (L 5599915 2788692) (S 8 5591203 2799956 (L 5588651 2799956) (S 5 2793472 5602347 (L 5602347 2786260) (S 7 2793472 5602475 (L 5602475 2786132) (S 13 8323077 5581483 (L 5581483 2807124) (S 22 2785280 5625168 (L 2763439 5625168) (S 1 2785312 5592434 (L 2796173 5592434) (S 20 699043 1398132 (L 6990475 1398132) (S 20 699011 1398260 (L 6990347 1398260) (S 20 698883 1398644 (L 6989963 1398644) (S 20 698371 1400180 (L 6988427 1400180) (S 20 696323 1408372 (L 6980235 1408372) (S 18 6466211 349556 (L 8039051 349556) (S 18 6466179 349684 (L 8038923 349684) (S 18 6466051 350068 (L 8038539 350068) (S 18 6465539 351604 (L 8037003 351604) (S 18 6463491 359796 (L 8028811 359796) (S 16 7908003 87412 (L 8301195 87412) (S 16 7907971 87540 (L 8301067 87540) (S 16 7907843 87924 (L 8300683 87924) (S 16 7907331 89460 (L 8299147 89460) (S 16 7905283 97652 (L 8290955 97652) (S 8 5587107 432 (L 8388175 432) (S 10 5587619 1460 (L 8387147 1460) (S 10 5587459 1972 (L 8386635 1972) (S 11 2785284 3516 (L 8385091 3516) (S 12 5573283 5556 (L 8383051 5556) (S 12 5573123 5812 (L 8382795 5812) (S 12 5572611 6836 (L 8381771 6836) (S 13 2752516 13756 (L 8374851 13756) (S 14 8268451 21872 (L 8366735 21872) (S 14 8268419 22000 (L 8366607 22000) (S 14 8268291 22384 (L 8366223 22384) (S 14 8267779 30064 (L 8358543 30064) (S 14 8259587 28016 (L 8360591 28016) (S 1 2785280 5625170 (L 2763437 5625170) (S 15 8126469 43693 (L 43693 8344914) (S 20 688131 1430868 (L 6957739 1430868) (S 18 6455299 382292 (L 8006315 382292) (S 16 7897091 120144 (L 8268463 120144) (S 8 5586947 2812244 (L 5576363 2812244) (S 5 2785280 5625131 (L 5625131 2763476) (S 3 2785280 5625099 (L 5625099 2763508) (S 17 7340037 218452 (L 8170155 218452) (S 14 8257539 2774356 (L 5614251 2774356) (S 7 2785280 5619883 (L 5619883 2768724) (S 4 5586945 2850836 (L 5537771 2850836) (S 16 7864323 2184532 (L 6204075 2184532) (S 16 5767171 2708820 (L 5679787 2708820) (S 17 7340033 5417643 (L 5417643 2970964) (S 22 2752512 6116688 (L 2271919 6116688) (S 20 655363 1922384 (L 6466223 1922384) (S 15 8126464 4237995 (L 4237995 4150612) (S 15 3932160 5286571 (L 5286571 3102036) (S 12 5570563 3052884 (L 5335723 3052884) (S 10 5586947 3048788 (L 5339819 3048788) (S 10 5324803 3073364 (L 5315243 3073364) (S 14 5505027 3036500 (L 5352107 3036500) (S 10 5308419 3122516 (L 5266091 3122516) (S 6 5586947 3144276 (L 5244331 3144276) (S 4 5521409 3145620 (L 5242987 3145620) (S 8 5570563 3144020 (L 5244587 3144020) (S 12 5308419 3118420 (L 5270187 3118420) (S 11 2785280 5360299 (L 5360299 3028308) (S 9 2785280 5358251 (L 5358251 3030356) (S 15 2883584 5548715 (L 5548715 2839892) (S 22 2228224 5723472 (L 2665135 5723472) (S 4 5242881 6291472 (L 2097135 6291472) (S 2 5592384 1529159 (L 1529159 6859448) (S 20 131075 1398106 (L 6990501 1398106) (S 20 131073 1572856 (L 6815751 1572856) (S 1 2752512 1922371 (L 1922371 6466236) (S 1 2228224 1529155 (L 1529155 6859452) (S 19 4194309 1048572 (L 7340035 1048572) (L 4893355 3495252)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 0 4 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30593_aux

theorem PEqualNP.Outside.L_lib_30593 : (
  let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [0, 22], [0, 1]]
  ∀ M : List (List ℕ), M.length = 23 →
    (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30593_aux.sound M 0 4 hM PEqualNP.Outside.L_lib_30593_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30593_aux.tree_ok

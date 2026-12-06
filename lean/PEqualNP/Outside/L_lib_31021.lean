import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31021_aux

def N : List (List ℕ) := [[1, 2], [2, 3], [3, 13], [4, 14], [5, 16], [6, 17], [7, 8], [8, 9], [9, 10], [10, 11], [11, 18], [12, 19], [0, 1], [3, 4], [4, 15], [4, 5], [5, 6], [6, 7], [11, 12], [12, 20, 22], [0, 21], [0, 12], [0, 21]]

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
  (S 21 6287358 6291456 (L 2097151 6291456) (S 21 2093054 3145728 (L 5242879 3145728) (S 21 1044478 6815744 (L 1572863 6815744) (S 18 8120319 263424 (L 263424 8125183) (S 21 520190 7866368 (L 522239 7866368) (S 0 8388600 7866369 (L 522238 7866369) (S 0 522232 7866881 (L 521726 7866881) (S 0 521720 7867009 (L 521598 7867009) (S 2 8380403 7866373 (L 522234 7866373) (S 13 8380391 7874565 (L 514042 7874565) (S 12 8384508 341332 (L 341332 8047275) (S 16 8322975 7940117 (L 448490 7940117) (S 4 8323023 7874581 (L 514026 7874581) (S 21 518142 7866880 (L 521727 7866880) (S 21 517630 7867008 (L 521599 7867008) (S 0 521592 7998081 (L 390526 7998081) (S 0 390520 7998113 (L 390494 7998113) (S 18 8119039 263488 (L 263488 8125119) (S 18 8118975 329024 (L 329024 8059583) (S 0 390488 8030881 (L 357726 8030881) (S 0 357720 8047265 (L 341342 8047265) (S 21 517502 8030880 (L 357727 8030880) (S 0 341336 8047273 (L 341334 8047273) (S 3 8372199 6295562 (L 2093045 6295562) (S 21 353630 8047264 (L 341343 8047264) (S 17 8257343 447786 (L 447786 7940821) (S 15 8355791 6607882 (L 1780725 6607882) (S 15 1780677 3462154 (L 4926453 3462154) (S 17 7940629 6737962 (L 1650645 6737962) (S 17 1649173 3592234 (L 4796373 3592234) (S 7 8387711 6738090 (L 1650517 6738090) (S 7 1649749 3592362 (L 4796245 3592362) (S 7 601173 6739114 (L 1649493 6739114) (S 12 8047272 3411968 (L 4976639 3411968) (S 12 4901544 6557696 (L 1830911 6557696) (S 1 8388593 6557698 (L 1830909 6557698) (S 3 2076645 6557706 (L 1830901 6557706) (S 3 1814501 3411978 (L 4976629 3411978) (S 14 8339439 6574090 (L 1814517 6574090) (S 14 1781733 3428362 (L 4960245 3428362) (S 5 8257439 6606890 (L 1781717 6606890) (S 5 1650581 3461162 (L 4927445 3461162) (S 5 602005 6607914 (L 1780693 6607914) (S 14 733157 6575114 (L 1813493 6575114) (S 1 1830897 3411970 (L 4976637 3411970) (S 9 8385023 6738602 (L 1650005 6738602) (S 1 782321 6558722 (L 1829885 6558722) (S 1 781297 7340035 (L 1048572 7340035) (S 14 732133 6577162 (L 1811445 6577162) (S 15 732101 6609930 (L 1778677 6609930) (S 17 600597 6741034 (L 1647573 6741034) (S 5 600981 6609962 (L 1778645 6609962) (S 3 765925 6560778 (L 1827829 6560778) (S 1 781296 6560770 (L 1827837 6560770) (S 12 707240 6560768 (L 1827839 6560768) (S 8 8386815 448 (L 448 8388159) (S 18 8053439 263616 (L 263616 8124991) (S 10 8123391 1472 (L 1472 8387135) (S 18 8053311 1910101 (L 1910101 6478506) (S 18 6472234 5055829 (L 5055829 3332778) (S 18 2277930 337239 (L 337239 8051368) (S 8 8386623 65856 (L 65856 8322751) (S 8 8321087 65872 (L 65872 8322735) (S 8 8321071 74064 (L 74064 8314543) (S 8 8312879 74068 (L 74068 8314539) (S 8 8312875 74069 (L 74069 8314538) (S 8 8312874 1122645 (L 1122645 7265962) (S 8 7264298 4268373 (L 4268373 4120234) (S 8 3069994 1646933 (L 1646933 6741674) (S 8 2545706 74071 (L 74071 8314536) (S 15 730053 316874 (L 316874 8071733) (S 7 600149 6741162 (L 1647445 6741162) (S 18 2277928 263936 (L 263936 8124671) (S 9 1646933 768 (L 768 8387839) (S 3 762853 7340045 (L 1048562 7340045) (S 10 8122943 1792 (L 1792 8386815) (S 11 7858175 3840 (L 3840 8384767) (S 11 7856383 265984 (L 265984 8122623) (S 1 779248 268034 (L 268034 8120573) (S 10 8122431 75092 (L 75092 8313515) (S 3 762848 267722 (L 267722 8120885) (S 9 1646677 3592874 (L 4795733 3592874) (S 3 762400 333130 (L 333130 8055477) (S 13 514018 8006277 (L 382330 8006277) (S 13 382306 8006309 (L 382298 8006309) (S 13 382274 8039077 (L 349530 8039077) (S 13 349506 8055461 (L 333146 8055461) (S 1 778480 333138 (L 333138 8055469) (S 1 712864 349522 (L 349522 8039085) (S 1 696480 341330 (L 341330 8047277) (S 8 2545704 82256 (L 82256 8306351) (S 8 2529320 74076 (L 74076 8314531) (S 10 8048683 83280 (L 83280 8305327) (S 10 8032299 75093 (L 75093 8313514) (S 10 8032298 1123669 (L 1123669 7264938) (S 10 6983722 4269397 (L 4269397 4119210) (S 10 2789418 75095 (L 75095 8313512) (S 10 2789416 75100 (L 75100 8313507) (S 18 2277416 353628 (L 353628 8034979) (S 10 2789408 1647957 (L 1647957 6740650) (S 8 2529312 1911125 (L 1911125 6477482) (S 2 514034 8047269 (L 341338 8047269) (S 1 688288 267714 (L 267714 8120893) (S 3 696864 270090 (L 270090 8118517) (S 14 730085 286474 (L 286474 8102133) (S 5 598933 319274 (L 319274 8069333) (S 8 2265120 131392 (L 131392 8257215) (S 10 2265120 132416 (L 132416 8256191) (S 18 2261024 394560 (L 394560 7994047) (S 12 705192 791808 (L 791808 7596799) (S 21 337246 8047272 (L 341335 8047272) (S 21 337238 8039080 (L 349527 8039080) (S 21 329046 8047274 (L 341333 8047274) (S 21 329044 8047278 (L 341329 8047278) (S 21 329040 8047288 (L 341319 8047288) (S 1 688160 398658 (L 398658 7989949) (S 12 180904 6912 (L 6912 8381695) (S 4 448458 7874583 (L 514024 7874583) (S 2 333138 7866375 (L 522232 7866375) (S 13 333122 7874567 (L 514040 7874567) (S 16 448394 7940757 (L 447850 7940757) (S 4 448456 7875221 (L 513386 7875221) (S 4 447816 8006293 (L 382314 8006293) (S 16 447754 8071829 (L 316778 8071829) (S 14 729317 349514 (L 349514 8039093) (S 14 663717 415050 (L 415050 7973557) (S 3 696352 398666 (L 398666 7989941) (S 8 2134048 98640 (L 98640 8289967) (S 18 2129952 361808 (L 361808 8026799) (S 10 2134048 99664 (L 99664 8288943) (S 12 180392 398656 (L 398656 7989951) (S 15 729605 317194 (L 317194 8071413) (S 0 341328 8063649 (L 324958 8063649) (S 21 329024 8063648 (L 324959 8063648) (S 1 557088 7864323 (L 524284 7864323) (S 21 263488 7998176 (L 390431 7998176) (S 0 275792 7998177 (L 390430 7998177) (S 12 49320 357724 (L 357724 8030883) (S 6 8388159 7938133 (L 450474 7938133) (S 6 450090 7940181 (L 448426 7940181) (S 16 316682 7938077 (L 450530 7938077) (S 4 316744 7872541 (L 516066 7872541) (S 6 448042 7938141 (L 450466 7938141) (S 16 316674 7954461 (L 434146 7954461) (S 4 316736 7356445 (L 1032162 7356445) (S 6 448034 7954525 (L 434082 7954525) (S 16 300290 7938071 (L 450536 7938071) (S 6 431650 7938135 (L 450472 7938135) (S 14 532645 7880717 (L 507890 7880717) (S 14 8352 7888911 (L 499696 7888911) (S 4 300352 7381013 (L 1007594 7381013) (S 3 565280 7866381 (L 522226 7866381) (S 3 40992 7874571 (L 514036 7874571) (S 14 160 7883405 (L 505202 7883405) (S 16 300288 7446549 (L 942058 7446549) (S 6 431648 7972949 (L 415658 7972949) (S 12 32928 267712 (L 267712 8120895) (S 15 729093 447818 (L 447818 7940789) (S 17 598549 450344 (L 450344 7938263) (S 9 598101 960 (L 960 8387647) (S 11 7594239 3520 (L 3520 8385087) (S 6 398880 7955039 (L 433568 7955039) (S 22 2097150 4721536 (L 4721536 3667071) (S 20 5242878 1575808 (L 1575808 6812799) (S 0 275728 4721537 (L 4721537 3667070) (S 11 7594047 396608 (L 396608 7991999) (S 0 275472 8047289 (L 341318 8047289) (S 2 333136 1575815 (L 1575815 6812792) (S 15 598021 382282 (L 382282 8006325) (S 12 32800 3609712 (L 4778895 3609712) (L 374036 8014571)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 8 21 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_31021_aux

theorem PEqualNP.Outside.L_lib_31021 : (
  let N : List (List ℕ) := [[1, 2], [2, 3], [3, 13], [4, 14], [5, 16], [6, 17], [7, 8], [8, 9], [9, 10], [10, 11], [11, 18], [12, 19], [0, 1], [3, 4], [4, 15], [4, 5], [5, 6], [6, 7], [11, 12], [12, 20, 22], [0, 21], [0, 12], [0, 21]]
  ∀ M : List (List ℕ), M.length = 23 →
    (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 21 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31021_aux.sound M 8 21 hM PEqualNP.Outside.L_lib_31021_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_31021_aux.tree_ok

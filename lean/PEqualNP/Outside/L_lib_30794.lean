import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30794_aux

def N : List (List ℕ) := [[1, 2], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [9, 17], [10, 18], [11, 12], [0, 12], [0, 1], [2, 3], [4, 5], [7, 16], [7, 8], [9, 10], [10, 11]]

def n : ℕ := 19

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
  (S 7 523391 65664 (L 458623 65664) (S 7 457855 32896 (L 491391 32896) (S 4 524175 16400 (L 16400 507887) (S 18 259071 262784 (L 261503 262784) (S 18 258431 262816 (L 261471 262816) (S 18 258399 279200 (L 245087 279200) (S 18 242015 279208 (L 245079 279208) (S 18 242007 291498 (L 232789 291498) (S 16 458367 363093 (L 363093 161194) (S 18 229717 263040 (L 261247 263040) (S 0 524280 265089 (L 259198 265089) (S 0 259192 264865 (L 259422 264865) (S 0 259160 281249 (L 243038 281249) (S 0 242776 281257 (L 243030 281257) (S 0 242768 289449 (L 234838 289449) (S 18 229461 287406 (L 236881 287406) (S 11 518142 265088 (L 259199 265088) (S 11 255102 264864 (L 259423 264864) (S 11 255070 281248 (L 243039 281248) (S 11 238686 281256 (L 243031 281256) (S 11 238678 289448 (L 234839 289448) (S 11 230486 289454 (L 234833 289454) (S 18 229457 291499 (L 232788 291499) (S 2 524259 264837 (L 259450 264837) (S 9 260607 640 (L 523647 640) (S 8 392447 98640 (L 98640 425647) (S 8 294063 98644 (L 98644 425643) (S 8 294059 98645 (L 98645 425642) (S 8 294058 100693 (L 100693 423594) (S 8 292010 362837 (L 362837 161450) (S 9 260479 29354 (L 494933 29354) (S 13 516083 243026 (L 243026 281261) (S 8 29866 98652 (L 98652 425635) (S 2 259426 281253 (L 243034 281253) (S 17 391679 229724 (L 229724 294563) (S 17 293027 491861 (L 491861 32426) (S 10 517119 230741 (L 230741 293546) (S 8 29858 104789 (L 104789 419498) (S 12 520188 234832 (L 234832 289455) (S 10 287402 230748 (L 230748 293539) (S 9 231765 29355 (L 494932 29355) (S 9 231764 29359 (L 494928 29359) (S 12 289452 234836 (L 234836 289451) (S 8 25762 98647 (L 98647 425640) (S 1 516089 234834 (L 234834 289453) (S 8 25760 106836 (L 106836 417451) (S 12 289448 243028 (L 243028 281259) (S 12 281256 234844 (L 234844 289443) (S 10 287394 238932 (L 238932 285355) (S 10 279202 238935 (L 238935 285352) (S 17 30882 237908 (L 237908 286379) (S 17 22690 237911 (L 237911 286376) (S 17 22688 244055 (L 244055 280232) (S 9 231760 896 (L 523391 896) (S 16 160810 112735 (L 112735 411552) (S 15 425855 47199 (L 47199 477088) (S 15 411424 297045 (L 297045 227242) (S 6 491327 14431 (L 14431 509856) (S 4 507791 14367 (L 14367 509920) (S 6 476960 264277 (L 264277 260010) (S 4 493440 264213 (L 264213 260074) (S 5 524063 48 (L 48 524239) (S 8 17568 384 (L 523903 384) (S 18 229456 393856 (L 130431 393856) (S 15 149280 297557 (L 297557 226730) (S 18 98384 328320 (L 195967 328320) (S 2 243010 265093 (L 259194 265093) (S 9 231504 131712 (L 392575 131712) (S 9 100432 66176 (L 458111 66176) (S 0 234576 395905 (L 128382 395905) (S 0 103504 330369 (L 193918 330369) (S 2 242754 395909 (L 128378 395909) (S 2 111682 330373 (L 193914 330373) (S 11 230480 395904 (L 128383 395904) (S 11 99408 330368 (L 193919 330368) (S 7 425087 160 (L 524127 160) (S 7 425055 16544 (L 507743 16544) (S 7 408671 16552 (L 507735 16552) (S 7 408663 24744 (L 499543 24744) (S 7 400471 24746 (L 499541 24746) (S 7 400469 24750 (L 499537 24750) (S 7 400465 28842 (L 495445 28842) (S 7 396369 28847 (L 495440 28847) (S 7 396368 159919 (L 364368 159919) (S 15 148768 298576 (L 298576 225711) (S 16 148512 364112 (L 364112 160175) (S 6 214816 269911 (L 269911 254376) (S 18 32848 295552 (L 228735 295552) (S 2 46146 297605 (L 226682 297605) (S 11 33872 297600 (L 226687 297600) (S 0 37968 297601 (L 226686 297601) (S 5 524047 16440 (L 16440 507847) (S 9 34896 33408 (L 490879 33408) (S 7 265296 423082 (L 101205 423082) (S 7 2128 192 (L 524095 192) (S 7 2064 31914 (L 492373 31914) (S 4 231296 264725 (L 264725 259562) (S 4 230784 269847 (L 269847 254440) (S 6 213280 133717 (L 133717 390570) (S 15 147744 426576 (L 426576 97711) (S 16 147488 492112 (L 492112 32175) (S 4 229760 395797 (L 395797 128490) (S 11 1104 134528 (L 389759 134528) (S 0 5200 397185 (L 127102 397185) (S 2 13378 397189 (L 127098 397189) (S 12 281248 138624 (L 385663 138624) (S 13 281249 146818 (L 377469 146818) (S 1 281257 134531 (L 389756 134531) (S 10 279200 394624 (L 129663 394624) (S 17 16544 131456 (L 392831 131456) (S 5 507655 81976 (L 81976 442311) (S 5 442119 114744 (L 114744 409543) (S 5 409351 147512 (L 147512 376775) (S 5 278279 147768 (L 147768 376519) (S 10 16928 132992 (L 391295 132992) (S 13 279073 145282 (L 379005 145282) (S 2 12354 137093 (L 387194 137093) (S 3 507879 145295 (L 378992 145295) (S 1 279080 139138 (L 385149 139138) (S 2 8258 142725 (L 381562 142725) (S 12 279072 137088 (L 387199 137088) (S 5 278023 155960 (L 155960 368327) (S 5 269831 156984 (L 156984 367303) (S 3 362592 44687 (L 479600 44687) (S 3 327776 77455 (L 446832 77455) (S 2 66 44679 (L 479608 44679) (S 1 278568 398722 (L 125565 398722) (S 13 278561 406914 (L 117373 406914) (S 4 98688 144666 (L 144666 379621) (S 4 98432 210202 (L 210202 314085) (S 4 32896 242970 (L 242970 281317) (S 13 16417 146819 (L 377468 146819) (S 0 4176 136577 (L 387710 136577) (S 3 262240 276106 (L 248181 276106) (S 5 268807 254266 (L 254266 270021) (S 5 268805 258362 (L 258362 265925) (S 12 278560 268928 (L 255359 268928) (S 14 507855 259530 (L 264757 259530) (S 15 16672 32880 (L 32880 491407) (S 13 16416 243058 (L 243058 281229) (S 3 96 264877 (L 259410 264877) (L 379445 144842))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 4 7 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30794_aux

theorem PEqualNP.Outside.L_lib_30794 : (
  let N : List (List ℕ) := [[1, 2], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [9, 17], [10, 18], [11, 12], [0, 12], [0, 1], [2, 3], [4, 5], [7, 16], [7, 8], [9, 10], [10, 11]]
  ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30794_aux.sound M 4 7 hM PEqualNP.Outside.L_lib_30794_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30794_aux.tree_ok

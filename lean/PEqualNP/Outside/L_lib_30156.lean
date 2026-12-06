import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30156_aux

def N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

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
  (S 1 65017 32770 (L 32770 32765) (S 15 32764 45136 (L 20399 45136) (S 15 20396 43088 (L 22447 43088) (S 15 18348 46160 (L 19375 46160) (S 15 17324 42068 (L 23467 42068) (S 15 17320 46420 (L 19115 46420) (S 15 17064 46292 (L 19243 46292) (S 10 64487 1415 (L 1415 64120) (S 13 57247 12304 (L 53231 12304) (S 13 53135 10256 (L 55279 10256) (S 4 57295 4112 (L 61423 4112) (S 4 53199 2064 (L 63471 2064) (S 5 49055 48 (L 65487 48) (S 6 32702 8272 (L 57263 8272) (S 6 24494 10320 (L 55215 10320) (S 6 22446 12368 (L 53167 12368) (S 6 18350 11344 (L 54191 11344) (S 4 51151 3088 (L 62447 3088) (S 6 17326 11604 (L 53931 11604) (S 14 49086 55978 (L 55978 9557) (S 6 17066 9428 (L 56107 9428) (S 4 50127 3348 (L 62187 3348) (S 4 49867 3220 (L 62315 3220) (S 14 9492 54058 (L 54058 11477) (S 4 49739 3349 (L 62186 3349) (S 4 49738 36117 (L 29418 36117) (S 3 59383 41674 (L 41674 23861) (S 3 17717 41802 (L 41802 23733) (S 12 61391 45770 (L 45770 19765) (S 15 16936 41072 (L 24463 41072) (S 5 49039 8240 (L 57295 8240) (S 6 16938 8304 (L 57231 8304) (S 6 16906 24656 (L 40879 24656) (S 12 19717 39562 (L 39562 25973) (S 5 40847 2096 (L 63439 2096) (S 12 17669 37642 (L 37642 27893) (S 4 16970 19733 (L 45802 19733) (S 13 51087 9232 (L 56303 9232) (S 13 50063 11413 (L 54122 11413) (S 13 49930 44181 (L 21354 44181) (S 13 17162 11541 (L 53994 11541) (S 13 16906 27797 (L 37738 27797) (S 3 17461 33483 (L 33483 32052) (S 5 38799 35626 (L 35626 29909) (S 15 16904 57424 (L 8111 57424) (S 10 64096 17831 (L 17831 47704) (S 9 65011 33731 (L 33731 31804) (S 9 31792 41794 (L 41794 23741) (S 1 32249 33219 (L 33219 32316) (S 1 31800 41282 (L 41282 24253) (S 2 64499 391 (L 391 65144) (S 10 47680 5543 (L 5543 59992) (S 4 586 4120 (L 61415 4120) (S 12 17413 39883 (L 39883 25652) (S 2 64112 20903 (L 20903 44632) (S 1 23608 20899 (L 20899 44636) (S 5 5253 37674 (L 37674 27861) (S 12 17412 64330 (L 64330 1205) (S 0 65150 16433 (L 49102 16433) (S 8 65273 16689 (L 48846 16689) (S 8 48840 16817 (L 48718 16817) (S 14 9236 16432 (L 49103 16432) (S 3 17460 49738 (L 49738 15797) (S 5 1157 35498 (L 35498 30037) (S 2 43600 18855 (L 18855 46680) (S 1 3096 18595 (L 18595 46940) (S 9 23600 49986 (L 49986 15549) (S 14 9220 26672 (L 38863 26672) (S 0 48718 26673 (L 38862 26673) (S 0 38478 59441 (L 6094 59441) (S 8 48712 26929 (L 38606 26929) (S 8 38472 59697 (L 5838 59697) (S 2 41552 32902 (L 32902 32633) (S 10 43584 19879 (L 19879 45656) (S 0 5710 22585 (L 42950 22585) (S 8 5704 22841 (L 42694 22841) (S 9 7216 42818 (L 42818 22717) (S 0 1606 16497 (L 49038 16497) (S 8 1600 16753 (L 48782 16753) (S 3 1076 32910 (L 32910 32625) (S 2 8784 32966 (L 32966 32569) (S 2 8720 41158 (L 41158 24377) (S 1 1048 33794 (S 10 41536 33794 (L 33794 31741) (S 15 520 45652 (L 19883 45652) (S 10 8768 42306 (L 42306 23229) (L 18311 47224)))) (S 15 520 63608 (S 10 41536 1927 (L 1927 63608) (S 2 528 21415 (L 21415 44120) (S 3 1072 34634 (L 34634 30901) (S 12 1028 38730 (L 38730 26805) (S 8 1536 19825 (L 45710 19825) (L 42182 23353)))))) (S 3 1072 17807 (L 17807 47728) (S 1 24 18859 (L 18859 46676) (S 9 6192 41584 (L 23951 41584) (S 3 48 16815 (L 16815 48720) (S 6 522 9564 (L 55971 9564) (S 13 522 25885 (L 39650 25885) (S 12 1028 48834 (L 48834 16701) (S 14 1028 27696 (L 37839 27696) (S 8 1536 13649 (L 51886 13649) (S 10 41536 42182 (L 42182 23353) (S 0 1542 13393 (L 52142 13393) (S 9 6144 46929 (L 18606 46929) (L 21935 43600)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 1 4 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30156_aux

theorem PEqualNP.Outside.L_lib_30156 : (
  let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30156_aux.sound M 1 4 hM PEqualNP.Outside.L_lib_30156_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30156_aux.tree_ok

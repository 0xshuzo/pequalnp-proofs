import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30159_aux

def N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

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
  (S 8 65273 384 (L 384 65151) (S 8 65145 257 (L 257 65278) (S 15 32764 44372 (L 44372 21163) (S 15 21160 43860 (L 43860 21675) (S 2 63475 389 (L 389 65146) (S 1 63997 33090 (L 33090 32445) (S 10 64499 34114 (L 34114 31421) (S 10 31409 34626 (L 34626 30909) (S 1 30909 41282 (L 41282 24253) (S 1 22717 41298 (L 41298 24237) (S 10 30897 42322 (L 42322 23213) (S 2 63090 772 (L 772 64763) (S 2 62578 1284 (L 1284 64251) (S 1 22701 259 (L 259 65276) (S 10 22689 1283 (L 1283 64252) (S 4 57295 19605 (L 45930 19605) (S 5 49055 5930 (L 5930 59605) (S 5 43157 38698 (L 38698 26837) (S 15 20648 49216 (L 16319 49216) (S 12 61391 5898 (L 5898 59637) (S 6 32702 16448 (L 49087 16448) (S 14 49086 16416 (L 49119 16416) (S 14 49054 24608 (L 40927 24608) (S 14 40862 20512 (L 45023 20512) (S 0 65150 16385 (L 49150 16385) (S 0 48766 49153 (L 16382 49153) (S 0 15998 16417 (L 49118 16417) (S 0 15966 24609 (L 40926 24609) (S 0 7774 20513 (L 45022 20513) (S 3 61415 781 (L 781 64754) (S 10 22688 50242 (L 15293 50242) (S 1 22700 49218 (L 16317 49218) (S 12 59589 38666 (L 38666 26869) (S 3 60642 34570 (L 34570 30965) (S 2 61554 17573 (L 47962 17573) (S 2 45138 21669 (L 43866 21669) (S 11 63463 19621 (L 45914 19621) (S 11 45890 23717 (L 41818 23717) (S 11 41794 19109 (L 46426 19109) (S 13 57247 11669 (L 11669 53866) (S 2 41042 24741 (L 40794 24741) (S 11 41282 26789 (L 38746 26789) (S 12 26821 46922 (L 46922 18613) (S 3 26848 42826 (L 42826 22709) (S 4 37706 19093 (L 46442 19093) (S 13 53770 26773 (L 38762 26773) (S 6 16318 16480 (L 49055 16480) (S 2 32850 17637 (L 47898 17637) (S 0 3678 16481 (L 49054 16481) (S 11 33090 18661 (L 46874 18661) (S 13 37386 27285 (L 38250 27285) (S 14 36766 53930 (L 11605 53930) (S 4 37194 2324 (L 2324 63211) (S 12 18565 54858 (L 10677 54858) (S 15 4264 57456 (L 8079 57456) (S 6 16286 24688 (L 40847 24688) (S 14 3348 16432 (L 49103 16432) (S 10 6304 58482 (L 7053 58482) (S 1 6316 57458 (L 8077 57458) (S 6 8078 10580 (L 10580 54955) (S 8 65144 33025 (L 33025 32510) (S 14 3332 21544 (L 43991 21544) (S 14 2308 22568 (L 42967 22568) (S 3 18592 50250 (L 15285 50250) (S 0 3614 29817 (L 35718 29817) (S 0 2566 29305 (L 36230 29305) (S 6 5770 29816 (L 35719 29816) (S 1 6284 45394 (L 45394 20141) (S 10 6272 46418 (L 46418 19117) (S 13 36874 43285 (L 43285 22250) (S 4 36938 35093 (L 35093 30442) (S 14 260 21036 (L 44499 21036) (S 2 32786 50405 (L 15130 50405) (S 11 33026 52453 (L 13082 52453) (S 15 4232 62076 (L 3459 62076) (S 12 2181 14091 (L 14091 51444) (S 1 2188 43330 (L 43330 22205) (S 10 2176 44354 (L 44354 21181) (S 0 2054 23101 (L 42434 23101) (L 43476 22059))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 8 14 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30159_aux

theorem PEqualNP.Outside.L_lib_30159 : (
  let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30159_aux.sound M 8 14 hM PEqualNP.Outside.L_lib_30159_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30159_aux.tree_ok

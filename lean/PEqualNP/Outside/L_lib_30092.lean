import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30092_aux

def N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 6], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [6, 13], [0, 14], [0, 6]]

def n : ℕ := 15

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
  (S 9 32249 768 (L 31999 768) (S 9 31993 896 (L 31871 896) (S 0 32636 16385 (L 16385 16382) (S 0 16252 8193 (L 8193 24574) (S 0 8060 12289 (L 12289 20478) (S 14 16318 32298 (L 469 32298) (S 10 29691 1602 (L 31165 1602) (S 5 28575 3626 (L 29141 3626) (S 12 20415 7722 (L 25045 7722) (S 13 8190 15914 (L 16853 15914) (S 3 32711 3594 (L 29173 3594) (S 8 31995 29097 (L 29097 3670) (S 7 32381 24705 (L 24705 8062) (S 7 7804 28801 (L 28801 3966) (S 7 3708 28833 (L 28833 3934) (S 7 3676 28841 (L 28841 3926) (S 0 3964 28713 (L 28713 4054) (S 0 3924 65 (L 65 32702) (S 1 31737 3 (L 3 32764) (S 1 31736 67 (L 67 32700) (S 10 29113 1091 (L 1091 31676) (S 4 32655 29077 (L 29077 3690) (S 3 29125 3658 (L 29109 3658) (S 3 29061 7754 (L 25013 7754) (S 3 24965 20042 (L 12725 20042) (S 11 30707 20034 (L 12733 20034) (S 8 3154 29153 (L 29153 3614) (S 7 3668 28897 (L 28897 3870) (S 11 12721 20050 (L 12717 20050) (S 2 32739 29093 (L 29093 3674) (S 2 3650 29157 (L 29157 3610) (S 10 29112 5698 (L 27069 5698) (S 10 25016 17986 (L 14781 17986) (S 1 31672 16962 (L 15805 16962) (S 1 14776 594 (L 32173 594) (S 10 8632 1618 (L 31149 1618) (S 3 8581 524 (L 32243 524) (S 8 3090 32161 (L 32161 606) (S 2 3586 516 (L 32251 516) (S 2 3074 1540 (L 31227 1540) (S 10 8616 22130 (L 10637 22130) (S 1 14760 4722 (L 28045 4722) (S 4 3594 788 (L 31979 788) (S 6 32700 852 (L 31915 852) (S 6 31912 980 (L 31787 980) (S 6 31784 17236 (L 15531 17236) (S 3 8577 3147 (L 3147 29620) (S 11 12705 3139 (L 3139 29628) (S 0 3860 14377 (L 14377 18390) (S 0 1812 15401 (L 15401 17366) (S 7 3604 14505 (L 14505 18262) (S 7 1556 15529 (L 15529 17238) (S 8 18 29177 (L 29177 3590) (S 4 3082 540 (L 32227 540) (S 6 15400 604 (L 32163 604) (S 6 15392 1620 (L 31147 1620) (S 4 3074 1556 (L 31211 1556) (S 12 16789 4660 (L 28107 4660) (S 5 24981 564 (L 32203 564) (S 6 14368 4724 (L 28043 4724) (S 6 10240 19028 (L 13739 19028) (S 11 12704 3331 (L 3331 29436) (S 3 8576 780 (L 31987 780) (S 12 16769 4916 (L 27851 4916) (S 5 24961 820 (L 31947 820) (S 11 12448 3203 (L 3203 29564) (S 3 8320 908 (L 31859 908) (S 11 12320 7794 (L 24973 7794) (S 14 404 32274 (L 493 32274) (S 12 16513 4788 (L 27979 4788) (L 23595 9172)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 0 9 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30092_aux

theorem PEqualNP.Outside.L_lib_30092 : (
  let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 6], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [6, 13], [0, 14], [0, 6]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30092_aux.sound M 0 9 hM PEqualNP.Outside.L_lib_30092_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30092_aux.tree_ok

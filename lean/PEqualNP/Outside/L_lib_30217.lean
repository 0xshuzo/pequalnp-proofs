import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30217_aux

def N : List (List ℕ) := [[5, 11], [8, 9], [4, 10], [0, 5], [0, 3, 10], [6, 12], [7, 13], [1, 2], [2, 3, 9], [2, 3], [0, 3], [5, 6], [6, 7], [1, 7]]

def n : ℕ := 14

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
  (S 10 15350 1040 (L 15343 1040) (S 13 8061 10305 (L 10305 6078) (S 13 5948 11329 (L 11329 5054) (S 13 4924 11333 (L 11333 5050) (S 13 4920 11589 (L 11589 4794) (S 13 4664 11845 (L 11845 4538) (S 1 15613 10307 (L 10307 6076) (S 1 5308 11331 (L 11331 5052) (S 7 16249 4792 (L 11591 4792) (S 7 11585 4536 (L 11847 4536) (S 9 15859 11075 (L 11075 5308) (S 9 5296 12099 (L 12099 4284) (S 6 7999 2113 (L 2113 14270) (S 6 5950 3137 (L 3137 13246) (S 0 14302 1025 (L 1025 15358) (S 11 14239 2049 (L 2049 14334) (S 11 14238 3073 (L 3073 13310) (S 5 12191 33 (L 33 16350) (S 11 13214 3077 (L 3077 13306) (S 11 13210 3333 (L 3333 13050) (S 0 13278 1029 (L 1029 15354) (S 0 13274 1285 (L 1285 15098) (S 6 4926 3397 (L 3397 12986) (S 11 12954 3589 (L 3589 12794) (S 0 13018 1541 (L 1541 14842) (S 6 4666 3653 (L 3653 12730) (S 5 12190 830 (L 15553 830) (S 0 12506 1927 (L 1927 14456) (S 12 12095 12856 (L 3527 12856) (S 12 3335 4408 (L 11975 4408) (S 12 3079 4922 (L 11461 4922) (S 11 12442 7173 (L 7173 9210) (S 12 3077 4926 (L 11457 4926) (S 11 8346 11909 (L 11909 4474) (S 5 11392 9018 (L 7365 9018) (S 11 26 3719 (L 3719 12664) (S 0 12376 9349 (L 9349 7034) (S 0 4184 5253 (L 5253 11130) (S 3 16342 798 (L 15585 798) (S 3 15552 8986 (L 7397 8986) (S 3 7360 9050 (L 7333 9050) (S 13 4152 8289 (L 8289 8094) (S 10 15334 5812 (L 10571 5812) (S 10 10562 5556 (L 10827 5556) (S 0 88 9 (L 9 16374) (S 12 3073 4137 (L 4137 12246) (S 7 11329 4265 (L 4265 12118) (S 3 7296 12376 (L 4007 12376) (S 13 4120 12385 (L 12385 3998) (S 1 4284 8291 (L 8291 8092) (S 1 4252 12387 (L 12387 3996) (S 9 4272 9059 (L 9059 7324) (S 9 4240 13155 (L 13155 3228) (S 6 4154 97 (L 97 16286) (S 6 4122 4193 (L 4193 12190) (S 3 3200 9178 (L 7205 9178) (S 7 11328 4321 (L 4321 12062) (S 2 15339 229 (L 229 16154) (S 2 15114 485 (L 485 15898) (S 2 14858 741 (L 741 15642) (S 2 14346 4325 (L 4325 12058) (S 3 3072 11034 (L 5349 11034) (S 7 11264 6305 (L 6305 10078) (S 2 10250 6821 (L 6821 9562) (S 1 156 4259 (L 4259 12124) (S 9 144 4771 (L 4771 11612) (S 2 8202 4269 (L 4269 12114) (L 12775 3608))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 0 4 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30217_aux

theorem PEqualNP.Outside.L_lib_30217 : (
  let N : List (List ℕ) := [[5, 11], [8, 9], [4, 10], [0, 5], [0, 3, 10], [6, 12], [7, 13], [1, 2], [2, 3, 9], [2, 3], [0, 3], [5, 6], [6, 7], [1, 7]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30217_aux.sound M 0 4 hM PEqualNP.Outside.L_lib_30217_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30217_aux.tree_ok

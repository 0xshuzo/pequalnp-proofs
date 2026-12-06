import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30142_aux

def N : List (List ℕ) := [[1, 3], [2, 9], [4, 5], [1, 8], [5, 6], [6, 10], [7, 12], [0, 1], [1, 2], [2, 11], [6, 7], [2, 4], [0, 7]]

def n : ℕ := 13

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
  (S 8 7929 265 (L 265 7926) (S 7 8060 1188 (L 7003 1188) (S 7 7000 1444 (L 6747 1444) (S 10 6975 1060 (L 7131 1060) (S 10 6939 1316 (L 6875 1316) (S 4 8079 3730 (L 4461 3730) (S 5 7071 301 (L 301 7890) (S 2 8139 269 (L 269 7922) (S 3 7925 9 (L 9 8182) (S 1 7673 10 (L 10 8181) (S 6 3903 1088 (L 7103 1088) (S 6 2879 1120 (L 7071 1120) (S 8 7920 4425 (L 4425 3766) (S 3 7924 4169 (L 4169 4022) (S 2 7874 4429 (L 4429 3762) (S 9 5627 1666 (L 6525 1666) (S 7 6744 1248 (L 6943 1248) (S 8 3760 4473 (L 4473 3718) (S 3 3764 4185 (L 4185 4006) (S 3 3748 4217 (L 4217 3974) (S 3 3716 6233 (L 6233 1958) (S 3 1668 6745 (L 6745 1446) (S 8 3712 7001 (L 7001 1190) (S 9 4473 1698 (L 6493 1698) (S 10 6683 3108 (L 5083 3108) (S 7 6680 3236 (L 4955 3236) (S 11 6123 3746 (L 4445 3746) (S 7 4632 1204 (L 6987 1204) (S 7 4616 5280 (L 2911 5280) (S 10 4635 1076 (L 7115 1076) (S 1 7665 1186 (L 7005 1186) (S 10 4619 1572 (L 6619 1572) (S 7 520 1700 (L 6491 1700) (S 8 1152 392 (L 392 7799) (S 3 1156 136 (L 136 8055) (S 6 2847 1344 (L 6847 1344) (S 11 4425 3810 (L 4381 3810) (S 6 2591 1140 (L 7051 1140) (S 1 6481 1250 (L 6941 1250) (S 5 6802 428 (L 428 7763) (S 2 3714 396 (L 396 7795) (S 5 6674 4397 (L 4397 3794) (S 12 3966 5440 (L 2751 5440) (S 0 8180 1153 (L 7038 1153) (S 0 7028 1409 (L 6782 1409) (S 0 6772 5441 (L 2750 5441) (S 9 4441 1762 (L 6429 1762) (S 1 6417 394 (L 394 7797) (S 2 3586 908 (L 908 7283) (S 5 2578 940 (L 940 7251) (S 12 2622 7036 (S 1 6161 1155 (L 7036 1155) (S 2 3074 5444 (S 12 2620 5444 (L 2747 5444) (S 0 2612 1157 (L 7034 1157) (S 6 2571 1604 (L 6587 1604) (S 5 2066 2991 (S 12 2616 5200 (L 2991 5200) (S 0 2608 1233 (L 6958 1233) (S 11 4361 2699 (S 12 2600 5492 (L 2699 5492) (S 0 2592 1441 (L 6750 1441) (S 5 2050 430 (L 430 7761) (S 9 4377 1746 (L 6445 1746) (S 6 2059 3188 (L 5003 3188) (S 9 4361 5699 (L 2492 5699) (S 12 2568 7284 (L 907 7284) (S 0 2560 3317 (L 4874 3317) (S 12 520 6458 (L 6458 1733) (S 1 6160 2362 (L 2362 5829) (L 2860 5331))))))))))) (S 10 4107 7969 (L 222 7969) (S 4 4365 158 (L 158 8033) (S 6 2059 3172 (L 5019 3172) (S 6 11 94 (L 94 8097) (S 1 6160 4490 (L 4490 3701) (S 12 2600 5700 (L 2491 5700) (S 0 2592 1925 (L 6266 1925) (S 9 4377 5794 (L 2397 5794) (S 9 281 1667 (L 6524 1667) (S 12 2088 4954 (L 4954 3237) (S 4 4353 794 (L 794 7397) (S 11 4352 7810 (L 381 7810) (S 12 2080 5236 (L 2955 5236) (S 3 1028 4125 (L 4125 4066) (S 4 4097 7826 (L 365 7826) (L 671 7520))))))))))))))))))) (S 6 2059 3140 (L 5051 3140) (S 1 6160 5187 (L 3004 5187) (S 12 2616 5700 (L 2491 5700) (S 9 4377 5699 (L 2492 5699) (S 12 2104 7236 (L 955 7236) (S 0 2608 3205 (L 4986 3205) (S 0 560 1669 (L 6522 1669) (S 11 4361 2698 (L 2698 5493) (S 11 4353 7874 (L 317 7874) (S 12 56 5236 (L 2955 5236) (S 0 48 1701 (L 6490 1701) (S 11 257 7747 (L 444 7747) (L 6922 1269))))))))))))))))) (S 12 2620 5232 (L 2959 5232) (S 0 2612 1185 (L 7006 1185) (S 0 2580 1201 (L 6990 1201) (S 11 4361 2699 (S 12 2572 5492 (L 2699 5492) (S 0 2564 1445 (L 6746 1445) (S 2 2050 398 (L 398 7793) (S 5 2066 430 (L 430 7761) (S 9 4377 5826 (L 2365 5826) (S 9 281 1778 (L 6413 1778) (S 12 2568 7284 (L 907 7284) (S 6 2571 3188 (L 5003 3188) (S 1 6160 1203 (L 6988 1203) (S 6 523 1652 (L 6539 1652) (S 9 265 5699 (L 2492 5699) (S 0 2560 3317 (L 4874 3317) (S 12 520 6490 (L 6490 1701) (S 9 264 6081 (L 2110 6081) (S 1 6144 2443 (L 2443 5748) (L 2828 5363)))))))))))))))) (S 11 4352 2955 (S 12 2572 5236 (L 2955 5236) (S 3 1028 4221 (L 4221 3970) (S 0 2564 1189 (L 7002 1189) (S 12 2568 4190 (L 4190 4001) (S 10 4107 7936 (L 255 7936) (S 10 11 3873 (L 4318 3873) (S 5 2066 302 (L 302 7889) (S 1 6160 5187 (L 3004 5187) (S 9 4377 5826 (L 2365 5826) (S 9 281 5699 (L 2492 5699) (S 2 2050 270 (L 270 7921) (S 9 280 1778 (L 6413 1778) (S 12 2560 7284 (L 907 7284) (S 4 4365 3219 (L 4972 3219) (S 0 2560 3457 (L 4734 3457) (S 6 2571 126 (L 126 8065) (S 6 2561 2394 (L 2394 5797) (S 1 2064 2443 (L 2443 5748) (L 2828 5363))))))))))))))))))) (S 10 4107 7683 (L 508 7683) (S 6 2571 381 (L 381 7810) (S 5 2066 316 (L 316 7875) (S 4 4365 284 (L 284 7907) (S 6 2562 1636 (L 6555 1636) (S 6 2050 3172 (L 5019 3172) (S 1 6160 346 (L 346 7845) (S 0 2564 5285 (L 2906 5285) (L 350 7841)))))))))))))))) (S 0 2612 1189 (L 7002 1189) (S 1 6161 4426 (L 4426 3765) (S 2 3074 4430 (L 4430 3761) (S 4 4365 3729 (L 4462 3729) (S 4 4364 3985 (L 4206 3985) (S 5 2066 4398 (L 4398 3793) (S 1 2065 5187 (L 3004 5187) (S 0 2576 1701 (L 6490 1701) (S 9 4377 4938 (L 4938 3253) (S 9 17 5827 (L 2364 5827) (S 0 2064 3237 (L 4954 3237) (S 11 4361 6922 (L 6922 1269) (S 10 4107 3619 (L 4572 3619) (S 2 3072 6990 (L 6990 1201) (S 6 2571 348 (L 348 7843) (L 4508 3683)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem tree_ok : chk 3 10 tree [] = true := by decide +kernel

end PEqualNP.Outside.L_lib_30142_aux

theorem PEqualNP.Outside.L_lib_30142 : (
  let N : List (List ℕ) := [[1, 3], [2, 9], [4, 5], [1, 8], [5, 6], [6, 10], [7, 12], [0, 1], [1, 2], [2, 11], [6, 7], [2, 4], [0, 7]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30142_aux.sound M 3 10 hM PEqualNP.Outside.L_lib_30142_aux.tree []
    (by intro x hx; simp at hx) PEqualNP.Outside.L_lib_30142_aux.tree_ok

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31016

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[13, 14], [2, 15], [3, 4], [16, 17], [5, 18], [19, 20], [7, 21], [8, 22], [9, 10], [10, 23], [11, 24], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3], [4, 5, 17], [4, 5], [5, 6], [6, 7, 20], [6, 7], [7, 8], [8, 9], [10, 11], [11, 12]]

def dom0 : List Nat := [33529854, 33521657, 33554403, 33357815, 33292239, 31981535, 31457087, 29359743, 33552639, 25164287, 16774143, 33548286, 33550332, 16390, 33538041, 33521651, 131120, 33423311, 33292191, 1048768, 32505663, 31456895, 29359359, 25162751, 16771071]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 16 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 25) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 25 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 16 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 13249197, 20305234, 0, 0), (0, 13773485, 19780946, 0, 0), (0, 13257389, 20297042, 0, 0), (0, 13249197, 20272466, 0, 0), (0, 13773485, 19748178, 0, 0), (0, 13257389, 20264274, 0, 0), (0, 13265583, 20256080, 0, 0), (0, 13789871, 19731792, 0, 0), (0, 13281963, 20272468, 0, 0), (0, 16387, 33538044, 0, 0), (0, 13281955, 20272476, 0, 0), (0, 13249195, 20305236, 0, 0), (0, 13290155, 20264276, 0, 0), (0, 40963, 33513468, 0, 0), (0, 19297631, 14224032, 0, 0), (0, 19166551, 14387880, 0, 0), (0, 19150165, 14404266, 0, 0), (0, 19158357, 14396074, 0, 0), (0, 13265583, 20251984, 0, 0), (0, 13789871, 19727696, 0, 0), (0, 19162455, 14391976, 0, 0), (0, 14339, 33540092, 0, 0), (0, 19195223, 14359208, 0, 0), (0, 47107, 33507324, 0, 0), (0, 13281955, 20268380, 0, 0), (0, 19277141, 14277290, 0, 0), (0, 2554207, 31000224, 0, 0), (0, 3078495, 30475936, 0, 0), (0, 3602783, 29951648, 0, 0), (0, 4877999, 3473744, 0, 0), (0, 10758485, 22795946, 0, 0), (0, 2553951, 31000480, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3078239, 30476192, 0, 0), (0, 3602527, 29951904, 0, 0), (0, 30042031, 3473488, 0, 0), (0, 10759765, 22794666, 0, 0), (0, 14953045, 18601386, 0, 0), (0, 456799, 33097632, 0, 0), (0, 981087, 32573344, 0, 0), (0, 1505375, 32049056, 0, 0), (0, 30042031, 1376336, 0, 0), (0, 8662613, 24891818, 0, 0), (0, 12855893, 20698538, 0, 0), (0, 456735, 33097696, 0, 0), (0, 31090671, 327696, 0, 0), (0, 12857237, 20697194, 0, 0), (0, 13381525, 20172906, 0, 0), (0, 20344223, 589920, 0, 0), (0, 13905813, 19648618, 0, 0), (0, 14953109, 18601322, 0, 0), (0, 17197087, 7930336, 0, 0), (0, 17197087, 3735648, 0, 0), (0, 17199135, 16322528, 0, 0), (0, 17197087, 16320480, 0, 0), (0, 2553183, 31001248, 0, 0), (0, 13265583, 3474768, 0, 0), (0, 1767407, 27592720, 0, 0), (0, 17215507, 16338924, 0, 0), (0, 16314339, 17240092, 0, 0), (0, 17197087, 16353248, 0, 0), (0, 2516319, 31038112, 0, 0), (0, 1751019, 27609108, 0, 0), (2, 10, 2516319, 60, 61), (2, 10, 16353248, 59, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 17240092, 58, 63), (2, 15, 17215507, 57, 64), (2, 11, 27592720, 56, 65), (2, 10, 3474768, 55, 66), (2, 11, 31001248, 54, 67), (2, 10, 16320480, 53, 68), (2, 11, 16322528, 52, 69), (2, 21, 3735648, 51, 70), (2, 8, 7930336, 50, 71), (2, 18, 14953109, 49, 72), (2, 18, 13905813, 48, 73), (2, 6, 589920, 47, 74), (2, 18, 13381525, 46, 75), (2, 18, 12857237, 45, 76), (2, 18, 327696, 44, 77), (2, 18, 456735, 43, 78), (2, 6, 12855893, 42, 79), (2, 6, 8662613, 41, 80), (2, 6, 1376336, 40, 81), (2, 6, 1505375, 39, 82), (2, 6, 981087, 38, 83), (2, 6, 456799, 37, 84), (2, 21, 14953045, 36, 85), (2, 21, 10759765, 35, 86), (2, 21, 3473488, 34, 87), (2, 21, 3602527, 33, 88), (2, 21, 3078239, 32, 89), (2, 21, 2553951, 31, 90), (2, 8, 10758485, 30, 91), (2, 8, 3473744, 29, 92), (2, 8, 3602783, 28, 93), (2, 8, 3078495, 27, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 2554207, 26, 95), (2, 24, 19277141, 25, 96), (2, 24, 20268380, 24, 97), (2, 15, 47107, 23, 98), (2, 24, 19195223, 22, 99), (2, 1, 14339, 21, 100), (2, 24, 19162455, 20, 101), (2, 24, 19727696, 19, 102), (2, 24, 20251984, 18, 103), (2, 11, 14396074, 17, 104), (2, 11, 14404266, 16, 105), (2, 11, 14387880, 15, 106), (2, 11, 14224032, 14, 107), (2, 15, 40963, 13, 108), (2, 12, 20264276, 12, 109), (2, 12, 20305236, 11, 110), (2, 12, 20272476, 10, 111), (2, 1, 16387, 9, 112), (2, 12, 20272468, 8, 113), (2, 12, 19731792, 7, 114), (2, 12, 20256080, 6, 115), (2, 1, 20264274, 5, 116), (2, 1, 19748178, 4, 117), (2, 1, 20272466, 3, 118), (2, 15, 20297042, 2, 119), (2, 15, 19780946, 1, 120), (2, 15, 20305234, 0, 121)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 25) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 25) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 25
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 25) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 25).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 25).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 25).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 25) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 25, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 25, (∀ w ∈ m x, w < 25 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 63 122 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 63 122 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31016

theorem PEqualNP.Outside.L_lib_31016 : let N : List (List ℕ) := [[13, 14], [2, 15], [3, 4], [16, 17], [5, 18], [19, 20], [7, 21], [8, 22], [9, 10], [10, 23], [11, 24], [0, 12], [0, 1], [1, 2, 14], [1, 2], [2, 3], [4, 5, 17], [4, 5], [5, 6], [6, 7, 20], [6, 7], [7, 8], [8, 9], [10, 11], [11, 12]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31016.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

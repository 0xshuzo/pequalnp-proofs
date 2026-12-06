import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30787

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[12, 13], [0, 3], [6, 16], [0, 11, 20], [5, 14], [2, 15], [17, 18], [8, 9], [9, 10], [10, 19], [1, 3], [0, 4], [4, 5, 13], [4, 5], [2, 5], [2, 6], [6, 7], [7, 8, 18], [7, 8], [1, 10], [0, 4]]

def dom0 : List Nat := [2084862, 2097140, 2031547, 1050625, 2080719, 2064347, 1703871, 2096255, 2095359, 1571327, 2096117, 2095086, 8240, 2088911, 2080731, 2064315, 2031423, 262528, 1834623, 1571837, 1048558]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 21) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 21 ∧ s.testBit y = true}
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
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 177529, 868998, 0, 0), (0, 308601, 737926, 0, 0), (0, 169321, 1927830, 0, 0), (0, 173417, 1923734, 0, 0), (0, 169313, 1927838, 0, 0), (0, 171361, 1925790, 0, 0), (0, 177505, 1919646, 0, 0), (0, 431457, 1665694, 0, 0), (0, 1217889, 879262, 0, 0), (0, 168289, 1928862, 0, 0), (0, 168291, 1928860, 0, 0), (0, 168299, 1928852, 0, 0), (0, 170337, 1926814, 0, 0), (0, 176481, 1920670, 0, 0), (0, 430433, 1666718, 0, 0), (0, 1216865, 880286, 0, 0), (0, 692579, 1404572, 0, 0), (0, 1071129, 1026022, 0, 0), (0, 1079321, 1017830, 0, 0), (0, 177523, 868996, 0, 0), (0, 308595, 737924, 0, 0), (0, 169315, 1927836, 0, 0), (0, 173411, 1923740, 0, 0), (0, 1054745, 1042406, 0, 0), (0, 1062937, 1034214, 0, 0), (0, 177523, 344708, 0, 0), (0, 308595, 213636, 0, 0), (0, 169315, 1403548, 0, 0), (0, 173411, 1399452, 0, 0), (0, 299105, 1798046, 0, 0), (0, 430177, 1666974, 0, 0), (0, 430179, 1666972, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 430187, 1666964, 0, 0), (0, 432225, 1664926, 0, 0), (0, 438369, 1658782, 0, 0), (0, 1478753, 618398, 0, 0), (0, 956003, 1141148, 0, 0), (0, 177011, 344196, 0, 0), (0, 308083, 213124, 0, 0), (0, 168803, 1928348, 0, 0), (0, 693089, 1404062, 0, 0), (0, 172899, 1924252, 0, 0), (0, 36897, 2060254, 0, 0), (0, 36899, 2060252, 0, 0), (0, 36907, 2060244, 0, 0), (0, 38945, 2058206, 0, 0), (0, 45089, 2052062, 0, 0), (0, 1085473, 1011678, 0, 0), (0, 563107, 1534044, 0, 0), (0, 627363, 1469788, 0, 0), (0, 694179, 1402972, 0, 0), (0, 823971, 1273180, 0, 0), (0, 61489, 985028, 0, 0), (0, 61489, 985030, 0, 0), (0, 61489, 459204, 0, 0), (0, 61489, 458820, 0, 0), (0, 61489, 984004, 0, 0), (0, 61489, 458948, 0, 0), (0, 61489, 459716, 0, 0), (0, 61489, 987086, 0, 0), (0, 61489, 2033614, 0, 0), (0, 1187161, 909990, 0, 0), (0, 1318169, 778982, 0, 0), (0, 1071385, 1025766, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1072153, 1024998, 0, 0), (0, 1333273, 763878, 0, 0), (0, 1333337, 763814, 0, 0), (0, 774803, 273772, 0, 0), (0, 778899, 269676, 0, 0), (0, 774803, 1320300, 0, 0), (0, 778899, 1316204, 0, 0), (0, 4115, 2093036, 0, 0), (0, 529043, 1568108, 0, 0), (0, 594579, 1502572, 0, 0), (0, 1202457, 894694, 0, 0), (0, 12337, 2084814, 0, 0), (0, 12339, 2084812, 0, 0), (0, 537267, 1559884, 0, 0), (0, 602803, 1494348, 0, 0), (0, 1473913, 623238, 0, 0), (0, 1219929, 877222, 0, 0), (0, 184673, 1912478, 0, 0), (0, 176497, 870020, 0, 0), (0, 53281, 2043870, 0, 0), (0, 45105, 475204, 0, 0), (0, 1473913, 98436, 0, 0), (0, 45105, 1003470, 0, 0), (0, 1473913, 623236, 0, 0), (0, 45105, 2049998, 0, 0), (0, 1473913, 98948, 0, 0), (0, 20499, 2076652, 0, 0), (0, 1694361, 402790, 0, 0), (0, 1103897, 993254, 0, 0), (0, 610963, 1486188, 0, 0), (2, 14, 1103897, 92, 93), (2, 19, 1694361, 91, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 20499, 90, 95), (2, 9, 98948, 89, 96), (2, 20, 2049998, 88, 97), (2, 19, 623236, 87, 98), (2, 11, 1003470, 86, 99), (2, 7, 98436, 85, 100), (2, 18, 475204, 84, 101), (2, 15, 53281, 83, 102), (2, 10, 870020, 82, 103), (2, 8, 184673, 81, 104), (2, 4, 1219929, 80, 105), (2, 1, 623238, 79, 106), (2, 5, 602803, 78, 107), (2, 5, 537267, 77, 108), (2, 5, 12339, 76, 109), (2, 5, 12337, 75, 110), (2, 14, 1202457, 74, 111), (2, 4, 594579, 73, 112), (2, 4, 529043, 72, 113), (2, 4, 4115, 71, 114), (2, 20, 1316204, 70, 115), (2, 20, 1320300, 69, 116), (2, 11, 269676, 68, 117), (2, 11, 273772, 67, 118), (2, 14, 1333337, 66, 119), (2, 14, 1333273, 65, 120), (2, 14, 1072153, 64, 121), (2, 14, 1071385, 63, 122), (2, 4, 1318169, 62, 123), (2, 4, 1187161, 61, 124), (2, 20, 2033614, 60, 125), (2, 11, 987086, 59, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 459716, 58, 127), (2, 7, 458948, 57, 128), (2, 19, 984004, 56, 129), (2, 18, 458820, 55, 130), (2, 8, 459204, 54, 131), (2, 1, 985030, 53, 132), (2, 10, 985028, 52, 133), (2, 15, 823971, 51, 134), (2, 15, 694179, 50, 135), (2, 15, 627363, 49, 136), (2, 15, 563107, 48, 137), (2, 15, 1085473, 47, 138), (2, 15, 45089, 46, 139), (2, 15, 38945, 45, 140), (2, 15, 36907, 44, 141), (2, 15, 36899, 43, 142), (2, 15, 36897, 42, 143), (2, 7, 1924252, 41, 144), (2, 7, 1404062, 40, 145), (2, 7, 1928348, 39, 146), (2, 7, 213124, 38, 147), (2, 7, 344196, 37, 148), (2, 18, 956003, 36, 149), (2, 18, 1478753, 35, 150), (2, 18, 438369, 34, 151), (2, 18, 432225, 33, 152), (2, 18, 430187, 32, 153), (2, 18, 430179, 31, 154), (2, 18, 430177, 30, 155), (2, 18, 299105, 29, 156), (2, 9, 1399452, 28, 157), (2, 9, 1403548, 27, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 213636, 26, 159), (2, 9, 344708, 25, 160), (2, 4, 1062937, 24, 161), (2, 4, 1054745, 23, 162), (2, 19, 1923740, 22, 163), (2, 19, 1927836, 21, 164), (2, 19, 737924, 20, 165), (2, 19, 868996, 19, 166), (2, 14, 1079321, 18, 167), (2, 14, 1071129, 17, 168), (2, 8, 692579, 16, 169), (2, 8, 1216865, 15, 170), (2, 8, 430433, 14, 171), (2, 8, 176481, 13, 172), (2, 8, 170337, 12, 173), (2, 8, 168299, 11, 174), (2, 8, 168291, 10, 175), (2, 8, 168289, 9, 176), (2, 10, 1217889, 8, 177), (2, 10, 431457, 7, 178), (2, 10, 177505, 6, 179), (2, 10, 171361, 5, 180), (2, 10, 169313, 4, 181), (2, 1, 1923734, 3, 182), (2, 1, 1927830, 2, 183), (2, 1, 737926, 1, 184), (2, 1, 868998, 0, 185)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 21) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 21) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 21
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
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 21) (hI : Inv m d)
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
    (List.range 21).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 21).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 21).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 21) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 21, (∀ w ∈ m x, w < 21 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 95 186 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 95 186 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30787

theorem PEqualNP.Outside.L_lib_30787 : let N : List (List ℕ) := [[12, 13], [0, 3], [6, 16], [0, 11, 20], [5, 14], [2, 15], [17, 18], [8, 9], [9, 10], [10, 19], [1, 3], [0, 4], [4, 5, 13], [4, 5], [2, 5], [2, 6], [6, 7], [7, 8, 18], [7, 8], [1, 10], [0, 4]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30787.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

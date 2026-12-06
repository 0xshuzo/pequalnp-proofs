import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30945

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 4], [3, 11], [5, 14], [2, 3], [0, 16], [1, 7], [2, 8], [1, 9], [2, 10], [1, 2], [3, 12], [5, 13], [3, 5], [5, 15], [0, 5], [0, 17], [0, 1]]

def dom0 : List Nat := [262076, 262121, 260083, 245719, 262115, 196574, 261949, 261755, 261373, 260603, 261113, 255991, 249823, 253911, 212959, 229342, 65534, 131068]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 18, ∃ w < 18, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 18) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 18).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 4 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 18) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 18 ∧ s.testBit y = true}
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 4 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 202790, 59353, 0, 0), (0, 202790, 58329, 0, 0), (0, 202790, 57817, 0, 0), (0, 202790, 57561, 0, 0), (0, 202790, 57433, 0, 0), (0, 202790, 57369, 0, 0), (0, 6183, 57368, 0, 0), (0, 6183, 24600, 0, 0), (0, 6183, 8216, 0, 0), (0, 3, 262140, 0, 0), (0, 66, 262077, 0, 0), (0, 258, 261885, 0, 0), (0, 1026, 261117, 0, 0), (0, 131074, 131069, 0, 0), (0, 196642, 65501, 0, 0), (0, 1794, 260349, 0, 0), (0, 202786, 59357, 0, 0), (0, 208930, 53213, 0, 0), (0, 49547, 212532, 0, 0), (0, 49547, 81460, 0, 0), (0, 49547, 15924, 0, 0), (0, 49547, 15892, 0, 0), (0, 260551, 56, 0, 0), (0, 49547, 7700, 0, 0), (0, 49547, 3604, 0, 0), (0, 6, 262137, 0, 0), (0, 7, 262136, 0, 0), (0, 49547, 1556, 0, 0), (0, 258534, 2072, 0, 0), (0, 386, 261757, 0, 0), (0, 49163, 212980, 0, 0), (0, 49163, 16372, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 49163, 81908, 0, 0), (0, 49163, 16340, 0, 0), (0, 180266, 81877, 0, 0), (0, 114730, 147413, 0, 0), (0, 16327, 245816, 0, 0), (0, 196650, 65493, 0, 0), (0, 49155, 212988, 0, 0), (0, 49155, 81916, 0, 0), (0, 49155, 16348, 0, 0), (0, 180258, 81885, 0, 0), (0, 114722, 147421, 0, 0), (0, 49155, 2004, 0, 0), (0, 180258, 67541, 0, 0), (0, 114722, 133077, 0, 0), (0, 49155, 8148, 0, 0), (0, 180258, 73685, 0, 0), (0, 114722, 139221, 0, 0), (0, 8135, 254008, 0, 0), (0, 49155, 4052, 0, 0), (0, 180258, 69589, 0, 0), (0, 114722, 135125, 0, 0), (0, 4039, 258104, 0, 0), (0, 262086, 57, 0, 0), (0, 49154, 212989, 0, 0), (0, 49218, 212925, 0, 0), (0, 262022, 121, 0, 0), (0, 49410, 212733, 0, 0), (0, 50178, 211965, 0, 0), (0, 114690, 147453, 0, 0), (0, 180226, 81917, 0, 0), (0, 49538, 212605, 0, 0), (0, 50946, 211197, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 63490, 198653, 0, 0), (0, 63494, 198649, 0, 0), (0, 49166, 212977, 0, 0), (0, 32782, 229361, 0, 0), (0, 196654, 65489, 0, 0), (0, 63494, 197625, 0, 0), (0, 49158, 212985, 0, 0), (0, 208934, 53209, 0, 0), (0, 51206, 210937, 0, 0), (0, 206886, 55257, 0, 0), (2, 11, 51206, 72, 73), (2, 10, 53209, 71, 74), (2, 2, 49158, 70, 75), (2, 9, 197625, 69, 76), (2, 4, 65489, 68, 77), (2, 4, 229361, 67, 78), (2, 4, 212977, 66, 79), (2, 10, 198649, 65, 80), (2, 15, 63490, 64, 81), (2, 15, 50946, 63, 82), (2, 15, 49538, 62, 83), (2, 15, 180226, 61, 84), (2, 15, 114690, 60, 85), (2, 15, 50178, 59, 86), (2, 15, 49410, 58, 87), (2, 6, 121, 57, 88), (2, 15, 49218, 56, 89), (2, 15, 49154, 55, 90), (2, 0, 57, 54, 91), (2, 11, 4039, 53, 92), (2, 11, 135125, 52, 93), (2, 11, 69589, 51, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 4052, 50, 95), (2, 12, 8135, 49, 96), (2, 12, 139221, 48, 97), (2, 12, 73685, 47, 98), (2, 12, 8148, 46, 99), (2, 2, 133077, 45, 100), (2, 2, 67541, 44, 101), (2, 2, 2004, 43, 102), (2, 3, 147421, 42, 103), (2, 3, 81885, 41, 104), (2, 3, 16348, 40, 105), (2, 16, 81916, 39, 106), (2, 17, 212988, 38, 107), (2, 1, 196650, 37, 108), (2, 13, 16327, 36, 109), (2, 13, 147413, 35, 110), (2, 13, 81877, 34, 111), (2, 13, 16340, 33, 112), (2, 16, 81908, 32, 113), (2, 5, 16372, 31, 114), (2, 17, 212980, 30, 115), (2, 1, 386, 29, 116), (0, 134, 262009, 0, 0), (0, 261766, 377, 0, 0), (0, 195206, 65913, 0, 0), (0, 64134, 196985, 0, 0), (0, 63622, 198521, 0, 0), (0, 63622, 197497, 0, 0), (0, 49286, 212857, 0, 0), (0, 51334, 210809, 0, 0), (2, 11, 51334, 125, 73), (2, 10, 53209, 71, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 49286, 124, 127), (2, 9, 197497, 123, 128), (2, 15, 63490, 64, 129), (2, 10, 198521, 122, 130), (2, 15, 50946, 63, 131), (2, 8, 196985, 121, 132), (2, 15, 180226, 61, 133), (2, 8, 65913, 120, 134), (2, 15, 114690, 60, 135), (2, 15, 50178, 59, 136), (2, 8, 377, 119, 137), (2, 15, 49410, 58, 138), (2, 15, 49218, 56, 139), (2, 15, 49154, 55, 140), (2, 0, 57, 54, 141), (2, 11, 4039, 53, 142), (2, 11, 135125, 52, 143), (2, 11, 69589, 51, 144), (2, 11, 4052, 50, 145), (2, 2, 133077, 45, 146), (2, 2, 67541, 44, 147), (2, 2, 2004, 43, 148), (2, 12, 8135, 49, 149), (2, 12, 139221, 48, 150), (2, 12, 73685, 47, 151), (2, 12, 8148, 46, 152), (2, 3, 147421, 42, 153), (2, 3, 81885, 41, 154), (2, 3, 16348, 40, 155), (2, 16, 81916, 39, 156), (2, 17, 212988, 38, 157), (2, 1, 196650, 37, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 16327, 36, 159), (2, 13, 147413, 35, 160), (2, 13, 81877, 34, 161), (2, 13, 16340, 33, 162), (2, 16, 81908, 32, 163), (2, 5, 16372, 31, 164), (2, 17, 212980, 30, 165), (0, 386, 261693, 0, 0), (0, 386, 261692, 0, 0), (0, 49167, 212976, 0, 0), (0, 386, 130620, 0, 0), (0, 386, 65084, 0, 0), (0, 386, 65052, 0, 0), (0, 204450, 57693, 0, 0), (0, 386, 32284, 0, 0), (0, 130, 262013, 0, 0), (0, 1154, 260989, 0, 0), (0, 131202, 130941, 0, 0), (0, 196770, 65373, 0, 0), (0, 202914, 59229, 0, 0), (0, 1666, 260477, 0, 0), (0, 203426, 58717, 0, 0), (2, 8, 260477, 180, 181), (2, 7, 202914, 179, 182), (2, 7, 196770, 178, 183), (2, 7, 131202, 177, 184), (2, 7, 1154, 176, 185), (2, 7, 130, 175, 186), (2, 14, 32284, 174, 187), (2, 8, 57693, 173, 188), (2, 15, 65052, 172, 189), (2, 5, 65084, 171, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 130620, 170, 191), (2, 4, 212976, 169, 192), (2, 17, 261692, 168, 193), (2, 0, 261693, 167, 194), (2, 1, 49163, 166, 195), (2, 2, 134, 118, 196), (2, 6, 261757, 117, 197), (2, 3, 2072, 28, 198), (2, 2, 1556, 27, 199), (2, 2, 7, 26, 200), (2, 2, 6, 25, 201), (2, 11, 3604, 24, 202), (2, 12, 7700, 23, 203), (2, 5, 56, 22, 204), (2, 13, 15892, 21, 205), (2, 5, 15924, 20, 206), (2, 16, 81460, 19, 207), (2, 17, 212532, 18, 208), (2, 1, 208930, 17, 209), (2, 1, 202786, 16, 210), (2, 1, 1794, 15, 211), (2, 1, 196642, 14, 212), (2, 1, 131074, 13, 213), (2, 1, 1026, 12, 214), (2, 1, 258, 11, 215), (2, 1, 66, 10, 216), (2, 1, 3, 9, 217), (2, 3, 8216, 8, 218), (2, 14, 24600, 7, 219), (2, 15, 57368, 6, 220), (2, 0, 57369, 5, 221), (2, 6, 57433, 4, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 57561, 3, 223), (2, 8, 57817, 2, 224), (2, 9, 58329, 1, 225), (2, 10, 59353, 0, 226)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 18) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 18) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 18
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 18) (hI : Inv m d)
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
    (List.range 18).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 18).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 18).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 18) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 18, (∀ w ∈ m x, w < 18 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 76 227 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 76 227 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30945

theorem PEqualNP.Outside.L_lib_30945 : let N : List (List ℕ) := [[1, 6], [2, 4], [3, 11], [5, 14], [2, 3], [0, 16], [1, 7], [2, 8], [1, 9], [2, 10], [1, 2], [3, 12], [5, 13], [3, 5], [5, 15], [0, 5], [0, 17], [0, 1]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30945.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

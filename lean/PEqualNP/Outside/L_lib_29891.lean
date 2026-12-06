import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29891

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 10], [3, 11], [12, 13], [5, 6], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13], [4, 5], [0, 6], [0, 1]]

def dom0 : List Nat := [896, 64505, 63475, 53239, 65423, 49055, 32702, 774, 518, 65017, 64499, 63463, 8240, 57295, 49086, 32764]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 16, ∃ w < 16, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 16) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 16).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 5 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 16) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 16 ∧ s.testBit y = true}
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
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 37978, 27557, 0, 0), (0, 42074, 23461, 0, 0), (0, 37978, 25509, 0, 0), (0, 42074, 21413, 0, 0), (0, 36958, 25505, 0, 0), (0, 41054, 21409, 0, 0), (0, 4120, 61415, 0, 0), (0, 12312, 53223, 0, 0), (0, 57247, 8288, 0, 0), (0, 61343, 4192, 0, 0), (0, 40921, 24608, 0, 0), (0, 45017, 20512, 0, 0), (0, 12, 65523, 0, 0), (0, 1032, 64503, 0, 0), (0, 2056, 63479, 0, 0), (0, 1034, 64501, 0, 0), (0, 33866, 31669, 0, 0), (0, 1162, 64373, 0, 0), (0, 1290, 64245, 0, 0), (0, 1546, 63989, 0, 0), (0, 40921, 8224, 0, 0), (0, 65487, 48, 0, 0), (0, 45017, 4128, 0, 0), (0, 8200, 57335, 0, 0), (0, 12296, 53239, 0, 0), (0, 13320, 52215, 0, 0), (0, 14344, 51191, 0, 0), (0, 13322, 52213, 0, 0), (0, 46154, 19381, 0, 0), (0, 13450, 52085, 0, 0), (0, 13578, 51957, 0, 0), (0, 13834, 51701, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 29581, 35954, 0, 0), (0, 28813, 36722, 0, 0), (0, 28941, 36594, 0, 0), (0, 25485, 40050, 0, 0), (0, 36958, 26529, 0, 0), (0, 6236, 59299, 0, 0), (0, 6364, 59171, 0, 0), (0, 6492, 59043, 0, 0), (0, 6748, 58787, 0, 0), (0, 39004, 26531, 0, 0), (0, 39132, 26403, 0, 0), (0, 39260, 26275, 0, 0), (0, 39516, 26019, 0, 0), (0, 29581, 34928, 0, 0), (0, 29581, 34930, 0, 0), (0, 28813, 35698, 0, 0), (0, 28941, 35570, 0, 0), (0, 25485, 39026, 0, 0), (0, 4124, 61411, 0, 0), (0, 6172, 59363, 0, 0), (0, 4252, 61283, 0, 0), (0, 4380, 61155, 0, 0), (0, 4636, 60899, 0, 0), (0, 29581, 2096, 0, 0), (0, 38811, 24672, 0, 0), (0, 5210, 60325, 0, 0), (0, 5210, 58277, 0, 0), (0, 5210, 58273, 0, 0), (0, 7260, 58275, 0, 0), (0, 40028, 25507, 0, 0), (0, 1935, 63600, 0, 0), (0, 7196, 58339, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8095, 57440, 0, 0), (0, 37789, 24674, 0, 0), (0, 37789, 27746, 0, 0), (0, 45080, 20455, 0, 0), (0, 54169, 11366, 0, 0), (0, 36894, 28641, 0, 0), (0, 36894, 26593, 0, 0), (0, 56217, 9318, 0, 0), (0, 53336, 12199, 0, 0), (0, 19337, 46198, 0, 0), (0, 12300, 53235, 0, 0), (0, 31625, 33910, 0, 0), (2, 13, 12300, 74, 75), (2, 3, 19337, 73, 76), (2, 5, 12199, 72, 77), (2, 2, 9318, 71, 78), (2, 9, 26593, 70, 79), (2, 11, 28641, 69, 80), (2, 9, 54169, 68, 81), (2, 15, 45080, 67, 82), (2, 10, 27746, 66, 83), (2, 1, 24674, 65, 84), (2, 4, 8095, 64, 85), (2, 4, 7196, 63, 86), (2, 3, 1935, 62, 87), (2, 15, 40028, 61, 88), (2, 6, 7260, 60, 89), (0, 36954, 28581, 0, 0), (0, 36954, 26533, 0, 0), (0, 907, 64628, 0, 0), (0, 5144, 60391, 0, 0), (0, 7071, 58464, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 7071, 95, 66), (0, 29579, 3188, 0, 0), (0, 47196, 18339, 0, 0), (0, 13195, 52340, 0, 0), (0, 29579, 35956, 0, 0), (0, 36890, 28645, 0, 0), (0, 28746, 36789, 0, 0), (0, 36890, 26593, 0, 0), (2, 9, 26593, 103, 75), (2, 9, 54169, 68, 104), (2, 5, 36789, 102, 105), (2, 5, 12199, 72, 106), (2, 11, 28645, 101, 107), (2, 4, 8095, 64, 108), (2, 15, 35956, 100, 109), (2, 13, 13195, 99, 110), (2, 15, 47196, 98, 111), (2, 6, 3188, 97, 112), (2, 13, 12300, 74, 113), (2, 10, 25696, 96, 114), (2, 4, 5144, 94, 115), (2, 3, 907, 93, 116), (2, 2, 26533, 92, 117), (2, 11, 28581, 91, 118), (2, 1, 58275, 90, 119), (2, 9, 58273, 59, 120), (2, 2, 58277, 58, 121), (2, 11, 60325, 57, 122), (2, 6, 24672, 56, 123), (0, 21405, 44130, 0, 0), (0, 21405, 41056, 0, 0), (0, 14223, 51312, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 21401, 44134, 0, 0), (0, 21405, 41058, 0, 0), (0, 62409, 3126, 0, 0), (0, 28811, 3892, 0, 0), (0, 28939, 3764, 0, 0), (0, 29770, 35765, 0, 0), (0, 20504, 45031, 0, 0), (0, 23582, 41953, 0, 0), (0, 23710, 41825, 0, 0), (0, 63242, 2293, 0, 0), (2, 14, 23710, 136, 137), (2, 14, 23582, 135, 138), (2, 14, 20504, 134, 139), (2, 5, 35765, 133, 140), (2, 5, 3764, 132, 141), (2, 5, 3892, 131, 142), (2, 5, 3126, 130, 143), (2, 3, 1935, 62, 144), (2, 1, 41058, 129, 145), (2, 9, 31625, 75, 146), (2, 9, 21401, 128, 147), (2, 13, 14223, 127, 148), (2, 15, 35956, 100, 149), (2, 15, 41056, 126, 150), (2, 6, 3188, 97, 151), (2, 13, 12300, 74, 152), (2, 10, 44130, 125, 153), (2, 4, 40863, 124, 154), (2, 5, 2096, 55, 155), (2, 4, 4636, 54, 156), (2, 4, 4380, 53, 157), (2, 4, 4252, 52, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 6172, 51, 159), (2, 4, 4124, 50, 160), (2, 1, 39026, 49, 161), (2, 1, 35570, 48, 162), (2, 1, 35698, 47, 163), (2, 1, 34930, 46, 164), (2, 15, 34928, 45, 165), (2, 15, 39516, 44, 166), (2, 15, 39260, 43, 167), (2, 15, 39132, 42, 168), (2, 15, 39004, 41, 169), (2, 6, 6748, 40, 170), (2, 6, 6492, 39, 171), (2, 6, 6364, 38, 172), (2, 6, 6236, 37, 173), (2, 9, 26529, 36, 174), (2, 10, 40050, 35, 175), (2, 10, 36594, 34, 176), (2, 10, 36722, 33, 177), (2, 10, 35954, 32, 178), (2, 13, 13834, 31, 179), (2, 13, 13578, 30, 180), (2, 13, 13450, 29, 181), (2, 13, 46154, 28, 182), (2, 13, 13322, 27, 183), (2, 13, 14344, 26, 184), (2, 13, 13320, 25, 185), (2, 13, 12296, 24, 186), (2, 13, 8200, 23, 187), (2, 5, 4128, 22, 188), (2, 5, 48, 21, 189), (2, 5, 8224, 20, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 1546, 19, 191), (2, 3, 1290, 18, 192), (2, 3, 1162, 17, 193), (2, 3, 33866, 16, 194), (2, 3, 1034, 15, 195), (2, 3, 2056, 14, 196), (2, 3, 1032, 13, 197), (2, 3, 12, 12, 198), (2, 14, 20512, 11, 199), (2, 14, 24608, 10, 200), (2, 6, 4192, 9, 201), (2, 6, 8288, 8, 202), (2, 4, 12312, 7, 203), (2, 4, 4120, 6, 204), (2, 9, 21409, 5, 205), (2, 9, 25505, 4, 206), (2, 2, 21413, 3, 207), (2, 2, 25509, 2, 208), (2, 11, 23461, 1, 209), (2, 11, 27557, 0, 210)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 16) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 16) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 16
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
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 16) (hI : Inv m d)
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
    (List.range 16).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 16).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 16).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 16) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 16, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 16, (∀ w ∈ m x, w < 16 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 80 211 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 80 211 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_29891

theorem PEqualNP.Outside.L_lib_29891 : let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [12, 13], [5, 6], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29891.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

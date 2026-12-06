import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30770

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 9], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [0, 1]]

def dom0 : List Nat := [4194292, 4193785, 3932154, 4194277, 4194251, 4194205, 4194107, 4193917, 4194041, 4192763, 4191230, 4188155, 4182014, 4169723, 4145150, 4095995, 3997694, 4063226, 3407870, 2621437, 1048574, 2097148]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 22, ∃ w < 22, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 22) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 22).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 22) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 22 ∧ s.testBit y = true}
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1539, 522748, 0, 0), (0, 261634, 3932669, 0, 0), (0, 261666, 3932637, 0, 0), (0, 261762, 3932541, 0, 0), (0, 262018, 3932285, 0, 0), (0, 785922, 3408381, 0, 0), (0, 2358786, 1835517, 0, 0), (0, 261858, 3932445, 0, 0), (0, 3931650, 262653, 0, 0), (0, 130562, 4063741, 0, 0), (0, 130594, 4063709, 0, 0), (0, 130690, 4063613, 0, 0), (0, 130946, 4063357, 0, 0), (0, 654850, 3539453, 0, 0), (0, 2227714, 1966589, 0, 0), (0, 130786, 4063517, 0, 0), (0, 3800578, 393725, 0, 0), (0, 65026, 4129277, 0, 0), (0, 65058, 4129245, 0, 0), (0, 65154, 4129149, 0, 0), (0, 65410, 4128893, 0, 0), (0, 589314, 3604989, 0, 0), (0, 2162178, 2032125, 0, 0), (0, 65250, 4129053, 0, 0), (0, 3735042, 459261, 0, 0), (0, 32258, 4162045, 0, 0), (0, 32290, 4162013, 0, 0), (0, 32386, 4161917, 0, 0), (0, 32642, 4161661, 0, 0), (0, 556546, 3637757, 0, 0), (0, 2129410, 2064893, 0, 0), (0, 32482, 4161821, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3702274, 492029, 0, 0), (0, 15874, 4178429, 0, 0), (0, 15906, 4178397, 0, 0), (0, 16002, 4178301, 0, 0), (0, 16258, 4178045, 0, 0), (0, 540162, 3654141, 0, 0), (0, 2113026, 2081277, 0, 0), (0, 16098, 4178205, 0, 0), (0, 3685890, 508413, 0, 0), (0, 7682, 4186621, 0, 0), (0, 7714, 4186589, 0, 0), (0, 7810, 4186493, 0, 0), (0, 8066, 4186237, 0, 0), (0, 531970, 3662333, 0, 0), (0, 2104834, 2089469, 0, 0), (0, 7906, 4186397, 0, 0), (0, 3677698, 516605, 0, 0), (0, 3586, 4190717, 0, 0), (0, 3618, 4190685, 0, 0), (0, 3714, 4190589, 0, 0), (0, 3970, 4190333, 0, 0), (0, 527874, 3666429, 0, 0), (0, 2100738, 2093565, 0, 0), (0, 3810, 4190493, 0, 0), (0, 3673602, 520701, 0, 0), (0, 7, 3932160, 0, 0), (0, 1539, 4192764, 0, 0), (0, 7, 4194296, 0, 0), (0, 7, 4194040, 0, 0), (0, 7, 4193792, 0, 0), (0, 7, 4193912, 0, 0), (0, 7, 4062720, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 7, 4193848, 0, 0), (0, 7, 3997184, 0, 0), (0, 7, 4193816, 0, 0), (0, 7, 3964416, 0, 0), (0, 7, 3948032, 0, 0), (0, 7, 3939840, 0, 0), (0, 7, 3935744, 0, 0), (0, 7, 3933696, 0, 0), (0, 1538, 4192765, 0, 0), (0, 1570, 4192733, 0, 0), (0, 1666, 4192637, 0, 0), (0, 1794, 4192509, 0, 0), (0, 1762, 4192541, 0, 0), (0, 7, 1835008, 0, 0), (0, 1539, 2095612, 0, 0), (0, 3932158, 262145, 0, 0), (0, 261690, 3932613, 0, 0), (0, 3, 4194300, 0, 0), (0, 10, 4194293, 0, 0), (0, 34, 4194269, 0, 0), (0, 130, 4194173, 0, 0), (0, 258, 4194045, 0, 0), (0, 524290, 3670013, 0, 0), (0, 2097154, 2097149, 0, 0), (0, 59, 4194244, 0, 0), (0, 483, 4193820, 0, 0), (0, 4099, 4190204, 0, 0), (0, 28675, 4165628, 0, 0), (0, 114691, 4079612, 0, 0), (0, 196667, 3997636, 0, 0), (0, 3670018, 524285, 0, 0), (0, 6, 4194297, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 14, 4194289, 0, 0), (0, 518, 4193785, 0, 0), (0, 2054, 4192249, 0, 0), (0, 8198, 4186105, 0, 0), (0, 32774, 4161529, 0, 0), (0, 131078, 4063225, 0, 0), (0, 3800574, 393217, 0, 0), (0, 524294, 3670009, 0, 0), (0, 2097158, 2097145, 0, 0), (0, 3590, 4190713, 0, 0), (0, 3396094, 263681, 0, 0), (0, 14342, 4179961, 0, 0), (0, 1265662, 2363393, 0, 0), (0, 3359230, 269825, 0, 0), (0, 7690, 4186613, 0, 0), (0, 57350, 4136953, 0, 0), (0, 1118206, 2519041, 0, 0), (0, 32266, 4162037, 0, 0), (0, 15882, 4178421, 0, 0), (0, 229382, 3964921, 0, 0), (0, 1052662, 2617345, 0, 0), (0, 261642, 3932661, 0, 0), (0, 130570, 4063733, 0, 0), (0, 65034, 4129269, 0, 0), (0, 1576454, 2617849, 0, 0), (0, 502, 4193801, 0, 0), (0, 261682, 3932621, 0, 0), (0, 22, 4194281, 0, 0), (0, 486, 4193817, 0, 0), (0, 262098, 3932205, 0, 0), (0, 70, 4194233, 0, 0), (0, 261650, 3932653, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 38, 4194265, 0, 0), (0, 261778, 3932525, 0, 0), (0, 261906, 3932397, 0, 0), (0, 261842, 3932461, 0, 0), (0, 390, 4193913, 0, 0), (0, 261970, 3932333, 0, 0), (2, 6, 4193913, 132, 133), (2, 5, 3932461, 131, 134), (2, 4, 261906, 130, 135), (2, 4, 261778, 129, 136), (2, 2, 38, 128, 137), (2, 4, 261650, 127, 138), (2, 2, 70, 126, 139), (2, 5, 3932205, 125, 140), (2, 4, 4193817, 124, 141), (2, 2, 22, 123, 142), (2, 3, 3932621, 122, 143), (2, 3, 4193801, 121, 144), (2, 2, 1576454, 120, 145), (2, 15, 65034, 119, 146), (2, 16, 130570, 118, 147), (2, 17, 261642, 117, 148), (2, 0, 2617345, 116, 149), (2, 2, 229382, 115, 150), (2, 13, 15882, 114, 151), (2, 14, 32266, 113, 152), (2, 0, 2519041, 112, 153), (2, 2, 57350, 111, 154), (2, 12, 7690, 110, 155), (2, 0, 269825, 109, 156), (2, 0, 2363393, 108, 157), (2, 2, 14342, 107, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 263681, 106, 159), (2, 2, 3590, 105, 160), (2, 2, 2097158, 104, 161), (2, 2, 524294, 103, 162), (2, 0, 393217, 102, 163), (2, 2, 131078, 101, 164), (2, 2, 32774, 100, 165), (2, 2, 8198, 99, 166), (2, 2, 2054, 98, 167), (2, 2, 518, 97, 168), (2, 2, 14, 96, 169), (2, 2, 6, 95, 170), (2, 1, 3670018, 94, 171), (2, 1, 196667, 93, 172), (2, 1, 114691, 92, 173), (2, 1, 28675, 91, 174), (2, 1, 4099, 90, 175), (2, 1, 483, 89, 176), (2, 1, 59, 88, 177), (2, 1, 2097154, 87, 178), (2, 1, 524290, 86, 179), (2, 1, 258, 85, 180), (2, 1, 130, 84, 181), (2, 1, 34, 83, 182), (2, 1, 10, 82, 183), (2, 1, 3, 81, 184), (2, 0, 3932613, 80, 185), (2, 0, 262145, 79, 186), (2, 20, 2095612, 78, 187), (2, 20, 1835008, 77, 188), (2, 10, 1762, 76, 189), (2, 10, 1794, 75, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 1666, 74, 191), (2, 10, 1570, 73, 192), (2, 10, 1538, 72, 193), (2, 10, 3933696, 71, 194), (2, 11, 3935744, 70, 195), (2, 12, 3939840, 69, 196), (2, 13, 3948032, 68, 197), (2, 14, 3964416, 67, 198), (2, 4, 4193816, 66, 199), (2, 15, 3997184, 65, 200), (2, 5, 4193848, 64, 201), (2, 16, 4062720, 63, 202), (2, 6, 4193912, 62, 203), (2, 17, 4193792, 61, 204), (2, 7, 4194040, 60, 205), (2, 8, 4194296, 59, 206), (2, 21, 4192764, 58, 207), (2, 21, 3932160, 57, 208), (2, 11, 3673602, 56, 209), (2, 11, 3810, 55, 210), (2, 11, 2100738, 54, 211), (2, 11, 527874, 53, 212), (2, 11, 3970, 52, 213), (2, 11, 3714, 51, 214), (2, 11, 3618, 50, 215), (2, 11, 3586, 49, 216), (2, 12, 3677698, 48, 217), (2, 12, 7906, 47, 218), (2, 12, 2104834, 46, 219), (2, 12, 531970, 45, 220), (2, 12, 8066, 44, 221), (2, 12, 7810, 43, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 7714, 42, 223), (2, 12, 7682, 41, 224), (2, 13, 3685890, 40, 225), (2, 13, 16098, 39, 226), (2, 13, 2113026, 38, 227), (2, 13, 540162, 37, 228), (2, 13, 16258, 36, 229), (2, 13, 16002, 35, 230), (2, 13, 15906, 34, 231), (2, 13, 15874, 33, 232), (2, 14, 3702274, 32, 233), (2, 14, 32482, 31, 234), (2, 14, 2129410, 30, 235), (2, 14, 556546, 29, 236), (2, 14, 32642, 28, 237), (2, 14, 32386, 27, 238), (2, 14, 32290, 26, 239), (2, 14, 32258, 25, 240), (2, 15, 3735042, 24, 241), (2, 15, 65250, 23, 242), (2, 15, 2162178, 22, 243), (2, 15, 589314, 21, 244), (2, 15, 65410, 20, 245), (2, 15, 65154, 19, 246), (2, 15, 65058, 18, 247), (2, 15, 65026, 17, 248), (2, 16, 3800578, 16, 249), (2, 16, 130786, 15, 250), (2, 16, 2227714, 14, 251), (2, 16, 654850, 13, 252), (2, 16, 130946, 12, 253), (2, 16, 130690, 11, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 130594, 10, 255), (2, 16, 130562, 9, 256), (2, 17, 3931650, 8, 257), (2, 17, 261858, 7, 258), (2, 17, 2358786, 6, 259), (2, 17, 785922, 5, 260), (2, 17, 262018, 4, 261), (2, 17, 261762, 3, 262), (2, 17, 261666, 2, 263), (2, 17, 261634, 1, 264), (2, 18, 522748, 0, 265)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 22) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 22) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 22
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
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 22) (hI : Inv m d)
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
    (List.range 22).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 22).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 22).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 22) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 22, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 22, (∀ w ∈ m x, w < 22 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 135 266 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 135 266 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30770

theorem PEqualNP.Outside.L_lib_30770 : let N : List (List ℕ) := [[1, 3], [2, 9], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30770.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

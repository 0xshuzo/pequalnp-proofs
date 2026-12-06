import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30910

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [9, 17], [10, 18], [11, 12], [0, 12], [0, 1], [2, 3], [4, 5], [7, 16], [7, 8], [9, 10], [10, 11]]

def dom0 : List Nat := [524280, 516089, 524259, 507879, 524175, 524063, 491327, 523391, 392447, 260607, 517119, 518142, 520188, 516083, 507855, 425855, 458367, 391679, 259071]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 19, ∃ w < 19, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 19) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 19).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 16 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 19) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 19 ∧ s.testBit y = true}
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 16 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 264917, 259370, 0, 0), (0, 264757, 259530, 0, 0), (0, 264757, 243146, 0, 0), (0, 264765, 243138, 0, 0), (0, 281101, 243186, 0, 0), (0, 264877, 259410, 0, 0), (0, 264767, 234944, 0, 0), (0, 281103, 234992, 0, 0), (0, 264879, 251216, 0, 0), (0, 272899, 251388, 0, 0), (0, 264767, 230848, 0, 0), (0, 281103, 230896, 0, 0), (0, 264879, 247120, 0, 0), (0, 272899, 247292, 0, 0), (0, 32855, 491432, 0, 0), (0, 34901, 489386, 0, 0), (0, 297557, 226730, 0, 0), (0, 264767, 229824, 0, 0), (0, 281103, 229872, 0, 0), (0, 264879, 246096, 0, 0), (0, 272899, 246268, 0, 0), (0, 87, 524200, 0, 0), (0, 2133, 522154, 0, 0), (0, 264789, 259498, 0, 0), (0, 264767, 98752, 0, 0), (0, 281103, 98800, 0, 0), (0, 264879, 115024, 0, 0), (0, 272899, 115196, 0, 0), (0, 193919, 330368, 0, 0), (0, 23, 524264, 0, 0), (0, 2069, 522218, 0, 0), (0, 264853, 259434, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 297621, 226666, 0, 0), (0, 264767, 98496, 0, 0), (0, 281103, 98544, 0, 0), (0, 272899, 114940, 0, 0), (0, 408831, 99072, 0, 0), (0, 193919, 66176, 0, 0), (0, 408767, 99136, 0, 0), (0, 425135, 99152, 0, 0), (0, 425131, 99156, 0, 0), (0, 193919, 328320, 0, 0), (0, 264767, 98368, 0, 0), (0, 281103, 98416, 0, 0), (0, 264879, 114768, 0, 0), (0, 272899, 114812, 0, 0), (0, 2049, 522238, 0, 0), (0, 4097, 520190, 0, 0), (0, 281257, 243030, 0, 0), (0, 264929, 259358, 0, 0), (0, 272897, 251390, 0, 0), (0, 297601, 226686, 0, 0), (0, 3, 524284, 0, 0), (0, 264765, 234946, 0, 0), (0, 281101, 234994, 0, 0), (0, 281259, 243028, 0, 0), (0, 24639, 499648, 0, 0), (0, 24591, 499696, 0, 0), (0, 8195, 516092, 0, 0), (0, 15, 524272, 0, 0), (0, 264749, 251346, 0, 0), (0, 264747, 255444, 0, 0), (0, 264747, 254420, 0, 0), (0, 191, 524096, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8447, 515840, 0, 0), (0, 32895, 491392, 0, 0), (0, 41087, 483200, 0, 0), (0, 49279, 475008, 0, 0), (0, 264747, 123348, 0, 0), (0, 169311, 82592, 0, 0), (0, 169303, 90792, 0, 0), (0, 169301, 90794, 0, 0), (0, 31, 524256, 0, 0), (0, 8223, 516064, 0, 0), (0, 16415, 507872, 0, 0), (0, 95, 524192, 0, 0), (0, 127, 524160, 0, 0), (0, 8319, 515968, 0, 0), (0, 16511, 507776, 0, 0), (0, 264747, 122964, 0, 0), (0, 169343, 354944, 0, 0), (0, 169311, 354976, 0, 0), (0, 169335, 354952, 0, 0), (0, 169341, 354946, 0, 0), (0, 29355, 494932, 0, 0), (0, 28843, 495444, 0, 0), (0, 169311, 344736, 0, 0), (0, 169303, 352936, 0, 0), (0, 291499, 232788, 0, 0), (0, 31915, 492372, 0, 0), (0, 31787, 492500, 0, 0), (0, 15363, 508924, 0, 0), (0, 31755, 492532, 0, 0), (0, 7171, 517116, 0, 0), (0, 15371, 508916, 0, 0), (0, 399615, 100096, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3073, 521214, 0, 0), (0, 28331, 491860, 0, 0), (0, 5, 524282, 0, 0), (0, 7, 524280, 0, 0), (0, 8199, 516088, 0, 0), (0, 2053, 522234, 0, 0), (0, 264741, 259546, 0, 0), (0, 264933, 259354, 0, 0), (0, 281093, 243194, 0, 0), (0, 281145, 243142, 0, 0), (0, 297605, 226682, 0, 0), (0, 264405, 259882, 0, 0), (0, 131327, 392960, 0, 0), (0, 133373, 390914, 0, 0), (0, 298837, 225450, 0, 0), (0, 265985, 258302, 0, 0), (0, 135423, 386816, 0, 0), (0, 132351, 391936, 0, 0), (2, 10, 386816, 112, 113), (2, 0, 265985, 111, 114), (2, 15, 298837, 110, 115), (2, 17, 133373, 109, 116), (2, 17, 131327, 108, 117), (2, 7, 264405, 107, 118), (0, 263231, 236480, 0, 0), (0, 263231, 230336, 0, 0), (0, 2815, 496896, 0, 0), (2, 9, 230336, 121, 122), (2, 12, 236480, 120, 123), (2, 5, 227114, 119, 124), (2, 2, 297605, 106, 125), (2, 0, 281145, 105, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 281093, 104, 127), (2, 2, 264933, 103, 128), (2, 2, 264741, 102, 129), (2, 2, 2053, 101, 130), (2, 2, 8199, 100, 131), (2, 2, 7, 99, 132), (2, 2, 5, 98, 133), (2, 17, 491860, 97, 134), (2, 0, 3073, 96, 135), (2, 10, 100096, 95, 136), (2, 3, 15371, 94, 137), (2, 1, 7171, 93, 138), (2, 14, 31755, 92, 139), (2, 13, 15363, 91, 140), (2, 5, 31787, 90, 141), (2, 7, 31915, 89, 142), (2, 18, 291499, 88, 143), (2, 18, 352936, 87, 144), (2, 18, 344736, 86, 145), (2, 7, 28843, 85, 146), (2, 9, 29355, 84, 147), (2, 11, 354946, 83, 148), (2, 11, 354952, 82, 149), (2, 11, 354976, 81, 150), (2, 11, 354944, 80, 151), (2, 16, 122964, 79, 152), (2, 6, 16511, 78, 153), (2, 6, 8319, 77, 154), (2, 6, 127, 76, 155), (2, 6, 95, 75, 156), (2, 4, 16415, 74, 157), (2, 4, 8223, 73, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 31, 72, 159), (2, 9, 90794, 71, 160), (2, 9, 90792, 70, 161), (2, 9, 82592, 69, 162), (2, 8, 123348, 68, 163), (2, 15, 49279, 67, 164), (2, 15, 41087, 66, 165), (2, 15, 32895, 65, 166), (2, 7, 8447, 64, 167), (2, 7, 191, 63, 168), (2, 17, 254420, 62, 169), (2, 10, 255444, 61, 170), (2, 1, 251346, 60, 171), (2, 3, 15, 59, 172), (2, 13, 8195, 58, 173), (2, 14, 24591, 57, 174), (2, 5, 24639, 56, 175), (2, 12, 243028, 55, 176), (2, 1, 234994, 54, 177), (2, 1, 234946, 53, 178), (2, 1, 3, 52, 179), (2, 0, 297601, 51, 180), (2, 0, 272897, 50, 181), (2, 0, 264929, 49, 182), (2, 0, 281257, 48, 183), (2, 0, 4097, 47, 184), (2, 0, 2049, 46, 185), (2, 16, 114812, 45, 186), (2, 16, 114768, 44, 187), (2, 16, 98416, 43, 188), (2, 16, 98368, 42, 189), (2, 18, 328320, 41, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 99156, 40, 191), (2, 9, 99152, 39, 192), (2, 9, 99136, 38, 193), (2, 9, 66176, 37, 194), (2, 9, 99072, 36, 195), (2, 7, 114940, 35, 196), (2, 7, 98544, 34, 197), (2, 7, 98496, 33, 198), (2, 4, 297621, 32, 199), (2, 4, 264853, 31, 200), (2, 4, 2069, 30, 201), (2, 4, 23, 29, 202), (2, 11, 330368, 28, 203), (2, 8, 115196, 27, 204), (2, 8, 115024, 26, 205), (2, 8, 98800, 25, 206), (2, 8, 98752, 24, 207), (2, 6, 264789, 23, 208), (2, 6, 2133, 22, 209), (2, 6, 87, 21, 210), (2, 17, 246268, 20, 211), (2, 17, 246096, 19, 212), (2, 17, 229872, 18, 213), (2, 17, 229824, 17, 214), (2, 15, 297557, 16, 215), (2, 15, 34901, 15, 216), (2, 15, 32855, 14, 217), (2, 10, 247292, 13, 218), (2, 10, 247120, 12, 219), (2, 10, 230896, 11, 220), (2, 10, 230848, 10, 221), (2, 12, 251388, 9, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 251216, 8, 223), (2, 12, 234992, 7, 224), (2, 12, 234944, 6, 225), (2, 13, 259410, 5, 226), (2, 13, 243186, 4, 227), (2, 13, 243138, 3, 228), (2, 3, 243146, 2, 229), (2, 14, 259530, 1, 230), (2, 5, 259370, 0, 231)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 19) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 19) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 19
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
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 19) (hI : Inv m d)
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
    (List.range 19).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 19).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 19).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 19) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 19, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 19, (∀ w ∈ m x, w < 19 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 116 232 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 116 232 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30910

theorem PEqualNP.Outside.L_lib_30910 : let N : List (List ℕ) := [[1, 2], [2, 13], [3, 4], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [9, 17], [10, 18], [11, 12], [0, 12], [0, 1], [2, 3], [4, 5], [7, 16], [7, 8], [9, 10], [10, 11]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30910.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

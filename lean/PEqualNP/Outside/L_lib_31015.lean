import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31015

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 10], [3, 11], [4, 15], [5, 16], [6, 17], [7, 18], [8, 20], [0, 22], [1, 2], [2, 3], [3, 12], [4, 13, 24], [3, 14], [3, 4], [4, 5], [5, 6], [6, 7], [7, 19], [7, 8], [8, 21], [0, 8], [0, 23], [0, 1], [3, 14]]

def dom0 : List Nat := [33553916, 33553401, 33552371, 33521639, 33488847, 33423263, 33292095, 32505471, 29359870, 33553913, 33553395, 33548279, 16785424, 33529847, 33538023, 33521615, 33488799, 33423167, 32767871, 33029759, 30408447, 31457022, 20971518, 25165820, 16760823]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 21 ∧ q 0 = 24 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 21 && b.testBit 24 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 21 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 24 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3310253, 30244178, 0, 0), (0, 3310253, 30243154, 0, 0), (0, 3309743, 30243152, 0, 0), (0, 3310763, 30243668, 0, 0), (0, 3311267, 30243164, 0, 0), (0, 3310251, 30244180, 0, 0), (0, 3309743, 21854544, 0, 0), (0, 3310763, 21855060, 0, 0), (0, 3311267, 21854556, 0, 0), (0, 3310251, 21855572, 0, 0), (0, 2261423, 17659984, 0, 0), (0, 2262443, 17660500, 0, 0), (0, 3311267, 17659996, 0, 0), (0, 3310251, 17661012, 0, 0), (0, 2955861, 30598570, 0, 0), (0, 4004437, 29549994, 0, 0), (0, 15892896, 17661535, 0, 0), (0, 7505322, 26049109, 0, 0), (0, 2955607, 18015400, 0, 0), (0, 2956117, 30598314, 0, 0), (0, 14680320, 18874111, 0, 0), (0, 2098179, 31456252, 0, 0), (0, 2098691, 31455740, 0, 0), (0, 6291712, 27262719, 0, 0), (0, 2097155, 31457276, 0, 0), (0, 2097667, 31456764, 0, 0), (0, 2955607, 16966824, 0, 0), (0, 2956117, 29549738, 0, 0), (0, 2261423, 17135696, 0, 0), (0, 2431575, 31122856, 0, 0), (0, 2432599, 31121832, 0, 0), (0, 3310755, 17136220, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3480149, 30074282, 0, 0), (0, 10820181, 22734250, 0, 0), (0, 2261423, 16873552, 0, 0), (0, 2169431, 31385000, 0, 0), (0, 2170455, 31383976, 0, 0), (0, 3310755, 16874076, 0, 0), (0, 3218005, 30336426, 0, 0), (0, 10558037, 22996394, 0, 0), (0, 2112007, 31442424, 0, 0), (0, 2113031, 31441400, 0, 0), (0, 3160965, 30393466, 0, 0), (0, 10500613, 23053818, 0, 0), (0, 3291813, 30262618, 0, 0), (0, 3324581, 30229850, 0, 0), (0, 3422853, 30131578, 0, 0), (0, 3684997, 29869434, 0, 0), (0, 2955991, 16966696, 0, 0), (0, 2955989, 30598442, 0, 0), (0, 2169813, 30336042, 0, 0), (0, 14845226, 18709205, 0, 0), (0, 16516546, 17037885, 0, 0), (0, 16515520, 17038911, 0, 0), (0, 8126912, 25427519, 0, 0), (0, 3145731, 30408700, 0, 0), (0, 3146115, 30408316, 0, 0), (0, 2955991, 16835624, 0, 0), (0, 2955989, 30467370, 0, 0), (0, 3218133, 30205226, 0, 0), (0, 14714154, 18840277, 0, 0), (0, 2130415, 16873488, 0, 0), (0, 2169367, 31385064, 0, 0), (0, 3218327, 30336104, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2170391, 31384040, 0, 0), (0, 3480215, 30074216, 0, 0), (0, 3742359, 29812072, 0, 0), (0, 6980963, 16874012, 0, 0), (0, 2300437, 31253994, 0, 0), (0, 10557973, 22996458, 0, 0), (0, 4078565, 29475866, 0, 0), (0, 2097679, 31456752, 0, 0), (0, 3146639, 30407792, 0, 0), (0, 2098703, 31455728, 0, 0), (0, 2099727, 31454704, 0, 0), (0, 2105871, 31448560, 0, 0), (0, 2112015, 31442416, 0, 0), (0, 3408527, 30145904, 0, 0), (0, 3670671, 29883760, 0, 0), (0, 2956023, 16802824, 0, 0), (0, 10486285, 23068146, 0, 0), (0, 2956021, 30434570, 0, 0), (0, 3218101, 30303562, 0, 0), (0, 3283637, 30238026, 0, 0), (0, 2097647, 16906256, 0, 0), (0, 2098157, 29490194, 0, 0), (0, 2097647, 29489168, 0, 0), (0, 2098157, 29489170, 0, 0), (0, 2228651, 17694292, 0, 0), (0, 6363159, 26141800, 0, 0), (0, 2228715, 21888532, 0, 0), (0, 2228651, 17170004, 0, 0), (0, 6363159, 25617512, 0, 0), (0, 2228651, 16907860, 0, 0), (0, 6363159, 25355368, 0, 0), (0, 6363159, 27190504, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 15336770, 18217661, 0, 0), (0, 15335744, 18218687, 0, 0), (0, 3277187, 30277244, 0, 0), (0, 6947136, 26607295, 0, 0), (0, 6363159, 26141928, 0, 0), (0, 6816107, 16842260, 0, 0), (0, 2103831, 31450600, 0, 0), (0, 3152791, 30401640, 0, 0), (0, 3283863, 30270568, 0, 0), (0, 3357605, 30196826, 0, 0), (0, 3414679, 30139752, 0, 0), (0, 3676823, 29877608, 0, 0), (0, 6817123, 16841244, 0, 0), (0, 10492437, 23061994, 0, 0), (0, 6822231, 25420840, 0, 0), (0, 6822231, 26731688, 0, 0), (0, 6822231, 25289768, 0, 0), (0, 6822231, 25683112, 0, 0), (0, 6816107, 16809476, 0, 0), (0, 2128391, 31426040, 0, 0), (0, 3177351, 30377080, 0, 0), (0, 3308423, 30246008, 0, 0), (0, 3439239, 30115192, 0, 0), (0, 3701383, 29853048, 0, 0), (0, 10516997, 23037434, 0, 0), (0, 3308517, 30245914, 0, 0), (0, 3341285, 30213146, 0, 0), (0, 3373989, 30180442, 0, 0), (0, 2163167, 30342176, 0, 0), (0, 6322183, 25396280, 0, 0), (0, 2164187, 30341668, 0, 0), (0, 2228267, 18742996, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2228267, 17694420, 0, 0), (0, 2162911, 31259936, 0, 0), (0, 6322183, 25265208, 0, 0), (0, 2163931, 31259428, 0, 0), (0, 2130447, 31423984, 0, 0), (0, 2130575, 31423856, 0, 0), (0, 3179407, 30375024, 0, 0), (0, 2131471, 31422960, 0, 0), (0, 2132495, 31421936, 0, 0), (0, 2138639, 31415792, 0, 0), (0, 2261519, 31292912, 0, 0), (0, 2144783, 31409648, 0, 0), (0, 2103989, 31450442, 0, 0), (2, 15, 2144783, 139, 140), (2, 15, 2261519, 138, 141), (2, 15, 2138639, 137, 142), (2, 15, 2132495, 136, 143), (2, 15, 2131471, 135, 144), (2, 15, 3179407, 134, 145), (2, 15, 2130575, 133, 146), (2, 15, 2130447, 132, 147), (2, 5, 31259428, 131, 148), (2, 5, 25265208, 130, 149), (2, 5, 31259936, 129, 150), (2, 7, 17694420, 128, 151), (2, 20, 18742996, 127, 152), (2, 17, 30341668, 126, 153), (2, 17, 25396280, 125, 154), (2, 17, 30342176, 124, 155), (2, 14, 3373989, 123, 156), (2, 14, 3341285, 122, 157), (2, 14, 3308517, 121, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 10516997, 120, 159), (2, 14, 3701383, 119, 160), (2, 14, 3439239, 118, 161), (2, 14, 3308423, 117, 162), (2, 14, 3177351, 116, 163), (2, 14, 2128391, 115, 164), (2, 14, 16809476, 114, 165), (2, 7, 25683112, 113, 166), (2, 5, 25289768, 112, 167), (2, 20, 26731688, 111, 168), (2, 17, 25420840, 110, 169), (2, 4, 10492437, 109, 170), (2, 4, 16841244, 108, 171), (2, 4, 3676823, 107, 172), (2, 4, 3414679, 106, 173), (2, 13, 3357605, 105, 174), (2, 4, 3283863, 104, 175), (2, 4, 3152791, 103, 176), (2, 4, 2103831, 102, 177), (2, 4, 16842260, 101, 178), (2, 7, 26141928, 100, 179), (2, 22, 6947136, 99, 180), (2, 1, 3277187, 98, 181), (2, 23, 15335744, 97, 182), (2, 10, 15336770, 96, 183), (2, 20, 27190504, 95, 184), (2, 6, 25355368, 94, 185), (2, 6, 16907860, 93, 186), (2, 18, 25617512, 92, 187), (2, 18, 17170004, 91, 188), (2, 22, 21888532, 90, 189), (2, 19, 26141800, 89, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 17694292, 88, 191), (2, 1, 29489170, 87, 192), (2, 23, 29489168, 86, 193), (2, 10, 29490194, 85, 194), (2, 16, 16906256, 84, 195), (2, 3, 30238026, 83, 196), (2, 3, 30303562, 82, 197), (2, 3, 30434570, 81, 198), (2, 3, 10486285, 80, 199), (2, 3, 16802824, 79, 200), (2, 3, 3670671, 78, 201), (2, 3, 3408527, 77, 202), (2, 3, 2112015, 76, 203), (2, 3, 2105871, 75, 204), (2, 3, 2099727, 74, 205), (2, 3, 2098703, 73, 206), (2, 3, 3146639, 72, 207), (2, 3, 2097679, 71, 208), (2, 13, 4078565, 70, 209), (2, 16, 10557973, 69, 210), (2, 16, 2300437, 68, 211), (2, 16, 16874012, 67, 212), (2, 16, 3742359, 66, 213), (2, 16, 3480215, 65, 214), (2, 16, 2170391, 64, 215), (2, 16, 3218327, 63, 216), (2, 16, 2169367, 62, 217), (2, 16, 16873488, 61, 218), (2, 5, 14714154, 60, 219), (2, 5, 30205226, 59, 220), (2, 5, 30467370, 58, 221), (2, 5, 16835624, 57, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 3146115, 56, 223), (2, 1, 3145731, 55, 224), (2, 22, 8126912, 54, 225), (2, 23, 16515520, 53, 226), (2, 10, 16516546, 52, 227), (2, 17, 14845226, 51, 228), (2, 17, 30336042, 50, 229), (2, 17, 30598442, 49, 230), (2, 17, 16966696, 48, 231), (2, 13, 3684997, 47, 232), (2, 13, 3422853, 46, 233), (2, 13, 3324581, 45, 234), (2, 13, 3291813, 44, 235), (2, 13, 10500613, 43, 236), (2, 13, 3160965, 42, 237), (2, 13, 2113031, 41, 238), (2, 13, 2112007, 40, 239), (2, 6, 10558037, 39, 240), (2, 6, 3218005, 38, 241), (2, 6, 16874076, 37, 242), (2, 6, 2170455, 36, 243), (2, 6, 2169431, 35, 244), (2, 6, 16873552, 34, 245), (2, 18, 10820181, 33, 246), (2, 18, 3480149, 32, 247), (2, 18, 17136220, 31, 248), (2, 18, 2432599, 30, 249), (2, 18, 2431575, 29, 250), (2, 18, 17135696, 28, 251), (2, 7, 29549738, 27, 252), (2, 7, 16966824, 26, 253), (2, 1, 2097667, 25, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 2097155, 24, 255), (2, 22, 6291712, 23, 256), (2, 10, 2098691, 22, 257), (2, 10, 2098179, 21, 258), (2, 23, 14680320, 20, 259), (2, 20, 30598314, 19, 260), (2, 20, 18015400, 18, 261), (2, 19, 26049109, 17, 262), (2, 19, 17661535, 16, 263), (2, 19, 4004437, 15, 264), (2, 19, 2955861, 14, 265), (2, 19, 17661012, 13, 266), (2, 19, 17659996, 12, 267), (2, 19, 17660500, 11, 268), (2, 19, 17659984, 10, 269), (2, 22, 21855572, 9, 270), (2, 22, 21854556, 8, 271), (2, 22, 21855060, 7, 272), (2, 22, 21854544, 6, 273), (2, 23, 30244180, 5, 274), (2, 23, 30243164, 4, 275), (2, 23, 30243668, 3, 276), (2, 23, 30243152, 2, 277), (2, 1, 30243154, 1, 278), (2, 10, 30244178, 0, 279)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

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
private theorem cert_dom : checkD 142 280 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 142 280 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31015

theorem PEqualNP.Outside.L_lib_31015 : let N : List (List ℕ) := [[1, 9], [2, 10], [3, 11], [4, 15], [5, 16], [6, 17], [7, 18], [8, 20], [0, 22], [1, 2], [2, 3], [3, 12], [4, 13, 24], [3, 14], [3, 4], [4, 5], [5, 6], [6, 7], [7, 19], [7, 8], [8, 21], [0, 8], [0, 23], [0, 1], [3, 14]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 21 ∧ q 0 = 24 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31015.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

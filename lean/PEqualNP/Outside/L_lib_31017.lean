import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31017

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 8], [3, 12], [4, 16], [0, 18], [1, 6], [2, 7], [1, 2], [2, 9, 24], [3, 10], [2, 11], [2, 3], [3, 13], [4, 14], [3, 15], [3, 4], [4, 17], [0, 4], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [0, 1], [3, 10]]

def dom0 : List Nat := [33554396, 33554169, 33550323, 33488871, 33292270, 33554333, 33554235, 33554297, 16777732, 33552887, 33551355, 33552371, 33542135, 33529839, 33505271, 33521639, 33357807, 33423342, 32767998, 31981565, 30408702, 27262973, 20971518, 25165820, 16776183]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 25, ∃ w < 25, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 25) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 25).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 798742, 32755689, 0, 0), (0, 798742, 32755561, 0, 0), (0, 798742, 32755497, 0, 0), (0, 798742, 32755465, 0, 0), (0, 12311, 17026824, 0, 0), (0, 1847477, 31706890, 0, 0), (0, 12405, 33542026, 0, 0), (0, 1847509, 31706922, 0, 0), (0, 16527380, 17027051, 0, 0), (0, 16527444, 17026987, 0, 0), (0, 16527572, 17026859, 0, 0), (0, 16560148, 16994283, 0, 0), (0, 16527604, 17026827, 0, 0), (0, 16576532, 16977899, 0, 0), (0, 12311, 16895752, 0, 0), (0, 1847477, 31575818, 0, 0), (0, 12405, 33410954, 0, 0), (0, 1847509, 31575850, 0, 0), (0, 8138772, 25415659, 0, 0), (0, 8138836, 25415595, 0, 0), (0, 8138964, 25415467, 0, 0), (0, 8171540, 25382891, 0, 0), (0, 8138996, 25415435, 0, 0), (0, 8187924, 25366507, 0, 0), (0, 3944468, 29609963, 0, 0), (0, 3944532, 29609899, 0, 0), (0, 3944660, 29609771, 0, 0), (0, 3977236, 29577195, 0, 0), (0, 3944692, 29609739, 0, 0), (0, 3993620, 29560811, 0, 0), (0, 1847316, 31707115, 0, 0), (0, 1847380, 31707051, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1847508, 31706923, 0, 0), (0, 1880084, 31674347, 0, 0), (0, 1847540, 31706891, 0, 0), (0, 1896468, 31657963, 0, 0), (0, 798740, 32755691, 0, 0), (0, 798804, 32755627, 0, 0), (0, 798932, 32755499, 0, 0), (0, 831508, 32722923, 0, 0), (0, 798964, 32755467, 0, 0), (0, 847892, 32706539, 0, 0), (0, 31, 16781056, 0, 0), (0, 125, 33296258, 0, 0), (0, 1847517, 31461154, 0, 0), (0, 225356, 33329075, 0, 0), (0, 196717, 33357714, 0, 0), (0, 94317, 33460114, 0, 0), (0, 16576540, 16977891, 0, 0), (0, 16577052, 16977379, 0, 0), (0, 33353756, 200675, 0, 0), (0, 8187932, 25366499, 0, 0), (0, 8188444, 25365987, 0, 0), (0, 24965148, 8589283, 0, 0), (0, 3993628, 29560803, 0, 0), (0, 3994140, 29560291, 0, 0), (0, 20770844, 12783587, 0, 0), (0, 1896476, 31657955, 0, 0), (0, 1896988, 31657443, 0, 0), (0, 18673692, 14880739, 0, 0), (0, 847900, 32706531, 0, 0), (0, 848412, 32706019, 0, 0), (0, 17625116, 15929315, 0, 0), (0, 323612, 33230819, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 324124, 33230307, 0, 0), (0, 17100828, 16453603, 0, 0), (0, 274516, 33279915, 0, 0), (0, 274644, 33279787, 0, 0), (0, 274548, 33279883, 0, 0), (0, 61468, 33492963, 0, 0), (0, 61980, 33492451, 0, 0), (0, 16838684, 16715747, 0, 0), (0, 12372, 33542059, 0, 0), (0, 12500, 33541931, 0, 0), (0, 12404, 33542027, 0, 0), (0, 61444, 33492987, 0, 0), (0, 61671, 33492760, 0, 0), (0, 127077, 33427354, 0, 0), (0, 192580, 33361851, 0, 0), (0, 323685, 33230746, 0, 0), (0, 1110117, 32444314, 0, 0), (0, 7401573, 26152858, 0, 0), (0, 8450149, 25104282, 0, 0), (0, 31, 16779008, 0, 0), (0, 125, 33294210, 0, 0), (0, 1847517, 31459106, 0, 0), (0, 225356, 33327027, 0, 0), (0, 196717, 33355666, 0, 0), (0, 94317, 33458066, 0, 0), (0, 16529428, 17025003, 0, 0), (0, 63492, 33490939, 0, 0), (0, 8140820, 25413611, 0, 0), (0, 3946516, 29607915, 0, 0), (0, 1849364, 31705067, 0, 0), (0, 800788, 32753643, 0, 0), (0, 276500, 33277931, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 14356, 33540075, 0, 0), (0, 28676, 33525755, 0, 0), (0, 28903, 33525528, 0, 0), (0, 30724, 33523707, 0, 0), (0, 94309, 33460122, 0, 0), (0, 159812, 33394619, 0, 0), (0, 290917, 33263514, 0, 0), (0, 1077349, 32477082, 0, 0), (0, 7368805, 26185626, 0, 0), (0, 8417381, 25137050, 0, 0), (0, 12292, 33542139, 0, 0), (0, 12519, 33541912, 0, 0), (0, 14340, 33540091, 0, 0), (0, 77925, 33476506, 0, 0), (0, 143428, 33411003, 0, 0), (0, 274533, 33279898, 0, 0), (0, 1060965, 32493466, 0, 0), (0, 7352421, 26202010, 0, 0), (0, 8400997, 25153434, 0, 0), (0, 6, 33554425, 0, 0), (0, 68, 33554363, 0, 0), (0, 132, 33554299, 0, 0), (0, 260, 33554171, 0, 0), (0, 2052, 33552379, 0, 0), (0, 7, 33554424, 0, 0), (0, 39, 33554392, 0, 0), (0, 196709, 33357722, 0, 0), (0, 262245, 33292186, 0, 0), (0, 1048677, 32505754, 0, 0), (0, 2097158, 31457273, 0, 0), (0, 4194405, 29360026, 0, 0), (0, 8388614, 25165817, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 12, 33554419, 0, 0), (0, 14, 33554417, 0, 0), (0, 140, 33554291, 0, 0), (0, 270, 33554161, 0, 0), (0, 524, 33553907, 0, 0), (0, 4108, 33550323, 0, 0), (0, 16396, 33538035, 0, 0), (0, 32780, 33521651, 0, 0), (0, 16777228, 16777203, 0, 0), (0, 15, 33554416, 0, 0), (0, 47, 33554384, 0, 0), (0, 28684, 33525747, 0, 0), (0, 2097166, 31457265, 0, 0), (0, 14680078, 18874353, 0, 0), (0, 12311, 16830216, 0, 0), (0, 12405, 33345418, 0, 0), (0, 159820, 33394611, 0, 0), (0, 159820, 33392563, 0, 0), (0, 196620, 33357811, 0, 0), (0, 31, 33554400, 0, 0), (0, 31, 33554272, 0, 0), (0, 1847485, 31461186, 0, 0), (0, 200716, 33353715, 0, 0), (0, 225292, 33329139, 0, 0), (0, 16642076, 16912355, 0, 0), (0, 16773148, 16781283, 0, 0), (0, 196623, 33357808, 0, 0), (2, 23, 16773148, 153, 154), (2, 23, 16642076, 152, 155), (2, 17, 225292, 151, 156), (2, 17, 200716, 150, 157), (2, 6, 31461186, 149, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 33554272, 148, 159), (2, 7, 33554400, 147, 160), (2, 17, 196620, 146, 161), (2, 10, 33392563, 145, 162), (2, 11, 33394611, 144, 163), (2, 3, 33345418, 143, 164), (2, 3, 16830216, 142, 165), (2, 3, 14680078, 141, 166), (2, 3, 2097166, 140, 167), (2, 3, 28684, 139, 168), (2, 3, 47, 138, 169), (2, 3, 15, 137, 170), (2, 3, 16777228, 136, 171), (2, 3, 32780, 135, 172), (2, 3, 16396, 134, 173), (2, 3, 4108, 133, 174), (2, 3, 524, 132, 175), (2, 3, 270, 131, 176), (2, 3, 140, 130, 177), (2, 3, 14, 129, 178), (2, 3, 12, 128, 179), (2, 2, 8388614, 127, 180), (2, 2, 4194405, 126, 181), (2, 2, 2097158, 125, 182), (2, 2, 1048677, 124, 183), (2, 2, 262245, 123, 184), (2, 2, 196709, 122, 185), (2, 2, 39, 121, 186), (2, 2, 7, 120, 187), (2, 2, 2052, 119, 188), (2, 2, 260, 118, 189), (2, 2, 132, 117, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 68, 116, 191), (2, 2, 6, 115, 192), (2, 13, 8400997, 114, 193), (2, 13, 7352421, 113, 194), (2, 13, 1060965, 112, 195), (2, 13, 274533, 111, 196), (2, 13, 143428, 110, 197), (2, 13, 77925, 109, 198), (2, 13, 14340, 108, 199), (2, 13, 12519, 107, 200), (2, 13, 12292, 106, 201), (2, 14, 8417381, 105, 202), (2, 14, 7368805, 104, 203), (2, 14, 1077349, 103, 204), (2, 14, 290917, 102, 205), (2, 14, 159812, 101, 206), (2, 14, 94309, 100, 207), (2, 14, 30724, 99, 208), (2, 14, 28903, 98, 209), (2, 14, 28676, 97, 210), (2, 4, 14356, 96, 211), (2, 18, 276500, 95, 212), (2, 19, 800788, 94, 213), (2, 20, 1849364, 93, 214), (2, 21, 3946516, 92, 215), (2, 22, 8140820, 91, 216), (2, 15, 63492, 90, 217), (2, 23, 16529428, 89, 218), (2, 10, 33458066, 88, 219), (2, 10, 33355666, 87, 220), (2, 10, 33327027, 86, 221), (2, 10, 31459106, 85, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 33294210, 84, 223), (2, 10, 16779008, 83, 224), (2, 15, 8450149, 82, 225), (2, 15, 7401573, 81, 226), (2, 15, 1110117, 80, 227), (2, 15, 323685, 79, 228), (2, 15, 192580, 78, 229), (2, 15, 127077, 77, 230), (2, 15, 61671, 76, 231), (2, 15, 61444, 75, 232), (2, 4, 12404, 74, 233), (2, 4, 12500, 73, 234), (2, 4, 12372, 72, 235), (2, 4, 16838684, 71, 236), (2, 4, 61980, 70, 237), (2, 4, 61468, 69, 238), (2, 18, 274548, 68, 239), (2, 18, 274644, 67, 240), (2, 18, 274516, 66, 241), (2, 18, 17100828, 65, 242), (2, 18, 324124, 64, 243), (2, 18, 323612, 63, 244), (2, 19, 17625116, 62, 245), (2, 19, 848412, 61, 246), (2, 19, 847900, 60, 247), (2, 20, 18673692, 59, 248), (2, 20, 1896988, 58, 249), (2, 20, 1896476, 57, 250), (2, 21, 20770844, 56, 251), (2, 21, 3994140, 55, 252), (2, 21, 3993628, 54, 253), (2, 22, 24965148, 53, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 8188444, 52, 255), (2, 22, 8187932, 51, 256), (2, 23, 33353756, 50, 257), (2, 23, 16577052, 49, 258), (2, 23, 16576540, 48, 259), (2, 11, 33460114, 47, 260), (2, 11, 33357714, 46, 261), (2, 11, 33329075, 45, 262), (2, 11, 31461154, 44, 263), (2, 11, 33296258, 43, 264), (2, 11, 16781056, 42, 265), (2, 19, 847892, 41, 266), (2, 19, 798964, 40, 267), (2, 19, 831508, 39, 268), (2, 19, 798932, 38, 269), (2, 19, 798804, 37, 270), (2, 19, 798740, 36, 271), (2, 20, 1896468, 35, 272), (2, 20, 1847540, 34, 273), (2, 20, 1880084, 33, 274), (2, 20, 1847508, 32, 275), (2, 20, 1847380, 31, 276), (2, 20, 1847316, 30, 277), (2, 21, 3993620, 29, 278), (2, 21, 3944692, 28, 279), (2, 21, 3977236, 27, 280), (2, 21, 3944660, 26, 281), (2, 21, 3944532, 25, 282), (2, 21, 3944468, 24, 283), (2, 22, 8187924, 23, 284), (2, 22, 8138996, 22, 285), (2, 22, 8171540, 21, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 22, 8138964, 20, 287), (2, 22, 8138836, 19, 288), (2, 22, 8138772, 18, 289), (2, 16, 31575850, 17, 290), (2, 16, 33410954, 16, 291), (2, 16, 31575818, 15, 292), (2, 16, 16895752, 14, 293), (2, 23, 16576532, 13, 294), (2, 23, 16527604, 12, 295), (2, 23, 16560148, 11, 296), (2, 23, 16527572, 10, 297), (2, 23, 16527444, 9, 298), (2, 23, 16527380, 8, 299), (2, 17, 31706922, 7, 300), (2, 17, 33542026, 6, 301), (2, 17, 31706890, 5, 302), (2, 17, 17026824, 4, 303), (2, 0, 32755465, 3, 304), (2, 5, 32755497, 2, 305), (2, 6, 32755561, 1, 306), (2, 7, 32755689, 0, 307)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 156 308 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 156 308 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31017

theorem PEqualNP.Outside.L_lib_31017 : let N : List (List ℕ) := [[1, 5], [2, 8], [3, 12], [4, 16], [0, 18], [1, 6], [2, 7], [1, 2], [2, 9, 24], [3, 10], [2, 11], [2, 3], [3, 13], [4, 14], [3, 15], [3, 4], [4, 17], [0, 4], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [0, 1], [3, 10]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31017.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

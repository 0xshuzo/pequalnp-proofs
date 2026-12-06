import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30979

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 8], [3, 11], [4, 14], [5, 21], [0, 6], [0, 23], [1, 2], [2, 9, 25], [3, 10], [2, 3], [3, 12], [4, 13], [3, 4], [4, 15], [5, 16], [4, 17], [5, 18], [4, 19], [5, 20], [4, 5], [5, 22], [5, 6], [0, 24], [0, 1], [3, 10]]

def dom0 : List Nat := [67108732, 67108601, 67106803, 67092455, 65011663, 67108766, 58720190, 67108729, 33554948, 67107319, 67107827, 67102711, 67096559, 67100647, 67059695, 67010527, 66912239, 66715615, 66322415, 65535967, 66060239, 60817375, 62914463, 41943038, 50331644, 33553399]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 25 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 26, ∃ w < 26, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 26) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 26).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 16 && b.testBit 25 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 26) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 26 ∧ s.testBit y = true}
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 16 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 25 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 31529046, 35579817, 0, 0), (0, 229537, 66879326, 0, 0), (0, 31529046, 35579689, 0, 0), (0, 229409, 66879454, 0, 0), (0, 6363223, 35579688, 0, 0), (0, 6363349, 60745514, 0, 0), (0, 31529169, 35579694, 0, 0), (0, 31529045, 35579818, 0, 0), (0, 229408, 66879455, 0, 0), (0, 31523666, 35585197, 0, 0), (0, 31527762, 35581101, 0, 0), (0, 31535954, 35572909, 0, 0), (0, 31785810, 35323053, 0, 0), (0, 32572242, 34536621, 0, 0), (0, 31529810, 35579053, 0, 0), (0, 31916882, 35191981, 0, 0), (0, 33358674, 33750189, 0, 0), (0, 31522898, 35585965, 0, 0), (0, 31526994, 35581869, 0, 0), (0, 31535186, 35573677, 0, 0), (0, 31785042, 35323821, 0, 0), (0, 32571474, 34537389, 0, 0), (0, 31529042, 35579821, 0, 0), (0, 31916114, 35192749, 0, 0), (0, 33357906, 33750957, 0, 0), (0, 71735, 33613576, 0, 0), (0, 71861, 65070922, 0, 0), (0, 31529201, 33613582, 0, 0), (0, 31529077, 33613706, 0, 0), (0, 6363184, 58779599, 0, 0), (0, 66363, 33569924, 0, 0), (0, 25232250, 33569925, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 31523674, 35585189, 0, 0), (0, 243877, 66864986, 0, 0), (0, 2080824, 65028039, 0, 0), (0, 2080953, 65027910, 0, 0), (0, 245413, 66863450, 0, 0), (0, 2080825, 65028038, 0, 0), (0, 71735, 33580808, 0, 0), (0, 71861, 65038154, 0, 0), (0, 31529201, 33580814, 0, 0), (0, 31529077, 33580938, 0, 0), (0, 6363184, 58746831, 0, 0), (0, 31522896, 35585967, 0, 0), (0, 31526992, 35581871, 0, 0), (0, 31535184, 35573679, 0, 0), (0, 31785040, 35323823, 0, 0), (0, 32571472, 34537391, 0, 0), (0, 31529044, 35579819, 0, 0), (0, 31529168, 35579695, 0, 0), (0, 31529300, 35579563, 0, 0), (0, 31530580, 35578283, 0, 0), (0, 31916112, 35192751, 0, 0), (0, 33357904, 33750959, 0, 0), (0, 246571, 66862292, 0, 0), (0, 25280632, 33570695, 0, 0), (0, 71735, 33564424, 0, 0), (0, 71861, 65021770, 0, 0), (0, 31529201, 33564430, 0, 0), (0, 31529077, 33564554, 0, 0), (0, 6363184, 58730447, 0, 0), (0, 66363, 33561732, 0, 0), (0, 25280632, 33562503, 0, 0), (0, 31523674, 35576997, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 235685, 66873178, 0, 0), (0, 14745680, 52363183, 0, 0), (0, 14749776, 52359087, 0, 0), (0, 14757968, 52350895, 0, 0), (0, 15007824, 52101039, 0, 0), (0, 15794256, 51314607, 0, 0), (0, 14751828, 52357035, 0, 0), (0, 14751956, 52356907, 0, 0), (0, 14752084, 52356779, 0, 0), (0, 14753364, 52355499, 0, 0), (0, 15138896, 51969967, 0, 0), (0, 16580688, 50528175, 0, 0), (0, 246571, 50085076, 0, 0), (0, 8504186, 50347141, 0, 0), (0, 8504186, 50338949, 0, 0), (0, 6357072, 60751791, 0, 0), (0, 6361168, 60747695, 0, 0), (0, 6369360, 60739503, 0, 0), (0, 6619216, 60489647, 0, 0), (0, 7405648, 59703215, 0, 0), (0, 6363220, 60745643, 0, 0), (0, 6363348, 60745515, 0, 0), (0, 6363476, 60745387, 0, 0), (0, 6364756, 60744107, 0, 0), (0, 6750288, 60358575, 0, 0), (0, 8192080, 58916783, 0, 0), (0, 246571, 41696468, 0, 0), (0, 16892794, 41958533, 0, 0), (0, 16892794, 41950341, 0, 0), (0, 66363, 33557636, 0, 0), (0, 25280632, 33558407, 0, 0), (0, 8504186, 50334853, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 16892794, 41946245, 0, 0), (0, 31523674, 35572901, 0, 0), (0, 231589, 66877274, 0, 0), (0, 2031616, 65077247, 0, 0), (0, 2064384, 65044479, 0, 0), (0, 27247435, 39861428, 0, 0), (0, 2081674, 65027189, 0, 0), (0, 33547082, 33561781, 0, 0), (0, 66363, 33555588, 0, 0), (0, 33552247, 33556488, 0, 0), (0, 31529201, 33556230, 0, 0), (0, 25280632, 33556359, 0, 0), (0, 8504186, 50332805, 0, 0), (0, 16892794, 41944197, 0, 0), (0, 6363184, 58722247, 0, 0), (0, 31523674, 35570853, 0, 0), (0, 6369367, 60739368, 0, 0), (0, 6361136, 58724295, 0, 0), (0, 229541, 66879322, 0, 0), (0, 2082824, 65026039, 0, 0), (0, 31535190, 35573673, 0, 0), (0, 6361136, 58781647, 0, 0), (0, 31535190, 35573545, 0, 0), (0, 6361136, 58748879, 0, 0), (0, 6361136, 58722243, 0, 0), (0, 65725, 65027906, 0, 0), (0, 31524690, 35584173, 0, 0), (0, 31537244, 35571619, 0, 0), (0, 14760028, 52348835, 0, 0), (0, 6371420, 60737443, 0, 0), (0, 31786834, 35322029, 0, 0), (0, 32573266, 34535597, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 31917906, 35190957, 0, 0), (0, 33359698, 33749165, 0, 0), (0, 2076845, 65029970, 0, 0), (0, 31553628, 35555235, 0, 0), (0, 14776412, 52332451, 0, 0), (0, 6387804, 60721059, 0, 0), (0, 100147, 33585292, 0, 0), (0, 25264240, 35553167, 0, 0), (0, 100147, 33568908, 0, 0), (0, 25264240, 35536783, 0, 0), (0, 6361136, 58720707, 0, 0), (0, 65725, 65026370, 0, 0), (0, 229549, 66877778, 0, 0), (0, 983040, 66125823, 0, 0), (0, 1015808, 66093055, 0, 0), (0, 26198859, 40910004, 0, 0), (0, 1033098, 66075765, 0, 0), (0, 1034248, 66074615, 0, 0), (0, 32498506, 34610357, 0, 0), (0, 6357008, 60751855, 0, 0), (0, 6371356, 60737507, 0, 0), (0, 6387740, 60721123, 0, 0), (0, 6619152, 60489711, 0, 0), (0, 7405584, 59703279, 0, 0), (0, 6369431, 60739432, 0, 0), (0, 6369556, 60739307, 0, 0), (0, 6371868, 60736995, 0, 0), (0, 6370324, 60738539, 0, 0), (0, 6750224, 60358639, 0, 0), (0, 8192016, 58916847, 0, 0), (0, 14758037, 52350826, 0, 0), (0, 23146645, 43962218, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 213803, 41729172, 0, 0), (0, 6361136, 60747727, 0, 0), (0, 66363, 41876612, 0, 0), (0, 25233267, 41875596, 0, 0), (0, 65725, 67043138, 0, 0), (2, 10, 25233267, 163, 164), (2, 13, 41876612, 162, 165), (2, 20, 60747727, 161, 166), (2, 15, 41729172, 160, 167), (2, 22, 23146645, 159, 168), (2, 22, 14758037, 158, 169), (2, 22, 8192016, 157, 170), (2, 22, 6750224, 156, 171), (2, 22, 6370324, 155, 172), (2, 22, 6371868, 154, 173), (2, 22, 6369556, 153, 174), (2, 22, 6369431, 152, 175), (2, 22, 7405584, 151, 176), (2, 22, 6619152, 150, 177), (2, 22, 6387740, 149, 178), (2, 22, 6371356, 148, 179), (2, 22, 6357008, 147, 180), (2, 19, 32498506, 146, 181), (2, 19, 1034248, 145, 182), (2, 19, 1033098, 144, 183), (2, 19, 26198859, 143, 184), (2, 19, 1015808, 142, 185), (2, 19, 983040, 141, 186), (2, 25, 66877778, 140, 187), (2, 25, 65026370, 139, 188), (2, 25, 58720707, 138, 189), (2, 3, 35536783, 137, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 3, 33568908, 136, 191), (2, 14, 35553167, 135, 192), (2, 14, 33585292, 134, 193), (2, 6, 6387804, 133, 194), (2, 23, 14776412, 132, 195), (2, 24, 31553628, 131, 196), (2, 10, 65029970, 130, 197), (2, 10, 33359698, 129, 198), (2, 10, 31917906, 128, 199), (2, 10, 32573266, 127, 200), (2, 10, 31786834, 126, 201), (2, 6, 6371420, 125, 202), (2, 23, 14760028, 124, 203), (2, 24, 31537244, 123, 204), (2, 10, 31524690, 122, 205), (2, 10, 65027906, 121, 206), (2, 10, 58722243, 120, 207), (2, 14, 58748879, 119, 208), (2, 0, 35573545, 118, 209), (2, 15, 58781647, 117, 210), (2, 7, 35573673, 116, 211), (2, 20, 2082824, 115, 212), (2, 2, 229541, 114, 213), (2, 11, 58724295, 113, 214), (2, 5, 60739368, 112, 215), (2, 2, 35570853, 111, 216), (2, 2, 58722247, 110, 217), (2, 2, 41944197, 109, 218), (2, 2, 50332805, 108, 219), (2, 2, 33556359, 107, 220), (2, 2, 33556230, 106, 221), (2, 3, 33556488, 105, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 33555588, 104, 223), (2, 20, 33547082, 103, 224), (2, 20, 2081674, 102, 225), (2, 20, 27247435, 101, 226), (2, 20, 2064384, 100, 227), (2, 20, 2031616, 99, 228), (2, 11, 231589, 98, 229), (2, 11, 35572901, 97, 230), (2, 11, 41946245, 96, 231), (2, 11, 50334853, 95, 232), (2, 11, 33558407, 94, 233), (2, 11, 33557636, 93, 234), (2, 12, 41950341, 92, 235), (2, 13, 41958533, 91, 236), (2, 6, 41696468, 90, 237), (2, 6, 8192080, 89, 238), (2, 6, 6750288, 88, 239), (2, 6, 6364756, 87, 240), (2, 6, 6363476, 86, 241), (2, 6, 6363348, 85, 242), (2, 6, 6363220, 84, 243), (2, 6, 7405648, 83, 244), (2, 6, 6619216, 82, 245), (2, 6, 6369360, 81, 246), (2, 6, 6361168, 80, 247), (2, 6, 6357072, 79, 248), (2, 12, 50338949, 78, 249), (2, 13, 50347141, 77, 250), (2, 23, 50085076, 76, 251), (2, 23, 16580688, 75, 252), (2, 23, 15138896, 74, 253), (2, 23, 14753364, 73, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 23, 14752084, 72, 255), (2, 23, 14751956, 71, 256), (2, 23, 14751828, 70, 257), (2, 23, 15794256, 69, 258), (2, 23, 15007824, 68, 259), (2, 23, 14757968, 67, 260), (2, 23, 14749776, 66, 261), (2, 23, 14745680, 65, 262), (2, 12, 235685, 64, 263), (2, 12, 35576997, 63, 264), (2, 12, 33562503, 62, 265), (2, 12, 33561732, 61, 266), (2, 3, 58730447, 60, 267), (2, 3, 33564554, 59, 268), (2, 3, 33564430, 58, 269), (2, 3, 65021770, 57, 270), (2, 3, 33564424, 56, 271), (2, 13, 33570695, 55, 272), (2, 24, 66862292, 54, 273), (2, 24, 33357904, 53, 274), (2, 24, 31916112, 52, 275), (2, 24, 31530580, 51, 276), (2, 24, 31529300, 50, 277), (2, 24, 31529168, 49, 278), (2, 24, 31529044, 48, 279), (2, 24, 32571472, 47, 280), (2, 24, 31785040, 46, 281), (2, 24, 31535184, 45, 282), (2, 24, 31526992, 44, 283), (2, 24, 31522896, 43, 284), (2, 14, 58746831, 42, 285), (2, 14, 33580938, 41, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 33580814, 40, 287), (2, 14, 65038154, 39, 288), (2, 14, 33580808, 38, 289), (2, 0, 2080825, 37, 290), (2, 13, 245413, 36, 291), (2, 7, 2080953, 35, 292), (2, 5, 2080824, 34, 293), (2, 13, 243877, 33, 294), (2, 13, 35585189, 32, 295), (2, 13, 33569925, 31, 296), (2, 13, 33569924, 30, 297), (2, 15, 58779599, 29, 298), (2, 15, 33613706, 28, 299), (2, 15, 33613582, 27, 300), (2, 15, 65070922, 26, 301), (2, 15, 33613576, 25, 302), (2, 1, 33357906, 24, 303), (2, 1, 31916114, 23, 304), (2, 1, 31529042, 22, 305), (2, 1, 32571474, 21, 306), (2, 1, 31785042, 20, 307), (2, 1, 31535186, 19, 308), (2, 1, 31526994, 18, 309), (2, 1, 31522898, 17, 310), (2, 9, 33358674, 16, 311), (2, 9, 31916882, 15, 312), (2, 9, 31529810, 14, 313), (2, 9, 32572242, 13, 314), (2, 9, 31785810, 12, 315), (2, 9, 31535954, 11, 316), (2, 9, 31527762, 10, 317), (2, 9, 31523666, 9, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 229408, 8, 319), (2, 5, 35579818, 7, 320), (2, 5, 35579694, 6, 321), (2, 5, 60745514, 5, 322), (2, 5, 35579688, 4, 323), (2, 0, 229409, 3, 324), (2, 0, 35579689, 2, 325), (2, 7, 229537, 1, 326), (2, 7, 35579817, 0, 327)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 26) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 26) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 26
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 26) (hI : Inv m d)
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
    (List.range 26).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 26).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 26).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 26) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 26, (∀ w ∈ m x, w < 26 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 166 328 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 166 328 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30979

theorem PEqualNP.Outside.L_lib_30979 : let N : List (List ℕ) := [[1, 7], [2, 8], [3, 11], [4, 14], [5, 21], [0, 6], [0, 23], [1, 2], [2, 9, 25], [3, 10], [2, 3], [3, 12], [4, 13], [3, 4], [4, 15], [5, 16], [4, 17], [5, 18], [4, 19], [5, 20], [4, 5], [5, 22], [5, 6], [0, 24], [0, 1], [3, 10]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 25 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30979.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

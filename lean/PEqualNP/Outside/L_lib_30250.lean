import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30250

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [7, 9], [3, 11], [4, 5], [5, 13], [0, 14], [1, 8], [2, 3], [1, 7], [7, 10], [2, 7], [3, 12], [3, 4], [5, 15], [0, 1], [0, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 7 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 92, 92, 1, 92, 0, 7, 74, 80, 92, 92, 92, 92, 92, 92, 0]), (12, [93, 94, 94, 0, 0, 95, 93, 2, 93, 94, 94, 94, 0, 5, 94, 6]), (10, [96, 97, 0, 98, 98, 99, 96, 0, 96, 97, 0, 3, 4, 98, 97, 98]), (2, [100, 101, 0, 0, 102, 103, 104, 105, 106, 101, 101, 0, 107, 108, 101, 109]), (11, [110, 111, 112, 0, 113, 114, 115, 112, 116, 111, 111, 0, 0, 117, 111, 118]), (4, [119, 120, 120, 121, 0, 0, 122, 121, 123, 120, 120, 120, 120, 0, 120, 124]), (13, [125, 126, 126, 127, 127, 0, 128, 127, 129, 126, 126, 126, 126, 0, 126, 0]), (7, [130, 8, 0, 0, 131, 9, 132, 0, 133, 10, 11, 134, 135, 136, 12, 137]), (0, [0, 0, 138, 139, 140, 141, 0, 142, 143, 144, 145, 146, 147, 148, 149, 150]), (3, [151, 152, 152, 0, 0, 0, 153, 154, 155, 152, 152, 152, 152, 156, 152, 157]), (1, [158, 0, 159, 160, 161, 162, 158, 0, 158, 0, 163, 164, 165, 166, 158, 167]), (9, [168, 168, 169, 170, 171, 172, 168, 0, 168, 0, 0, 173, 174, 175, 168, 176]), (13, [13, 126, 126, 33, 126, 0, 38, 58, 63, 126, 126, 126, 126, 0, 126, 0]), (12, [177, 94, 94, 0, 0, 178, 14, 23, 26, 94, 94, 94, 0, 32, 94, 125]), (10, [179, 97, 0, 180, 181, 182, 15, 0, 18, 97, 0, 21, 22, 183, 97, 184]), (0, [0, 0, 185, 185, 185, 185, 0, 185, 186, 16, 17, 187, 188, 189, 190, 191]), (1, [192, 0, 193, 194, 195, 196, 197, 0, 198, 0, 199, 200, 201, 202, 203, 204]), (9, [205, 206, 207, 208, 209, 210, 211, 0, 212, 0, 0, 213, 214, 215, 206, 216]), (0, [0, 0, 217, 217, 217, 217, 0, 217, 218, 19, 20, 219, 220, 221, 190, 222]), (1, [192, 0, 193, 194, 195, 196, 197, 0, 198, 0, 223, 200, 201, 202, 203, 204]), (9, [205, 206, 207, 208, 209, 210, 211, 0, 212, 0, 0, 213, 214, 215, 206, 216]), (2, [100, 101, 0, 0, 224, 225, 104, 105, 106, 101, 101, 0, 226, 227, 101, 109]), (11, [110, 111, 112, 0, 228, 229, 115, 112, 116, 111, 111, 0, 0, 230, 111, 118]), (10, [179, 97, 0, 98, 231, 182, 232, 0, 232, 97, 0, 24, 25, 233, 97, 184]), (2, [100, 101, 0, 0, 224, 225, 104, 105, 106, 101, 101, 0, 107, 227, 101, 109]), (11, [110, 111, 112, 0, 228, 229, 115, 112, 116, 111, 111, 0, 0, 230, 111, 118]), (10, [179, 97, 0, 234, 235, 182, 236, 0, 27, 97, 0, 30, 31, 237, 97, 184]), (0, [0, 0, 217, 217, 217, 217, 0, 217, 143, 28, 29, 219, 220, 221, 190, 222]), (1, [192, 0, 238, 239, 195, 196, 197, 0, 198, 0, 223, 240, 241, 202, 203, 204]), (9, [205, 206, 242, 243, 209, 210, 211, 0, 212, 0, 0, 244, 245, 215, 206, 216]), (2, [100, 101, 0, 0, 224, 225, 104, 105, 106, 101, 101, 0, 246, 227, 101, 109]), (11, [110, 111, 112, 0, 228, 229, 115, 112, 116, 111, 111, 0, 0, 230, 111, 118])]
private def br_1 : List (Nat × List Nat) := [(4, [119, 120, 120, 121, 0, 0, 122, 121, 123, 120, 120, 120, 120, 0, 120, 247]), (12, [248, 248, 248, 0, 0, 249, 248, 34, 248, 248, 248, 248, 0, 37, 248, 127]), (10, [250, 250, 0, 98, 98, 251, 250, 0, 250, 250, 0, 35, 36, 98, 250, 252]), (2, [100, 253, 0, 0, 102, 254, 104, 105, 106, 253, 253, 0, 107, 108, 253, 109]), (11, [110, 255, 112, 0, 113, 256, 115, 112, 116, 255, 255, 0, 0, 117, 255, 118]), (4, [119, 120, 120, 121, 0, 0, 122, 121, 123, 120, 120, 120, 120, 0, 120, 247]), (12, [257, 94, 94, 0, 0, 258, 39, 48, 51, 94, 94, 94, 0, 57, 94, 128]), (10, [259, 97, 0, 260, 181, 261, 40, 0, 43, 97, 0, 46, 47, 183, 97, 262]), (0, [0, 0, 185, 185, 185, 185, 0, 185, 186, 41, 42, 187, 188, 189, 263, 191]), (1, [264, 0, 193, 265, 195, 266, 197, 0, 198, 0, 199, 200, 201, 202, 203, 204]), (9, [267, 206, 207, 268, 209, 269, 211, 0, 212, 0, 0, 213, 214, 215, 206, 216]), (0, [0, 0, 217, 217, 217, 217, 0, 217, 218, 44, 45, 219, 220, 221, 263, 222]), (1, [264, 0, 193, 265, 195, 266, 197, 0, 198, 0, 223, 200, 201, 202, 203, 204]), (9, [267, 206, 207, 268, 209, 269, 211, 0, 212, 0, 0, 213, 214, 215, 206, 216]), (2, [100, 101, 0, 0, 270, 271, 104, 105, 106, 101, 101, 0, 272, 273, 101, 109]), (11, [110, 111, 112, 0, 274, 275, 115, 112, 116, 111, 111, 0, 0, 276, 111, 118]), (10, [259, 97, 0, 98, 231, 261, 232, 0, 232, 97, 0, 49, 50, 233, 97, 262]), (2, [100, 101, 0, 0, 270, 271, 104, 105, 106, 101, 101, 0, 107, 273, 101, 109]), (11, [110, 111, 112, 0, 274, 275, 115, 112, 116, 111, 111, 0, 0, 276, 111, 118]), (10, [259, 97, 0, 234, 235, 261, 236, 0, 52, 97, 0, 55, 56, 237, 97, 262]), (0, [0, 0, 217, 217, 217, 217, 0, 217, 143, 53, 54, 219, 220, 221, 263, 222]), (1, [264, 0, 238, 239, 195, 266, 197, 0, 198, 0, 223, 240, 241, 202, 203, 204]), (9, [267, 206, 242, 243, 209, 269, 211, 0, 212, 0, 0, 244, 245, 215, 206, 216]), (2, [100, 101, 0, 0, 270, 271, 104, 105, 106, 101, 101, 0, 246, 273, 101, 109]), (11, [110, 111, 112, 0, 274, 275, 115, 112, 116, 111, 111, 0, 0, 276, 111, 118]), (4, [119, 120, 120, 121, 0, 0, 122, 121, 123, 120, 120, 120, 120, 0, 120, 247]), (12, [248, 248, 248, 0, 0, 249, 248, 59, 248, 248, 248, 248, 0, 62, 248, 127]), (10, [250, 250, 0, 98, 231, 251, 250, 0, 250, 250, 0, 60, 61, 233, 250, 252]), (2, [100, 253, 0, 0, 277, 278, 104, 105, 106, 253, 253, 0, 107, 279, 253, 109]), (11, [110, 255, 112, 0, 280, 281, 115, 112, 116, 255, 255, 0, 0, 282, 255, 118]), (4, [119, 120, 120, 121, 0, 0, 122, 121, 123, 120, 120, 120, 120, 0, 120, 247]), (12, [283, 94, 94, 0, 0, 284, 283, 64, 67, 94, 94, 94, 0, 73, 94, 129])]
private def br_2 : List (Nat × List Nat) := [(10, [285, 97, 0, 98, 231, 286, 285, 0, 232, 97, 0, 65, 66, 233, 97, 287]), (2, [100, 101, 0, 0, 288, 289, 104, 105, 106, 101, 101, 0, 107, 290, 101, 109]), (11, [110, 111, 112, 0, 291, 292, 115, 112, 116, 111, 111, 0, 0, 293, 111, 118]), (10, [285, 97, 0, 234, 235, 286, 285, 0, 68, 97, 0, 71, 72, 237, 97, 287]), (0, [0, 0, 217, 217, 217, 217, 0, 217, 143, 69, 70, 219, 220, 221, 294, 222]), (1, [295, 0, 238, 239, 195, 296, 197, 0, 198, 0, 223, 240, 241, 202, 203, 204]), (9, [297, 206, 242, 243, 209, 298, 211, 0, 212, 0, 0, 244, 245, 215, 206, 216]), (2, [100, 101, 0, 0, 288, 289, 104, 105, 106, 101, 101, 0, 246, 290, 101, 109]), (11, [110, 111, 112, 0, 291, 292, 115, 112, 116, 111, 111, 0, 0, 293, 111, 118]), (4, [119, 120, 120, 121, 0, 0, 122, 121, 123, 120, 120, 120, 120, 0, 120, 247]), (12, [93, 94, 94, 0, 0, 95, 93, 75, 93, 94, 94, 94, 0, 78, 94, 79]), (10, [96, 97, 0, 98, 231, 99, 96, 0, 96, 97, 0, 76, 77, 233, 97, 299]), (2, [100, 101, 0, 0, 300, 301, 104, 105, 106, 101, 101, 0, 107, 302, 101, 303]), (11, [110, 111, 112, 0, 304, 305, 115, 112, 116, 111, 111, 0, 0, 306, 111, 307]), (4, [119, 120, 120, 121, 0, 0, 122, 121, 123, 120, 120, 120, 120, 0, 120, 124]), (13, [125, 126, 126, 127, 127, 0, 128, 127, 129, 126, 126, 126, 126, 0, 126, 0]), (12, [308, 94, 94, 0, 0, 309, 308, 81, 84, 94, 94, 94, 0, 90, 94, 91]), (10, [310, 97, 0, 98, 231, 311, 310, 0, 232, 97, 0, 82, 83, 233, 97, 299]), (2, [100, 101, 0, 0, 312, 313, 104, 105, 106, 101, 101, 0, 107, 314, 101, 315]), (11, [110, 111, 112, 0, 316, 317, 115, 112, 116, 111, 111, 0, 0, 318, 111, 319]), (10, [310, 97, 0, 234, 235, 311, 310, 0, 85, 97, 0, 88, 89, 237, 97, 320]), (6, [321, 0, 321, 321, 321, 321, 0, 321, 0, 86, 87, 322, 323, 324, 325, 326]), (1, [327, 0, 328, 239, 329, 330, 327, 0, 331, 0, 332, 333, 334, 335, 336, 337]), (9, [338, 339, 340, 243, 341, 342, 338, 0, 343, 0, 0, 344, 345, 346, 339, 347]), (2, [100, 101, 0, 0, 312, 313, 104, 105, 106, 101, 101, 0, 246, 314, 101, 315]), (11, [110, 111, 112, 0, 316, 317, 115, 112, 116, 111, 111, 0, 0, 318, 111, 319]), (4, [119, 120, 120, 121, 0, 0, 122, 121, 123, 120, 120, 120, 120, 0, 120, 348]), (13, [125, 126, 126, 127, 127, 0, 128, 127, 129, 126, 126, 126, 126, 0, 126, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(489, 65046), (41112, 24391), (505, 24070), (41112, 24423), (41116, 18243), (509, 17922), (6276, 59259), (41116, 18275), (453, 65082), (505, 17926), (41429, 24106), (485, 65050), (452, 65083), (132, 65403), (388, 65147), (4228, 61307), (41413, 24122), (33221, 32314), (2501, 63034), (505, 19974), (2180, 63355), (43477, 22058), (2533, 63002), (2500, 63035), (2436, 63099), (43461, 22074), (35269, 30266), (473, 65062), (489, 24086), (152, 65383), (472, 65063), (408, 65127)]
private def lf_1 : List (Nat × Nat) := [(32920, 32615), (8665, 56870), (489, 32278), (8344, 57191), (8664, 56871), (8600, 56935), (449, 65086), (41425, 24110), (448, 65087), (384, 65151), (47569, 17966), (45521, 20014), (41409, 24126), (33217, 32318), (130, 63549), (130, 57401), (130, 57393), (130, 16417), (169, 65366), (425, 65110), (130, 65085), (130, 64573), (130, 63545), (130, 61497), (130, 57377), (130, 16385), (130, 49185), (457, 65078), (481, 24078), (456, 65079), (136, 65399), (392, 65143)]
private def lf_2 : List (Nat × Nat) := [(41417, 24118), (33225, 32310), (640, 16707), (640, 63871), (640, 57723), (640, 57715), (640, 16739), (640, 64895), (640, 63867), (640, 61819), (640, 57699), (640, 49507), (1152, 17219), (1152, 64383), (1152, 58235), (1152, 58227), (1152, 17251), (1152, 64379), (1152, 62331), (1152, 58211), (1152, 50019), (41432, 24071), (8665, 24102), (41436, 17923), (14805, 17962), (6596, 58931), (8669, 17954), (6596, 58915), (8669, 50722), (189, 18242), (445, 17986), (2237, 18242)]
private def lf_3 : List (Nat × Nat) := [(4285, 18242), (8381, 18242), (41182, 16385), (32957, 18242), (41436, 16387), (697, 22854), (14997, 16426), (685, 57682), (8861, 16418), (701, 16706), (701, 16642), (701, 17730), (701, 22850), (701, 20802), (701, 57666), (701, 16386), (701, 49474), (41436, 16899), (1213, 16898), (1209, 23366), (15509, 16938), (1197, 58194), (9373, 16930), (1213, 17218), (1213, 17154), (1213, 23362), (1213, 21314), (1213, 58178), (1213, 49986), (189, 18178), (441, 24134), (2237, 18178)]
private def lf_4 : List (Nat × Nat) := [(4285, 18178), (8381, 18178), (32957, 18178), (701, 17666), (8661, 24106), (8665, 17958), (12757, 20010), (8645, 24122), (10709, 22058), (8665, 20006), (10693, 22074), (6276, 59251), (6276, 18243), (6276, 59235), (6532, 59003), (6532, 58995), (6532, 17987), (6532, 58979), (697, 22790), (6532, 57467), (701, 22786), (701, 20738), (1209, 23302), (6532, 57979), (1213, 23298), (1213, 21250), (4484, 61051), (33241, 32294), (8344, 24391), (8344, 24423), (8348, 18243), (8348, 18275)]
private def lf_5 : List (Nat × Nat) := [(8348, 51043), (8344, 18247), (485, 32282), (8344, 20295), (2533, 30234), (8664, 24071), (8664, 24103), (8668, 17923), (14804, 17963), (8668, 17955), (8668, 50723), (8414, 16385), (8668, 16387), (14804, 16427), (8668, 16419), (8668, 16899), (14804, 16939), (8668, 16931), (8660, 24107), (8664, 17959), (12756, 20011), (8644, 24123), (10708, 22059), (8664, 20007), (10692, 22075), (8340, 24427), (8344, 18279), (8324, 24443), (10388, 22379), (8344, 20327), (10372, 22395), (8600, 24135)]
private def lf_6 : List (Nat × Nat) := [(8600, 24167), (8604, 17987), (8604, 18019), (8604, 50787), (8596, 24171), (8600, 18023), (8580, 24187), (10644, 22123), (8600, 20071), (10628, 22139), (8604, 16385), (8604, 16451), (8604, 16483), (8604, 16963), (8604, 16995), (6276, 51043), (41108, 24427), (41112, 18279), (41092, 24443), (32900, 32635), (43156, 22379), (41112, 20327), (43140, 22395), (34948, 30587), (41368, 24135), (41368, 24167), (41372, 17987), (41372, 18019), (41364, 24171), (41368, 18023), (41348, 24187), (33156, 32379)]
private def lf_7 : List (Nat × Nat) := [(43412, 22123), (41368, 20071), (43396, 22139), (35204, 30331), (6532, 50787), (253, 18178), (2301, 18178), (4349, 18178), (8445, 18178), (41372, 16449), (33021, 18178), (41372, 16451), (761, 22790), (749, 57618), (41372, 16483), (765, 16642), (765, 17666), (765, 22786), (765, 20738), (765, 57602), (509, 16386), (765, 49410), (41372, 16963), (509, 16898), (1273, 23302), (1261, 58130), (41372, 16995), (1277, 17154), (1277, 23298), (1277, 21250), (1277, 58114), (1277, 49922)]
private def lf_8 : List (Nat × Nat) := [(33176, 32359)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 92 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 92
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 1 (extend g_0 15 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 15 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 8 (extend g_s1 7 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_s1 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 10 (extend g_s1 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 11 (extend g_s1 7 10) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 7 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 13 (extend g_s2 13 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 33 (extend g_s2 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 38 (extend g_s2 13 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 58 (extend g_s2 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 63 (extend g_s2 13 8) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 13 _ sub' cert_5
  · exact good_sound (a := 489) (b := 32278) sub' (by decide)
  · exact good_sound (a := 489) (b := 32278) sub' (by decide)
  · exact sound deg 4 33 _ sub' cert_6
  · exact good_sound (a := 489) (b := 32278) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 38 _ sub' cert_7
  · exact sound deg 4 58 _ sub' cert_8
  · exact sound deg 5 63 _ sub' cert_9
  · exact good_sound (a := 489) (b := 32278) sub' (by decide)
  · exact good_sound (a := 489) (b := 32278) sub' (by decide)
  · exact good_sound (a := 489) (b := 32278) sub' (by decide)
  · exact good_sound (a := 489) (b := 32278) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 489) (b := 32278) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 449) (b := 65086) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 41425) (b := 24110) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 448) (b := 65087) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 384) (b := 65151) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_3
  · exact sound deg 2 11 _ sub' cert_4
  · exact good_sound (a := 47569) (b := 17966) sub' (by decide)
  · exact good_sound (a := 45521) (b := 20014) sub' (by decide)
  · exact good_sound (a := 41409) (b := 24126) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 33217) (b := 32318) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 74 (extend g_0 15 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 80 (extend g_0 15 8) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact sound deg 4 74 _ sub' cert_10
  · exact sound deg 5 80 _ sub' cert_11
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact good_sound (a := 489) (b := 65046) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30250

theorem PEqualNP.Outside.L_lib_30250 : let N : List (List ℕ) := [[1, 6], [7, 9], [3, 11], [4, 5], [5, 13], [0, 14], [1, 8], [2, 3], [1, 7], [7, 10], [2, 7], [3, 12], [3, 4], [5, 15], [0, 1], [0, 5]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30250.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

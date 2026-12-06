import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30514

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 12], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 17 && b.testBit 18 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 17 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [63, 0, 0, 63, 63, 63, 63, 63, 63, 63, 63, 0, 64, 65, 66, 67, 68, 63, 1, 2, 69, 70, 71, 72]), (2, [0, 73, 0, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 0, 89, 90, 91, 92, 93]), (2, [0, 73, 0, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 0, 3, 28, 91, 92, 93]), (10, [94, 4, 0, 94, 94, 94, 94, 94, 94, 94, 0, 0, 95, 96, 97, 98, 99, 94, 100, 16, 101, 102, 103, 104]), (18, [0, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 5, 0, 0, 12, 121, 122, 123]), (23, [0, 0, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 6, 7, 134, 135, 136, 137, 138, 138, 138, 138, 138, 0]), (1, [139, 0, 0, 140, 141, 142, 143, 144, 145, 146, 147, 148, 0, 149, 150, 151, 152, 139, 153, 153, 153, 153, 153, 153]), (12, [154, 154, 0, 155, 156, 157, 158, 159, 160, 161, 162, 163, 0, 0, 8, 164, 165, 154, 166, 166, 166, 166, 166, 166]), (13, [0, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 0, 0, 9, 179, 180, 181, 181, 181, 181, 181, 181]), (14, [182, 182, 0, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 0, 0, 10, 182, 193, 193, 193, 193, 193, 193]), (15, [0, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 206, 0, 0, 11, 206, 206, 206, 206, 206, 206]), (16, [207, 208, 0, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 219, 219, 0, 0, 219, 219, 219, 219, 219, 219]), (19, [220, 0, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 220, 236, 0, 0, 13, 237, 238]), (20, [0, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 256, 0, 0, 14, 257]), (21, [258, 0, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 258, 274, 274, 274, 0, 0, 15]), (22, [0, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 292, 292, 292, 0, 0]), (18, [0, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 17, 0, 0, 24, 121, 122, 123]), (23, [0, 0, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 18, 19, 134, 135, 136, 137, 138, 138, 138, 138, 138, 0]), (1, [139, 0, 0, 140, 141, 142, 143, 144, 145, 146, 293, 148, 0, 149, 150, 151, 152, 139, 153, 153, 153, 153, 153, 153]), (12, [154, 154, 0, 155, 156, 157, 158, 159, 160, 161, 294, 163, 0, 0, 20, 164, 165, 154, 166, 166, 166, 166, 166, 166]), (13, [0, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 0, 0, 21, 179, 180, 181, 181, 181, 181, 181, 181]), (14, [182, 182, 0, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 0, 0, 22, 182, 193, 193, 193, 193, 193, 193]), (15, [0, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 206, 0, 0, 23, 206, 206, 206, 206, 206, 206]), (16, [207, 208, 0, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 219, 219, 0, 0, 219, 219, 219, 219, 219, 219]), (19, [295, 0, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 295, 236, 0, 0, 25, 237, 238]), (20, [0, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 256, 0, 0, 26, 257]), (21, [258, 0, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 258, 274, 274, 274, 0, 0, 27]), (22, [0, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 292, 292, 292, 0, 0]), (10, [94, 29, 0, 94, 94, 94, 94, 94, 94, 94, 0, 0, 95, 96, 97, 98, 99, 94, 296, 46, 101, 102, 103, 104]), (18, [0, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 30, 0, 0, 42, 121, 122, 123]), (19, [297, 0, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 298, 299, 233, 234, 235, 31, 236, 0, 0, 39, 300, 301]), (17, [0, 302, 0, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 0, 32, 317, 318, 319, 320, 321])]
private def br_1 : List (Nat × List Nat) := [(23, [0, 0, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 33, 34, 134, 135, 136, 322, 138, 138, 138, 138, 138, 0]), (1, [139, 0, 0, 140, 141, 142, 143, 144, 145, 146, 147, 148, 0, 149, 150, 151, 152, 139, 153, 153, 153, 153, 153, 153]), (12, [154, 154, 0, 155, 156, 157, 158, 159, 160, 161, 162, 163, 0, 0, 35, 164, 165, 154, 166, 166, 166, 166, 166, 166]), (13, [0, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 0, 0, 36, 179, 323, 181, 181, 181, 181, 181, 181]), (14, [182, 182, 0, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 0, 0, 37, 182, 193, 193, 193, 193, 193, 193]), (15, [0, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 206, 0, 0, 38, 206, 206, 206, 206, 206, 206]), (16, [324, 208, 0, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 219, 219, 0, 0, 219, 219, 219, 219, 219, 219]), (20, [0, 325, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 326, 327, 252, 253, 254, 328, 256, 256, 0, 0, 40, 329]), (21, [330, 0, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 331, 332, 271, 272, 273, 333, 274, 274, 274, 0, 0, 41]), (22, [0, 334, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 335, 336, 288, 289, 290, 337, 292, 292, 292, 292, 0, 0]), (19, [220, 0, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 220, 236, 0, 0, 43, 237, 238]), (20, [0, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 328, 256, 256, 0, 0, 44, 257]), (21, [258, 0, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 258, 274, 274, 274, 0, 0, 45]), (22, [0, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 337, 292, 292, 292, 292, 0, 0]), (18, [0, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 47, 0, 0, 59, 121, 122, 123]), (19, [297, 0, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 298, 299, 233, 234, 235, 48, 236, 0, 0, 56, 300, 301]), (17, [0, 302, 0, 338, 339, 305, 306, 307, 308, 309, 340, 311, 312, 313, 314, 315, 316, 0, 49, 317, 318, 319, 320, 321]), (23, [0, 0, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 50, 51, 134, 135, 136, 322, 138, 138, 138, 138, 138, 0]), (1, [139, 0, 0, 140, 141, 142, 143, 144, 145, 146, 293, 148, 0, 149, 150, 151, 152, 139, 153, 153, 153, 153, 153, 153]), (12, [154, 154, 0, 155, 156, 157, 158, 159, 160, 161, 294, 163, 0, 0, 52, 164, 165, 154, 166, 166, 166, 166, 166, 166]), (13, [0, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 0, 0, 53, 179, 323, 181, 181, 181, 181, 181, 181]), (14, [182, 182, 0, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 0, 0, 54, 182, 193, 193, 193, 193, 193, 193]), (15, [0, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 206, 0, 0, 55, 206, 206, 206, 206, 206, 206]), (16, [324, 208, 0, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 219, 219, 0, 0, 219, 219, 219, 219, 219, 219]), (20, [0, 325, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 326, 327, 252, 253, 254, 328, 256, 256, 0, 0, 57, 329]), (21, [330, 0, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 331, 332, 271, 272, 273, 333, 274, 274, 274, 0, 0, 58]), (22, [0, 334, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 335, 336, 288, 289, 290, 337, 292, 292, 292, 292, 0, 0]), (19, [295, 0, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 295, 236, 0, 0, 60, 237, 238]), (20, [0, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 328, 256, 256, 0, 0, 61, 257]), (21, [258, 0, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 258, 274, 274, 274, 0, 0, 62]), (22, [0, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 337, 292, 292, 292, 292, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(135161, 16642054), (147449, 16515078), (143353, 16519174), (184313, 16519174), (167929, 16543750), (200697, 16543750), (1183737, 913414), (6426617, 913414), (4329465, 4059142), (8523769, 4059142), (131078, 16519161), (131100, 16576515), (131092, 16576523), (131172, 16576523), (131140, 16576571), (131460, 16576571), (131332, 16576763), (132612, 16576763), (132100, 16577531), (133124, 16577531), (135172, 16519161), (155652, 16519161), (147460, 16531451), (229380, 16531451), (196612, 16580603), (131076, 16580603), (655366, 266233), (3276806, 266233), (2228230, 1839097), (12713990, 1839097), (8519686, 8130553), (133113, 16642054)]
private def lf_1 : List (Nat × Nat) := [(145401, 16515078), (141305, 16519174), (182265, 16519174), (165881, 16543750), (198649, 16543750), (655366, 264185), (1181689, 913414), (6424569, 913414), (4327417, 4059142), (8521721, 4059142), (1708025, 389126), (143363, 262148), (143363, 266236), (143363, 266228), (143363, 266212), (143363, 266180), (143363, 266116), (143363, 265988), (143363, 265732), (143363, 265220), (143363, 264196), (1708025, 389124), (1708025, 385028), (143363, 376836), (143363, 360452), (143363, 327684), (1708025, 15069190), (1708025, 12972038), (1708025, 8777734), (143363, 16515076), (131079, 16519160), (131079, 16519152)]
private def lf_2 : List (Nat × Nat) := [(131079, 16519136), (131079, 16519104), (131079, 16519040), (131079, 16518912), (131079, 16518656), (131079, 16518144), (131079, 16517120), (143363, 16629764), (143363, 16613380), (143363, 16580612), (16384004, 327675), (131079, 16515072), (131075, 16642052), (131083, 16642052), (131123, 16642052), (131107, 16642052), (131267, 16642052), (131203, 16642052), (131843, 16642052), (131587, 16642052), (132099, 16642052), (133123, 16642052), (139267, 16519172), (180227, 16519172), (163843, 16543748), (196611, 16543748), (131101, 16515074), (135171, 16637956), (135179, 16637956), (135219, 16637956), (135203, 16637956), (135363, 16637956)]
private def lf_3 : List (Nat × Nat) := [(135299, 16637956), (135939, 16637956), (135683, 16637956), (136195, 16637956), (137219, 16637956), (167939, 16539652), (200707, 16539652), (131101, 16519170), (131101, 16527362), (184323, 16523268), (131079, 16527352), (131079, 16527344), (131079, 16527328), (131079, 16527296), (131079, 16527232), (131079, 16527104), (131079, 16526848), (131079, 16526336), (131079, 16525312), (131079, 16527360), (184323, 16588804), (16392196, 319483), (131079, 16523264), (151555, 16621572), (131079, 16543736), (131079, 16543728), (131079, 16543712), (131079, 16543680), (131079, 16543616), (131079, 16543488), (131079, 16543232), (131079, 16542720)]
private def lf_4 : List (Nat × Nat) := [(131079, 16541696), (131079, 16543744), (131079, 16539648), (131101, 16576514), (217091, 16556036), (131079, 16576504), (131079, 16576496), (131079, 16576480), (131079, 16576448), (131079, 16576384), (131079, 16576256), (131079, 16576000), (131079, 16575488), (131079, 16574464), (131079, 16576512), (131079, 16572416), (16424964, 352251), (131101, 16642050), (131079, 16642040), (131079, 16642032), (131079, 16642016), (131079, 16641984), (131079, 16641920), (131079, 16641792), (131079, 16641536), (131079, 16641024), (131079, 16640000), (131079, 16642048), (131079, 16637952), (659449, 16117766), (143363, 786436), (131079, 790520)]
private def lf_5 : List (Nat × Nat) := [(131079, 790512), (131079, 790496), (131079, 790464), (131079, 790400), (131079, 790272), (131079, 790016), (131079, 789504), (131079, 788480), (671737, 15990790), (667641, 15994886), (143363, 901124), (143363, 884740), (143363, 851972), (131079, 786432), (4853753, 3534854), (9048057, 3534854), (6950905, 1437702), (143363, 1835012), (131079, 1839096), (131079, 1839088), (131079, 1839072), (131079, 1839040), (131079, 1838976), (131079, 1838848), (131079, 1838592), (131079, 1838080), (131079, 1837056), (6950905, 1437700), (6950905, 1433604), (143363, 1949700), (143363, 1933316), (143363, 1900548)]
private def lf_6 : List (Nat × Nat) := [(1703940, 327675), (131079, 1835008), (6950905, 9826310), (2756601, 14020614), (143363, 3932164), (131079, 3936248), (131079, 3936240), (131079, 3936224), (131079, 3936192), (131079, 3936128), (131079, 3936000), (131079, 3935744), (131079, 3935232), (131079, 3934208), (2768889, 13893638), (2764793, 13897734), (143363, 4046852), (143363, 4030468), (143363, 3997700), (131079, 3932160), (11145209, 5632006), (143363, 8126468), (131079, 8130552), (131079, 8130544), (131079, 8130528), (131079, 8130496), (131079, 8130432), (131079, 8130304), (131079, 8130048), (131079, 8129536), (131079, 8128512), (11145209, 5632004)]
private def lf_7 : List (Nat × Nat) := [(11145209, 5627908), (143363, 8241156), (143363, 8224772), (143363, 8192004), (5898244, 327675), (131079, 8126464), (134147, 16642052), (138243, 16637956), (657401, 16117766), (3276806, 264185), (3276806, 790521), (3276806, 851961), (3276806, 847865), (3276806, 13373433), (3276806, 9179129), (258050, 16519165), (659448, 16117767), (659440, 16117775), (258082, 16515101), (258242, 16515101), (258178, 16515197), (258818, 16515197), (258562, 16515581), (259074, 16515581), (657408, 16119807), (258048, 16519167), (253952, 16523263), (245760, 16531455), (229376, 16547839), (196608, 16580607), (655360, 16121855), (3403778, 266237)]
private def lf_8 : List (Nat × Nat) := [(2355202, 1839101), (12840962, 1839101), (8646658, 8130557), (15859716, 851963), (15867908, 843771), (15900676, 876539), (1179654, 15470585), (1183748, 15470585), (1204228, 15470585), (1179652, 15532027), (9568262, 7081977), (13762566, 2887673), (13762566, 2949113), (13762566, 2945017), (3276804, 851963), (5373958, 11276281), (5378052, 11276281), (5398532, 11276281), (5373956, 11337723), (657400, 16117767), (657392, 16117775), (656384, 16118783)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 63 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 63
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 11 18) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 19

private def g_s2 : Graph := extend g_s1 2 19

private def g_s3 : Graph := extend g_s2 10 1

private def g_s4 : Graph := extend g_s3 18 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 6 (extend g_s4 23 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 7 (extend g_s4 23 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 23 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 143363) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519160) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519152) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519136) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519104) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519040) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518912) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518656) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518144) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16517120) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_1
  · exact sound deg 6 7 _ sub' cert_2
  · exact good_sound (a := 143363) (b := 16629764) sub' (by decide)
  · exact good_sound (a := 143363) (b := 16613380) sub' (by decide)
  · exact good_sound (a := 143363) (b := 16580612) sub' (by decide)
  · exact good_sound (a := 16384004) (b := 327675) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 12 (extend g_s3 18 20) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1708025) (b := 389126) sub' (by decide)
  · exact good_sound (a := 143363) (b := 262148) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266236) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266228) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266212) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266180) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266116) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265988) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265732) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265220) sub' (by decide)
  · exact good_sound (a := 143363) (b := 264196) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 389124) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 385028) sub' (by decide)
  · exact good_sound (a := 143363) (b := 376836) sub' (by decide)
  · exact good_sound (a := 143363) (b := 360452) sub' (by decide)
  · exact good_sound (a := 143363) (b := 327684) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 12 _ sub' cert_3
  · exact good_sound (a := 1708025) (b := 15069190) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 12972038) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 8777734) sub' (by decide)

private def g_s5 : Graph := extend g_s2 10 19

private def g_s6 : Graph := extend g_s5 18 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 18 (extend g_s6 23 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 19 (extend g_s6 23 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 23 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 143363) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519160) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519152) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519136) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519104) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519040) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518912) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518656) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518144) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16517120) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_4
  · exact sound deg 6 19 _ sub' cert_5
  · exact good_sound (a := 143363) (b := 16629764) sub' (by decide)
  · exact good_sound (a := 143363) (b := 16613380) sub' (by decide)
  · exact good_sound (a := 143363) (b := 16580612) sub' (by decide)
  · exact good_sound (a := 16384004) (b := 327675) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 24 (extend g_s5 18 20) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1708025) (b := 389126) sub' (by decide)
  · exact good_sound (a := 143363) (b := 262148) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266236) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266228) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266212) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266180) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266116) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265988) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265732) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265220) sub' (by decide)
  · exact good_sound (a := 143363) (b := 264196) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 389124) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 385028) sub' (by decide)
  · exact good_sound (a := 143363) (b := 376836) sub' (by decide)
  · exact good_sound (a := 143363) (b := 360452) sub' (by decide)
  · exact good_sound (a := 143363) (b := 327684) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 24 _ sub' cert_6
  · exact good_sound (a := 1708025) (b := 15069190) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 12972038) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 8777734) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 145401) (b := 16515078) sub' (by decide)
  · exact good_sound (a := 141305) (b := 16519174) sub' (by decide)
  · exact good_sound (a := 182265) (b := 16519174) sub' (by decide)
  · exact good_sound (a := 165881) (b := 16543750) sub' (by decide)
  · exact good_sound (a := 198649) (b := 16543750) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 655366) (b := 264185) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1181689) (b := 913414) sub' (by decide)
  · exact good_sound (a := 6424569) (b := 913414) sub' (by decide)
  · exact good_sound (a := 4327417) (b := 4059142) sub' (by decide)
  · exact good_sound (a := 8521721) (b := 4059142) sub' (by decide)

private def g_s7 : Graph := extend g_s1 2 20

private def g_s8 : Graph := extend g_s7 10 1

private def g_s9 : Graph := extend g_s8 18 17

private def g_s10 : Graph := extend g_s9 19 17

private def g_s11 : Graph := extend g_s10 17 18

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 33 (extend g_s11 23 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 34 (extend g_s11 23 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 23 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 143363) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519160) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519152) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519136) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519104) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519040) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518912) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518656) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518144) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16517120) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_7
  · exact sound deg 6 34 _ sub' cert_8
  · exact good_sound (a := 143363) (b := 16629764) sub' (by decide)
  · exact good_sound (a := 143363) (b := 16613380) sub' (by decide)
  · exact good_sound (a := 143363) (b := 16580612) sub' (by decide)
  · exact good_sound (a := 15859716) (b := 851963) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact absurd rfl hne

private theorem node_10 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 258050) (b := 16519165) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 659448) (b := 16117767) sub' (by decide)
  · exact good_sound (a := 659440) (b := 16117775) sub' (by decide)
  · exact good_sound (a := 258082) (b := 16515101) sub' (by decide)
  · exact good_sound (a := 258242) (b := 16515101) sub' (by decide)
  · exact good_sound (a := 258178) (b := 16515197) sub' (by decide)
  · exact good_sound (a := 258818) (b := 16515197) sub' (by decide)
  · exact good_sound (a := 258562) (b := 16515581) sub' (by decide)
  · exact good_sound (a := 259074) (b := 16515581) sub' (by decide)
  · exact good_sound (a := 657408) (b := 16119807) sub' (by decide)
  · exact good_sound (a := 258048) (b := 16519167) sub' (by decide)
  · exact good_sound (a := 253952) (b := 16523263) sub' (by decide)
  · exact good_sound (a := 245760) (b := 16531455) sub' (by decide)
  · exact good_sound (a := 229376) (b := 16547839) sub' (by decide)
  · exact good_sound (a := 196608) (b := 16580607) sub' (by decide)
  · exact absurd rfl hne
  · exact node_11 deg sub'
  · exact good_sound (a := 655360) (b := 16121855) sub' (by decide)
  · exact good_sound (a := 3403778) (b := 266237) sub' (by decide)
  · exact good_sound (a := 2355202) (b := 1839101) sub' (by decide)
  · exact good_sound (a := 12840962) (b := 1839101) sub' (by decide)
  · exact good_sound (a := 8646658) (b := 8130557) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 39 (extend g_s9 19 21) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3276806) (b := 790521) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 143363) (b := 786436) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790520) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790512) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790496) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790464) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790400) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790272) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790016) sub' (by decide)
  · exact good_sound (a := 131079) (b := 789504) sub' (by decide)
  · exact good_sound (a := 131079) (b := 788480) sub' (by decide)
  · exact good_sound (a := 3276806) (b := 851961) sub' (by decide)
  · exact good_sound (a := 3276806) (b := 847865) sub' (by decide)
  · exact good_sound (a := 143363) (b := 901124) sub' (by decide)
  · exact good_sound (a := 143363) (b := 884740) sub' (by decide)
  · exact good_sound (a := 143363) (b := 851972) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 131079) (b := 786432) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 39 _ sub' cert_9
  · exact good_sound (a := 3276806) (b := 13373433) sub' (by decide)
  · exact good_sound (a := 3276806) (b := 9179129) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 42 (extend g_s8 18 20) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1708025) (b := 389126) sub' (by decide)
  · exact good_sound (a := 143363) (b := 262148) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266236) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266228) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266212) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266180) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266116) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265988) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265732) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265220) sub' (by decide)
  · exact good_sound (a := 143363) (b := 264196) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 389124) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 385028) sub' (by decide)
  · exact good_sound (a := 143363) (b := 376836) sub' (by decide)
  · exact good_sound (a := 143363) (b := 360452) sub' (by decide)
  · exact good_sound (a := 143363) (b := 327684) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 42 _ sub' cert_10
  · exact good_sound (a := 1708025) (b := 15069190) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 12972038) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 8777734) sub' (by decide)

private def g_s12 : Graph := extend g_s7 10 19

private def g_s13 : Graph := extend g_s12 18 17

private def g_s14 : Graph := extend g_s13 19 17

private def g_s15 : Graph := extend g_s14 17 18

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 50 (extend g_s15 23 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 51 (extend g_s15 23 13) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 23 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 143363) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519160) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519152) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519136) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519104) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16519040) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518912) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518656) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16518144) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16517120) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_11
  · exact sound deg 6 51 _ sub' cert_12
  · exact good_sound (a := 143363) (b := 16629764) sub' (by decide)
  · exact good_sound (a := 143363) (b := 16613380) sub' (by decide)
  · exact good_sound (a := 143363) (b := 16580612) sub' (by decide)
  · exact good_sound (a := 15859716) (b := 851963) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact good_sound (a := 131079) (b := 16515072) sub' (by decide)
  · exact absurd rfl hne

private theorem node_14 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 258050) (b := 16519165) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 657400) (b := 16117767) sub' (by decide)
  · exact good_sound (a := 657392) (b := 16117775) sub' (by decide)
  · exact good_sound (a := 258082) (b := 16515101) sub' (by decide)
  · exact good_sound (a := 258242) (b := 16515101) sub' (by decide)
  · exact good_sound (a := 258178) (b := 16515197) sub' (by decide)
  · exact good_sound (a := 258818) (b := 16515197) sub' (by decide)
  · exact good_sound (a := 258562) (b := 16515581) sub' (by decide)
  · exact good_sound (a := 656384) (b := 16118783) sub' (by decide)
  · exact good_sound (a := 657408) (b := 16119807) sub' (by decide)
  · exact good_sound (a := 258048) (b := 16519167) sub' (by decide)
  · exact good_sound (a := 253952) (b := 16523263) sub' (by decide)
  · exact good_sound (a := 245760) (b := 16531455) sub' (by decide)
  · exact good_sound (a := 229376) (b := 16547839) sub' (by decide)
  · exact good_sound (a := 196608) (b := 16580607) sub' (by decide)
  · exact absurd rfl hne
  · exact node_15 deg sub'
  · exact good_sound (a := 655360) (b := 16121855) sub' (by decide)
  · exact good_sound (a := 3403778) (b := 266237) sub' (by decide)
  · exact good_sound (a := 2355202) (b := 1839101) sub' (by decide)
  · exact good_sound (a := 12840962) (b := 1839101) sub' (by decide)
  · exact good_sound (a := 8646658) (b := 8130557) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 56 (extend g_s13 19 21) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3276806) (b := 790521) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 143363) (b := 786436) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790520) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790512) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790496) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790464) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790400) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790272) sub' (by decide)
  · exact good_sound (a := 131079) (b := 790016) sub' (by decide)
  · exact good_sound (a := 131079) (b := 789504) sub' (by decide)
  · exact good_sound (a := 131079) (b := 788480) sub' (by decide)
  · exact good_sound (a := 3276806) (b := 851961) sub' (by decide)
  · exact good_sound (a := 3276806) (b := 847865) sub' (by decide)
  · exact good_sound (a := 143363) (b := 901124) sub' (by decide)
  · exact good_sound (a := 143363) (b := 884740) sub' (by decide)
  · exact good_sound (a := 143363) (b := 851972) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 131079) (b := 786432) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 56 _ sub' cert_13
  · exact good_sound (a := 3276806) (b := 13373433) sub' (by decide)
  · exact good_sound (a := 3276806) (b := 9179129) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 59 (extend g_s12 18 20) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1708025) (b := 389126) sub' (by decide)
  · exact good_sound (a := 143363) (b := 262148) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266236) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266228) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266212) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266180) sub' (by decide)
  · exact good_sound (a := 143363) (b := 266116) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265988) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265732) sub' (by decide)
  · exact good_sound (a := 143363) (b := 265220) sub' (by decide)
  · exact good_sound (a := 143363) (b := 264196) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 389124) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 385028) sub' (by decide)
  · exact good_sound (a := 143363) (b := 376836) sub' (by decide)
  · exact good_sound (a := 143363) (b := 360452) sub' (by decide)
  · exact good_sound (a := 143363) (b := 327684) sub' (by decide)
  · exact node_13 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 59 _ sub' cert_14
  · exact good_sound (a := 1708025) (b := 15069190) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 12972038) sub' (by decide)
  · exact good_sound (a := 1708025) (b := 8777734) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 145401) (b := 16515078) sub' (by decide)
  · exact good_sound (a := 141305) (b := 16519174) sub' (by decide)
  · exact good_sound (a := 182265) (b := 16519174) sub' (by decide)
  · exact good_sound (a := 165881) (b := 16543750) sub' (by decide)
  · exact good_sound (a := 198649) (b := 16543750) sub' (by decide)
  · exact good_sound (a := 133113) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 3276806) (b := 264185) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 1181689) (b := 913414) sub' (by decide)
  · exact good_sound (a := 6424569) (b := 913414) sub' (by decide)
  · exact good_sound (a := 4327417) (b := 4059142) sub' (by decide)
  · exact good_sound (a := 8521721) (b := 4059142) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 131078) (b := 16519161) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 131100) (b := 16576515) sub' (by decide)
  · exact good_sound (a := 131092) (b := 16576523) sub' (by decide)
  · exact good_sound (a := 131172) (b := 16576523) sub' (by decide)
  · exact good_sound (a := 131140) (b := 16576571) sub' (by decide)
  · exact good_sound (a := 131460) (b := 16576571) sub' (by decide)
  · exact good_sound (a := 131332) (b := 16576763) sub' (by decide)
  · exact good_sound (a := 132612) (b := 16576763) sub' (by decide)
  · exact good_sound (a := 132100) (b := 16577531) sub' (by decide)
  · exact good_sound (a := 133124) (b := 16577531) sub' (by decide)
  · exact good_sound (a := 135172) (b := 16519161) sub' (by decide)
  · exact good_sound (a := 155652) (b := 16519161) sub' (by decide)
  · exact good_sound (a := 147460) (b := 16531451) sub' (by decide)
  · exact good_sound (a := 229380) (b := 16531451) sub' (by decide)
  · exact good_sound (a := 196612) (b := 16580603) sub' (by decide)
  · exact good_sound (a := 131076) (b := 16580603) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact node_7 deg sub'
  · exact good_sound (a := 2228230) (b := 1839097) sub' (by decide)
  · exact good_sound (a := 12713990) (b := 1839097) sub' (by decide)
  · exact good_sound (a := 8519686) (b := 8130553) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 147449) (b := 16515078) sub' (by decide)
  · exact good_sound (a := 143353) (b := 16519174) sub' (by decide)
  · exact good_sound (a := 184313) (b := 16519174) sub' (by decide)
  · exact good_sound (a := 167929) (b := 16543750) sub' (by decide)
  · exact good_sound (a := 200697) (b := 16543750) sub' (by decide)
  · exact good_sound (a := 135161) (b := 16642054) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 1183737) (b := 913414) sub' (by decide)
  · exact good_sound (a := 6426617) (b := 913414) sub' (by decide)
  · exact good_sound (a := 4329465) (b := 4059142) sub' (by decide)
  · exact good_sound (a := 8523769) (b := 4059142) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30514

theorem PEqualNP.Outside.L_lib_30514 : let N : List (List ℕ) := [[1, 3], [2, 12], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30514.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

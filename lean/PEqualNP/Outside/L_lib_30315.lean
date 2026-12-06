import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30315

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 6], [4, 8], [3, 10], [1, 11], [5, 8], [0, 2], [2, 7], [3, 9], [5, 13], [2, 3], [1, 3], [1, 12], [1, 4], [0, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [133, 1, 0, 0, 5, 40, 133, 133, 133, 0, 78, 82, 118, 133]), (1, [134, 0, 135, 2, 0, 136, 137, 138, 0, 139, 140, 3, 4, 141]), (10, [142, 0, 142, 0, 143, 142, 142, 142, 142, 142, 0, 144, 145, 142]), (3, [146, 0, 146, 0, 147, 146, 146, 146, 146, 146, 146, 0, 148, 146]), (11, [149, 0, 149, 149, 150, 149, 149, 149, 149, 149, 149, 0, 0, 149]), (12, [151, 0, 6, 151, 0, 12, 151, 151, 151, 151, 29, 151, 0, 151]), (1, [7, 0, 152, 153, 0, 154, 8, 9, 0, 155, 140, 156, 157, 10]), (5, [0, 158, 0, 159, 160, 0, 161, 162, 163, 164, 165, 166, 167, 163]), (5, [0, 158, 0, 168, 158, 0, 169, 170, 171, 172, 165, 173, 174, 171]), (5, [0, 158, 0, 175, 158, 0, 169, 170, 176, 172, 165, 177, 178, 176]), (5, [0, 158, 0, 179, 158, 0, 169, 170, 180, 172, 165, 181, 182, 11]), (4, [183, 184, 185, 186, 0, 0, 187, 188, 0, 189, 190, 191, 192, 193]), (4, [194, 184, 195, 13, 0, 0, 196, 197, 0, 189, 190, 15, 19, 193]), (10, [198, 0, 198, 0, 14, 198, 198, 198, 198, 198, 0, 199, 200, 198]), (1, [201, 0, 152, 143, 0, 154, 202, 203, 0, 204, 140, 205, 206, 207]), (3, [208, 0, 208, 0, 16, 208, 208, 208, 208, 208, 208, 0, 209, 208]), (10, [210, 0, 210, 0, 17, 210, 210, 210, 210, 210, 0, 18, 211, 210]), (1, [212, 0, 213, 144, 0, 214, 215, 216, 0, 217, 140, 147, 218, 219]), (1, [212, 0, 213, 144, 0, 214, 215, 216, 0, 217, 140, 147, 218, 219]), (11, [220, 0, 220, 220, 20, 220, 220, 220, 220, 220, 220, 0, 0, 220]), (3, [221, 0, 221, 0, 21, 221, 221, 221, 221, 221, 221, 0, 25, 221]), (10, [222, 0, 222, 0, 22, 222, 222, 222, 222, 222, 0, 23, 24, 222]), (1, [223, 0, 224, 145, 0, 225, 226, 227, 0, 228, 140, 148, 150, 229]), (1, [212, 0, 224, 144, 0, 225, 215, 216, 0, 217, 140, 148, 150, 219]), (1, [223, 0, 224, 145, 0, 225, 226, 227, 0, 228, 140, 148, 150, 229]), (10, [222, 0, 222, 0, 26, 222, 222, 222, 222, 222, 0, 27, 28, 222]), (1, [223, 0, 224, 145, 0, 225, 226, 227, 0, 228, 140, 148, 150, 229]), (1, [212, 0, 224, 144, 0, 225, 215, 216, 0, 217, 140, 148, 150, 219]), (1, [223, 0, 224, 145, 0, 225, 226, 227, 0, 228, 140, 148, 150, 229]), (1, [30, 0, 152, 153, 0, 154, 32, 34, 0, 155, 140, 156, 157, 36]), (5, [0, 158, 0, 159, 160, 0, 161, 162, 163, 164, 31, 166, 167, 163]), (2, [230, 230, 0, 0, 231, 232, 233, 234, 232, 235, 0, 236, 237, 238])]
private def br_1 : List (Nat × List Nat) := [(5, [0, 158, 0, 168, 158, 0, 169, 170, 171, 172, 33, 173, 174, 171]), (2, [239, 240, 0, 0, 240, 240, 239, 239, 239, 239, 0, 241, 242, 239]), (2, [243, 240, 0, 0, 240, 240, 243, 35, 243, 244, 0, 245, 246, 243]), (5, [0, 158, 0, 247, 158, 0, 169, 170, 176, 172, 239, 248, 249, 176]), (8, [250, 37, 251, 252, 253, 0, 254, 255, 0, 256, 252, 252, 252, 0]), (5, [0, 158, 0, 179, 158, 0, 169, 170, 180, 172, 38, 181, 182, 39]), (2, [239, 240, 0, 0, 240, 240, 239, 239, 239, 239, 0, 257, 258, 239]), (4, [183, 184, 185, 186, 0, 0, 187, 188, 0, 189, 259, 191, 192, 193]), (12, [151, 0, 41, 151, 0, 51, 151, 151, 151, 151, 66, 151, 0, 151]), (1, [42, 0, 260, 261, 0, 136, 43, 44, 0, 155, 140, 262, 263, 45]), (5, [0, 158, 0, 159, 160, 0, 264, 265, 163, 266, 165, 166, 167, 163]), (5, [0, 158, 0, 168, 158, 0, 169, 170, 171, 172, 165, 173, 174, 171]), (5, [0, 158, 0, 175, 158, 0, 169, 170, 176, 172, 165, 177, 178, 176]), (5, [0, 158, 0, 179, 158, 0, 169, 170, 180, 172, 165, 181, 182, 46]), (4, [183, 184, 267, 268, 0, 0, 187, 188, 0, 269, 190, 270, 271, 47]), (8, [272, 48, 273, 273, 274, 0, 275, 276, 0, 277, 273, 273, 273, 0]), (13, [0, 278, 279, 279, 280, 0, 49, 50, 281, 282, 279, 279, 279, 0]), (0, [0, 283, 0, 284, 283, 283, 0, 285, 286, 287, 288, 289, 290, 286]), (6, [291, 291, 0, 292, 291, 291, 0, 0, 293, 294, 295, 296, 297, 293]), (1, [52, 0, 260, 261, 0, 136, 56, 57, 0, 155, 140, 262, 263, 58]), (13, [0, 53, 298, 299, 300, 0, 301, 302, 303, 304, 305, 306, 307, 0]), (5, [0, 54, 0, 159, 160, 0, 264, 265, 163, 266, 55, 166, 167, 163]), (10, [308, 0, 309, 0, 201, 309, 308, 308, 309, 310, 0, 212, 223, 309]), (2, [230, 230, 0, 0, 231, 232, 233, 234, 232, 235, 0, 236, 237, 238]), (5, [0, 311, 0, 168, 312, 0, 311, 313, 171, 314, 315, 173, 174, 171]), (5, [0, 316, 0, 175, 317, 0, 311, 316, 176, 318, 319, 177, 178, 176]), (8, [320, 59, 321, 322, 253, 0, 323, 324, 0, 325, 326, 327, 328, 0]), (5, [0, 60, 0, 179, 329, 0, 330, 331, 180, 332, 61, 181, 182, 62]), (10, [308, 0, 308, 0, 207, 333, 308, 308, 308, 308, 0, 219, 229, 308]), (2, [239, 238, 0, 0, 334, 335, 239, 239, 239, 239, 0, 257, 258, 239]), (4, [183, 184, 267, 268, 0, 0, 187, 188, 0, 269, 190, 270, 271, 63]), (13, [0, 278, 336, 337, 280, 0, 64, 65, 281, 338, 339, 340, 341, 0])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 342, 0, 343, 342, 344, 0, 345, 286, 346, 347, 348, 349, 286]), (6, [293, 350, 0, 351, 350, 352, 0, 0, 293, 353, 354, 355, 356, 293]), (1, [67, 0, 260, 261, 0, 136, 69, 70, 0, 155, 140, 262, 263, 71]), (5, [0, 158, 0, 159, 160, 0, 264, 265, 163, 266, 68, 166, 167, 163]), (2, [230, 230, 0, 0, 231, 232, 233, 234, 232, 235, 0, 236, 237, 238]), (5, [0, 158, 0, 168, 158, 0, 169, 170, 171, 172, 315, 173, 174, 171]), (5, [0, 158, 0, 175, 158, 0, 169, 170, 176, 172, 319, 177, 178, 176]), (8, [320, 72, 251, 252, 253, 0, 323, 324, 0, 325, 252, 252, 252, 0]), (5, [0, 158, 0, 179, 158, 0, 169, 170, 180, 172, 73, 181, 182, 74]), (2, [239, 240, 0, 0, 240, 240, 239, 239, 239, 239, 0, 257, 258, 239]), (4, [183, 184, 267, 268, 0, 0, 187, 188, 0, 269, 357, 270, 271, 75]), (13, [0, 278, 279, 358, 280, 0, 76, 77, 281, 282, 358, 358, 358, 0]), (0, [0, 283, 0, 284, 283, 283, 0, 285, 286, 287, 359, 289, 290, 286]), (6, [291, 291, 0, 292, 291, 291, 0, 0, 293, 360, 361, 296, 297, 293]), (1, [362, 0, 135, 79, 0, 136, 363, 364, 0, 365, 140, 80, 81, 366]), (10, [142, 0, 142, 0, 143, 142, 142, 142, 142, 142, 0, 144, 145, 142]), (3, [146, 0, 146, 0, 147, 146, 146, 146, 146, 146, 146, 0, 148, 146]), (11, [149, 0, 149, 149, 150, 149, 149, 149, 149, 149, 149, 0, 0, 149]), (12, [367, 0, 83, 151, 0, 107, 367, 367, 367, 367, 114, 367, 0, 367]), (11, [368, 0, 84, 369, 90, 96, 368, 368, 368, 368, 102, 0, 0, 368]), (1, [85, 0, 213, 370, 0, 214, 86, 87, 0, 155, 140, 88, 149, 89]), (3, [371, 0, 372, 0, 373, 372, 371, 371, 372, 371, 372, 0, 374, 372]), (3, [371, 0, 375, 0, 376, 375, 371, 371, 371, 371, 375, 0, 377, 371]), (3, [371, 0, 378, 0, 379, 378, 371, 371, 371, 371, 378, 0, 380, 371]), (3, [146, 0, 146, 0, 147, 146, 146, 146, 146, 146, 146, 0, 148, 146]), (3, [371, 0, 381, 0, 382, 381, 371, 371, 371, 371, 381, 0, 383, 371]), (1, [91, 0, 213, 370, 0, 214, 92, 93, 0, 155, 140, 94, 150, 95]), (3, [371, 0, 372, 0, 373, 372, 371, 371, 372, 371, 372, 0, 374, 372]), (3, [371, 0, 375, 0, 376, 375, 371, 371, 371, 371, 375, 0, 377, 371]), (3, [371, 0, 378, 0, 379, 378, 371, 371, 371, 371, 378, 0, 380, 371]), (3, [146, 0, 146, 0, 147, 146, 146, 146, 146, 146, 146, 0, 148, 146]), (3, [371, 0, 381, 0, 382, 381, 371, 371, 371, 371, 381, 0, 383, 371])]
private def br_3 : List (Nat × List Nat) := [(1, [97, 0, 213, 370, 0, 214, 98, 99, 0, 155, 140, 100, 149, 101]), (3, [371, 0, 372, 0, 373, 372, 371, 371, 372, 371, 372, 0, 374, 372]), (3, [371, 0, 375, 0, 376, 375, 371, 371, 371, 371, 375, 0, 377, 371]), (3, [371, 0, 378, 0, 379, 378, 371, 371, 371, 371, 378, 0, 380, 371]), (3, [146, 0, 146, 0, 147, 146, 146, 146, 146, 146, 146, 0, 148, 146]), (3, [371, 0, 381, 0, 382, 381, 371, 371, 371, 371, 381, 0, 383, 371]), (10, [384, 0, 103, 0, 104, 105, 384, 384, 384, 384, 0, 384, 106, 384]), (1, [309, 0, 213, 144, 0, 214, 385, 386, 0, 387, 140, 388, 149, 333]), (1, [201, 0, 389, 144, 0, 390, 202, 203, 0, 204, 140, 205, 150, 207]), (1, [309, 0, 389, 144, 0, 214, 385, 386, 0, 387, 140, 388, 149, 333]), (1, [223, 0, 389, 144, 0, 390, 226, 227, 0, 228, 140, 391, 149, 229]), (3, [371, 0, 108, 0, 109, 110, 371, 371, 371, 371, 111, 0, 112, 371]), (1, [372, 0, 213, 370, 0, 214, 375, 378, 0, 392, 140, 146, 393, 381]), (1, [373, 0, 213, 370, 0, 214, 376, 379, 0, 394, 140, 147, 218, 382]), (1, [372, 0, 213, 370, 0, 214, 375, 378, 0, 392, 140, 146, 393, 381]), (1, [372, 0, 213, 370, 0, 214, 375, 378, 0, 392, 140, 146, 393, 381]), (1, [374, 0, 213, 370, 0, 214, 377, 380, 0, 395, 140, 148, 113, 383]), (11, [149, 0, 149, 149, 150, 149, 149, 149, 149, 149, 149, 0, 0, 149]), (10, [396, 0, 115, 0, 116, 117, 396, 396, 396, 396, 0, 396, 396, 396]), (1, [309, 0, 213, 144, 0, 214, 385, 386, 0, 387, 140, 388, 397, 333]), (1, [201, 0, 389, 144, 0, 390, 202, 203, 0, 204, 140, 205, 206, 207]), (1, [309, 0, 389, 144, 0, 214, 385, 386, 0, 387, 140, 388, 397, 333]), (12, [398, 0, 119, 151, 0, 124, 398, 398, 398, 398, 129, 367, 0, 398]), (11, [369, 0, 120, 369, 121, 122, 369, 369, 369, 369, 123, 0, 0, 369]), (1, [399, 0, 224, 400, 0, 225, 401, 402, 0, 403, 140, 404, 149, 405]), (1, [406, 0, 224, 400, 0, 225, 407, 408, 0, 409, 140, 404, 150, 410]), (1, [399, 0, 224, 400, 0, 225, 401, 402, 0, 403, 140, 404, 149, 405]), (1, [399, 0, 224, 400, 0, 225, 401, 402, 0, 403, 140, 404, 149, 405]), (11, [369, 0, 125, 369, 126, 127, 369, 369, 369, 369, 128, 0, 0, 369]), (1, [399, 0, 224, 400, 0, 225, 401, 402, 0, 403, 140, 404, 149, 405]), (1, [406, 0, 224, 400, 0, 225, 407, 408, 0, 409, 140, 404, 150, 410]), (1, [399, 0, 224, 400, 0, 225, 401, 402, 0, 403, 140, 404, 149, 405])]
private def br_4 : List (Nat × List Nat) := [(1, [399, 0, 224, 400, 0, 225, 401, 402, 0, 403, 140, 404, 149, 405]), (10, [411, 0, 130, 0, 131, 132, 411, 411, 411, 411, 0, 396, 411, 411]), (1, [309, 0, 224, 145, 0, 225, 385, 386, 0, 387, 140, 391, 397, 333]), (1, [201, 0, 412, 145, 0, 413, 202, 203, 0, 204, 140, 391, 206, 207]), (1, [309, 0, 412, 145, 0, 225, 385, 386, 0, 387, 140, 391, 397, 333])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(62, 9153), (707, 15676), (1030, 15353), (1062, 15321), (706, 15677), (642, 15741), (514, 15869), (1026, 15357), (8899, 7484), (10, 10213), (10, 10229), (10, 16373), (10, 14325), (2050, 10221), (2050, 10237), (2050, 14333), (4098, 12269), (4098, 12285), (1078, 15305), (14, 9201), (10, 9201), (46, 9169), (1542, 14841), (2050, 9201), (4098, 9201), (50, 16333), (1031, 14648), (15, 8496), (15, 9200), (15, 9136), (15, 8480), (15, 9008)]
private def lf_1 : List (Nat × Nat) := [(1074, 15309), (15, 14640), (15, 12592), (1094, 14648), (754, 15629), (690, 15693), (78, 8480), (562, 15821), (78, 14640), (78, 12592), (1670, 14648), (138, 8480), (138, 14640), (138, 12592), (9223, 6456), (8207, 288), (8207, 6448), (8207, 4400), (31, 8480), (18, 16365), (30, 8480), (26, 8480), (94, 8480), (154, 8480), (530, 15853), (1042, 15341), (2066, 8480), (4114, 8480), (8915, 7468), (723, 15660), (1046, 15337), (722, 15661)]
private def lf_2 : List (Nat × Nat) := [(658, 15725), (26, 10213), (26, 16357), (26, 14309), (203, 9524), (202, 9525), (138, 9589), (522, 9589), (2050, 10229), (4098, 10229), (8395, 1332), (2066, 10221), (2066, 14317), (2066, 10213), (2066, 14309), (203, 15668), (14, 15345), (46, 15313), (202, 15669), (138, 15733), (522, 15733), (4098, 10237), (8395, 7476), (4114, 12269), (4114, 10221), (4114, 10213), (203, 13620), (14, 13297), (46, 13265), (202, 13621), (138, 13685), (522, 13685)]
private def lf_3 : List (Nat × Nat) := [(8395, 5428), (7, 15672), (203, 8500), (203, 8484), (71, 15672), (647, 15672), (519, 15672), (203, 14644), (203, 12596), (8199, 7480), (1074, 9157), (54, 16329), (202, 14645), (202, 12597), (138, 8549), (566, 15817), (138, 14709), (138, 12661), (58, 9157), (2098, 9157), (4146, 9157), (8238, 977), (755, 7436), (755, 7432), (8207, 272), (8207, 976), (8207, 912), (8207, 784), (8395, 6452), (8395, 4404), (1042, 8480), (14, 9185)]
private def lf_4 : List (Nat × Nat) := [(10, 9185), (2050, 9185), (4098, 9185), (15, 9184), (15, 9120), (15, 8992), (30, 9185), (26, 9185), (538, 8480), (2066, 9185), (4114, 9185), (8242, 8141), (8242, 7436), (8226, 272), (8242, 8140), (8242, 8076), (8242, 7948), (8194, 8189), (755, 15628), (8210, 8173), (63, 8448), (9734, 6649), (51, 16332), (9286, 6457), (691, 15692), (62, 8449), (563, 15820), (1075, 15308), (8270, 6449), (8270, 4401), (115, 16268), (9862, 6521)]
private def lf_5 : List (Nat × Nat) := [(62, 8513), (627, 15756), (1139, 15244), (8330, 6513), (8330, 4465), (739, 15644), (1031, 14616), (15, 8464), (1031, 15320), (1031, 15256), (15, 8448), (1031, 15128), (739, 15640), (15, 14608), (15, 12560), (50, 10181), (203, 9508), (203, 10020), (738, 15645), (78, 8496), (78, 9120), (78, 8992), (1762, 14621), (674, 15709), (138, 8496), (138, 8992), (1698, 14685), (9254, 7129), (8931, 7452), (9223, 6424), (9223, 7128), (9223, 7064)]
private def lf_6 : List (Nat × Nat) := [(9223, 6936), (8931, 7448), (8207, 6416), (8207, 4368), (8207, 304), (8207, 992), (8207, 928), (8207, 800), (8395, 1316), (8395, 308), (8395, 292), (8222, 993), (8218, 993), (9750, 6633), (9234, 7149), (10258, 993), (12306, 993), (8211, 7468), (9302, 6441), (8286, 289), (8286, 929), (8286, 801), (9235, 6444), (8286, 6433), (8286, 4385), (8275, 7468), (9878, 6505), (8346, 353), (8346, 865), (9299, 6444), (8346, 6497), (8346, 4449)]
private def lf_7 : List (Nat × Nat) := [(1042, 9185), (755, 15624), (9219, 6460), (627, 15752), (9283, 6460), (1731, 14652), (1730, 14653), (1666, 14717), (1538, 14845), (9923, 6460), (62, 15297), (62, 11201), (1078, 11209), (10, 15345), (1078, 9161), (2755, 9516), (2755, 9532), (2755, 13628), (2754, 9517), (2754, 9533), (2754, 13629), (2690, 9581), (2690, 9597), (2690, 13693), (10947, 1324), (10947, 1340), (10947, 5436), (62, 12225), (202, 9509), (138, 9573), (522, 9573), (2050, 10213)]
private def lf_8 : List (Nat × Nat) := [(14, 16369), (46, 16337), (2050, 14325), (2562, 9709), (4098, 10221), (2562, 9725), (2562, 13821), (62, 16321), (4098, 10213), (62, 13249), (4803, 11564), (10, 13297), (4802, 11565), (4738, 11629), (4610, 11757), (2050, 13297), (12995, 3372), (4803, 11580), (4802, 11581), (4738, 11645), (4610, 11773), (12995, 3388), (62, 14273), (14, 14321), (46, 14289)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 133 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 133
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 9 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 6 (extend g_s1 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 12 (extend g_s1 12 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 29 (extend g_s1 12 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 6 _ sub' cert_1
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 12 _ sub' cert_2
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact sound deg 5 29 _ sub' cert_3
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)

private def g_s2 : Graph := extend g_0 9 5

private def g_s3 : Graph := extend g_s2 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 42 (extend g_s3 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 43 (extend g_s3 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 44 (extend g_s3 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 45 (extend g_s3 1 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 42 _ sub' cert_4
  · exact absurd rfl hne
  · exact good_sound (a := 14) (b := 9185) sub' (by decide)
  · exact good_sound (a := 10) (b := 9185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1062) (b := 15321) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_5
  · exact sound deg 2 44 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact good_sound (a := 1542) (b := 14841) sub' (by decide)
  · exact good_sound (a := 1026) (b := 15357) sub' (by decide)
  · exact good_sound (a := 2050) (b := 9185) sub' (by decide)
  · exact good_sound (a := 4098) (b := 9185) sub' (by decide)
  · exact sound deg 6 45 _ sub' cert_7

private def g_s4 : Graph := extend g_s2 12 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 52 (extend g_s4 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 56 (extend g_s4 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 57 (extend g_s4 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 58 (extend g_s4 1 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 52 _ sub' cert_8
  · exact absurd rfl hne
  · exact good_sound (a := 14) (b := 9185) sub' (by decide)
  · exact good_sound (a := 10) (b := 9185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1062) (b := 15321) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_9
  · exact sound deg 2 57 _ sub' cert_10
  · exact absurd (by decide) hn
  · exact good_sound (a := 1542) (b := 14841) sub' (by decide)
  · exact good_sound (a := 1026) (b := 15357) sub' (by decide)
  · exact good_sound (a := 2050) (b := 9185) sub' (by decide)
  · exact good_sound (a := 4098) (b := 9185) sub' (by decide)
  · exact sound deg 6 58 _ sub' cert_11

private def g_s5 : Graph := extend g_s2 12 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 67 (extend g_s5 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 69 (extend g_s5 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 70 (extend g_s5 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 71 (extend g_s5 1 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 67 _ sub' cert_12
  · exact absurd rfl hne
  · exact good_sound (a := 14) (b := 9185) sub' (by decide)
  · exact good_sound (a := 10) (b := 9185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1062) (b := 15321) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_13
  · exact sound deg 2 70 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact good_sound (a := 1542) (b := 14841) sub' (by decide)
  · exact good_sound (a := 1026) (b := 15357) sub' (by decide)
  · exact good_sound (a := 2050) (b := 9185) sub' (by decide)
  · exact good_sound (a := 4098) (b := 9185) sub' (by decide)
  · exact sound deg 6 71 _ sub' cert_15

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 78 (extend g_0 9 10) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_0 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 83 (extend g_s6 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 107 (extend g_s6 12 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 114 (extend g_s6 12 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 15297) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 83 _ sub' cert_17
  · exact good_sound (a := 1078) (b := 15305) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 107 _ sub' cert_18
  · exact good_sound (a := 62) (b := 15297) sub' (by decide)
  · exact good_sound (a := 62) (b := 15297) sub' (by decide)
  · exact good_sound (a := 62) (b := 15297) sub' (by decide)
  · exact good_sound (a := 62) (b := 15297) sub' (by decide)
  · exact sound deg 3 114 _ sub' cert_19
  · exact good_sound (a := 62) (b := 15297) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 62) (b := 15297) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 118 (extend g_0 9 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact node_2 deg sub'
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 78 _ sub' cert_16
  · exact node_6 deg sub'
  · exact sound deg 4 118 _ sub' cert_20
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30315

theorem PEqualNP.Outside.L_lib_30315 : let N : List (List ℕ) := [[2, 6], [4, 8], [3, 10], [1, 11], [5, 8], [0, 2], [2, 7], [3, 9], [5, 13], [2, 3], [1, 3], [1, 12], [1, 4], [0, 5]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30315.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

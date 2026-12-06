import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29724

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 12], [5, 14], [0, 6], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 13], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 9 ∧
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
  a.testBit 0 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [110, 1, 110, 0, 0, 111, 23, 110, 110, 24, 33, 0, 112, 113, 60, 61]), (8, [114, 0, 0, 115, 116, 117, 118, 114, 0, 2, 119, 22, 120, 121, 122, 123]), (5, [0, 124, 3, 125, 125, 0, 0, 126, 127, 125, 125, 18, 125, 125, 125, 128]), (7, [129, 0, 4, 130, 131, 132, 133, 0, 0, 11, 134, 135, 136, 137, 138, 139]), (14, [140, 5, 140, 141, 141, 0, 0, 142, 143, 141, 141, 140, 141, 141, 0, 8]), (15, [0, 0, 6, 144, 144, 144, 144, 145, 146, 144, 144, 7, 144, 144, 144, 0]), (1, [147, 0, 0, 148, 149, 150, 151, 152, 153, 0, 154, 155, 156, 157, 158, 159]), (1, [147, 0, 0, 148, 149, 150, 151, 152, 153, 0, 154, 160, 156, 157, 158, 159]), (6, [0, 161, 9, 162, 162, 162, 0, 163, 164, 162, 162, 10, 162, 162, 162, 0]), (1, [165, 0, 0, 166, 167, 168, 151, 169, 170, 0, 171, 172, 173, 174, 175, 176]), (1, [165, 0, 0, 166, 167, 168, 151, 169, 170, 0, 171, 160, 173, 174, 175, 176]), (14, [177, 12, 177, 141, 141, 0, 0, 142, 143, 141, 141, 177, 141, 141, 0, 15]), (15, [0, 0, 13, 144, 144, 144, 144, 145, 146, 144, 144, 14, 144, 144, 144, 0]), (1, [147, 0, 0, 148, 149, 150, 151, 152, 153, 0, 154, 155, 156, 157, 158, 159]), (1, [147, 0, 0, 148, 149, 150, 151, 152, 153, 0, 154, 160, 156, 157, 158, 159]), (6, [0, 178, 16, 162, 162, 162, 0, 163, 164, 162, 162, 17, 162, 162, 162, 0]), (1, [165, 0, 0, 166, 167, 168, 151, 169, 170, 0, 171, 172, 173, 174, 175, 176]), (1, [165, 0, 0, 166, 167, 168, 151, 169, 170, 0, 171, 160, 173, 174, 175, 176]), (10, [19, 179, 0, 0, 180, 181, 182, 183, 184, 185, 0, 186, 187, 188, 189, 190]), (2, [191, 191, 0, 0, 192, 193, 194, 195, 196, 20, 21, 0, 197, 198, 199, 200]), (1, [201, 0, 0, 202, 203, 204, 151, 205, 206, 0, 207, 208, 209, 210, 211, 159]), (1, [201, 0, 0, 202, 203, 204, 151, 205, 206, 0, 207, 208, 209, 210, 211, 159]), (2, [212, 213, 0, 0, 214, 193, 215, 212, 212, 216, 216, 0, 197, 198, 217, 218]), (14, [177, 219, 177, 220, 220, 0, 0, 177, 177, 220, 220, 177, 220, 220, 0, 221]), (1, [222, 0, 0, 223, 224, 225, 226, 227, 228, 0, 229, 25, 230, 231, 232, 233]), (8, [114, 0, 0, 234, 235, 117, 236, 114, 0, 26, 237, 32, 238, 121, 239, 240]), (13, [27, 241, 242, 243, 0, 0, 244, 245, 246, 243, 243, 31, 243, 0, 247, 248]), (5, [0, 124, 249, 250, 28, 0, 0, 251, 252, 250, 250, 29, 250, 250, 30, 128]), (2, [253, 253, 0, 0, 254, 254, 255, 256, 257, 258, 258, 0, 259, 260, 261, 262]), (2, [191, 191, 0, 0, 192, 263, 194, 195, 196, 258, 258, 0, 264, 265, 199, 200]), (2, [253, 253, 0, 0, 254, 266, 255, 256, 257, 258, 258, 0, 259, 260, 266, 262]), (2, [267, 267, 0, 0, 268, 269, 270, 271, 272, 258, 258, 0, 273, 274, 275, 276])]
private def br_1 : List (Nat × List Nat) := [(2, [277, 213, 0, 0, 214, 263, 215, 278, 279, 258, 258, 0, 273, 274, 217, 218]), (1, [222, 0, 0, 223, 224, 225, 226, 227, 228, 0, 34, 51, 230, 231, 232, 233]), (8, [114, 0, 0, 234, 235, 117, 236, 114, 0, 35, 280, 50, 238, 121, 239, 240]), (9, [36, 281, 0, 282, 283, 284, 285, 286, 287, 0, 0, 288, 289, 290, 291, 292]), (7, [129, 0, 37, 293, 294, 132, 295, 0, 0, 43, 296, 49, 297, 137, 298, 299]), (13, [38, 300, 39, 243, 0, 0, 301, 245, 246, 243, 243, 42, 243, 0, 302, 303]), (5, [0, 304, 305, 250, 305, 0, 0, 251, 252, 250, 250, 305, 250, 250, 305, 306]), (10, [307, 307, 0, 0, 308, 309, 310, 311, 312, 313, 0, 314, 40, 41, 315, 316]), (3, [317, 318, 319, 0, 0, 320, 321, 322, 323, 324, 324, 319, 0, 325, 326, 327]), (12, [328, 329, 330, 331, 0, 332, 333, 334, 335, 331, 331, 330, 0, 0, 336, 337]), (10, [307, 307, 0, 0, 308, 309, 310, 311, 312, 313, 0, 314, 338, 339, 315, 316]), (13, [44, 241, 45, 243, 0, 0, 244, 245, 246, 243, 243, 48, 243, 0, 247, 248]), (5, [0, 124, 305, 250, 305, 0, 0, 251, 252, 250, 250, 305, 250, 250, 305, 128]), (10, [307, 307, 0, 0, 308, 309, 310, 311, 312, 313, 0, 314, 46, 47, 315, 316]), (3, [340, 341, 319, 0, 0, 342, 343, 322, 323, 324, 324, 319, 0, 325, 344, 345]), (12, [346, 347, 330, 331, 0, 348, 349, 334, 335, 331, 331, 330, 0, 0, 350, 351]), (10, [307, 307, 0, 0, 308, 309, 310, 311, 312, 313, 0, 314, 338, 339, 315, 316]), (2, [212, 352, 0, 0, 353, 193, 354, 355, 356, 357, 358, 0, 197, 198, 359, 360]), (2, [212, 213, 0, 0, 214, 193, 215, 355, 356, 357, 216, 0, 197, 198, 217, 218]), (8, [114, 0, 0, 234, 235, 117, 236, 114, 0, 52, 280, 59, 238, 121, 239, 240]), (9, [53, 281, 0, 282, 288, 284, 285, 286, 287, 0, 0, 288, 289, 290, 291, 292]), (13, [54, 241, 242, 243, 0, 0, 244, 245, 246, 243, 243, 58, 243, 0, 247, 248]), (5, [0, 124, 249, 250, 55, 0, 0, 251, 252, 250, 250, 56, 250, 250, 57, 128]), (2, [253, 253, 0, 0, 254, 254, 255, 256, 257, 258, 258, 0, 259, 260, 261, 262]), (2, [191, 191, 0, 0, 192, 263, 194, 195, 196, 258, 258, 0, 264, 265, 199, 200]), (2, [253, 253, 0, 0, 254, 266, 255, 256, 257, 258, 258, 0, 259, 260, 266, 262]), (2, [267, 267, 0, 0, 268, 269, 270, 271, 272, 258, 258, 0, 273, 274, 275, 276]), (2, [277, 213, 0, 0, 214, 263, 215, 278, 279, 258, 258, 0, 273, 274, 217, 218]), (4, [361, 362, 361, 363, 0, 0, 364, 361, 361, 363, 363, 361, 363, 363, 0, 365]), (14, [177, 366, 177, 367, 367, 0, 0, 177, 177, 367, 367, 177, 367, 367, 0, 62]), (8, [114, 0, 0, 368, 369, 117, 370, 114, 0, 63, 371, 80, 372, 121, 373, 81]), (4, [361, 374, 361, 375, 0, 0, 64, 376, 377, 375, 375, 361, 375, 375, 0, 72])]
private def br_2 : List (Nat × List Nat) := [(5, [0, 378, 65, 379, 379, 0, 0, 380, 381, 379, 379, 68, 379, 379, 379, 382]), (6, [0, 383, 66, 384, 384, 384, 0, 385, 386, 384, 384, 67, 384, 384, 384, 0]), (1, [165, 0, 0, 166, 387, 168, 151, 169, 170, 0, 171, 388, 173, 174, 389, 176]), (1, [165, 0, 0, 166, 387, 168, 151, 169, 170, 0, 171, 390, 173, 174, 389, 176]), (10, [69, 179, 0, 0, 180, 391, 182, 311, 312, 313, 0, 392, 393, 394, 189, 190]), (2, [191, 191, 0, 0, 395, 193, 194, 195, 196, 70, 71, 0, 197, 198, 199, 200]), (1, [201, 0, 0, 202, 203, 204, 151, 205, 206, 0, 207, 396, 209, 210, 211, 159]), (1, [201, 0, 0, 202, 203, 204, 151, 205, 206, 0, 207, 396, 209, 210, 211, 159]), (5, [0, 378, 73, 379, 379, 0, 0, 380, 381, 379, 379, 76, 379, 379, 379, 128]), (6, [0, 383, 74, 384, 384, 384, 0, 385, 386, 384, 384, 75, 384, 384, 384, 0]), (1, [165, 0, 0, 166, 397, 168, 151, 169, 170, 0, 171, 388, 173, 174, 175, 176]), (1, [165, 0, 0, 166, 397, 168, 151, 169, 170, 0, 171, 390, 173, 174, 175, 176]), (10, [77, 179, 0, 0, 180, 398, 182, 311, 312, 313, 0, 392, 399, 400, 189, 190]), (2, [191, 191, 0, 0, 401, 193, 194, 195, 196, 78, 79, 0, 197, 198, 199, 200]), (1, [201, 0, 0, 202, 203, 204, 151, 205, 206, 0, 207, 396, 209, 210, 211, 159]), (1, [201, 0, 0, 202, 203, 204, 151, 205, 206, 0, 207, 396, 209, 210, 211, 159]), (2, [212, 402, 0, 0, 214, 193, 403, 212, 212, 404, 404, 0, 197, 198, 217, 218]), (5, [0, 405, 406, 379, 379, 0, 0, 82, 106, 379, 379, 406, 379, 379, 379, 128]), (0, [0, 0, 407, 408, 409, 410, 411, 0, 412, 83, 413, 414, 415, 416, 417, 418]), (4, [361, 419, 420, 375, 0, 0, 84, 361, 361, 375, 375, 420, 375, 375, 0, 95]), (2, [212, 421, 0, 0, 85, 193, 403, 212, 212, 422, 422, 0, 197, 198, 423, 90]), (6, [0, 424, 425, 426, 384, 426, 0, 86, 89, 426, 426, 427, 426, 426, 384, 0]), (1, [428, 0, 0, 429, 430, 431, 432, 87, 88, 0, 433, 434, 435, 436, 437, 438]), (15, [0, 0, 152, 152, 152, 152, 152, 439, 440, 152, 152, 152, 152, 152, 152, 0]), (15, [0, 0, 153, 153, 153, 153, 153, 439, 439, 153, 153, 153, 153, 153, 153, 0]), (7, [441, 0, 442, 443, 444, 443, 445, 0, 0, 443, 443, 446, 443, 443, 447, 448]), (6, [0, 424, 425, 449, 449, 449, 0, 91, 94, 449, 449, 450, 449, 449, 449, 0]), (1, [428, 0, 0, 429, 430, 431, 432, 92, 93, 0, 433, 434, 435, 436, 437, 438]), (15, [0, 0, 152, 152, 152, 152, 152, 451, 440, 152, 152, 152, 152, 152, 152, 0]), (15, [0, 0, 153, 153, 153, 153, 153, 451, 451, 153, 153, 153, 153, 153, 153, 0]), (7, [441, 0, 452, 453, 453, 453, 445, 0, 0, 453, 453, 454, 453, 453, 453, 448]), (2, [212, 421, 0, 0, 96, 193, 403, 212, 212, 422, 422, 0, 197, 198, 455, 101])]
private def br_3 : List (Nat × List Nat) := [(6, [0, 424, 425, 456, 384, 456, 0, 97, 100, 456, 456, 457, 456, 456, 458, 0]), (1, [428, 0, 0, 429, 459, 431, 432, 98, 99, 0, 433, 434, 435, 436, 460, 438]), (15, [0, 0, 152, 152, 152, 152, 152, 461, 440, 152, 152, 152, 152, 152, 152, 0]), (15, [0, 0, 153, 153, 153, 153, 153, 461, 461, 153, 153, 153, 153, 153, 153, 0]), (7, [441, 0, 462, 463, 444, 463, 445, 0, 0, 463, 463, 464, 463, 463, 465, 448]), (6, [0, 424, 425, 449, 449, 449, 0, 102, 105, 449, 449, 450, 449, 449, 449, 0]), (1, [428, 0, 0, 429, 459, 431, 432, 103, 104, 0, 433, 434, 435, 436, 460, 438]), (15, [0, 0, 152, 152, 152, 152, 152, 466, 440, 152, 152, 152, 152, 152, 152, 0]), (15, [0, 0, 153, 153, 153, 153, 153, 466, 466, 153, 153, 153, 153, 153, 153, 0]), (7, [441, 0, 452, 453, 453, 453, 445, 0, 0, 453, 453, 454, 453, 453, 453, 448]), (7, [441, 0, 467, 468, 469, 132, 470, 0, 0, 107, 471, 472, 473, 137, 474, 475]), (6, [0, 424, 425, 384, 384, 384, 0, 476, 108, 384, 384, 425, 384, 384, 384, 0]), (1, [477, 0, 0, 478, 479, 480, 481, 482, 109, 0, 483, 484, 485, 486, 487, 488]), (15, [0, 0, 153, 153, 153, 153, 153, 489, 490, 153, 153, 153, 153, 153, 153, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2437, 63098), (2469, 63066), (14757, 50778), (10661, 54874), (385, 65150), (441, 3590), (433, 3590), (417, 65118), (449, 3590), (1465, 2566), (4529, 3590), (8609, 56926), (16801, 3590), (33153, 3590), (18901, 13866), (2055, 30264), (2055, 30648), (2055, 30520), (18901, 46634), (129, 65150), (185, 3590), (177, 3590), (161, 65118), (193, 32318), (1209, 2566), (18641, 13868), (4273, 3590), (8353, 56926), (16545, 3590), (32897, 32318), (18581, 46698), (2055, 30232)]
private def lf_1 : List (Nat × Nat) := [(2055, 30616), (2055, 30488), (2055, 63096), (2055, 63480), (2055, 63352), (3, 65148), (12331, 52820), (16403, 48748), (35, 65116), (67, 32316), (131, 65148), (259, 65148), (13355, 51796), (2051, 63100), (12323, 52828), (8227, 56924), (16387, 48764), (32771, 32316), (2051, 30268), (51349, 13930), (2055, 30328), (2055, 30712), (2055, 30584), (3, 32380), (12331, 20052), (16467, 15916), (35, 32348), (131, 32380), (259, 32380), (13355, 19028), (2051, 30332), (12323, 20060)]
private def lf_2 : List (Nat × Nat) := [(8227, 24156), (16451, 15932), (32771, 32380), (18837, 46698), (51605, 13930), (445, 1538), (12717, 50770), (16861, 3618), (445, 34370), (2055, 1920), (2055, 1792), (2055, 1536), (445, 3586), (16861, 15906), (16861, 11810), (445, 50754), (445, 34306), (7, 32312), (16471, 15912), (421, 63066), (71, 32312), (135, 32312), (263, 32312), (12709, 50778), (8613, 54874), (16455, 15928), (32775, 32312), (3, 32316), (59, 1540), (51, 1540), (35, 1540), (131, 32316)]
private def lf_3 : List (Nat × Nat) := [(259, 32316), (1027, 31292), (2051, 1540), (4147, 1540), (8227, 1540), (16419, 1540), (389, 63098), (2489, 1542), (14761, 50774), (2489, 34374), (2489, 1540), (2489, 50758), (2489, 34310), (2501, 30234), (2119, 30232), (2501, 63002), (3, 3588), (59, 3588), (51, 3588), (35, 3588), (67, 3588), (131, 3588), (259, 3588), (1083, 2564), (4147, 3588), (8227, 3588), (16419, 3588), (32771, 3588), (441, 3588), (433, 3588), (449, 3588), (1465, 2564)]
private def lf_4 : List (Nat × Nat) := [(4529, 3588), (16801, 3588), (33153, 3588), (2485, 13834), (2099, 13836), (2103, 13832), (2485, 46666), (2103, 14216), (2103, 14088), (2485, 63050), (2485, 46602), (18515, 13868), (18519, 13864), (18519, 14248), (18519, 14120), (7, 30264), (14347, 17972), (71, 30264), (135, 30264), (263, 30264), (2107, 1540), (12295, 17976), (8199, 22072), (16455, 13880), (32775, 30264), (421, 65114), (12295, 20024), (8199, 24120), (14347, 17956), (7, 15880), (55, 15880), (39, 15880)]
private def lf_5 : List (Nat × Nat) := [(71, 15880), (135, 15880), (263, 15880), (12709, 52826), (8613, 56922), (16423, 15880), (32775, 15880), (389, 65146), (2107, 1924), (2107, 1796), (13737, 51798), (445, 514), (3461, 62074), (12717, 49746), (3461, 33378), (445, 33346), (63, 896), (63, 768), (12717, 51794), (3461, 62066), (3461, 57970), (445, 49730), (445, 33282), (185, 3588), (177, 3588), (193, 3588), (13481, 51798), (4273, 3588), (16545, 3588), (32897, 3588), (2229, 13834), (2229, 46666)]
private def lf_6 : List (Nat × Nat) := [(2229, 63050), (2229, 46602), (18645, 13866), (13323, 18996), (18645, 46634), (1027, 14860), (1075, 14860), (1059, 14860), (1091, 14860), (63, 1920), (63, 1792), (63, 1536), (63, 3584), (17443, 14860), (33795, 14860), (141, 63090), (2229, 1546), (5171, 2572), (173, 63058), (2229, 34378), (2103, 1928), (2103, 1800), (2103, 1544), (5171, 10764), (2229, 50762), (2229, 34314), (4237, 58994), (2229, 5642), (9251, 6668), (2103, 5640), (4269, 58962), (2229, 38474)]
private def lf_7 : List (Nat × Nat) := [(2103, 6024), (2103, 5896), (2229, 54858), (2229, 38410), (63, 15872), (63, 11776), (397, 63090), (2485, 1546), (429, 63058), (2485, 34378), (2485, 50762), (2485, 34314), (4493, 58994), (2485, 5642), (4525, 58962), (2485, 38474), (2485, 54858), (2485, 38410), (2233, 1542), (14505, 50774), (2233, 34374), (1083, 900), (1083, 772), (1083, 516), (2233, 1540), (2233, 50758), (2233, 34310), (2453, 46698), (18853, 13850), (18471, 13848), (18853, 46682), (18853, 46618)]
private def lf_8 : List (Nat × Nat) := [(35205, 30234), (34823, 30232), (441, 36358), (433, 36358), (449, 65054), (1465, 35334), (4529, 36358), (16801, 36358), (35205, 13850), (34823, 13848), (34823, 14232), (34823, 14104), (35205, 30266), (34823, 30264), (34823, 30648), (34823, 30520), (2517, 46634), (35205, 30330), (34823, 30328), (34823, 30712), (34823, 30584), (83, 15916), (34819, 30332), (16419, 15964), (34819, 30268), (477, 36386), (445, 36354), (477, 48674), (477, 44578), (87, 15912), (34819, 1540), (32787, 15980)]
private def lf_9 : List (Nat × Nat) := [(16861, 36386), (16861, 48674), (16861, 44578), (32791, 15912), (35201, 1542), (453, 63002), (35201, 1540), (33153, 32318), (33153, 32316), (34821, 30650), (57, 36358), (49, 36358), (33, 65118), (65, 65470), (33025, 32446), (1081, 35334), (34817, 30654), (4145, 36358), (8225, 56926), (16417, 36358), (32769, 32702), (33153, 15902), (33153, 15900), (33153, 1542), (33153, 1540), (16805, 46682), (33153, 32382), (33153, 32380), (49175, 13928), (49175, 15976), (3, 32764), (12331, 20436)]
private def lf_10 : List (Nat × Nat) := [(83, 16300), (35, 32732), (67, 32700), (13355, 19412), (34819, 30716), (12323, 20444), (8227, 24540), (16419, 16348), (32771, 32764), (87, 47016), (131, 65404), (129, 65406), (49301, 14186), (87, 13992), (34823, 30392), (193, 65054), (87, 16040), (87, 30376), (32897, 32638), (32775, 30328), (32775, 32376), (2135, 47016), (32901, 30586), (32775, 30392), (32775, 32440), (16805, 46618), (32791, 13928), (32791, 15976), (32791, 30312), (32787, 16364), (16451, 16316), (16471, 47016)]
private def lf_11 : List (Nat × Nat) := [(32917, 14186), (32791, 13992), (32791, 16040), (32791, 30376), (18519, 47016), (34949, 30522), (185, 36358), (177, 36358), (193, 65342), (1209, 35334), (34945, 30526), (4273, 36358), (16545, 36358), (32897, 32574), (34823, 30456), (3, 32636), (12331, 20308), (16467, 16172), (35, 32604), (67, 32572), (131, 32636), (13355, 19284), (34819, 30588), (12323, 20316), (8227, 24412), (16451, 16188), (32771, 32636), (259, 65276), (18519, 46888)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 110 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 110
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

private def g_s1 : Graph := extend g_0 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 22 (extend g_s1 8 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 65150) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 441) (b := 3590) sub' (by decide)
  · exact good_sound (a := 433) (b := 3590) sub' (by decide)
  · exact good_sound (a := 417) (b := 65118) sub' (by decide)
  · exact good_sound (a := 449) (b := 3590) sub' (by decide)
  · exact good_sound (a := 385) (b := 65150) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 1465) (b := 2566) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_1
  · exact good_sound (a := 4529) (b := 3590) sub' (by decide)
  · exact good_sound (a := 8609) (b := 56926) sub' (by decide)
  · exact good_sound (a := 16801) (b := 3590) sub' (by decide)
  · exact good_sound (a := 33153) (b := 3590) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 23 (extend g_0 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 24 (extend g_0 11 9) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 11 10

private def g_s3 : Graph := extend g_s2 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 35 (extend g_s3 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 50 (extend g_s3 8 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 65150) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 441) (b := 3588) sub' (by decide)
  · exact good_sound (a := 433) (b := 3588) sub' (by decide)
  · exact good_sound (a := 417) (b := 65118) sub' (by decide)
  · exact good_sound (a := 449) (b := 3588) sub' (by decide)
  · exact good_sound (a := 385) (b := 65150) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 35 _ sub' cert_4
  · exact good_sound (a := 13737) (b := 51798) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_5
  · exact good_sound (a := 4529) (b := 3588) sub' (by decide)
  · exact good_sound (a := 8609) (b := 56926) sub' (by decide)
  · exact good_sound (a := 16801) (b := 3588) sub' (by decide)
  · exact good_sound (a := 33153) (b := 3588) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 51 (extend g_s2 1 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 3588) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 3588) sub' (by decide)
  · exact good_sound (a := 51) (b := 3588) sub' (by decide)
  · exact good_sound (a := 35) (b := 3588) sub' (by decide)
  · exact good_sound (a := 67) (b := 3588) sub' (by decide)
  · exact good_sound (a := 131) (b := 3588) sub' (by decide)
  · exact good_sound (a := 259) (b := 3588) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact sound deg 6 51 _ sub' cert_6
  · exact good_sound (a := 4147) (b := 3588) sub' (by decide)
  · exact good_sound (a := 8227) (b := 3588) sub' (by decide)
  · exact good_sound (a := 16419) (b := 3588) sub' (by decide)
  · exact good_sound (a := 32771) (b := 3588) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 60 (extend g_0 11 14) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 11 15

private def g_s5 : Graph := extend g_s4 14 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 63 (extend g_s5 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 80 (extend g_s5 8 11) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 8 15

private def g_s7 : Graph := extend g_s6 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 83 (extend g_s7 0 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 34821) (b := 30650) sub' (by decide)
  · exact good_sound (a := 57) (b := 36358) sub' (by decide)
  · exact good_sound (a := 49) (b := 36358) sub' (by decide)
  · exact good_sound (a := 33) (b := 65118) sub' (by decide)
  · exact good_sound (a := 65) (b := 65470) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 33025) (b := 32446) sub' (by decide)
  · exact sound deg 6 83 _ sub' cert_10
  · exact good_sound (a := 1081) (b := 35334) sub' (by decide)
  · exact good_sound (a := 34817) (b := 30654) sub' (by decide)
  · exact good_sound (a := 4145) (b := 36358) sub' (by decide)
  · exact good_sound (a := 8225) (b := 56926) sub' (by decide)
  · exact good_sound (a := 16417) (b := 36358) sub' (by decide)
  · exact good_sound (a := 32769) (b := 32702) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 106 (extend g_s6 5 8) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 33153) (b := 32318) sub' (by decide)
  · exact good_sound (a := 33153) (b := 32316) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30264) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30264) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact sound deg 5 106 _ sub' cert_11
  · exact good_sound (a := 34823) (b := 30264) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30264) sub' (by decide)
  · exact good_sound (a := 33153) (b := 32316) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30264) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30264) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30264) sub' (by decide)
  · exact good_sound (a := 18901) (b := 46634) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 65150) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 441) (b := 36358) sub' (by decide)
  · exact good_sound (a := 433) (b := 36358) sub' (by decide)
  · exact good_sound (a := 417) (b := 65118) sub' (by decide)
  · exact good_sound (a := 449) (b := 65054) sub' (by decide)
  · exact good_sound (a := 385) (b := 65150) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 63 _ sub' cert_8
  · exact good_sound (a := 1465) (b := 35334) sub' (by decide)
  · exact sound deg 2 80 _ sub' cert_9
  · exact good_sound (a := 4529) (b := 36358) sub' (by decide)
  · exact good_sound (a := 8609) (b := 56926) sub' (by decide)
  · exact good_sound (a := 16801) (b := 36358) sub' (by decide)
  · exact node_6 deg sub'

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18837) (b := 46698) sub' (by decide)
  · exact good_sound (a := 35205) (b := 30234) sub' (by decide)
  · exact good_sound (a := 18837) (b := 46698) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30232) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30232) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18837) (b := 46698) sub' (by decide)
  · exact good_sound (a := 18837) (b := 46698) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30232) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30232) sub' (by decide)
  · exact good_sound (a := 18837) (b := 46698) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30232) sub' (by decide)
  · exact good_sound (a := 34823) (b := 30232) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 63098) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2437) (b := 63098) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2469) (b := 63066) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_2
  · exact good_sound (a := 2437) (b := 63098) sub' (by decide)
  · exact good_sound (a := 2437) (b := 63098) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_3
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 14757) (b := 50778) sub' (by decide)
  · exact good_sound (a := 10661) (b := 54874) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_7
  · exact node_4 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29724

theorem PEqualNP.Outside.L_lib_29724 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 14], [0, 6], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 13], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29724.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

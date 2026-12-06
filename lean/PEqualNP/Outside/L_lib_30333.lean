import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30333

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 13], [5, 14], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 12], [3, 4], [4, 5], [5, 15], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 13 ∧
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
  a.testBit 3 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [145, 0, 0, 1, 5, 145, 58, 145, 0, 92, 96, 100, 107, 145, 113, 129]), (3, [146, 147, 2, 0, 0, 148, 149, 150, 151, 152, 153, 3, 4, 0, 154, 155]), (10, [156, 156, 0, 0, 156, 156, 156, 156, 156, 156, 0, 157, 158, 156, 156, 156]), (2, [159, 159, 0, 0, 159, 159, 159, 159, 159, 159, 159, 0, 160, 159, 159, 159]), (11, [161, 161, 161, 0, 161, 161, 161, 161, 161, 161, 161, 0, 0, 161, 161, 161]), (12, [162, 6, 162, 0, 0, 162, 12, 162, 162, 17, 28, 162, 0, 162, 48, 53]), (3, [7, 163, 164, 0, 0, 8, 165, 10, 11, 166, 153, 167, 168, 0, 169, 170]), (6, [0, 0, 171, 172, 173, 173, 0, 174, 175, 176, 177, 178, 179, 173, 173, 173]), (6, [0, 0, 180, 172, 172, 9, 0, 181, 182, 176, 177, 183, 184, 185, 172, 172]), (15, [186, 187, 188, 189, 189, 0, 0, 190, 191, 192, 193, 194, 195, 196, 189, 0]), (6, [0, 0, 197, 172, 172, 198, 0, 181, 182, 176, 177, 199, 200, 198, 172, 172]), (6, [0, 0, 201, 172, 172, 202, 0, 181, 182, 176, 177, 203, 204, 202, 172, 172]), (3, [13, 163, 164, 0, 0, 14, 165, 15, 16, 166, 153, 167, 168, 0, 169, 170]), (15, [205, 206, 207, 205, 208, 0, 0, 209, 210, 211, 212, 213, 214, 208, 208, 0]), (15, [205, 206, 215, 189, 189, 0, 0, 190, 191, 216, 193, 217, 218, 219, 189, 0]), (15, [205, 206, 220, 189, 189, 0, 0, 190, 191, 216, 193, 221, 222, 223, 189, 0]), (15, [205, 206, 224, 189, 189, 0, 0, 190, 191, 216, 193, 225, 226, 227, 189, 0]), (3, [18, 163, 164, 0, 0, 21, 165, 24, 26, 166, 153, 167, 168, 0, 169, 170]), (5, [0, 228, 229, 19, 230, 0, 0, 231, 232, 233, 233, 234, 235, 230, 230, 230]), (6, [0, 0, 171, 172, 173, 173, 0, 174, 175, 20, 177, 178, 179, 173, 173, 173]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 237, 237]), (6, [0, 0, 180, 172, 172, 22, 0, 181, 182, 23, 177, 183, 184, 185, 172, 172]), (15, [186, 187, 188, 189, 189, 0, 0, 190, 191, 192, 193, 194, 195, 196, 189, 0]), (1, [244, 0, 0, 245, 245, 244, 245, 244, 244, 0, 246, 247, 248, 244, 245, 245]), (6, [0, 0, 197, 172, 172, 198, 0, 181, 182, 25, 177, 199, 200, 198, 172, 172]), (1, [244, 0, 0, 245, 245, 244, 245, 244, 244, 0, 246, 249, 250, 244, 245, 245]), (1, [251, 0, 0, 245, 245, 251, 245, 251, 27, 0, 246, 252, 253, 251, 245, 245]), (6, [0, 0, 254, 172, 172, 255, 0, 181, 182, 244, 177, 256, 257, 255, 172, 172]), (3, [29, 163, 164, 0, 0, 34, 165, 38, 46, 166, 153, 167, 168, 0, 169, 170]), (5, [0, 228, 229, 30, 230, 0, 0, 231, 232, 233, 258, 234, 235, 230, 230, 230]), (13, [259, 260, 261, 31, 0, 0, 262, 263, 264, 265, 261, 261, 261, 0, 266, 267]), (6, [0, 0, 171, 172, 173, 173, 0, 174, 175, 32, 33, 178, 179, 173, 173, 173])]
private def br_1 : List (Nat × List Nat) := [(1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 237, 237]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 269, 269]), (6, [0, 0, 180, 172, 172, 35, 0, 181, 182, 36, 37, 183, 184, 185, 172, 172]), (15, [186, 187, 188, 189, 189, 0, 0, 190, 191, 192, 275, 194, 195, 196, 189, 0]), (1, [244, 0, 0, 276, 276, 244, 276, 244, 244, 0, 277, 247, 248, 244, 276, 276]), (9, [278, 278, 0, 279, 279, 278, 279, 278, 278, 0, 0, 280, 281, 278, 279, 279]), (5, [0, 228, 258, 39, 282, 0, 0, 43, 283, 233, 258, 258, 258, 284, 282, 282]), (13, [259, 285, 286, 40, 0, 0, 287, 263, 264, 288, 286, 286, 286, 0, 289, 290]), (6, [0, 0, 197, 172, 172, 198, 0, 181, 182, 41, 42, 199, 200, 198, 172, 172]), (1, [244, 0, 0, 276, 276, 244, 276, 244, 244, 0, 291, 249, 250, 244, 276, 276]), (9, [278, 278, 0, 279, 279, 278, 279, 278, 278, 0, 0, 292, 293, 278, 279, 279]), (0, [0, 0, 294, 295, 295, 296, 295, 0, 297, 44, 45, 298, 299, 296, 295, 295]), (1, [300, 0, 0, 245, 245, 301, 245, 301, 301, 0, 302, 249, 250, 301, 245, 245]), (9, [303, 304, 0, 303, 303, 304, 303, 304, 304, 0, 0, 292, 293, 304, 303, 303]), (9, [305, 279, 0, 279, 279, 305, 279, 305, 47, 0, 0, 306, 307, 305, 279, 279]), (6, [0, 0, 308, 172, 172, 202, 0, 181, 182, 309, 278, 310, 311, 202, 172, 172]), (3, [49, 163, 164, 0, 0, 50, 165, 51, 52, 166, 153, 167, 168, 0, 169, 170]), (4, [312, 313, 314, 315, 0, 0, 316, 317, 318, 319, 320, 321, 322, 323, 0, 324]), (4, [312, 313, 325, 315, 0, 0, 316, 326, 327, 328, 329, 330, 331, 332, 0, 324]), (4, [312, 313, 333, 315, 0, 0, 316, 326, 327, 328, 329, 334, 335, 336, 0, 324]), (4, [312, 313, 337, 315, 0, 0, 316, 326, 327, 328, 329, 338, 339, 340, 0, 324]), (3, [54, 163, 164, 0, 0, 55, 165, 56, 57, 166, 153, 167, 168, 0, 169, 170]), (14, [341, 342, 343, 341, 344, 0, 345, 346, 347, 348, 349, 350, 351, 344, 0, 0]), (14, [341, 342, 352, 353, 353, 0, 345, 354, 355, 356, 357, 358, 359, 360, 0, 0]), (14, [341, 342, 361, 353, 353, 0, 345, 354, 355, 356, 357, 362, 363, 364, 0, 0]), (14, [341, 342, 365, 353, 353, 0, 345, 354, 355, 356, 357, 366, 367, 368, 0, 0]), (3, [59, 163, 164, 0, 0, 89, 149, 90, 91, 166, 153, 167, 168, 0, 154, 155]), (5, [0, 369, 229, 60, 230, 0, 0, 370, 371, 372, 373, 234, 235, 230, 230, 230]), (14, [61, 374, 343, 375, 344, 0, 75, 376, 377, 378, 379, 350, 351, 344, 0, 0]), (15, [62, 380, 207, 381, 208, 0, 0, 382, 383, 384, 385, 213, 214, 208, 208, 0]), (4, [63, 386, 314, 387, 0, 0, 67, 388, 389, 390, 391, 321, 322, 323, 0, 71]), (6, [0, 0, 171, 64, 173, 173, 0, 174, 175, 65, 66, 178, 179, 173, 173, 173])]
private def br_2 : List (Nat × List Nat) := [(10, [392, 393, 0, 0, 393, 393, 393, 392, 392, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 396, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 398, 399]), (6, [0, 0, 171, 68, 173, 173, 0, 174, 175, 69, 70, 178, 179, 173, 173, 173]), (10, [400, 393, 0, 0, 393, 393, 393, 400, 400, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 396, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 398, 399]), (6, [0, 0, 171, 72, 173, 173, 0, 174, 175, 73, 74, 178, 179, 173, 173, 173]), (10, [392, 393, 0, 0, 393, 393, 393, 392, 392, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 401, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 402, 399]), (15, [76, 380, 207, 381, 208, 0, 0, 382, 383, 384, 385, 213, 214, 208, 208, 0]), (4, [77, 386, 314, 387, 0, 0, 81, 388, 389, 390, 391, 321, 322, 323, 0, 85]), (6, [0, 0, 171, 78, 173, 173, 0, 174, 175, 79, 80, 178, 179, 173, 173, 173]), (10, [403, 393, 0, 0, 393, 393, 393, 403, 403, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 404, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 405, 399]), (6, [0, 0, 171, 82, 173, 173, 0, 174, 175, 83, 84, 178, 179, 173, 173, 173]), (10, [400, 393, 0, 0, 393, 393, 393, 400, 400, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 406, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 407, 399]), (6, [0, 0, 171, 86, 173, 173, 0, 174, 175, 87, 88, 178, 179, 173, 173, 173]), (10, [403, 393, 0, 0, 393, 393, 393, 403, 403, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 408, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 409, 399]), (15, [410, 411, 412, 381, 381, 0, 0, 413, 414, 415, 416, 417, 418, 219, 381, 0]), (6, [0, 0, 197, 419, 198, 198, 0, 419, 420, 421, 422, 199, 200, 198, 198, 198]), (6, [0, 0, 201, 423, 202, 202, 0, 419, 423, 424, 425, 203, 204, 202, 202, 202]), (3, [426, 147, 93, 0, 0, 427, 149, 428, 429, 152, 153, 94, 95, 0, 154, 155]), (10, [156, 156, 0, 0, 156, 156, 156, 156, 156, 156, 0, 157, 158, 156, 156, 156]), (2, [159, 159, 0, 0, 159, 159, 159, 159, 159, 159, 159, 0, 160, 159, 159, 159]), (11, [161, 161, 161, 0, 161, 161, 161, 161, 161, 161, 161, 0, 0, 161, 161, 161])]
private def br_3 : List (Nat × List Nat) := [(3, [430, 147, 97, 0, 0, 431, 149, 432, 433, 152, 153, 98, 99, 0, 154, 155]), (10, [156, 156, 0, 0, 156, 156, 156, 156, 156, 156, 0, 157, 158, 156, 156, 156]), (2, [159, 159, 0, 0, 159, 159, 159, 159, 159, 159, 159, 0, 160, 159, 159, 159]), (11, [161, 161, 161, 0, 161, 161, 161, 161, 161, 161, 161, 0, 0, 161, 161, 161]), (3, [101, 434, 435, 0, 0, 102, 436, 103, 104, 437, 153, 105, 106, 0, 438, 439]), (2, [440, 441, 0, 0, 441, 441, 441, 440, 440, 441, 441, 0, 442, 441, 441, 441]), (2, [440, 443, 0, 0, 443, 440, 443, 440, 440, 443, 443, 0, 444, 440, 443, 443]), (2, [440, 445, 0, 0, 445, 440, 445, 440, 440, 445, 445, 0, 446, 440, 445, 445]), (2, [440, 447, 0, 0, 447, 440, 447, 440, 440, 447, 447, 0, 448, 440, 447, 447]), (2, [159, 159, 0, 0, 159, 159, 159, 159, 159, 159, 159, 0, 160, 159, 159, 159]), (11, [161, 161, 161, 0, 161, 161, 161, 161, 161, 161, 161, 0, 0, 161, 161, 161]), (3, [108, 449, 450, 0, 0, 109, 451, 110, 111, 452, 153, 453, 112, 0, 454, 455]), (11, [456, 457, 457, 0, 457, 457, 457, 456, 456, 457, 457, 0, 0, 457, 457, 457]), (11, [456, 458, 456, 0, 458, 456, 458, 456, 456, 458, 458, 0, 0, 456, 458, 458]), (11, [456, 459, 456, 0, 459, 456, 459, 456, 456, 459, 459, 0, 0, 456, 459, 459]), (11, [456, 460, 456, 0, 460, 456, 460, 456, 456, 460, 460, 0, 0, 456, 460, 460]), (11, [161, 161, 161, 0, 161, 161, 161, 161, 161, 161, 161, 0, 0, 161, 161, 161]), (3, [114, 163, 164, 0, 0, 126, 165, 127, 128, 166, 153, 167, 168, 0, 154, 170]), (4, [115, 461, 314, 462, 0, 0, 463, 388, 389, 464, 465, 321, 322, 323, 0, 466]), (5, [0, 467, 229, 116, 230, 0, 0, 231, 232, 468, 469, 234, 235, 230, 230, 230]), (15, [470, 117, 207, 470, 208, 0, 0, 209, 210, 471, 472, 213, 214, 208, 208, 0]), (14, [473, 118, 343, 473, 344, 0, 122, 346, 347, 474, 475, 350, 351, 344, 0, 0]), (6, [0, 0, 171, 119, 173, 173, 0, 174, 175, 120, 121, 178, 179, 173, 173, 173]), (10, [392, 393, 0, 0, 393, 393, 393, 392, 392, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 396, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 398, 399]), (6, [0, 0, 171, 123, 173, 173, 0, 174, 175, 124, 125, 178, 179, 173, 173, 173]), (10, [403, 393, 0, 0, 393, 393, 393, 403, 403, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 404, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 405, 399]), (4, [476, 477, 478, 462, 0, 0, 479, 480, 481, 482, 483, 484, 485, 332, 0, 486]), (6, [0, 0, 197, 487, 198, 198, 0, 487, 420, 488, 489, 199, 200, 198, 198, 198])]
private def br_4 : List (Nat × List Nat) := [(6, [0, 0, 201, 490, 202, 202, 0, 487, 490, 491, 492, 203, 204, 202, 202, 202]), (3, [130, 163, 164, 0, 0, 142, 165, 143, 144, 166, 153, 167, 168, 0, 154, 155]), (5, [0, 493, 229, 131, 230, 0, 0, 231, 232, 494, 495, 234, 235, 230, 230, 230]), (14, [132, 496, 343, 497, 344, 0, 498, 376, 377, 499, 500, 350, 351, 344, 0, 0]), (15, [501, 133, 207, 501, 208, 0, 0, 209, 210, 502, 503, 213, 214, 208, 208, 0]), (4, [134, 504, 314, 505, 0, 0, 506, 388, 389, 507, 508, 321, 322, 323, 0, 138]), (6, [0, 0, 171, 135, 173, 173, 0, 174, 175, 136, 137, 178, 179, 173, 173, 173]), (10, [392, 393, 0, 0, 393, 393, 393, 392, 392, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 396, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 398, 399]), (6, [0, 0, 171, 139, 173, 173, 0, 174, 175, 140, 141, 178, 179, 173, 173, 173]), (10, [392, 393, 0, 0, 393, 393, 393, 392, 392, 393, 0, 394, 395, 393, 393, 393]), (1, [236, 0, 0, 236, 237, 238, 237, 239, 240, 0, 241, 242, 243, 237, 401, 397]), (9, [268, 268, 0, 268, 269, 270, 269, 271, 272, 0, 0, 273, 274, 269, 402, 399]), (14, [509, 510, 511, 497, 497, 0, 512, 513, 514, 515, 516, 517, 518, 360, 0, 0]), (6, [0, 0, 197, 519, 198, 198, 0, 519, 420, 520, 521, 199, 200, 198, 198, 198]), (6, [0, 0, 201, 522, 202, 202, 0, 519, 522, 523, 524, 203, 204, 202, 202, 202])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(49246, 8609), (393, 65142), (1546, 63989), (425, 65110), (1610, 63925), (392, 65143), (264, 65271), (1544, 63991), (1032, 64503), (50762, 14773), (34378, 31157), (12, 59379), (12, 65523), (12, 63475), (2056, 59383), (2056, 63479), (4104, 61431), (50778, 14757), (14, 57841), (12, 57841), (78, 57777), (524, 57841), (2056, 57841), (4104, 57841), (49230, 8625), (32846, 25009), (1547, 63604), (49240, 16295), (15, 57456), (15, 57840), (15, 57712), (50776, 14759)]
private def lf_1 : List (Nat × Nat) := [(50264, 15271), (15, 63600), (15, 61552), (1579, 63572), (49624, 15911), (49496, 16039), (47, 63568), (47, 61520), (47, 57424), (49183, 8288), (49182, 8288), (49180, 8288), (49176, 16359), (49560, 15975), (49432, 16103), (49692, 8288), (50200, 15335), (51224, 8288), (53272, 8288), (104, 57360), (1674, 63604), (142, 57456), (142, 63600), (142, 61552), (1802, 63604), (268, 57456), (268, 63600), (268, 61552), (49561, 15974), (50714, 14821), (1547, 63508), (15, 57360)]
private def lf_2 : List (Nat × Nat) := [(15, 57744), (15, 57616), (51097, 14438), (50585, 14950), (15, 63504), (15, 61456), (1579, 63508), (50712, 14823), (47, 63504), (47, 61456), (47, 57360), (1674, 63508), (142, 63504), (142, 61456), (142, 57360), (1802, 63508), (268, 63504), (268, 61456), (268, 57360), (49625, 15910), (1547, 63540), (15, 57392), (15, 57776), (15, 57648), (49625, 15908), (15, 63536), (15, 61488), (11, 65140), (397, 57458), (43, 65108), (139, 65140), (267, 65140)]
private def lf_3 : List (Nat × Nat) := [(1035, 64116), (397, 63602), (397, 61554), (49756, 8611), (49242, 16293), (50266, 15269), (429, 63570), (429, 61522), (396, 63603), (396, 61555), (268, 57587), (268, 63731), (268, 61683), (49244, 8611), (266, 57456), (51288, 8611), (53336, 8611), (49625, 15396), (56, 16263), (441, 15878), (441, 15364), (441, 15942), (56, 16262), (56, 16134), (441, 15876), (441, 65094), (441, 48710), (523, 64628), (397, 57970), (555, 64596), (651, 64628), (779, 64628)]
private def lf_4 : List (Nat × Nat) := [(397, 64114), (397, 62066), (50200, 8288), (49242, 15781), (1067, 64084), (50264, 9123), (49754, 15781), (429, 64082), (429, 62034), (142, 57392), (142, 57648), (49247, 8224), (56, 15878), (56, 15364), (56, 16327), (56, 15876), (56, 65479), (56, 49095), (1162, 64116), (396, 64115), (396, 62067), (1674, 63605), (49241, 16294), (49246, 8225), (49497, 16038), (142, 63601), (142, 61553), (49243, 15780), (49757, 8610), (1162, 64117), (49755, 15780), (50265, 9122)]
private def lf_5 : List (Nat × Nat) := [(268, 58099), (268, 64243), (268, 62195), (49244, 9123), (50008, 15527), (51288, 9123), (53336, 9123), (409, 65126), (1562, 63973), (1547, 14356), (24, 65511), (1626, 63909), (15, 8592), (15, 8464), (1945, 63590), (1433, 64102), (15, 14352), (15, 12304), (15, 8208), (34394, 31141), (1579, 14356), (408, 65127), (280, 65255), (1560, 63975), (1048, 64487), (47, 14352), (47, 12304), (47, 8208), (1674, 14356), (142, 14352), (142, 12304), (142, 8208)]
private def lf_6 : List (Nat × Nat) := [(1802, 14356), (268, 14352), (268, 12304), (268, 8208), (16793, 48742), (17946, 47589), (1547, 30740), (15, 24592), (18010, 47525), (15, 24976), (15, 24848), (18329, 47206), (17817, 47718), (15, 30736), (15, 28688), (1579, 30740), (16408, 49127), (16792, 48743), (16664, 48871), (17944, 47591), (17432, 48103), (47, 30736), (47, 28688), (47, 24592), (1674, 30740), (142, 30736), (142, 28688), (142, 24592), (1802, 30740), (268, 30736), (268, 28688), (268, 24592)]
private def lf_7 : List (Nat × Nat) := [(457, 65078), (1547, 63924), (1547, 63796), (457, 65076), (457, 64564), (457, 32278), (16408, 8673), (1547, 31124), (1547, 30996), (457, 32276), (457, 31764), (457, 65046), (49176, 8673), (1547, 63892), (1547, 63764), (457, 65044), (457, 64532), (457, 15894), (24, 8673), (1547, 14740), (1547, 14612), (457, 15892), (457, 15380), (49240, 10147), (397, 58994), (397, 65138), (397, 63090), (16395, 15988), (32779, 32372), (16907, 15476), (33291, 31860), (88, 10147)]
private def lf_8 : List (Nat × Nat) := [(16395, 48756), (16907, 48244), (16472, 10147), (49163, 15988), (49675, 15476), (16427, 15956), (16939, 15444), (16427, 48724), (16939, 48212), (1642, 63893), (49182, 8673), (49180, 8673), (1579, 63892), (1579, 63764), (49692, 8673), (50200, 8673), (51224, 8673), (53272, 8673), (456, 65079), (142, 57712), (1992, 63543), (1480, 64055), (328, 65207), (1864, 63671), (1352, 64183), (1929, 63606), (1961, 63574), (1928, 63607), (1800, 63735), (1417, 64118), (1449, 64086), (1416, 64119)]
private def lf_9 : List (Nat × Nat) := [(1288, 64247), (14, 63985), (12, 63985), (78, 63921), (524, 63985), (49230, 14769), (32846, 31153), (50778, 8613), (2441, 58998), (2441, 63094), (2473, 58966), (2473, 63062), (2440, 58999), (2440, 63095), (2312, 59127), (2312, 63223), (14, 61937), (12, 61937), (78, 61873), (524, 61937), (2056, 61937), (49230, 12721), (32846, 29105), (50778, 10661), (4489, 61046), (4521, 61014), (4488, 61047), (4360, 61175), (16809, 15894), (24, 57825), (16809, 15958), (16809, 15892)]
private def lf_10 : List (Nat × Nat) := [(16809, 15380), (16809, 48726), (49609, 15926), (49609, 15924), (49609, 15412), (49545, 15990), (51081, 14454), (50569, 14966), (16777, 15990), (18313, 14454), (17801, 14966), (1642, 14741), (30, 57825), (28, 57825), (94, 57761), (1579, 14740), (1579, 14612), (540, 57825), (1048, 57825), (2072, 57825), (4120, 57825), (32862, 24993), (49608, 15927), (51144, 14391), (50632, 14903), (49480, 16055), (51016, 14519), (50504, 15031), (33225, 32310), (33225, 32308), (33225, 31796), (33193, 32278)]
private def lf_11 : List (Nat × Nat) := [(16408, 41441), (33193, 32342), (33193, 32276), (33193, 31764), (33161, 32374), (34697, 30838), (34185, 31350), (33193, 15894), (24, 41441), (33193, 15958), (33193, 15892), (33193, 15380), (1642, 31125), (16414, 41441), (16412, 41441), (16478, 41377), (1579, 31124), (1579, 30996), (16924, 41441), (17432, 41441), (18456, 41441), (20504, 41441), (33224, 32311), (34760, 30775), (34248, 31287), (33096, 32439), (34632, 30903), (34120, 31415)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 145 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 145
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
private theorem cert_0 : check 3 1 (extend g_0 8 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 6 (extend g_s1 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 12 (extend g_s1 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 17 (extend g_s1 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 28 (extend g_s1 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 48 (extend g_s1 12 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 53 (extend g_s1 12 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 50778) (b := 14757) sub' (by decide)
  · exact sound deg 4 6 _ sub' cert_1
  · exact good_sound (a := 50778) (b := 14757) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 50778) (b := 14757) sub' (by decide)
  · exact sound deg 3 12 _ sub' cert_2
  · exact good_sound (a := 50778) (b := 14757) sub' (by decide)
  · exact good_sound (a := 50778) (b := 14757) sub' (by decide)
  · exact sound deg 5 17 _ sub' cert_3
  · exact sound deg 6 28 _ sub' cert_4
  · exact good_sound (a := 50778) (b := 14757) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 50778) (b := 14757) sub' (by decide)
  · exact sound deg 3 48 _ sub' cert_5
  · exact sound deg 3 53 _ sub' cert_6

private def g_s2 : Graph := extend g_0 8 6

private def g_s3 : Graph := extend g_s2 3 0

private def g_s4 : Graph := extend g_s3 5 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 61 (extend g_s4 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 75 (extend g_s4 14 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 61 _ sub' cert_7
  · exact good_sound (a := 457) (b := 32278) sub' (by decide)
  · exact good_sound (a := 1547) (b := 30740) sub' (by decide)
  · exact good_sound (a := 16408) (b := 8673) sub' (by decide)
  · exact good_sound (a := 15) (b := 24592) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 75 _ sub' cert_8
  · exact good_sound (a := 1547) (b := 31124) sub' (by decide)
  · exact good_sound (a := 1547) (b := 30996) sub' (by decide)
  · exact good_sound (a := 457) (b := 32276) sub' (by decide)
  · exact good_sound (a := 457) (b := 31764) sub' (by decide)
  · exact good_sound (a := 15) (b := 30736) sub' (by decide)
  · exact good_sound (a := 15) (b := 28688) sub' (by decide)
  · exact good_sound (a := 15) (b := 24592) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 457) (b := 65078) sub' (by decide)
  · exact good_sound (a := 1547) (b := 63540) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 15) (b := 57392) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1547) (b := 63924) sub' (by decide)
  · exact good_sound (a := 1547) (b := 63796) sub' (by decide)
  · exact good_sound (a := 457) (b := 65076) sub' (by decide)
  · exact good_sound (a := 457) (b := 64564) sub' (by decide)
  · exact good_sound (a := 15) (b := 63536) sub' (by decide)
  · exact good_sound (a := 15) (b := 61488) sub' (by decide)
  · exact good_sound (a := 15) (b := 57392) sub' (by decide)
  · exact good_sound (a := 15) (b := 57392) sub' (by decide)
  · exact good_sound (a := 15) (b := 57392) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 89 (extend g_s2 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 90 (extend g_s2 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 91 (extend g_s2 3 8) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 14) (b := 57841) sub' (by decide)
  · exact good_sound (a := 12) (b := 57841) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 89 _ sub' cert_9
  · exact good_sound (a := 1610) (b := 63925) sub' (by decide)
  · exact sound deg 2 90 _ sub' cert_10
  · exact sound deg 2 91 _ sub' cert_11
  · exact good_sound (a := 524) (b := 57841) sub' (by decide)
  · exact good_sound (a := 1032) (b := 64503) sub' (by decide)
  · exact good_sound (a := 2056) (b := 57841) sub' (by decide)
  · exact good_sound (a := 4104) (b := 57841) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 50762) (b := 14773) sub' (by decide)
  · exact good_sound (a := 34378) (b := 31157) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 92 (extend g_0 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 96 (extend g_0 8 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 100 (extend g_0 8 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 107 (extend g_0 8 12) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 8 14

private def g_s6 : Graph := extend g_s5 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 115 (extend g_s6 4 0) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 115 _ sub' cert_16
  · exact good_sound (a := 16809) (b := 15894) sub' (by decide)
  · exact good_sound (a := 1547) (b := 14356) sub' (by decide)
  · exact good_sound (a := 24) (b := 57825) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16809) (b := 15958) sub' (by decide)
  · exact good_sound (a := 1547) (b := 14740) sub' (by decide)
  · exact good_sound (a := 1547) (b := 14612) sub' (by decide)
  · exact good_sound (a := 16809) (b := 15892) sub' (by decide)
  · exact good_sound (a := 16809) (b := 15380) sub' (by decide)
  · exact good_sound (a := 15) (b := 14352) sub' (by decide)
  · exact good_sound (a := 15) (b := 12304) sub' (by decide)
  · exact good_sound (a := 15) (b := 8208) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16809) (b := 48726) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 126 (extend g_s5 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 127 (extend g_s5 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 128 (extend g_s5 3 8) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_6 deg sub'
  · exact good_sound (a := 14) (b := 57841) sub' (by decide)
  · exact good_sound (a := 12) (b := 57841) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 126 _ sub' cert_17
  · exact good_sound (a := 78) (b := 57777) sub' (by decide)
  · exact sound deg 2 127 _ sub' cert_18
  · exact sound deg 2 128 _ sub' cert_19
  · exact good_sound (a := 524) (b := 57841) sub' (by decide)
  · exact good_sound (a := 1032) (b := 64503) sub' (by decide)
  · exact good_sound (a := 2056) (b := 57841) sub' (by decide)
  · exact good_sound (a := 4104) (b := 57841) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 50762) (b := 14773) sub' (by decide)
  · exact good_sound (a := 32846) (b := 25009) sub' (by decide)

private def g_s7 : Graph := extend g_0 8 15

private def g_s8 : Graph := extend g_s7 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 131 (extend g_s8 5 3) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 33225) (b := 32310) sub' (by decide)
  · exact good_sound (a := 1547) (b := 63540) sub' (by decide)
  · exact sound deg 6 131 _ sub' cert_20
  · exact good_sound (a := 15) (b := 57392) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 15) (b := 57776) sub' (by decide)
  · exact good_sound (a := 15) (b := 57648) sub' (by decide)
  · exact good_sound (a := 33225) (b := 32308) sub' (by decide)
  · exact good_sound (a := 33225) (b := 31796) sub' (by decide)
  · exact good_sound (a := 15) (b := 63536) sub' (by decide)
  · exact good_sound (a := 15) (b := 61488) sub' (by decide)
  · exact good_sound (a := 15) (b := 57392) sub' (by decide)
  · exact good_sound (a := 15) (b := 57392) sub' (by decide)
  · exact good_sound (a := 15) (b := 57392) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 142 (extend g_s7 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 143 (extend g_s7 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 144 (extend g_s7 3 8) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact good_sound (a := 14) (b := 57841) sub' (by decide)
  · exact good_sound (a := 12) (b := 57841) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 142 _ sub' cert_21
  · exact good_sound (a := 78) (b := 57777) sub' (by decide)
  · exact sound deg 2 143 _ sub' cert_22
  · exact sound deg 2 144 _ sub' cert_23
  · exact good_sound (a := 524) (b := 57841) sub' (by decide)
  · exact good_sound (a := 1032) (b := 64503) sub' (by decide)
  · exact good_sound (a := 2056) (b := 57841) sub' (by decide)
  · exact good_sound (a := 4104) (b := 57841) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 50762) (b := 14773) sub' (by decide)
  · exact good_sound (a := 34378) (b := 31157) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49246) (b := 8609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 49246) (b := 8609) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 49246) (b := 8609) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 92 _ sub' cert_12
  · exact sound deg 3 96 _ sub' cert_13
  · exact sound deg 3 100 _ sub' cert_14
  · exact sound deg 3 107 _ sub' cert_15
  · exact good_sound (a := 49246) (b := 8609) sub' (by decide)
  · exact node_5 deg sub'
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30333

theorem PEqualNP.Outside.L_lib_30333 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 13], [5, 14], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 12], [3, 4], [4, 5], [5, 15], [5, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30333.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

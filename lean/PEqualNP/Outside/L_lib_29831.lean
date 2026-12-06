import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29831

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 9], [4, 10], [5, 11], [0, 6], [0, 12], [1, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 8 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [0, 0, 157, 1, 157, 94, 157, 129, 157, 157, 130, 157, 0]), (6, [0, 2, 158, 31, 158, 58, 0, 77, 158, 158, 79, 158, 0]), (7, [159, 0, 3, 160, 4, 161, 15, 0, 0, 20, 162, 27, 163]), (1, [164, 0, 0, 0, 165, 166, 167, 168, 169, 170, 171, 172, 173]), (9, [174, 175, 176, 0, 0, 177, 178, 5, 176, 0, 179, 180, 181]), (1, [164, 0, 0, 0, 6, 166, 182, 168, 183, 184, 171, 185, 186]), (2, [187, 188, 0, 0, 7, 189, 190, 10, 191, 0, 192, 193, 194]), (10, [8, 195, 196, 196, 0, 0, 197, 9, 196, 196, 0, 198, 199]), (5, [0, 200, 201, 202, 201, 0, 0, 203, 201, 201, 202, 201, 204]), (0, [0, 0, 205, 206, 205, 205, 205, 0, 205, 205, 206, 205, 205]), (8, [11, 0, 0, 207, 207, 207, 207, 12, 0, 208, 207, 207, 207]), (0, [0, 0, 206, 209, 209, 209, 209, 0, 210, 211, 209, 209, 209]), (10, [13, 195, 196, 196, 0, 0, 197, 14, 196, 196, 0, 198, 199]), (5, [0, 200, 201, 202, 201, 0, 0, 203, 201, 201, 202, 201, 204]), (0, [0, 0, 205, 206, 205, 205, 205, 0, 205, 205, 206, 205, 205]), (5, [0, 212, 212, 212, 212, 0, 0, 16, 212, 212, 212, 212, 213]), (10, [17, 214, 214, 214, 0, 0, 215, 215, 214, 214, 0, 216, 217]), (11, [218, 219, 220, 219, 220, 0, 0, 18, 220, 220, 219, 0, 221]), (1, [164, 0, 0, 0, 222, 223, 19, 168, 224, 225, 226, 227, 228]), (0, [0, 0, 229, 229, 229, 229, 230, 0, 229, 229, 229, 229, 231]), (1, [164, 0, 0, 0, 232, 166, 233, 168, 234, 21, 171, 235, 236]), (2, [237, 238, 0, 0, 239, 240, 241, 22, 191, 0, 242, 243, 244]), (8, [23, 0, 0, 207, 207, 207, 207, 24, 0, 208, 207, 207, 207]), (0, [0, 0, 245, 209, 209, 209, 209, 0, 210, 211, 209, 209, 209]), (9, [246, 184, 176, 0, 0, 247, 25, 248, 176, 0, 249, 26, 250]), (11, [251, 225, 252, 253, 252, 0, 0, 225, 252, 252, 253, 0, 254]), (4, [255, 256, 257, 258, 0, 0, 259, 256, 257, 257, 258, 0, 260]), (4, [261, 262, 257, 262, 0, 0, 263, 28, 257, 257, 262, 0, 264]), (1, [164, 0, 0, 0, 265, 166, 266, 168, 267, 256, 171, 29, 268]), (10, [30, 269, 270, 270, 0, 0, 271, 216, 270, 270, 0, 216, 272]), (5, [0, 273, 201, 274, 201, 0, 0, 275, 201, 201, 274, 201, 276]), (1, [164, 0, 0, 0, 32, 166, 46, 168, 49, 50, 171, 53, 277])]
private def br_1 : List (Nat × List Nat) := [(11, [278, 222, 252, 33, 252, 0, 0, 222, 252, 252, 45, 0, 279]), (7, [159, 0, 165, 160, 34, 161, 219, 0, 0, 232, 162, 44, 163]), (9, [280, 175, 281, 0, 0, 282, 178, 35, 281, 0, 283, 180, 181]), (2, [284, 188, 0, 0, 36, 285, 190, 39, 286, 0, 287, 193, 194]), (10, [37, 195, 196, 196, 0, 0, 197, 38, 196, 196, 0, 198, 199]), (5, [0, 200, 201, 288, 201, 0, 0, 203, 201, 201, 288, 201, 289]), (0, [0, 0, 205, 290, 205, 205, 205, 0, 205, 205, 290, 205, 205]), (8, [40, 0, 0, 207, 207, 207, 207, 41, 0, 208, 207, 207, 207]), (0, [0, 0, 290, 209, 209, 209, 209, 0, 210, 211, 209, 209, 209]), (10, [42, 195, 196, 196, 0, 0, 197, 43, 196, 196, 0, 198, 199]), (5, [0, 200, 201, 288, 201, 0, 0, 203, 201, 201, 288, 201, 289]), (0, [0, 0, 205, 290, 205, 205, 205, 0, 205, 205, 290, 205, 205]), (4, [291, 265, 257, 262, 0, 0, 292, 265, 257, 257, 262, 0, 293]), (3, [294, 295, 296, 0, 0, 297, 298, 295, 296, 296, 0, 299, 300]), (7, [159, 0, 167, 301, 182, 161, 47, 0, 0, 233, 302, 266, 163]), (5, [0, 212, 303, 303, 303, 0, 0, 48, 303, 303, 303, 303, 304]), (0, [0, 0, 230, 305, 230, 305, 230, 0, 230, 230, 305, 230, 230]), (7, [159, 0, 169, 306, 183, 161, 224, 0, 0, 234, 307, 267, 163]), (9, [246, 184, 176, 0, 0, 247, 51, 184, 176, 0, 249, 52, 308]), (11, [251, 225, 252, 309, 252, 0, 0, 225, 252, 252, 309, 0, 310]), (4, [255, 256, 257, 311, 0, 0, 259, 256, 257, 257, 311, 0, 312]), (7, [159, 0, 172, 313, 185, 161, 54, 0, 0, 235, 314, 55, 163]), (4, [315, 316, 257, 317, 0, 0, 318, 319, 257, 257, 317, 0, 320]), (4, [321, 262, 257, 317, 0, 0, 318, 56, 257, 257, 317, 0, 320]), (10, [57, 269, 322, 322, 0, 0, 271, 323, 322, 322, 0, 323, 324]), (5, [0, 273, 201, 325, 201, 0, 0, 275, 201, 201, 325, 201, 326]), (1, [164, 0, 0, 0, 59, 166, 60, 168, 62, 63, 171, 75, 277]), (10, [327, 328, 196, 328, 0, 0, 197, 328, 196, 196, 0, 198, 329]), (7, [159, 0, 167, 301, 182, 161, 61, 0, 0, 233, 302, 266, 163]), (10, [327, 328, 330, 328, 0, 0, 215, 328, 330, 330, 0, 216, 329]), (7, [159, 0, 169, 306, 183, 161, 224, 0, 0, 234, 307, 267, 163]), (10, [327, 328, 331, 328, 0, 0, 332, 328, 331, 64, 0, 333, 329])]
private def br_2 : List (Nat × List Nat) := [(7, [159, 0, 170, 160, 195, 161, 214, 0, 0, 65, 162, 269, 163]), (2, [334, 335, 0, 0, 336, 337, 337, 66, 191, 0, 242, 338, 339]), (3, [340, 341, 342, 0, 0, 67, 343, 341, 342, 70, 0, 344, 345]), (11, [251, 225, 346, 68, 346, 0, 0, 225, 346, 346, 297, 0, 310]), (9, [246, 184, 281, 0, 0, 347, 347, 248, 281, 0, 348, 69, 308]), (4, [349, 350, 351, 350, 0, 0, 259, 350, 351, 351, 352, 0, 353]), (8, [71, 0, 0, 208, 208, 208, 208, 72, 0, 208, 208, 208, 208]), (0, [0, 0, 354, 211, 211, 211, 211, 0, 210, 211, 211, 211, 211]), (9, [246, 184, 176, 0, 0, 247, 73, 248, 176, 0, 355, 74, 308]), (11, [356, 347, 252, 347, 347, 0, 0, 347, 252, 252, 357, 0, 358]), (4, [349, 350, 257, 350, 0, 0, 259, 350, 257, 257, 352, 0, 353]), (10, [327, 328, 322, 328, 0, 0, 271, 328, 322, 322, 0, 76, 329]), (7, [159, 0, 172, 313, 359, 161, 216, 0, 0, 235, 314, 216, 163]), (7, [159, 0, 360, 160, 361, 161, 362, 0, 0, 363, 162, 364, 78]), (5, [0, 365, 365, 365, 365, 0, 0, 366, 365, 365, 365, 365, 366]), (1, [164, 0, 0, 0, 80, 166, 81, 168, 83, 84, 171, 92, 277]), (3, [367, 368, 296, 0, 0, 369, 370, 368, 296, 296, 0, 299, 371]), (7, [159, 0, 167, 301, 182, 161, 82, 0, 0, 233, 302, 266, 163]), (3, [367, 368, 372, 0, 0, 369, 373, 368, 372, 372, 0, 374, 371]), (7, [159, 0, 169, 306, 183, 161, 224, 0, 0, 234, 307, 267, 163]), (3, [367, 368, 342, 0, 0, 369, 343, 368, 342, 85, 0, 344, 371]), (7, [159, 0, 170, 160, 375, 161, 376, 0, 0, 86, 377, 378, 163]), (2, [379, 380, 0, 0, 381, 381, 381, 87, 382, 0, 381, 381, 383]), (8, [88, 0, 0, 208, 208, 208, 208, 89, 0, 208, 208, 208, 208]), (0, [0, 0, 354, 211, 211, 211, 211, 0, 210, 211, 211, 211, 211]), (9, [246, 184, 176, 0, 0, 247, 90, 248, 176, 0, 249, 91, 308]), (11, [384, 348, 252, 348, 348, 0, 0, 348, 252, 252, 309, 0, 385]), (4, [386, 387, 257, 387, 0, 0, 259, 387, 257, 257, 311, 0, 388]), (3, [367, 368, 389, 0, 0, 369, 390, 368, 389, 389, 0, 93, 371]), (7, [159, 0, 172, 313, 391, 161, 374, 0, 0, 235, 392, 374, 163]), (7, [159, 0, 95, 160, 98, 161, 99, 0, 0, 105, 162, 123, 128]), (1, [164, 0, 0, 0, 165, 96, 167, 168, 169, 170, 97, 172, 173])]
private def br_3 : List (Nat × List Nat) := [(10, [393, 394, 395, 394, 0, 0, 396, 394, 395, 395, 0, 397, 398]), (3, [399, 400, 401, 0, 0, 402, 403, 400, 401, 401, 0, 404, 405]), (10, [393, 394, 195, 394, 0, 0, 406, 394, 195, 195, 0, 359, 407]), (5, [0, 212, 212, 212, 212, 0, 0, 100, 212, 212, 212, 212, 213]), (11, [408, 219, 409, 219, 409, 0, 0, 101, 409, 409, 219, 0, 221]), (10, [393, 394, 214, 394, 0, 0, 102, 394, 214, 214, 0, 410, 217]), (0, [0, 0, 230, 103, 230, 411, 230, 0, 230, 230, 104, 230, 230]), (1, [164, 0, 0, 0, 412, 413, 305, 414, 224, 415, 416, 417, 418]), (3, [399, 419, 376, 0, 0, 420, 421, 419, 376, 376, 0, 422, 423]), (10, [393, 394, 424, 394, 0, 0, 425, 394, 424, 106, 0, 426, 427]), (1, [164, 0, 0, 0, 196, 395, 330, 168, 428, 107, 122, 322, 429]), (2, [334, 335, 0, 0, 430, 431, 431, 108, 191, 0, 121, 432, 431]), (3, [399, 400, 342, 0, 0, 109, 433, 400, 342, 115, 0, 434, 435]), (8, [110, 0, 0, 208, 436, 437, 437, 111, 0, 208, 208, 438, 437]), (0, [0, 0, 354, 211, 439, 440, 440, 0, 210, 211, 211, 441, 440]), (11, [251, 225, 346, 112, 346, 0, 0, 225, 346, 346, 297, 0, 114]), (9, [246, 184, 281, 0, 0, 442, 442, 248, 281, 0, 443, 113, 442]), (4, [444, 445, 351, 445, 0, 0, 446, 445, 351, 351, 447, 0, 448]), (6, [0, 449, 450, 310, 450, 310, 0, 363, 450, 450, 369, 450, 0]), (8, [116, 0, 0, 208, 436, 437, 437, 117, 0, 208, 208, 438, 437]), (0, [0, 0, 354, 211, 439, 440, 440, 0, 210, 211, 211, 441, 440]), (9, [246, 184, 176, 0, 0, 451, 118, 248, 176, 0, 355, 119, 120]), (11, [452, 442, 252, 442, 442, 0, 0, 442, 252, 252, 453, 0, 454]), (4, [444, 445, 257, 445, 0, 0, 446, 445, 257, 257, 447, 0, 448]), (5, [0, 455, 456, 457, 457, 0, 0, 458, 456, 456, 459, 457, 456]), (3, [460, 461, 342, 0, 0, 462, 433, 461, 342, 463, 0, 434, 435]), (3, [399, 400, 401, 0, 0, 464, 433, 400, 401, 401, 0, 434, 435]), (4, [465, 262, 257, 262, 0, 0, 263, 124, 257, 257, 262, 0, 264]), (9, [466, 467, 468, 0, 0, 469, 469, 125, 468, 0, 470, 445, 469]), (10, [393, 394, 269, 394, 0, 0, 471, 394, 269, 269, 0, 126, 472]), (11, [473, 410, 252, 410, 252, 0, 0, 474, 252, 252, 410, 0, 127]), (6, [0, 475, 158, 323, 158, 476, 0, 364, 158, 158, 477, 158, 0])]
private def br_4 : List (Nat × List Nat) := [(5, [0, 365, 365, 365, 365, 0, 0, 478, 365, 365, 365, 365, 478]), (7, [159, 0, 479, 160, 480, 161, 481, 0, 0, 482, 162, 483, 484]), (3, [460, 461, 131, 0, 0, 485, 133, 461, 138, 139, 0, 149, 155]), (1, [164, 0, 0, 0, 296, 166, 372, 168, 132, 342, 401, 389, 486]), (7, [159, 0, 487, 487, 375, 161, 376, 0, 0, 488, 377, 378, 489]), (7, [159, 0, 403, 160, 490, 161, 134, 0, 0, 433, 491, 492, 137]), (5, [0, 212, 493, 212, 493, 0, 0, 135, 493, 493, 494, 493, 495]), (0, [0, 0, 496, 136, 496, 496, 230, 0, 496, 496, 421, 496, 230]), (1, [164, 0, 0, 0, 497, 413, 305, 414, 224, 498, 416, 499, 418]), (5, [0, 365, 493, 365, 493, 0, 0, 500, 493, 493, 494, 493, 495]), (7, [159, 0, 501, 160, 375, 161, 376, 0, 0, 502, 377, 378, 489]), (1, [164, 0, 0, 0, 296, 166, 372, 168, 140, 141, 401, 389, 486]), (7, [159, 0, 488, 503, 375, 161, 376, 0, 0, 503, 377, 378, 489]), (7, [159, 0, 170, 160, 375, 161, 376, 0, 0, 142, 377, 378, 489]), (2, [379, 380, 0, 0, 463, 463, 463, 143, 382, 0, 463, 463, 463]), (8, [144, 0, 0, 208, 504, 504, 504, 145, 0, 208, 504, 504, 504]), (0, [0, 0, 354, 211, 505, 505, 505, 0, 210, 211, 505, 505, 505]), (9, [246, 184, 176, 0, 0, 247, 146, 248, 176, 0, 506, 147, 148]), (11, [507, 443, 252, 443, 443, 0, 0, 443, 252, 252, 309, 0, 508]), (4, [509, 510, 257, 510, 0, 0, 259, 510, 257, 257, 311, 0, 511]), (5, [0, 455, 459, 457, 457, 0, 0, 512, 459, 459, 459, 457, 459]), (11, [513, 514, 252, 514, 252, 0, 0, 514, 252, 252, 150, 0, 152]), (7, [159, 0, 404, 160, 391, 161, 219, 0, 0, 434, 392, 151, 515]), (10, [516, 269, 269, 269, 0, 0, 471, 517, 269, 269, 0, 517, 472]), (7, [159, 0, 404, 160, 391, 161, 221, 0, 0, 434, 392, 153, 154]), (6, [0, 475, 158, 518, 158, 519, 0, 364, 158, 158, 520, 158, 0]), (4, [521, 522, 257, 522, 0, 0, 523, 524, 257, 257, 525, 0, 526]), (7, [159, 0, 405, 160, 527, 161, 528, 0, 0, 435, 529, 530, 156]), (5, [0, 365, 531, 365, 531, 0, 0, 500, 531, 531, 532, 531, 500])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(1195, 6996), (1195, 2900), (129, 8062), (1193, 6998), (161, 8030), (1185, 7006), (4225, 3966), (131, 8060), (1197, 6482), (163, 8028), (189, 4418), (130, 8060), (189, 258), (1197, 6994), (1187, 7004), (189, 6466), (189, 4354), (4344, 775), (177, 774), (187, 772), (6360, 807), (177, 4934), (6360, 1831), (177, 6982), (177, 4870), (177, 4418), (177, 258), (642, 7548), (177, 6466), (177, 4354), (4344, 263), (177, 262)]
private def lf_1 : List (Nat × Nat) := [(6360, 295), (177, 4422), (187, 260), (6360, 1319), (177, 6470), (177, 4358), (177, 1806), (179, 1804), (179, 5964), (179, 8012), (179, 5900), (2257, 1838), (1163, 2868), (2258, 1836), (176, 1807), (2258, 5932), (1162, 7029), (2258, 1837), (134, 7544), (134, 8056), (134, 7545), (134, 257), (134, 8057), (193, 3902), (193, 7998), (193, 1806), (5320, 2871), (7368, 823), (193, 5902), (5352, 2839), (193, 3870), (1163, 2836)]
private def lf_2 : List (Nat × Nat) := [(193, 7966), (2194, 5996), (162, 8028), (193, 258), (2706, 5484), (1155, 7036), (2178, 6012), (193, 4354), (194, 3901), (1194, 6997), (194, 7997), (1705, 6482), (697, 4418), (697, 258), (697, 6466), (697, 4354), (4856, 263), (697, 262), (1705, 6486), (6872, 295), (697, 4422), (6872, 1319), (697, 6470), (697, 4358), (2770, 1325), (643, 7548), (675, 7516), (640, 7551), (1699, 6492), (4737, 3454), (2707, 5484), (1195, 2836)]
private def lf_3 : List (Nat × Nat) := [(706, 3356), (706, 7452), (659, 5484), (658, 5484), (1195, 788), (2754, 1308), (2723, 5468), (2754, 5404), (7400, 791), (2209, 1822), (2209, 5982), (2209, 5918), (146, 5996), (2209, 4418), (2209, 258), (2209, 4354), (2209, 1806), (2242, 1804), (2211, 5964), (2242, 5900), (2241, 1854), (2242, 1852), (2208, 1807), (2242, 5948), (4226, 3964), (2195, 5996), (6290, 1900), (248, 775), (2202, 772), (2200, 4967), (2200, 5991), (248, 263)]
private def lf_4 : List (Nat × Nat) := [(2200, 4455), (2202, 260), (2200, 5479), (2259, 1836), (2259, 5932), (6354, 1837), (147, 5996), (3241, 4950), (4242, 1900), (139, 3860), (138, 3860), (179, 780), (171, 3860), (202, 3860), (179, 6988), (4234, 3860), (185, 4418), (1201, 4418), (195, 3900), (195, 7996), (4290, 3901), (185, 258), (1201, 258), (4738, 3452), (707, 3356), (6802, 1388), (2723, 1308), (4754, 1388), (185, 6466), (1201, 6466), (1256, 791), (193, 1822)]
private def lf_5 : List (Nat × Nat) := [(2211, 1820), (2211, 5980), (216, 2339), (2211, 5916), (3304, 791), (2211, 1804), (3272, 823), (2211, 5900), (2243, 1852), (2243, 5948), (1163, 2932), (1162, 2932), (5258, 2932), (195, 1804), (691, 1292), (691, 5452), (691, 7500), (1672, 263), (1672, 262), (1674, 2420), (1674, 356), (1674, 2404), (1672, 4359), (139, 2932), (138, 2932), (691, 268), (691, 4428), (691, 6476), (4234, 2932), (171, 2836), (2202, 868), (2202, 1892)]
private def lf_6 : List (Nat × Nat) := [(155, 2916), (154, 2916), (171, 788), (1178, 2916), (4250, 2916), (6866, 1325), (187, 1796), (2203, 868), (3226, 868), (6298, 868), (177, 8014), (2772, 1323), (2256, 1839), (192, 3903), (2768, 1327), (2240, 1855), (4225, 3902), (5288, 2903), (139, 3956), (138, 3956), (171, 3924), (179, 4940), (4234, 3956), (195, 780), (4296, 2871), (6344, 823), (177, 782), (193, 782), (1201, 782), (2209, 782), (648, 263), (648, 262)]
private def lf_7 : List (Nat × Nat) := [(650, 3444), (650, 260), (648, 4359), (2203, 1892), (6298, 1892), (155, 3940), (154, 3940), (4250, 3940), (2211, 780), (2211, 4940), (177, 6990), (1201, 6990), (1163, 7028), (1162, 7028), (163, 1804), (693, 5450), (693, 7498), (693, 5386), (139, 7028), (138, 7028), (1203, 780), (173, 7506), (693, 4426), (693, 6474), (693, 4362), (177, 5966), (177, 5902), (4320, 3871), (1194, 2836), (3210, 4980), (5322, 2869), (178, 5965)]
private def lf_8 : List (Nat × Nat) := [(162, 8029), (130, 8061), (690, 5453), (1186, 7005), (2178, 6013), (4226, 3965), (138, 8053), (170, 8021), (4298, 3893), (2186, 6005), (4234, 3957), (689, 1294), (689, 5454), (689, 7502), (689, 5390), (1672, 258), (4226, 1804), (1674, 6516), (1674, 4452), (1674, 6500), (689, 4430), (689, 6478), (689, 4366), (134, 6512), (134, 4448), (134, 6496), (134, 6513), (134, 4449), (134, 6497), (2202, 4964), (2202, 5988), (155, 7012)]
private def lf_9 : List (Nat × Nat) := [(154, 7012), (2721, 5470), (1178, 7012), (2721, 5406), (6801, 1390), (171, 2900), (673, 7518), (2203, 4964), (3226, 4964), (705, 7454), (2769, 1326), (2267, 4900), (4738, 3388), (4768, 3423), (2267, 5924), (139, 8052), (138, 8052), (681, 7510), (650, 7540), (681, 7506), (6368, 1823), (6368, 775), (2209, 774), (154, 772), (154, 4964), (154, 5988), (2209, 5966), (2209, 5902), (3211, 4980), (2176, 6015), (6273, 1918), (7306, 884)]
private def lf_10 : List (Nat × Nat) := [(3264, 831), (4256, 3935), (6868, 1323), (6352, 1839), (4288, 3903), (6864, 1327), (6336, 1855), (4224, 3967), (171, 8020), (4226, 780), (140, 258), (652, 258), (4225, 782), (177, 4942), (1201, 4942), (2209, 4942), (203, 2868), (203, 3892), (203, 7988), (4298, 2869), (178, 4941), (690, 4429), (2210, 4941), (5280, 2911), (693, 266), (689, 270), (648, 258), (134, 7536), (134, 7537), (1697, 6494), (2203, 5988), (707, 7452)]
private def lf_11 : List (Nat × Nat) := [(155, 8036), (154, 8036), (2723, 5404), (5792, 2399), (2187, 6004), (2186, 6004), (4225, 3870), (3201, 4990), (3200, 4991), (2248, 823), (6282, 884), (6282, 1908), (5344, 799), (4225, 1822), (2219, 5972), (5264, 2927), (6282, 1812), (2219, 5908), (177, 4878), (193, 4878), (1201, 4878), (2209, 4878), (4234, 2868), (4234, 3892)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 157 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 157
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 12 3

private def g_s2 : Graph := extend g_s1 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 7 2) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 9 7) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4344) (b := 775) sub' (by decide)
  · exact good_sound (a := 177) (b := 774) sub' (by decide)
  · exact good_sound (a := 187) (b := 772) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6360) (b := 807) sub' (by decide)
  · exact good_sound (a := 177) (b := 4934) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_1
  · exact good_sound (a := 187) (b := 772) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6360) (b := 1831) sub' (by decide)
  · exact good_sound (a := 177) (b := 6982) sub' (by decide)
  · exact good_sound (a := 177) (b := 4870) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 15 (extend g_s2 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 20 (extend g_s2 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 27 (extend g_s2 7 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 8062) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 3 _ sub' cert_0
  · exact good_sound (a := 1193) (b := 6998) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 161) (b := 8030) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 20 _ sub' cert_3
  · exact good_sound (a := 1185) (b := 7006) sub' (by decide)
  · exact sound deg 5 27 _ sub' cert_4
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)

private def g_s4 : Graph := extend g_s1 6 3

private def g_s5 : Graph := extend g_s4 1 4

private def g_s6 : Graph := extend g_s5 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 34 (extend g_s6 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 44 (extend g_s6 7 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 8062) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1197) (b := 6482) sub' (by decide)
  · exact good_sound (a := 1193) (b := 6998) sub' (by decide)
  · exact sound deg 6 34 _ sub' cert_5
  · exact good_sound (a := 161) (b := 8030) sub' (by decide)
  · exact good_sound (a := 193) (b := 3870) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1705) (b := 6482) sub' (by decide)
  · exact good_sound (a := 1185) (b := 7006) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_6
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 45 (extend g_s5 11 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2195) (b := 5996) sub' (by decide)
  · exact good_sound (a := 2194) (b := 5996) sub' (by decide)
  · exact good_sound (a := 1195) (b := 2836) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 1195) (b := 2836) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2194) (b := 5996) sub' (by decide)
  · exact good_sound (a := 1195) (b := 2836) sub' (by decide)
  · exact good_sound (a := 1195) (b := 2836) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 6290) (b := 1900) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 46 (extend g_s4 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 49 (extend g_s4 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 50 (extend g_s4 1 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 53 (extend g_s4 1 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 8060) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 163) (b := 8028) sub' (by decide)
  · exact sound deg 4 46 _ sub' cert_8
  · exact good_sound (a := 130) (b := 8060) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_9
  · exact sound deg 3 50 _ sub' cert_10
  · exact good_sound (a := 1187) (b := 7004) sub' (by decide)
  · exact sound deg 5 53 _ sub' cert_11
  · exact good_sound (a := 4226) (b := 3964) sub' (by decide)

private def g_s7 : Graph := extend g_s1 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 59 (extend g_s7 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 60 (extend g_s7 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 62 (extend g_s7 1 8) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 1 9

private def g_s9 : Graph := extend g_s8 10 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 65 (extend g_s9 7 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 8062) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1197) (b := 6994) sub' (by decide)
  · exact good_sound (a := 1193) (b := 6998) sub' (by decide)
  · exact good_sound (a := 177) (b := 1806) sub' (by decide)
  · exact good_sound (a := 161) (b := 8030) sub' (by decide)
  · exact good_sound (a := 193) (b := 1806) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 65 _ sub' cert_15
  · exact good_sound (a := 1185) (b := 7006) sub' (by decide)
  · exact good_sound (a := 2209) (b := 1806) sub' (by decide)
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1163) (b := 2932) sub' (by decide)
  · exact good_sound (a := 1162) (b := 2932) sub' (by decide)
  · exact good_sound (a := 691) (b := 1292) sub' (by decide)
  · exact good_sound (a := 1162) (b := 2932) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 691) (b := 5452) sub' (by decide)
  · exact good_sound (a := 1162) (b := 2932) sub' (by decide)
  · exact good_sound (a := 691) (b := 1292) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 691) (b := 7500) sub' (by decide)
  · exact good_sound (a := 5258) (b := 2932) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 75 (extend g_s7 1 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 8060) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 59 _ sub' cert_12
  · exact good_sound (a := 163) (b := 8028) sub' (by decide)
  · exact sound deg 3 60 _ sub' cert_13
  · exact good_sound (a := 130) (b := 8060) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_14
  · exact node_8 deg sub'
  · exact good_sound (a := 1187) (b := 7004) sub' (by decide)
  · exact sound deg 3 75 _ sub' cert_16
  · exact good_sound (a := 4226) (b := 3964) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 77 (extend g_s1 6 7) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s1 6 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 80 (extend g_s10 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 81 (extend g_s10 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 83 (extend g_s10 1 8) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 85 (extend g_s11 3 9) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 139) (b := 3956) sub' (by decide)
  · exact good_sound (a := 138) (b := 3956) sub' (by decide)
  · exact good_sound (a := 691) (b := 268) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 171) (b := 3924) sub' (by decide)
  · exact good_sound (a := 691) (b := 4428) sub' (by decide)
  · exact good_sound (a := 138) (b := 3956) sub' (by decide)
  · exact good_sound (a := 691) (b := 268) sub' (by decide)
  · exact sound deg 6 85 _ sub' cert_21
  · exact absurd (by decide) hn
  · exact good_sound (a := 691) (b := 6476) sub' (by decide)
  · exact good_sound (a := 4234) (b := 3956) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 92 (extend g_s10 1 11) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 8060) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 80 _ sub' cert_18
  · exact good_sound (a := 163) (b := 8028) sub' (by decide)
  · exact sound deg 3 81 _ sub' cert_19
  · exact good_sound (a := 130) (b := 8060) sub' (by decide)
  · exact sound deg 2 83 _ sub' cert_20
  · exact node_11 deg sub'
  · exact good_sound (a := 1187) (b := 7004) sub' (by decide)
  · exact sound deg 3 92 _ sub' cert_22
  · exact good_sound (a := 4226) (b := 3964) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 1195) (b := 2900) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 1195) (b := 2900) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact sound deg 3 77 _ sub' cert_17
  · exact good_sound (a := 1195) (b := 2900) sub' (by decide)
  · exact good_sound (a := 1195) (b := 2900) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 1195) (b := 2900) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s12 : Graph := extend g_0 12 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 95 (extend g_s12 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 98 (extend g_s12 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 99 (extend g_s12 7 6) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 7 9

private def g_s14 : Graph := extend g_s13 10 9

private def g_s15 : Graph := extend g_s14 1 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 108 (extend g_s15 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 121 (extend g_s15 2 10) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1672) (b := 263) sub' (by decide)
  · exact good_sound (a := 1672) (b := 262) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1674) (b := 6516) sub' (by decide)
  · exact good_sound (a := 1674) (b := 4452) sub' (by decide)
  · exact good_sound (a := 1674) (b := 4452) sub' (by decide)
  · exact sound deg 6 108 _ sub' cert_26
  · exact good_sound (a := 187) (b := 260) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 121 _ sub' cert_27
  · exact good_sound (a := 1674) (b := 6500) sub' (by decide)
  · exact good_sound (a := 1674) (b := 4452) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 122 (extend g_s14 1 10) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 8060) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 179) (b := 1804) sub' (by decide)
  · exact good_sound (a := 163) (b := 1804) sub' (by decide)
  · exact good_sound (a := 195) (b := 1804) sub' (by decide)
  · exact good_sound (a := 130) (b := 8060) sub' (by decide)
  · exact good_sound (a := 1672) (b := 258) sub' (by decide)
  · exact node_15 deg sub'
  · exact sound deg 2 122 _ sub' cert_28
  · exact good_sound (a := 2211) (b := 1804) sub' (by decide)
  · exact good_sound (a := 4226) (b := 1804) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1163) (b := 7028) sub' (by decide)
  · exact good_sound (a := 1162) (b := 7028) sub' (by decide)
  · exact good_sound (a := 689) (b := 1294) sub' (by decide)
  · exact good_sound (a := 1162) (b := 7028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 689) (b := 5454) sub' (by decide)
  · exact good_sound (a := 1162) (b := 7028) sub' (by decide)
  · exact good_sound (a := 689) (b := 1294) sub' (by decide)
  · exact node_14 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 689) (b := 7502) sub' (by decide)
  · exact good_sound (a := 689) (b := 5390) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 6 123 (extend g_s12 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 128 (extend g_s12 7 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 8062) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 95 _ sub' cert_23
  · exact good_sound (a := 1193) (b := 6998) sub' (by decide)
  · exact sound deg 2 98 _ sub' cert_24
  · exact good_sound (a := 161) (b := 8030) sub' (by decide)
  · exact sound deg 6 99 _ sub' cert_25
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 1185) (b := 7006) sub' (by decide)
  · exact sound deg 6 123 _ sub' cert_29
  · exact sound deg 2 128 _ sub' cert_30

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 129 (extend g_0 12 7) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_0 12 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 3 131 (extend g_s16 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 5 133 (extend g_s16 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 138 (extend g_s16 3 8) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s16 3 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 140 (extend g_s17 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 6 141 (extend g_s17 1 9) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 8060) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 179) (b := 780) sub' (by decide)
  · exact good_sound (a := 163) (b := 8028) sub' (by decide)
  · exact good_sound (a := 195) (b := 780) sub' (by decide)
  · exact good_sound (a := 130) (b := 8060) sub' (by decide)
  · exact sound deg 2 140 _ sub' cert_35
  · exact sound deg 6 141 _ sub' cert_36
  · exact good_sound (a := 1203) (b := 780) sub' (by decide)
  · exact good_sound (a := 2211) (b := 780) sub' (by decide)
  · exact good_sound (a := 4226) (b := 780) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 4 149 (extend g_s16 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 3 155 (extend g_s16 3 12) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 139) (b := 8052) sub' (by decide)
  · exact good_sound (a := 138) (b := 8052) sub' (by decide)
  · exact sound deg 3 131 _ sub' cert_32
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 171) (b := 8020) sub' (by decide)
  · exact sound deg 5 133 _ sub' cert_33
  · exact good_sound (a := 138) (b := 8052) sub' (by decide)
  · exact sound deg 2 138 _ sub' cert_34
  · exact node_17 deg sub'
  · exact absurd (by decide) hn
  · exact sound deg 4 149 _ sub' cert_37
  · exact sound deg 3 155 _ sub' cert_38

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1195) (b := 6996) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1195) (b := 6996) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 1195) (b := 6996) sub' (by decide)
  · exact sound deg 2 129 _ sub' cert_31
  · exact good_sound (a := 1195) (b := 6996) sub' (by decide)
  · exact good_sound (a := 1195) (b := 6996) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 1195) (b := 6996) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29831

theorem PEqualNP.Outside.L_lib_29831 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 10], [5, 11], [0, 6], [0, 12], [1, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29831.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

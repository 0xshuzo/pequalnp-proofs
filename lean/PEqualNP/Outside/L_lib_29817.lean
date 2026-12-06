import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29817

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [2, 3], [5, 6], [0, 13], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 13 ∧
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
  a.testBit 12 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 175, 1, 175, 76, 0, 0, 99, 126, 176, 175, 153, 174, 175]), (9, [177, 0, 0, 2, 178, 58, 179, 177, 177, 0, 73, 180, 177, 75]), (12, [0, 181, 182, 3, 183, 57, 184, 185, 186, 187, 188, 189, 0, 0]), (10, [190, 191, 0, 0, 192, 193, 194, 190, 190, 195, 0, 196, 4, 191]), (1, [197, 0, 0, 5, 198, 199, 200, 197, 197, 201, 0, 202, 31, 203]), (3, [204, 205, 6, 0, 0, 0, 206, 204, 204, 207, 205, 208, 209, 205]), (8, [210, 7, 0, 19, 211, 212, 213, 210, 0, 0, 214, 215, 210, 216]), (11, [217, 218, 218, 8, 218, 0, 0, 217, 217, 217, 218, 0, 10, 218]), (2, [219, 220, 0, 0, 0, 221, 222, 219, 219, 223, 224, 9, 219, 220]), (4, [225, 226, 227, 226, 0, 0, 228, 225, 225, 229, 226, 0, 225, 226]), (2, [230, 220, 0, 0, 0, 231, 232, 230, 230, 230, 220, 11, 12, 220]), (4, [225, 233, 227, 233, 0, 0, 228, 225, 225, 234, 233, 0, 225, 233]), (4, [235, 236, 227, 236, 0, 0, 13, 235, 235, 237, 236, 0, 16, 236]), (6, [0, 238, 239, 238, 238, 238, 0, 14, 15, 240, 238, 238, 0, 238]), (0, [0, 0, 241, 242, 243, 244, 245, 0, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 253, 254, 255, 256, 257, 0, 0, 258, 259, 260, 252, 261]), (6, [0, 238, 239, 238, 238, 238, 0, 17, 18, 240, 238, 238, 0, 238]), (0, [0, 0, 241, 242, 262, 244, 245, 0, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 253, 254, 263, 256, 257, 0, 0, 258, 259, 260, 252, 261]), (11, [217, 264, 264, 20, 264, 0, 0, 217, 217, 265, 264, 0, 22, 264]), (2, [219, 266, 0, 0, 0, 221, 222, 219, 219, 223, 224, 21, 219, 266]), (4, [267, 226, 268, 226, 0, 0, 269, 267, 267, 229, 226, 0, 267, 226]), (2, [230, 266, 0, 0, 0, 270, 232, 230, 230, 271, 266, 23, 24, 266]), (4, [267, 233, 268, 233, 0, 0, 269, 267, 267, 234, 233, 0, 267, 233]), (4, [235, 236, 268, 236, 0, 0, 25, 235, 235, 237, 236, 0, 28, 236]), (6, [0, 238, 272, 238, 238, 238, 0, 26, 27, 240, 238, 238, 0, 238]), (0, [0, 0, 241, 242, 243, 244, 245, 0, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 253, 254, 255, 256, 257, 0, 0, 258, 259, 260, 252, 261]), (6, [0, 238, 272, 238, 238, 238, 0, 29, 30, 240, 238, 238, 0, 238]), (0, [0, 0, 241, 242, 262, 244, 245, 0, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 253, 254, 263, 256, 257, 0, 0, 258, 259, 260, 252, 261]), (3, [204, 205, 32, 0, 0, 0, 206, 204, 204, 207, 205, 208, 209, 205])]
private def br_1 : List (Nat × List Nat) := [(8, [210, 33, 0, 45, 211, 212, 213, 210, 0, 0, 214, 215, 210, 216]), (11, [217, 218, 218, 34, 218, 0, 0, 217, 217, 217, 218, 0, 36, 218]), (2, [219, 220, 0, 0, 0, 221, 222, 219, 219, 223, 220, 35, 219, 220]), (4, [225, 226, 227, 226, 0, 0, 228, 225, 225, 229, 226, 0, 225, 226]), (2, [230, 220, 0, 0, 0, 231, 232, 230, 230, 230, 220, 37, 38, 220]), (4, [225, 233, 227, 233, 0, 0, 228, 225, 225, 234, 233, 0, 225, 233]), (4, [235, 236, 227, 236, 0, 0, 39, 235, 235, 237, 236, 0, 42, 236]), (6, [0, 238, 239, 238, 238, 238, 0, 40, 41, 240, 238, 238, 0, 238]), (0, [0, 0, 241, 242, 243, 244, 245, 0, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 253, 254, 255, 256, 257, 0, 0, 258, 259, 260, 252, 261]), (6, [0, 238, 239, 238, 238, 238, 0, 43, 44, 240, 238, 238, 0, 238]), (0, [0, 0, 241, 242, 262, 244, 245, 0, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 253, 254, 263, 256, 257, 0, 0, 258, 259, 260, 252, 261]), (11, [217, 264, 264, 46, 264, 0, 0, 217, 217, 265, 264, 0, 48, 264]), (2, [219, 266, 0, 0, 0, 221, 222, 219, 219, 223, 266, 47, 219, 266]), (4, [267, 226, 268, 226, 0, 0, 269, 267, 267, 229, 226, 0, 267, 226]), (2, [230, 266, 0, 0, 0, 270, 232, 230, 230, 271, 266, 49, 50, 266]), (4, [267, 233, 268, 233, 0, 0, 269, 267, 267, 234, 233, 0, 267, 233]), (4, [235, 236, 268, 236, 0, 0, 51, 235, 235, 237, 236, 0, 54, 236]), (6, [0, 238, 272, 238, 238, 238, 0, 52, 53, 240, 238, 238, 0, 238]), (0, [0, 0, 241, 242, 243, 244, 245, 0, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 253, 254, 255, 256, 257, 0, 0, 258, 259, 260, 252, 261]), (6, [0, 238, 272, 238, 238, 238, 0, 55, 56, 240, 238, 238, 0, 238]), (0, [0, 0, 241, 242, 262, 244, 245, 0, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 253, 254, 263, 256, 257, 0, 0, 258, 259, 260, 252, 261]), (3, [204, 205, 273, 0, 0, 0, 206, 204, 204, 207, 205, 208, 204, 205]), (12, [0, 274, 275, 276, 183, 59, 184, 185, 186, 187, 277, 189, 0, 0]), (3, [273, 205, 278, 0, 0, 0, 279, 273, 273, 207, 205, 280, 60, 205]), (11, [281, 282, 282, 282, 282, 0, 0, 281, 281, 281, 282, 0, 61, 282]), (2, [283, 284, 0, 0, 0, 285, 62, 283, 283, 283, 284, 69, 285, 284]), (4, [286, 287, 288, 287, 0, 0, 63, 286, 286, 289, 287, 0, 66, 287]), (6, [0, 290, 291, 290, 291, 290, 0, 64, 65, 292, 290, 291, 0, 290])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 293, 294, 295, 244, 245, 0, 296, 297, 298, 249, 250, 299]), (7, [252, 0, 300, 301, 302, 256, 257, 0, 0, 303, 304, 260, 252, 305]), (6, [0, 306, 291, 306, 291, 306, 0, 67, 68, 307, 306, 308, 0, 306]), (0, [0, 0, 309, 294, 262, 244, 245, 0, 310, 297, 298, 249, 250, 299]), (7, [252, 0, 311, 301, 263, 256, 257, 0, 0, 303, 304, 260, 252, 305]), (4, [286, 233, 288, 233, 0, 0, 312, 286, 286, 234, 233, 0, 70, 233]), (6, [0, 306, 291, 306, 313, 306, 0, 71, 72, 307, 306, 308, 0, 306]), (0, [0, 0, 309, 294, 314, 244, 245, 0, 310, 297, 298, 249, 250, 299]), (7, [252, 0, 311, 301, 315, 256, 257, 0, 0, 303, 304, 260, 252, 305]), (3, [316, 205, 74, 0, 0, 0, 317, 316, 316, 207, 205, 318, 316, 205]), (10, [319, 320, 0, 0, 321, 322, 323, 319, 319, 324, 0, 325, 319, 320]), (12, [0, 326, 327, 328, 329, 330, 184, 185, 186, 187, 331, 189, 0, 0]), (2, [332, 77, 0, 0, 0, 79, 333, 332, 332, 334, 94, 335, 332, 98]), (9, [177, 0, 0, 220, 336, 284, 179, 177, 177, 0, 337, 338, 177, 78]), (12, [0, 339, 339, 340, 341, 341, 184, 185, 186, 187, 342, 189, 0, 0]), (6, [0, 343, 80, 343, 343, 84, 0, 85, 88, 344, 343, 343, 0, 343]), (12, [0, 345, 182, 346, 183, 81, 184, 185, 186, 347, 348, 189, 0, 0]), (3, [349, 350, 349, 0, 0, 0, 351, 349, 349, 352, 350, 353, 82, 350]), (9, [354, 0, 0, 355, 83, 291, 179, 354, 354, 0, 356, 180, 354, 357]), (11, [358, 221, 281, 221, 221, 0, 0, 358, 358, 359, 221, 0, 358, 221]), (11, [290, 221, 290, 221, 221, 0, 0, 290, 290, 359, 221, 0, 290, 221]), (12, [0, 345, 182, 346, 183, 86, 184, 185, 186, 347, 348, 189, 0, 0]), (0, [0, 0, 360, 242, 87, 244, 245, 0, 361, 362, 363, 364, 250, 365]), (11, [366, 221, 293, 367, 366, 0, 0, 281, 296, 368, 369, 0, 366, 221]), (12, [0, 345, 182, 346, 183, 89, 184, 185, 186, 347, 348, 189, 0, 0]), (3, [349, 350, 349, 0, 0, 0, 351, 349, 349, 352, 350, 353, 90, 350]), (10, [370, 320, 0, 0, 371, 371, 372, 370, 370, 324, 0, 371, 91, 320]), (11, [281, 221, 281, 221, 221, 0, 0, 281, 281, 359, 221, 0, 92, 221]), (7, [252, 0, 373, 301, 374, 256, 257, 0, 0, 93, 259, 260, 252, 375]), (8, [210, 376, 0, 377, 376, 378, 213, 210, 0, 0, 214, 379, 210, 376]), (9, [177, 0, 0, 220, 336, 284, 179, 177, 177, 0, 95, 338, 177, 97]), (3, [316, 205, 96, 0, 0, 0, 317, 316, 316, 207, 205, 318, 316, 205])]
private def br_3 : List (Nat × List Nat) := [(10, [319, 320, 0, 0, 371, 371, 323, 319, 319, 324, 0, 371, 319, 320]), (12, [0, 342, 380, 340, 341, 341, 184, 185, 186, 187, 380, 189, 0, 0]), (12, [0, 381, 182, 340, 341, 341, 184, 185, 186, 382, 383, 189, 0, 0]), (0, [0, 0, 384, 100, 385, 107, 386, 0, 387, 388, 109, 389, 390, 125]), (6, [0, 391, 391, 101, 391, 104, 0, 242, 392, 393, 391, 391, 0, 391]), (11, [290, 394, 394, 102, 394, 0, 0, 395, 396, 397, 394, 0, 290, 394]), (2, [238, 398, 0, 0, 0, 399, 222, 400, 401, 402, 398, 103, 238, 398]), (4, [403, 404, 404, 403, 0, 0, 405, 406, 407, 408, 404, 0, 403, 404]), (11, [290, 394, 394, 105, 394, 0, 0, 395, 396, 397, 394, 0, 290, 394]), (2, [238, 398, 0, 0, 0, 367, 367, 400, 401, 402, 398, 106, 238, 398]), (4, [409, 404, 404, 409, 0, 0, 405, 406, 407, 408, 404, 0, 409, 404]), (6, [0, 410, 410, 410, 410, 108, 0, 244, 411, 412, 410, 410, 0, 410]), (11, [290, 413, 413, 413, 413, 0, 0, 414, 415, 416, 413, 0, 290, 413]), (3, [417, 205, 110, 0, 0, 0, 418, 115, 120, 207, 205, 419, 417, 205]), (10, [420, 320, 0, 0, 421, 422, 423, 111, 113, 324, 0, 424, 420, 320]), (12, [0, 425, 426, 426, 427, 273, 184, 428, 429, 430, 112, 189, 0, 0]), (9, [431, 0, 0, 188, 432, 278, 433, 431, 431, 0, 434, 435, 431, 436]), (12, [0, 425, 426, 426, 427, 273, 184, 428, 186, 430, 114, 189, 0, 0]), (9, [431, 0, 0, 188, 432, 278, 433, 431, 431, 0, 434, 435, 431, 436]), (10, [420, 320, 0, 0, 437, 438, 423, 116, 118, 324, 0, 439, 420, 320]), (12, [0, 425, 440, 441, 427, 273, 184, 428, 442, 430, 117, 189, 0, 0]), (9, [443, 0, 0, 444, 445, 277, 446, 443, 443, 0, 447, 448, 447, 443]), (12, [0, 425, 440, 441, 427, 273, 184, 428, 449, 430, 119, 189, 0, 0]), (9, [450, 0, 0, 444, 451, 452, 453, 443, 450, 0, 450, 454, 450, 443]), (10, [420, 320, 0, 0, 455, 456, 423, 121, 123, 324, 0, 457, 420, 320]), (12, [0, 425, 429, 441, 427, 273, 184, 428, 429, 430, 122, 189, 0, 0]), (9, [458, 0, 0, 458, 445, 277, 459, 443, 458, 0, 458, 460, 458, 443]), (12, [0, 425, 440, 441, 427, 273, 184, 428, 186, 430, 124, 189, 0, 0]), (9, [458, 0, 0, 458, 461, 277, 459, 443, 458, 0, 458, 460, 458, 443]), (12, [0, 462, 463, 464, 465, 299, 184, 466, 467, 468, 469, 189, 0, 0]), (7, [470, 0, 471, 127, 472, 135, 473, 0, 0, 140, 145, 474, 470, 152]), (3, [475, 205, 128, 0, 0, 0, 476, 475, 130, 207, 477, 478, 475, 205])]
private def br_4 : List (Nat × List Nat) := [(12, [0, 479, 182, 129, 427, 273, 184, 185, 186, 480, 481, 189, 0, 0]), (9, [431, 0, 0, 482, 432, 278, 433, 431, 431, 0, 483, 435, 431, 484]), (12, [0, 479, 485, 131, 427, 273, 184, 185, 186, 480, 481, 189, 0, 0]), (9, [486, 0, 0, 482, 132, 276, 487, 486, 486, 0, 483, 488, 482, 486]), (2, [489, 490, 0, 0, 0, 491, 492, 489, 493, 494, 490, 495, 133, 490]), (6, [0, 496, 496, 238, 496, 238, 0, 134, 254, 497, 496, 496, 0, 496]), (0, [0, 0, 241, 242, 498, 244, 499, 0, 246, 500, 363, 501, 250, 464]), (12, [0, 502, 503, 504, 183, 136, 184, 185, 505, 506, 507, 189, 0, 0]), (3, [273, 508, 508, 0, 0, 0, 509, 273, 510, 511, 508, 512, 137, 508]), (11, [281, 513, 513, 513, 513, 0, 0, 281, 514, 515, 513, 0, 138, 513]), (6, [0, 516, 516, 516, 516, 290, 0, 139, 256, 517, 516, 516, 0, 516]), (0, [0, 0, 293, 294, 366, 244, 499, 0, 296, 368, 298, 249, 250, 299]), (12, [0, 141, 182, 142, 183, 143, 184, 185, 518, 187, 144, 189, 0, 0]), (9, [519, 0, 0, 181, 520, 274, 521, 519, 522, 0, 523, 524, 519, 522]), (9, [519, 0, 0, 482, 520, 276, 521, 519, 486, 0, 483, 524, 519, 486]), (9, [519, 0, 0, 482, 520, 525, 521, 519, 330, 0, 483, 524, 519, 330]), (9, [519, 0, 0, 188, 520, 277, 521, 519, 443, 0, 483, 524, 519, 443]), (3, [477, 205, 146, 0, 0, 0, 526, 477, 149, 207, 205, 527, 477, 205]), (10, [528, 320, 0, 0, 529, 530, 531, 528, 147, 324, 0, 532, 528, 320]), (12, [0, 533, 426, 426, 427, 273, 184, 185, 186, 534, 148, 189, 0, 0]), (9, [431, 0, 0, 188, 432, 278, 433, 431, 431, 0, 434, 435, 431, 436]), (10, [528, 320, 0, 0, 535, 536, 531, 528, 150, 324, 0, 537, 528, 320]), (12, [0, 533, 440, 441, 427, 273, 184, 185, 186, 534, 151, 189, 0, 0]), (9, [443, 0, 0, 444, 538, 277, 539, 443, 443, 0, 483, 540, 483, 443]), (12, [0, 541, 542, 543, 544, 305, 184, 185, 545, 546, 547, 189, 0, 0]), (4, [548, 154, 548, 157, 0, 0, 549, 548, 548, 550, 165, 0, 548, 173]), (12, [0, 155, 182, 235, 183, 286, 184, 185, 186, 187, 551, 552, 0, 0]), (9, [177, 0, 0, 227, 156, 288, 179, 177, 177, 0, 553, 554, 177, 555]), (2, [332, 336, 0, 0, 0, 556, 333, 332, 332, 334, 336, 226, 332, 336]), (2, [332, 158, 0, 0, 0, 556, 333, 332, 332, 334, 160, 226, 332, 164]), (9, [177, 0, 0, 557, 557, 288, 179, 177, 177, 0, 558, 554, 177, 159]), (12, [0, 339, 339, 559, 559, 286, 184, 185, 186, 187, 342, 552, 0, 0])]
private def br_5 : List (Nat × List Nat) := [(9, [177, 0, 0, 557, 557, 288, 179, 177, 177, 0, 161, 554, 177, 163]), (10, [319, 560, 0, 0, 162, 561, 323, 319, 319, 562, 0, 561, 319, 560]), (12, [0, 523, 182, 559, 559, 286, 184, 185, 186, 563, 564, 552, 0, 0]), (12, [0, 342, 380, 559, 559, 286, 184, 185, 186, 187, 380, 552, 0, 0]), (12, [0, 565, 182, 559, 559, 286, 184, 185, 186, 566, 567, 552, 0, 0]), (12, [0, 166, 182, 235, 183, 286, 184, 185, 186, 187, 168, 552, 0, 0]), (9, [177, 0, 0, 227, 167, 288, 179, 177, 177, 0, 523, 554, 177, 568]), (2, [332, 336, 0, 0, 0, 556, 333, 332, 332, 334, 336, 226, 332, 336]), (2, [332, 567, 0, 0, 0, 556, 333, 332, 332, 334, 169, 226, 332, 567]), (1, [569, 0, 0, 570, 571, 572, 573, 569, 569, 574, 0, 572, 170, 575]), (9, [177, 0, 0, 227, 336, 288, 179, 177, 177, 0, 171, 554, 177, 380]), (3, [316, 205, 172, 0, 0, 0, 317, 316, 316, 207, 205, 576, 316, 205]), (10, [319, 320, 0, 0, 371, 577, 323, 319, 319, 324, 0, 577, 578, 320]), (12, [0, 579, 182, 235, 183, 286, 184, 185, 186, 580, 551, 552, 0, 0]), (12, [0, 581, 182, 582, 183, 583, 184, 185, 186, 584, 585, 189, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(6613, 9258), (6613, 9770), (4993, 11326), (7121, 9262), (5057, 11326), (7105, 9278), (6230, 9129), (6228, 10155), (6224, 10159), (4160, 12223), (6612, 9259), (6484, 9387), (6740, 9387), (7252, 9129), (6208, 10175), (4156, 10115), (4525, 9218), (4140, 12243), (6232, 10147), (4156, 10179), (4525, 9730), (4156, 12227), (4156, 9091), (4140, 11219), (6232, 9123), (4156, 9155), (4525, 8706), (4156, 11203), (4525, 8194), (5001, 11318), (4533, 9226), (5065, 11318)]
private def lf_1 : List (Nat × Nat) := [(4533, 9738), (7113, 9270), (4104, 12279), (4481, 11326), (4529, 9230), (4513, 9230), (4545, 11326), (5505, 10302), (6561, 9230), (4108, 8577), (4200, 12183), (5033, 11286), (4485, 11290), (5033, 9222), (4517, 11290), (4549, 11290), (4997, 11290), (5509, 10266), (5017, 11302), (6565, 9242), (5033, 9238), (5081, 11302), (6565, 9754), (6168, 10119), (7065, 9254), (6168, 10183), (6533, 9242), (6533, 9754), (4200, 10135), (4485, 9242), (4485, 9754), (4485, 11386)]
private def lf_2 : List (Nat × Nat) := [(5033, 11350), (4485, 11898), (4101, 12282), (4137, 12246), (4145, 9230), (4129, 12254), (4161, 11326), (4357, 11514), (4613, 11770), (5121, 11262), (6145, 10238), (4097, 12286), (4108, 8193), (4225, 12158), (4229, 12154), (4265, 12118), (4273, 9230), (4257, 12126), (4289, 11326), (4741, 11642), (5249, 11134), (6273, 10110), (4108, 8321), (4113, 10222), (4241, 10094), (4521, 11286), (4521, 11798), (4521, 9222), (4505, 11302), (4521, 9238), (4569, 11302), (6553, 9254)]
private def lf_3 : List (Nat × Nat) := [(4521, 9734), (4521, 11350), (4192, 10127), (6238, 9121), (6236, 9121), (6232, 9121), (7260, 9121), (5025, 9230), (4148, 10187), (4148, 12235), (4192, 12191), (5025, 11294), (4192, 10119), (5025, 9222), (4132, 12251), (4192, 10143), (4549, 9242), (5025, 9246), (4549, 9754), (6549, 9322), (5025, 11358), (6549, 9834), (6165, 10218), (4105, 12278), (4145, 10182), (6421, 9450), (4641, 11742), (5129, 11254), (4192, 8193), (6293, 10090), (4233, 12150), (4273, 10054)]
private def lf_4 : List (Nat × Nat) := [(4769, 11614), (5257, 11126), (4192, 8321), (4501, 9322), (4501, 9834), (4501, 11370), (4117, 10218), (4373, 9450), (4245, 10090), (6180, 10203), (6533, 9338), (4113, 12270), (4241, 12142), (6025, 10294), (6089, 10294), (8137, 8246), (6017, 10302), (4493, 9218), (6065, 8206), (6049, 8206), (6081, 10302), (4493, 9730), (8097, 8206), (4142, 9089), (4140, 9089), (4156, 9089), (4148, 9089), (4192, 9089), (5164, 9089), (4485, 11322), (4549, 11322), (4997, 11322)]
private def lf_5 : List (Nat × Nat) := [(6597, 9274), (5041, 9222), (6057, 8198), (7073, 9222), (4102, 9089), (4152, 10119), (4144, 10119), (5126, 9089), (4517, 11354), (4517, 11866), (7258, 9125), (6232, 10151), (7770, 8613), (7256, 9127), (4144, 10127), (4517, 9226), (4144, 10191), (4517, 9738), (4144, 12239), (4993, 11390), (5001, 11382), (6025, 10358), (4144, 9089), (7057, 9326), (4517, 11802), (4133, 12250), (4389, 11482), (4645, 11482), (5161, 11222), (6209, 9278), (4144, 8193), (6161, 10222)]
private def lf_6 : List (Nat × Nat) := [(6169, 10214), (6677, 9450), (7193, 9190), (4144, 10115), (4493, 11314), (4144, 10179), (4261, 12122), (6289, 10094), (4144, 8321), (4773, 11610), (4489, 11318), (6805, 9578), (6529, 9278), (5124, 9089), (5178, 9093), (5690, 8581), (5176, 9095), (6229, 10154), (6225, 10158), (4161, 12222), (6485, 9386), (6741, 9386), (6209, 10174), (4097, 12222), (4137, 11350), (4137, 12118), (4137, 11862), (4137, 11286), (4137, 12182), (4137, 12054), (4137, 11798), (4137, 9222)]
private def lf_7 : List (Nat × Nat) := [(6169, 10150), (4137, 10118), (4137, 9990), (4137, 9734), (4121, 12198), (4137, 9238), (4185, 12198), (4137, 10134), (4137, 10006), (4137, 9750), (4121, 12262), (4129, 11358), (4129, 12126), (4129, 11870), (4129, 11294), (4129, 12190), (4129, 12062), (4129, 11806), (5129, 11190), (5193, 11190), (7241, 9142), (5121, 11198), (5169, 8206), (5153, 8206), (5185, 11198), (7201, 8206), (6230, 9257), (4108, 10115), (4208, 10127), (6358, 9257), (4364, 9347), (6742, 9257)]
private def lf_8 : List (Nat × Nat) := [(4993, 9230), (5041, 9230), (5057, 9230), (6017, 8206), (7073, 9230), (5132, 9089), (5169, 9102), (5153, 9102), (7201, 9102), (4220, 10115), (4216, 10115), (4476, 9347), (5244, 9089), (5236, 9097), (8144, 8239), (6088, 10295), (6056, 10327), (8136, 8247), (4468, 9355), (5889, 10430), (5937, 8334), (5921, 8334), (5953, 10430), (7969, 8334), (5169, 8974), (5153, 8974), (7201, 8974), (5897, 10422), (5961, 10422), (8009, 8374), (8017, 8366), (4222, 8193)]
private def lf_9 : List (Nat × Nat) := [(4220, 8193), (4216, 8193), (4208, 8193), (4270, 8193), (4476, 8193), (4734, 8193), (5244, 8193), (4225, 12094), (6357, 10026), (6353, 10030), (4289, 12094), (6337, 10046), (4233, 12086), (4297, 12086), (5257, 11062), (6345, 10038), (6230, 8361), (6742, 8361), (7252, 8361), (4904, 11479), (5928, 10455), (4108, 9089), (4212, 10123), (4216, 9089), (4936, 11447), (6984, 9399), (4216, 10119), (4265, 9222), (6361, 10022), (4920, 9415), (4265, 9990), (4265, 9734)]
private def lf_10 : List (Nat × Nat) := [(4920, 11463), (4265, 11350), (4265, 11862), (4145, 9998), (4161, 12094), (4613, 11514), (6177, 9998), (6238, 8353), (6236, 8353), (6232, 8353), (6492, 8353), (6750, 8353), (7260, 8353), (4257, 9230), (4404, 9419), (4257, 9998), (4257, 9742), (4404, 11467), (4257, 11294), (4257, 12062), (4257, 11806), (4257, 11358), (4257, 11870), (6484, 9899), (4737, 11582), (6865, 9518), (4801, 11582), (4222, 9089), (6230, 10153), (6849, 9534), (4896, 11487), (5321, 11062)]
private def lf_11 : List (Nat × Nat) := [(7369, 9014), (5249, 11070), (5297, 8206), (5281, 8206), (5313, 11070), (7329, 8206), (6230, 9385), (6742, 9385), (5297, 8974), (5281, 8974), (7329, 8974), (8016, 8367), (5960, 10423), (8008, 8375), (4222, 8321), (4220, 8321), (4216, 8321), (4208, 8321), (4396, 8321), (4734, 8321), (5244, 8321), (4501, 11306), (4565, 11306), (5013, 11306), (5224, 9111), (6176, 10143), (6057, 8214), (7073, 9246), (4118, 9089), (4517, 9242), (5017, 9222), (6041, 8198)]
private def lf_12 : List (Nat × Nat) := [(4120, 10119), (4509, 9218), (4509, 11298), (4509, 9730), (7762, 8621), (7248, 9135), (5146, 9093), (5658, 8581), (5144, 9095), (5150, 9089), (5124, 9091), (5509, 10298), (5509, 10290), (5509, 10274), (5124, 9155), (5509, 8706), (5509, 8194), (7240, 9143), (4493, 11298), (5120, 11263), (5226, 9109), (5738, 8597), (5162, 11221), (4136, 12247), (4128, 12255), (5674, 10709), (5160, 11223)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 175 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 175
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

private def g_s1 : Graph := extend g_0 5 2

private def g_s2 : Graph := extend g_s1 9 3

private def g_s3 : Graph := extend g_s2 12 3

private def g_s4 : Graph := extend g_s3 10 12

private def g_s5 : Graph := extend g_s4 1 3

private def g_s6 : Graph := extend g_s5 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 7 (extend g_s6 8 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 19 (extend g_s6 8 3) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4481) (b := 11326) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact sound deg 6 19 _ sub' cert_1
  · exact good_sound (a := 4529) (b := 9230) sub' (by decide)
  · exact good_sound (a := 4513) (b := 9230) sub' (by decide)
  · exact good_sound (a := 4545) (b := 11326) sub' (by decide)
  · exact good_sound (a := 4481) (b := 11326) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5505) (b := 10302) sub' (by decide)
  · exact good_sound (a := 6561) (b := 9230) sub' (by decide)
  · exact good_sound (a := 4481) (b := 11326) sub' (by decide)
  · exact good_sound (a := 4108) (b := 8577) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5001) (b := 11318) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5065) (b := 11318) sub' (by decide)
  · exact good_sound (a := 5001) (b := 11318) sub' (by decide)
  · exact good_sound (a := 5001) (b := 11318) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9738) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)
  · exact good_sound (a := 7113) (b := 9270) sub' (by decide)
  · exact good_sound (a := 4104) (b := 12279) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)

private def g_s7 : Graph := extend g_s4 1 12

private def g_s8 : Graph := extend g_s7 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 33 (extend g_s8 8 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 45 (extend g_s8 8 3) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4481) (b := 11326) sub' (by decide)
  · exact sound deg 6 33 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact sound deg 6 45 _ sub' cert_3
  · exact good_sound (a := 4529) (b := 9230) sub' (by decide)
  · exact good_sound (a := 4513) (b := 9230) sub' (by decide)
  · exact good_sound (a := 4545) (b := 11326) sub' (by decide)
  · exact good_sound (a := 4481) (b := 11326) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5505) (b := 10302) sub' (by decide)
  · exact good_sound (a := 6561) (b := 9230) sub' (by decide)
  · exact good_sound (a := 4481) (b := 11326) sub' (by decide)
  · exact good_sound (a := 4108) (b := 8577) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5001) (b := 11318) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5065) (b := 11318) sub' (by decide)
  · exact good_sound (a := 5001) (b := 11318) sub' (by decide)
  · exact good_sound (a := 5001) (b := 11318) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9738) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)
  · exact good_sound (a := 7113) (b := 9270) sub' (by decide)
  · exact good_sound (a := 4104) (b := 12279) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4156) (b := 9091) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 4140) (b := 11219) sub' (by decide)
  · exact good_sound (a := 6232) (b := 9123) sub' (by decide)
  · exact good_sound (a := 4156) (b := 9155) sub' (by decide)
  · exact good_sound (a := 4156) (b := 9091) sub' (by decide)
  · exact good_sound (a := 4156) (b := 9091) sub' (by decide)
  · exact good_sound (a := 4525) (b := 8706) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4156) (b := 11203) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 4525) (b := 8194) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4156) (b := 10115) sub' (by decide)
  · exact good_sound (a := 4525) (b := 9218) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4140) (b := 12243) sub' (by decide)
  · exact good_sound (a := 6232) (b := 10147) sub' (by decide)
  · exact good_sound (a := 4156) (b := 10179) sub' (by decide)
  · exact good_sound (a := 4156) (b := 10115) sub' (by decide)
  · exact good_sound (a := 4156) (b := 10115) sub' (by decide)
  · exact good_sound (a := 4525) (b := 9730) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4156) (b := 12227) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 4525) (b := 9218) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 57 (extend g_s2 12 5) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 6230) (b := 9129) sub' (by decide)
  · exact good_sound (a := 6228) (b := 10155) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 6224) (b := 10159) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_4
  · exact good_sound (a := 4160) (b := 12223) sub' (by decide)
  · exact good_sound (a := 6612) (b := 9259) sub' (by decide)
  · exact good_sound (a := 6484) (b := 9387) sub' (by decide)
  · exact good_sound (a := 6740) (b := 9387) sub' (by decide)
  · exact good_sound (a := 7252) (b := 9129) sub' (by decide)
  · exact good_sound (a := 6208) (b := 10175) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private def g_s9 : Graph := extend g_s1 9 5

private def g_s10 : Graph := extend g_s9 12 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 60 (extend g_s10 3 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4192) (b := 10127) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)
  · exact good_sound (a := 5025) (b := 9230) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4148) (b := 10187) sub' (by decide)
  · exact good_sound (a := 4192) (b := 10127) sub' (by decide)
  · exact good_sound (a := 4192) (b := 10127) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9738) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)
  · exact good_sound (a := 4148) (b := 12235) sub' (by decide)
  · exact sound deg 6 60 _ sub' cert_5
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 6238) (b := 9121) sub' (by decide)
  · exact good_sound (a := 6236) (b := 9121) sub' (by decide)
  · exact good_sound (a := 6232) (b := 9121) sub' (by decide)
  · exact good_sound (a := 6224) (b := 10159) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 4160) (b := 12223) sub' (by decide)
  · exact good_sound (a := 6612) (b := 9259) sub' (by decide)
  · exact good_sound (a := 6484) (b := 9387) sub' (by decide)
  · exact good_sound (a := 6740) (b := 9387) sub' (by decide)
  · exact good_sound (a := 7260) (b := 9121) sub' (by decide)
  · exact good_sound (a := 6208) (b := 10175) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 73 (extend g_s1 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 75 (extend g_s1 9 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4993) (b := 11326) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 7121) (b := 9262) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 5057) (b := 11326) sub' (by decide)
  · exact good_sound (a := 4993) (b := 11326) sub' (by decide)
  · exact good_sound (a := 4993) (b := 11326) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 73 _ sub' cert_6
  · exact good_sound (a := 7105) (b := 9278) sub' (by decide)
  · exact good_sound (a := 4993) (b := 11326) sub' (by decide)
  · exact sound deg 2 75 _ sub' cert_7

private def g_s11 : Graph := extend g_0 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 77 (extend g_s11 2 1) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 80 (extend g_s12 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 84 (extend g_s12 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 85 (extend g_s12 6 7) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 89 (extend g_s13 12 5) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 7258) (b := 9125) sub' (by decide)
  · exact good_sound (a := 6228) (b := 10155) sub' (by decide)
  · exact good_sound (a := 6232) (b := 10151) sub' (by decide)
  · exact good_sound (a := 6224) (b := 10159) sub' (by decide)
  · exact sound deg 6 89 _ sub' cert_12
  · exact good_sound (a := 4160) (b := 12223) sub' (by decide)
  · exact good_sound (a := 6612) (b := 9259) sub' (by decide)
  · exact good_sound (a := 6484) (b := 9387) sub' (by decide)
  · exact good_sound (a := 7770) (b := 8613) sub' (by decide)
  · exact good_sound (a := 7256) (b := 9127) sub' (by decide)
  · exact good_sound (a := 6208) (b := 10175) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4517) (b := 11354) sub' (by decide)
  · exact sound deg 5 80 _ sub' cert_9
  · exact good_sound (a := 4517) (b := 11354) sub' (by decide)
  · exact good_sound (a := 4517) (b := 11354) sub' (by decide)
  · exact sound deg 2 84 _ sub' cert_10
  · exact absurd rfl hne
  · exact sound deg 4 85 _ sub' cert_11
  · exact node_13 deg sub'
  · exact good_sound (a := 4517) (b := 11866) sub' (by decide)
  · exact good_sound (a := 4517) (b := 11354) sub' (by decide)
  · exact good_sound (a := 4517) (b := 11354) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4517) (b := 11354) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 94 (extend g_s11 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 98 (extend g_s11 2 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4485) (b := 11322) sub' (by decide)
  · exact sound deg 3 77 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 4549) (b := 11322) sub' (by decide)
  · exact good_sound (a := 4485) (b := 11322) sub' (by decide)
  · exact good_sound (a := 4485) (b := 11322) sub' (by decide)
  · exact good_sound (a := 4997) (b := 11322) sub' (by decide)
  · exact sound deg 4 94 _ sub' cert_13
  · exact good_sound (a := 6597) (b := 9274) sub' (by decide)
  · exact good_sound (a := 4485) (b := 11322) sub' (by decide)
  · exact sound deg 2 98 _ sub' cert_14

private def g_s14 : Graph := extend g_0 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 100 (extend g_s14 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 107 (extend g_s14 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 109 (extend g_s14 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 125 (extend g_s14 0 13) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6229) (b := 10154) sub' (by decide)
  · exact sound deg 5 100 _ sub' cert_15
  · exact good_sound (a := 6225) (b := 10158) sub' (by decide)
  · exact sound deg 3 107 _ sub' cert_16
  · exact good_sound (a := 4161) (b := 12222) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6485) (b := 9386) sub' (by decide)
  · exact good_sound (a := 6741) (b := 9386) sub' (by decide)
  · exact sound deg 5 109 _ sub' cert_17
  · exact good_sound (a := 6209) (b := 10174) sub' (by decide)
  · exact good_sound (a := 4097) (b := 12222) sub' (by decide)
  · exact sound deg 2 125 _ sub' cert_18

private def g_s15 : Graph := extend g_0 5 8

private def g_s16 : Graph := extend g_s15 7 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 128 (extend g_s16 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 130 (extend g_s16 3 8) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4233) (b := 12086) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)
  · exact sound deg 3 128 _ sub' cert_19
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4297) (b := 12086) sub' (by decide)
  · exact good_sound (a := 4233) (b := 12086) sub' (by decide)
  · exact sound deg 6 130 _ sub' cert_20
  · exact good_sound (a := 4533) (b := 9738) sub' (by decide)
  · exact good_sound (a := 5257) (b := 11062) sub' (by decide)
  · exact good_sound (a := 6345) (b := 10038) sub' (by decide)
  · exact good_sound (a := 4233) (b := 12086) sub' (by decide)
  · exact good_sound (a := 4533) (b := 9226) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 135 (extend g_s15 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 140 (extend g_s15 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 5 145 (extend g_s15 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 152 (extend g_s15 7 13) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4225) (b := 12094) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6357) (b := 10026) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 6353) (b := 10030) sub' (by decide)
  · exact sound deg 6 135 _ sub' cert_21
  · exact good_sound (a := 4289) (b := 12094) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 140 _ sub' cert_22
  · exact sound deg 5 145 _ sub' cert_23
  · exact good_sound (a := 6337) (b := 10046) sub' (by decide)
  · exact good_sound (a := 4225) (b := 12094) sub' (by decide)
  · exact sound deg 2 152 _ sub' cert_24

private def g_s17 : Graph := extend g_0 5 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 4 154 (extend g_s17 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 5 157 (extend g_s17 4 3) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 4 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 3 166 (extend g_s18 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 6 168 (extend g_s18 12 10) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 166 _ sub' cert_27
  · exact good_sound (a := 6228) (b := 10155) sub' (by decide)
  · exact good_sound (a := 4200) (b := 10135) sub' (by decide)
  · exact good_sound (a := 6224) (b := 10159) sub' (by decide)
  · exact good_sound (a := 4192) (b := 10143) sub' (by decide)
  · exact good_sound (a := 4160) (b := 12223) sub' (by decide)
  · exact good_sound (a := 6612) (b := 9259) sub' (by decide)
  · exact good_sound (a := 6484) (b := 9387) sub' (by decide)
  · exact good_sound (a := 6740) (b := 9387) sub' (by decide)
  · exact sound deg 6 168 _ sub' cert_28
  · exact good_sound (a := 6176) (b := 10143) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 173 (extend g_s17 4 13) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4501) (b := 11306) sub' (by decide)
  · exact sound deg 4 154 _ sub' cert_25
  · exact good_sound (a := 4501) (b := 11306) sub' (by decide)
  · exact sound deg 5 157 _ sub' cert_26
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4565) (b := 11306) sub' (by decide)
  · exact good_sound (a := 4501) (b := 11306) sub' (by decide)
  · exact good_sound (a := 4501) (b := 11306) sub' (by decide)
  · exact good_sound (a := 5013) (b := 11306) sub' (by decide)
  · exact node_18 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 4501) (b := 11306) sub' (by decide)
  · exact sound deg 2 173 _ sub' cert_29

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 174 (extend g_0 5 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 6613) (b := 9258) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 6613) (b := 9258) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact node_15 deg sub'
  · exact good_sound (a := 6613) (b := 9770) sub' (by decide)
  · exact good_sound (a := 6613) (b := 9258) sub' (by decide)
  · exact node_17 deg sub'
  · exact sound deg 2 174 _ sub' cert_30
  · exact good_sound (a := 6613) (b := 9258) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29817

theorem PEqualNP.Outside.L_lib_29817 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [2, 3], [5, 6], [0, 13], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29817.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

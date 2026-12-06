import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30214

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [4, 10], [3, 7], [0, 7], [5, 6], [2, 6], [2, 12], [0, 13], [1, 9], [1, 4], [4, 11], [4, 5], [2, 7], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 3 ∧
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
  a.testBit 2 && b.testBit 3 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [139, 1, 11, 139, 0, 0, 0, 14, 139, 139, 84, 101, 121, 127]), (2, [2, 140, 0, 0, 3, 141, 142, 0, 5, 8, 143, 144, 145, 146]), (13, [0, 0, 147, 148, 149, 150, 151, 148, 152, 153, 154, 155, 156, 0]), (5, [157, 157, 0, 157, 4, 0, 0, 157, 157, 157, 157, 157, 158, 157]), (11, [159, 159, 160, 159, 0, 0, 161, 159, 159, 159, 159, 0, 162, 159]), (0, [0, 0, 6, 163, 164, 165, 166, 167, 0, 168, 169, 170, 171, 167]), (13, [0, 0, 147, 172, 173, 174, 175, 147, 7, 176, 177, 178, 179, 0]), (9, [180, 0, 181, 180, 0, 182, 183, 181, 180, 0, 184, 185, 186, 181]), (8, [187, 0, 9, 187, 188, 189, 190, 191, 0, 0, 192, 193, 194, 191]), (13, [0, 0, 147, 195, 196, 174, 175, 147, 197, 10, 177, 178, 179, 0]), (9, [180, 0, 198, 180, 0, 199, 200, 201, 180, 0, 202, 203, 204, 201]), (2, [205, 140, 0, 0, 206, 141, 12, 0, 207, 208, 143, 144, 13, 146]), (5, [209, 209, 0, 209, 209, 0, 0, 209, 209, 209, 209, 209, 210, 209]), (6, [211, 211, 0, 211, 211, 211, 0, 211, 211, 211, 211, 211, 0, 211]), (12, [212, 15, 0, 212, 212, 19, 212, 0, 212, 212, 49, 63, 0, 80]), (13, [0, 0, 213, 16, 214, 215, 17, 213, 216, 217, 218, 219, 18, 0]), (2, [220, 221, 0, 0, 222, 141, 142, 0, 223, 224, 225, 144, 145, 146]), (2, [226, 227, 0, 0, 228, 141, 142, 0, 229, 230, 231, 144, 145, 232]), (2, [233, 234, 0, 0, 235, 141, 236, 0, 237, 238, 239, 144, 145, 240]), (9, [180, 0, 20, 180, 0, 241, 241, 22, 180, 0, 242, 243, 241, 47]), (2, [244, 140, 0, 0, 21, 141, 142, 0, 245, 198, 143, 144, 145, 146]), (11, [159, 159, 246, 159, 0, 0, 161, 159, 159, 159, 159, 0, 162, 159]), (2, [23, 247, 0, 0, 248, 141, 142, 0, 39, 44, 249, 144, 145, 250]), (3, [0, 251, 24, 0, 252, 253, 253, 0, 37, 38, 254, 255, 253, 256]), (8, [257, 0, 257, 187, 25, 258, 259, 30, 0, 0, 260, 261, 262, 36]), (11, [26, 263, 246, 263, 0, 0, 264, 263, 29, 265, 263, 0, 266, 263]), (13, [0, 0, 213, 220, 267, 268, 226, 220, 269, 270, 27, 28, 233, 0]), (1, [271, 0, 271, 272, 0, 273, 274, 272, 275, 276, 0, 277, 278, 272]), (10, [279, 279, 279, 280, 0, 281, 282, 280, 283, 284, 0, 0, 285, 280]), (13, [0, 0, 213, 220, 149, 286, 226, 220, 269, 270, 287, 288, 233, 0]), (11, [31, 289, 246, 289, 0, 0, 290, 289, 34, 35, 289, 0, 291, 289]), (13, [0, 0, 213, 220, 267, 268, 226, 220, 269, 270, 32, 33, 233, 0])]
private def br_1 : List (Nat × List Nat) := [(1, [271, 0, 271, 292, 0, 273, 274, 292, 275, 276, 0, 277, 278, 292]), (10, [279, 279, 279, 293, 0, 281, 282, 293, 283, 284, 0, 0, 285, 293]), (13, [0, 0, 213, 220, 149, 286, 226, 220, 269, 270, 287, 288, 233, 0]), (13, [0, 0, 213, 220, 149, 294, 226, 220, 269, 270, 295, 296, 233, 0]), (7, [0, 297, 298, 299, 300, 301, 302, 0, 303, 304, 305, 306, 307, 0]), (0, [0, 0, 308, 163, 309, 310, 311, 312, 0, 313, 314, 315, 316, 317]), (8, [318, 0, 318, 187, 319, 320, 321, 322, 0, 0, 323, 324, 325, 326]), (0, [0, 0, 40, 163, 164, 327, 327, 328, 0, 329, 330, 331, 327, 328]), (3, [0, 332, 41, 0, 333, 334, 334, 0, 312, 335, 336, 337, 334, 338]), (11, [339, 246, 246, 339, 0, 0, 340, 246, 42, 43, 246, 0, 341, 246]), (13, [0, 0, 213, 223, 214, 342, 343, 213, 344, 345, 346, 347, 348, 0]), (13, [0, 0, 213, 223, 214, 342, 343, 213, 344, 345, 349, 350, 348, 0]), (8, [187, 0, 45, 187, 188, 351, 351, 352, 0, 0, 353, 354, 351, 352]), (11, [355, 246, 246, 355, 0, 0, 356, 246, 355, 46, 246, 0, 357, 246]), (13, [0, 0, 213, 224, 214, 342, 343, 213, 358, 345, 349, 350, 348, 0]), (7, [0, 359, 298, 48, 360, 361, 362, 0, 363, 364, 365, 366, 367, 0]), (2, [299, 247, 0, 0, 248, 141, 142, 0, 368, 369, 249, 144, 145, 370]), (9, [180, 0, 50, 180, 0, 242, 242, 52, 180, 0, 242, 242, 242, 61]), (2, [244, 140, 0, 0, 51, 141, 142, 0, 245, 198, 143, 144, 145, 146]), (1, [371, 0, 372, 371, 0, 373, 374, 371, 371, 371, 0, 375, 376, 371]), (2, [53, 247, 0, 0, 248, 141, 142, 0, 55, 59, 249, 144, 145, 250]), (13, [0, 0, 213, 220, 149, 215, 226, 220, 269, 270, 54, 219, 233, 0]), (1, [271, 0, 271, 292, 0, 273, 274, 292, 275, 276, 0, 377, 278, 292]), (0, [0, 0, 56, 163, 164, 330, 330, 328, 0, 329, 330, 330, 330, 328]), (3, [0, 332, 57, 0, 336, 336, 336, 0, 312, 335, 336, 336, 336, 338]), (13, [0, 0, 213, 223, 214, 215, 229, 213, 344, 345, 58, 219, 237, 0]), (1, [378, 0, 372, 378, 0, 373, 379, 372, 378, 378, 0, 375, 380, 372]), (1, [381, 0, 372, 381, 0, 373, 382, 372, 381, 60, 0, 375, 383, 372]), (13, [0, 0, 213, 384, 214, 215, 385, 213, 344, 345, 378, 386, 387, 0]), (7, [0, 359, 298, 62, 360, 388, 362, 0, 363, 364, 365, 366, 367, 0]), (2, [299, 247, 0, 0, 248, 141, 142, 0, 368, 369, 249, 144, 145, 370]), (9, [180, 0, 64, 180, 0, 243, 243, 66, 180, 0, 242, 243, 243, 78])]
private def br_2 : List (Nat × List Nat) := [(2, [244, 140, 0, 0, 65, 141, 142, 0, 245, 198, 143, 144, 145, 146]), (10, [389, 389, 390, 389, 0, 391, 392, 389, 389, 389, 0, 0, 393, 389]), (2, [67, 247, 0, 0, 248, 141, 142, 0, 70, 75, 249, 144, 145, 250]), (13, [0, 0, 213, 220, 149, 215, 226, 220, 269, 270, 68, 69, 233, 0]), (1, [271, 0, 271, 292, 0, 273, 274, 292, 275, 276, 0, 377, 278, 292]), (10, [279, 279, 279, 293, 0, 281, 282, 293, 283, 284, 0, 0, 285, 293]), (0, [0, 0, 71, 163, 164, 331, 331, 328, 0, 329, 330, 331, 331, 328]), (3, [0, 332, 72, 0, 337, 337, 337, 0, 312, 335, 336, 337, 337, 338]), (10, [394, 390, 390, 394, 0, 391, 395, 390, 73, 74, 0, 0, 396, 390]), (13, [0, 0, 213, 397, 214, 215, 398, 213, 344, 345, 399, 400, 401, 0]), (13, [0, 0, 213, 223, 214, 215, 398, 213, 344, 345, 402, 400, 401, 0]), (8, [187, 0, 76, 187, 188, 354, 354, 352, 0, 0, 353, 354, 354, 352]), (10, [403, 390, 390, 403, 0, 391, 404, 390, 403, 77, 0, 0, 405, 390]), (13, [0, 0, 213, 406, 214, 215, 398, 213, 358, 345, 402, 400, 401, 0]), (7, [0, 359, 298, 79, 360, 388, 362, 0, 363, 364, 365, 366, 367, 0]), (2, [299, 247, 0, 0, 248, 141, 142, 0, 368, 369, 249, 144, 145, 370]), (7, [0, 407, 298, 81, 360, 388, 82, 0, 408, 409, 410, 411, 83, 0]), (2, [299, 412, 0, 0, 413, 141, 142, 0, 368, 369, 414, 144, 145, 370]), (2, [302, 415, 0, 0, 416, 141, 142, 0, 417, 418, 419, 144, 145, 420]), (2, [307, 421, 0, 0, 422, 141, 236, 0, 423, 424, 425, 144, 145, 426]), (1, [85, 0, 427, 87, 0, 428, 429, 427, 88, 93, 0, 430, 431, 427]), (2, [86, 140, 0, 0, 371, 141, 142, 0, 432, 381, 433, 144, 145, 146]), (13, [0, 0, 147, 434, 271, 435, 436, 434, 437, 438, 271, 271, 439, 0]), (2, [292, 140, 0, 0, 371, 141, 142, 0, 432, 381, 433, 144, 145, 146]), (2, [89, 140, 0, 0, 371, 141, 142, 0, 90, 381, 433, 144, 145, 146]), (13, [0, 0, 147, 440, 275, 441, 442, 440, 152, 443, 275, 275, 444, 0]), (0, [0, 0, 91, 445, 446, 447, 448, 449, 0, 450, 446, 446, 451, 449]), (13, [0, 0, 147, 452, 453, 174, 175, 147, 92, 454, 378, 178, 179, 0]), (9, [455, 0, 181, 455, 0, 182, 183, 181, 455, 0, 456, 185, 186, 181]), (2, [94, 140, 0, 0, 371, 141, 142, 0, 95, 98, 433, 144, 145, 146]), (13, [0, 0, 147, 457, 276, 458, 459, 457, 152, 153, 276, 276, 460, 0]), (0, [0, 0, 96, 461, 462, 463, 464, 465, 0, 168, 462, 462, 466, 465])]
private def br_3 : List (Nat × List Nat) := [(13, [0, 0, 147, 467, 453, 174, 175, 147, 97, 176, 378, 178, 179, 0]), (8, [468, 0, 469, 468, 470, 471, 472, 473, 0, 0, 470, 470, 474, 473]), (8, [468, 0, 99, 468, 470, 475, 476, 477, 0, 0, 470, 470, 478, 477]), (13, [0, 0, 147, 384, 453, 174, 175, 147, 473, 100, 378, 178, 179, 0]), (9, [455, 0, 198, 455, 0, 199, 200, 201, 455, 0, 479, 203, 204, 201]), (2, [102, 140, 0, 0, 107, 141, 142, 0, 108, 113, 143, 144, 145, 146]), (9, [244, 0, 244, 455, 0, 480, 481, 103, 244, 0, 482, 483, 484, 106]), (13, [0, 0, 147, 220, 149, 485, 226, 220, 269, 270, 104, 105, 233, 0]), (1, [271, 0, 271, 292, 0, 273, 274, 292, 275, 276, 0, 377, 278, 292]), (10, [279, 279, 279, 293, 0, 281, 282, 293, 283, 284, 0, 0, 285, 293]), (7, [0, 486, 487, 299, 300, 488, 302, 0, 489, 490, 491, 492, 307, 0]), (10, [389, 389, 493, 389, 0, 494, 392, 389, 389, 389, 0, 0, 393, 389]), (9, [455, 0, 245, 455, 0, 495, 496, 109, 455, 0, 456, 497, 498, 112]), (10, [394, 493, 493, 394, 0, 499, 500, 493, 110, 111, 0, 0, 501, 493]), (13, [0, 0, 147, 397, 502, 174, 175, 147, 181, 201, 503, 400, 179, 0]), (13, [0, 0, 147, 223, 502, 174, 175, 147, 181, 201, 504, 400, 179, 0]), (13, [0, 0, 147, 223, 173, 174, 175, 147, 181, 201, 505, 506, 179, 0]), (10, [403, 493, 493, 403, 0, 499, 500, 493, 403, 114, 0, 0, 501, 493]), (1, [381, 0, 507, 381, 0, 508, 509, 507, 381, 115, 0, 118, 510, 507]), (8, [468, 0, 116, 468, 511, 475, 476, 477, 0, 0, 470, 511, 478, 477]), (13, [0, 0, 147, 384, 502, 174, 175, 147, 473, 117, 512, 400, 179, 0]), (9, [455, 0, 198, 455, 0, 199, 200, 201, 455, 0, 513, 514, 204, 201]), (8, [515, 0, 119, 515, 516, 517, 518, 519, 0, 0, 520, 516, 521, 519]), (13, [0, 0, 147, 406, 502, 174, 175, 147, 473, 120, 522, 400, 179, 0]), (9, [455, 0, 198, 455, 0, 199, 200, 201, 455, 0, 513, 514, 204, 201]), (2, [122, 140, 0, 0, 123, 141, 236, 0, 124, 125, 143, 144, 126, 146]), (6, [523, 524, 0, 524, 523, 524, 0, 524, 523, 523, 524, 524, 0, 524]), (6, [525, 525, 0, 525, 523, 525, 0, 525, 525, 525, 525, 525, 0, 525]), (6, [523, 526, 0, 523, 523, 526, 0, 526, 523, 523, 526, 526, 0, 526]), (6, [523, 527, 0, 523, 523, 527, 0, 527, 523, 523, 527, 527, 0, 527]), (6, [211, 211, 0, 211, 211, 211, 0, 211, 211, 211, 211, 211, 0, 211]), (2, [128, 140, 0, 0, 129, 141, 142, 0, 131, 135, 143, 144, 145, 146])]
private def br_4 : List (Nat × List Nat) := [(7, [0, 528, 487, 299, 300, 529, 302, 0, 489, 490, 530, 531, 307, 0]), (5, [157, 157, 0, 157, 130, 0, 0, 157, 157, 157, 157, 157, 158, 157]), (11, [159, 159, 160, 159, 0, 0, 161, 159, 159, 159, 159, 0, 162, 159]), (0, [0, 0, 132, 163, 164, 532, 533, 328, 0, 168, 534, 535, 536, 328]), (7, [0, 537, 487, 368, 538, 539, 540, 0, 133, 541, 542, 543, 544, 0]), (9, [180, 0, 545, 180, 0, 546, 547, 545, 545, 0, 548, 549, 550, 134]), (13, [0, 0, 551, 223, 173, 552, 229, 223, 551, 553, 505, 506, 237, 0]), (8, [187, 0, 136, 187, 188, 554, 555, 352, 0, 0, 556, 557, 558, 352]), (7, [0, 537, 487, 369, 559, 539, 540, 0, 560, 137, 542, 543, 544, 0]), (9, [180, 0, 198, 180, 0, 561, 562, 563, 545, 0, 564, 565, 566, 138]), (13, [0, 0, 567, 224, 196, 568, 230, 224, 569, 567, 570, 571, 238, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(11430, 793), (3110, 13273), (36, 16347), (68, 12187), (3108, 13275), (2084, 14299), (4100, 12187), (11302, 5081), (8324, 3867), (23, 8328), (3111, 12504), (23, 12520), (23, 12488), (3111, 13272), (3111, 13016), (23, 15592), (23, 14568), (23, 12424), (84, 12203), (84, 16299), (52, 12171), (11398, 825), (52, 16331), (52, 16267), (8342, 9), (3366, 12505), (278, 12521), (278, 12489), (278, 8329), (3366, 13017), (278, 15593), (278, 14569)]
private def lf_1 : List (Nat × Nat) := [(278, 12425), (278, 8328), (3366, 12504), (8356, 3867), (8388, 3867), (3366, 13016), (11428, 795), (10404, 1819), (12420, 3867), (8342, 777), (9092, 3099), (9124, 3099), (9156, 3099), (12196, 27), (11172, 1051), (13188, 3099), (8342, 265), (3622, 12761), (534, 12777), (534, 12745), (534, 8585), (534, 15849), (534, 14825), (534, 12681), (534, 8328), (3622, 12504), (8580, 3099), (516, 15867), (8868, 3355), (8900, 3355), (8836, 3355), (11940, 283)]
private def lf_2 : List (Nat × Nat) := [(10916, 1307), (12932, 3355), (789, 15594), (20, 16363), (788, 15595), (532, 15851), (68, 12219), (68, 16315), (4100, 12283), (11430, 4953), (8324, 8059), (8340, 8043), (8356, 8027), (9108, 7275), (8852, 7531), (11428, 4955), (10404, 5979), (55, 8328), (54, 8328), (52, 8328), (310, 8328), (566, 8328), (1076, 8328), (55, 12488), (54, 12488), (52, 12488), (310, 12488), (566, 12488), (1076, 12488), (8260, 3995), (55, 12424), (54, 12424)]
private def lf_3 : List (Nat × Nat) := [(52, 12424), (68, 16283), (310, 12424), (566, 12424), (1076, 12424), (12292, 3995), (8342, 4969), (8342, 8041), (8342, 7017), (773, 15610), (772, 15611), (11398, 4985), (54, 9097), (52, 9097), (1076, 9097), (8246, 905), (901, 7290), (901, 4216), (151, 4200), (151, 7272), (151, 6248), (901, 15482), (261, 15610), (293, 15578), (325, 11418), (3365, 12506), (2341, 13530), (4357, 11418), (309, 11402), (309, 15562), (309, 11914), (309, 15498)]
private def lf_4 : List (Nat × Nat) := [(3079, 12536), (3079, 12520), (55, 9096), (55, 8840), (7, 15608), (309, 8330), (39, 15576), (71, 11416), (263, 15608), (519, 15608), (2055, 13560), (4103, 11416), (1031, 14584), (309, 9354), (1063, 14552), (1095, 10392), (1287, 14584), (1543, 14584), (5127, 10392), (3335, 12520), (55, 12168), (55, 11144), (821, 11402), (821, 15562), (821, 15498), (821, 8330), (821, 9354), (3591, 12520), (55, 11912), (55, 10888), (8453, 7418), (132, 16251)]
private def lf_5 : List (Nat × Nat) := [(55, 136), (3111, 4312), (8453, 4328), (55, 4296), (55, 904), (55, 648), (8453, 7416), (8453, 6392), (55, 4232), (5, 16378), (149, 8042), (37, 16346), (69, 12186), (133, 8058), (645, 7546), (3109, 13274), (2085, 14298), (4101, 12186), (8197, 8058), (261, 16122), (405, 7786), (293, 16090), (325, 11930), (389, 7802), (3365, 13018), (2341, 14042), (4357, 11930), (8453, 7802), (8342, 4201), (310, 8329), (310, 8841), (8342, 7273)]
private def lf_6 : List (Nat × Nat) := [(8342, 6249), (133, 7290), (133, 4216), (133, 4200), (133, 7802), (133, 7288), (133, 6264), (133, 15482), (820, 11403), (820, 15563), (820, 15499), (8356, 3851), (8388, 3851), (9092, 7291), (8836, 7547), (12164, 4219), (11140, 5243), (12420, 3851), (11908, 4475), (10884, 5499), (8342, 4457), (566, 8585), (8342, 7529), (8342, 6505), (564, 11659), (564, 15819), (564, 15755), (8580, 7803), (150, 8969), (148, 16235), (164, 8969), (196, 8969)]
private def lf_7 : List (Nat × Nat) := [(916, 7275), (660, 7531), (1172, 8969), (2196, 8969), (4228, 8969), (310, 136), (566, 136), (8247, 136), (52, 9099), (8326, 8057), (8358, 8025), (52, 13259), (10406, 5977), (52, 13195), (2087, 13528), (9364, 779), (326, 11416), (4358, 11416), (564, 8587), (564, 12747), (564, 12683), (518, 8328), (8388, 779), (10388, 779), (12420, 779), (164, 16219), (52, 10123), (9350, 7033), (9382, 7001), (52, 14283), (52, 14219), (820, 9355)]
private def lf_8 : List (Nat × Nat) := [(820, 13515), (820, 13451), (1286, 8328), (8388, 1803), (10116, 6267), (10388, 1803), (12420, 1803), (9860, 6523), (564, 9611), (564, 13771), (564, 13707), (1542, 8328), (3238, 13145), (916, 15467), (660, 15723), (3236, 13147), (2212, 14171), (54, 136), (52, 136), (1076, 136), (54, 4296), (52, 4296), (310, 4296), (566, 4296), (1076, 4296), (8247, 4296), (54, 4232), (52, 4232), (310, 4232), (566, 4232), (1076, 4232), (8247, 4232)]
private def lf_9 : List (Nat × Nat) := [(8326, 3865), (8358, 3865), (8390, 3865), (10406, 1817), (12422, 3865), (820, 8331), (1044, 9099), (7, 8328), (7, 12520), (7, 12488), (7, 16376), (7, 16120), (7, 12424), (263, 8328), (263, 12520), (263, 12488), (263, 16120), (263, 12424), (8582, 9), (8582, 3097), (262, 12521), (262, 12489), (262, 8329), (8582, 3609), (262, 12425), (262, 8328), (8372, 779), (8884, 267), (8374, 777), (3876, 12507), (519, 8328), (519, 12520)]
private def lf_10 : List (Nat × Nat) := [(519, 12488), (519, 12424), (8838, 9), (8838, 3097), (774, 12521), (774, 12489), (774, 8329), (774, 12425), (774, 8328), (8838, 265), (260, 16123), (8838, 3353), (8612, 3611), (8644, 3611), (8580, 3611), (12676, 3611), (518, 12777), (518, 12745), (518, 8585), (518, 12681), (3620, 12763), (805, 15578), (837, 11418), (3877, 12506), (2853, 13530), (4869, 11418), (2071, 12520), (8965, 7418), (132, 12059), (2071, 4328), (3111, 5080), (3111, 4824)]
private def lf_11 : List (Nat × Nat) := [(8965, 7416), (8965, 6392), (9350, 2841), (2068, 14315), (804, 15579), (836, 11419), (2852, 13531), (4868, 11419), (9382, 2841), (9414, 2841), (13446, 2841), (8372, 1803), (10116, 2075), (9860, 2331), (12068, 4315), (11044, 5339), (8326, 2841), (8358, 2841), (8390, 2841), (12422, 2841), (8838, 2329), (9396, 779), (8374, 1801), (2596, 13787), (8374, 265), (9862, 2329), (1542, 12777), (1542, 12745), (1542, 8585), (2598, 13785), (1542, 12681), (2598, 13528)]
private def lf_12 : List (Nat × Nat) := [(11430, 857), (4885, 11498), (4116, 12267), (4884, 11499), (4628, 11755), (8981, 7402), (8215, 4328), (8215, 7400), (8215, 6376), (8470, 4329), (310, 12489), (8470, 7401), (8470, 6377), (310, 12425), (3238, 8985), (3366, 4312), (164, 12059), (196, 12059), (3366, 4824), (3236, 8987), (2212, 10011), (4228, 12059), (900, 11291), (932, 11291), (964, 11291), (4004, 8219), (2980, 9243), (4996, 11291), (8964, 7419), (8996, 7387), (310, 8840), (8726, 4585)]
private def lf_13 : List (Nat × Nat) := [(566, 12745), (8726, 7657), (8726, 6633), (566, 12681), (3622, 4312), (388, 11291), (676, 11547), (708, 11547), (644, 11547), (3748, 8475), (2724, 9499), (4740, 11547), (8708, 7675), (8740, 7643), (8980, 7403), (11812, 4571), (10788, 5595)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 139 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 139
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
private theorem cert_0 : check 5 1 (extend g_0 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 11 (extend g_0 4 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 15 (extend g_s1 12 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 12 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 20 (extend g_s2 9 2) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 23 (extend g_s3 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 39 (extend g_s3 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 44 (extend g_s3 2 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 23 _ sub' cert_4
  · exact good_sound (a := 54) (b := 9097) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 52) (b := 9097) sub' (by decide)
  · exact good_sound (a := 36) (b := 16347) sub' (by decide)
  · exact good_sound (a := 68) (b := 12187) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 39 _ sub' cert_5
  · exact sound deg 4 44 _ sub' cert_6
  · exact good_sound (a := 1076) (b := 9097) sub' (by decide)
  · exact good_sound (a := 2084) (b := 14299) sub' (by decide)
  · exact good_sound (a := 4100) (b := 12187) sub' (by decide)
  · exact good_sound (a := 8246) (b := 905) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 47 (extend g_s2 9 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 20 _ sub' cert_3
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8342) (b := 4969) sub' (by decide)
  · exact good_sound (a := 8342) (b := 4969) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8342) (b := 8041) sub' (by decide)
  · exact good_sound (a := 8342) (b := 7017) sub' (by decide)
  · exact good_sound (a := 8342) (b := 4969) sub' (by decide)
  · exact sound deg 3 47 _ sub' cert_7

private def g_s4 : Graph := extend g_s1 12 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 50 (extend g_s4 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 52 (extend g_s4 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 61 (extend g_s4 9 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 50 _ sub' cert_8
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8342) (b := 8041) sub' (by decide)
  · exact good_sound (a := 8342) (b := 8041) sub' (by decide)
  · exact sound deg 6 52 _ sub' cert_9
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8342) (b := 8041) sub' (by decide)
  · exact good_sound (a := 8342) (b := 8041) sub' (by decide)
  · exact good_sound (a := 8342) (b := 8041) sub' (by decide)
  · exact sound deg 3 61 _ sub' cert_10

private def g_s5 : Graph := extend g_s1 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 64 (extend g_s5 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 66 (extend g_s5 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 78 (extend g_s5 9 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 64 _ sub' cert_11
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8342) (b := 7017) sub' (by decide)
  · exact good_sound (a := 8342) (b := 7017) sub' (by decide)
  · exact sound deg 6 66 _ sub' cert_12
  · exact good_sound (a := 8342) (b := 777) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8342) (b := 8041) sub' (by decide)
  · exact good_sound (a := 8342) (b := 7017) sub' (by decide)
  · exact good_sound (a := 8342) (b := 7017) sub' (by decide)
  · exact sound deg 3 78 _ sub' cert_13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 80 (extend g_s1 12 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11430) (b := 4953) sub' (by decide)
  · exact sound deg 3 15 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact good_sound (a := 11430) (b := 4953) sub' (by decide)
  · exact good_sound (a := 11430) (b := 4953) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 11430) (b := 4953) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11430) (b := 4953) sub' (by decide)
  · exact good_sound (a := 11430) (b := 4953) sub' (by decide)
  · exact node_4 deg sub'
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact sound deg 3 80 _ sub' cert_14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 84 (extend g_0 4 10) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_0 4 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 102 (extend g_s6 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 107 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 108 (extend g_s6 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 113 (extend g_s6 2 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 102 _ sub' cert_16
  · exact good_sound (a := 3110) (b := 13273) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 107 _ sub' cert_17
  · exact good_sound (a := 36) (b := 16347) sub' (by decide)
  · exact good_sound (a := 68) (b := 12187) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 108 _ sub' cert_18
  · exact sound deg 6 113 _ sub' cert_19
  · exact good_sound (a := 3108) (b := 13275) sub' (by decide)
  · exact good_sound (a := 2084) (b := 14299) sub' (by decide)
  · exact good_sound (a := 4100) (b := 12187) sub' (by decide)
  · exact good_sound (a := 11302) (b := 5081) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 121 (extend g_0 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 127 (extend g_0 4 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11430) (b := 793) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact sound deg 3 11 _ sub' cert_1
  · exact good_sound (a := 11430) (b := 793) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 11430) (b := 793) sub' (by decide)
  · exact good_sound (a := 11430) (b := 793) sub' (by decide)
  · exact sound deg 6 84 _ sub' cert_15
  · exact node_6 deg sub'
  · exact sound deg 3 121 _ sub' cert_20
  · exact sound deg 6 127 _ sub' cert_21

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30214

theorem PEqualNP.Outside.L_lib_30214 : let N : List (List ℕ) := [[1, 8], [4, 10], [3, 7], [0, 7], [5, 6], [2, 6], [2, 12], [0, 13], [1, 9], [1, 4], [4, 11], [4, 5], [2, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30214.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

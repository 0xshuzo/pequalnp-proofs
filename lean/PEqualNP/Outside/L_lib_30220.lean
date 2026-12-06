import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30220

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [0, 13], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 5 ∧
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
  a.testBit 3 && b.testBit 5 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 162, 13, 163, 0, 0, 164, 32, 72, 165, 161, 0, 166, 167]), (13, [0, 0, 168, 2, 169, 170, 170, 171, 172, 173, 174, 3, 170, 0]), (1, [175, 0, 0, 0, 176, 175, 177, 175, 175, 175, 178, 179, 177, 177]), (1, [180, 0, 0, 0, 176, 180, 177, 180, 180, 180, 178, 4, 177, 177]), (3, [181, 182, 183, 0, 0, 5, 184, 185, 186, 187, 188, 0, 189, 190]), (5, [0, 191, 192, 6, 193, 0, 0, 194, 195, 196, 197, 198, 199, 200]), (12, [0, 7, 201, 202, 202, 203, 202, 204, 205, 206, 207, 10, 0, 0]), (4, [208, 209, 210, 211, 0, 0, 0, 212, 213, 214, 215, 8, 9, 216]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 218, 217, 217]), (6, [0, 219, 220, 221, 221, 222, 0, 223, 224, 225, 226, 227, 0, 228]), (4, [208, 209, 210, 211, 0, 0, 0, 212, 213, 214, 215, 11, 12, 229]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 230, 217, 217]), (6, [0, 219, 220, 221, 221, 231, 0, 223, 224, 225, 226, 232, 0, 233]), (1, [234, 0, 0, 0, 235, 234, 234, 234, 234, 234, 236, 14, 234, 234]), (3, [237, 238, 183, 0, 0, 15, 184, 239, 186, 240, 188, 0, 189, 190]), (9, [241, 0, 0, 16, 242, 241, 243, 241, 241, 0, 244, 245, 243, 243]), (13, [0, 0, 246, 179, 179, 247, 179, 248, 249, 250, 251, 17, 179, 0]), (8, [252, 18, 0, 25, 253, 252, 254, 252, 0, 0, 255, 256, 254, 254]), (12, [0, 19, 201, 202, 202, 257, 202, 204, 205, 258, 207, 22, 0, 0]), (4, [208, 209, 210, 211, 0, 0, 0, 212, 259, 260, 215, 20, 21, 216]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 218, 217, 217]), (6, [0, 219, 220, 221, 221, 222, 0, 223, 224, 261, 226, 227, 0, 228]), (4, [208, 209, 210, 211, 0, 0, 0, 212, 259, 260, 215, 23, 24, 229]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 230, 217, 217]), (6, [0, 219, 220, 221, 221, 231, 0, 223, 224, 261, 226, 232, 0, 233]), (12, [0, 26, 201, 202, 202, 257, 202, 262, 263, 264, 207, 29, 0, 0]), (4, [208, 209, 210, 211, 0, 0, 0, 212, 265, 266, 215, 27, 28, 267]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 218, 217, 217]), (6, [0, 268, 220, 221, 221, 222, 0, 269, 270, 271, 226, 227, 0, 228]), (4, [208, 209, 210, 211, 0, 0, 0, 212, 265, 266, 215, 30, 31, 229]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 230, 217, 217]), (6, [0, 268, 220, 221, 221, 231, 0, 269, 270, 271, 226, 232, 0, 233])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 272, 33, 273, 274, 275, 0, 276, 277, 278, 279, 275, 275]), (1, [280, 0, 0, 0, 281, 280, 280, 34, 56, 282, 283, 60, 280, 280]), (13, [0, 0, 284, 175, 175, 285, 175, 35, 286, 287, 288, 180, 175, 0]), (3, [289, 238, 290, 0, 0, 36, 184, 46, 291, 240, 292, 0, 189, 190]), (5, [0, 293, 294, 37, 295, 0, 0, 293, 293, 293, 296, 297, 298, 299]), (9, [241, 0, 0, 300, 38, 241, 301, 241, 241, 0, 45, 245, 302, 303]), (12, [0, 39, 304, 305, 305, 306, 305, 42, 307, 308, 309, 310, 0, 0]), (10, [311, 312, 311, 0, 0, 311, 40, 311, 311, 311, 0, 218, 41, 313]), (4, [314, 315, 316, 317, 0, 0, 0, 318, 319, 320, 321, 217, 322, 323]), (6, [0, 324, 325, 326, 326, 327, 0, 328, 329, 330, 331, 332, 0, 333]), (10, [334, 334, 334, 0, 0, 334, 43, 335, 335, 335, 0, 336, 44, 337]), (4, [314, 315, 316, 317, 0, 0, 0, 318, 319, 320, 321, 217, 338, 323]), (6, [0, 324, 325, 326, 326, 327, 0, 328, 329, 330, 331, 332, 0, 333]), (2, [339, 340, 0, 0, 341, 339, 342, 339, 339, 339, 0, 343, 342, 342]), (5, [0, 293, 344, 47, 345, 0, 0, 293, 293, 293, 346, 297, 298, 299]), (9, [241, 0, 0, 347, 48, 241, 348, 241, 241, 0, 55, 245, 349, 350]), (12, [0, 49, 304, 305, 305, 351, 305, 52, 307, 308, 309, 310, 0, 0]), (10, [311, 312, 311, 0, 0, 311, 50, 311, 311, 311, 0, 218, 51, 313]), (4, [314, 315, 316, 317, 0, 0, 0, 318, 319, 320, 321, 217, 322, 323]), (6, [0, 324, 325, 326, 326, 352, 0, 328, 329, 330, 331, 332, 0, 333]), (10, [334, 334, 334, 0, 0, 334, 53, 335, 335, 335, 0, 336, 54, 337]), (4, [314, 315, 316, 317, 0, 0, 0, 318, 319, 320, 321, 217, 338, 323]), (6, [0, 324, 325, 326, 326, 352, 0, 328, 329, 330, 331, 332, 0, 333]), (2, [339, 340, 0, 0, 353, 339, 354, 339, 339, 339, 0, 343, 354, 354]), (5, [0, 355, 294, 57, 295, 0, 0, 293, 355, 355, 296, 297, 356, 357]), (13, [0, 0, 284, 175, 175, 285, 175, 58, 358, 359, 288, 180, 175, 0]), (7, [360, 0, 361, 362, 362, 360, 362, 0, 0, 59, 363, 364, 362, 362]), (8, [252, 365, 0, 366, 367, 252, 368, 252, 0, 0, 369, 256, 370, 371]), (3, [372, 238, 183, 0, 0, 61, 184, 239, 186, 240, 188, 0, 189, 190]), (5, [0, 297, 294, 62, 295, 0, 0, 297, 297, 297, 296, 297, 373, 374]), (13, [0, 0, 246, 179, 179, 285, 179, 248, 249, 375, 251, 63, 179, 0]), (9, [241, 0, 0, 300, 64, 241, 301, 241, 241, 0, 71, 245, 302, 303])]
private def br_2 : List (Nat × List Nat) := [(12, [0, 65, 201, 202, 202, 306, 202, 204, 205, 264, 207, 68, 0, 0]), (4, [376, 209, 210, 211, 0, 0, 0, 212, 213, 266, 215, 66, 67, 377]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 218, 217, 217]), (6, [0, 378, 220, 221, 221, 379, 0, 223, 224, 271, 226, 378, 0, 380]), (4, [376, 209, 210, 211, 0, 0, 0, 212, 213, 266, 215, 69, 70, 377]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 230, 217, 217]), (6, [0, 378, 220, 221, 221, 379, 0, 223, 224, 271, 226, 378, 0, 380]), (2, [339, 381, 0, 0, 341, 339, 342, 339, 339, 339, 0, 343, 342, 342]), (7, [360, 0, 382, 73, 383, 360, 384, 0, 0, 160, 385, 364, 384, 384]), (0, [0, 0, 386, 74, 387, 274, 388, 0, 111, 159, 389, 279, 388, 388]), (1, [390, 0, 0, 0, 391, 390, 390, 390, 75, 392, 393, 99, 390, 390]), (5, [0, 355, 394, 76, 395, 0, 0, 293, 355, 355, 396, 397, 356, 357]), (3, [398, 238, 290, 0, 0, 77, 184, 399, 88, 240, 292, 0, 189, 190]), (13, [0, 0, 284, 175, 175, 400, 175, 362, 78, 87, 288, 180, 175, 0]), (9, [241, 0, 0, 401, 79, 241, 402, 241, 241, 0, 86, 245, 403, 404]), (12, [0, 80, 304, 305, 305, 405, 305, 406, 83, 407, 309, 310, 0, 0]), (10, [311, 408, 311, 0, 0, 311, 81, 311, 311, 311, 0, 218, 82, 313]), (4, [409, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 322, 412]), (6, [0, 324, 325, 326, 326, 413, 0, 414, 415, 330, 331, 332, 0, 333]), (10, [416, 416, 416, 0, 0, 416, 84, 416, 335, 335, 0, 417, 85, 418]), (4, [409, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 419, 412]), (6, [0, 324, 325, 326, 326, 413, 0, 414, 415, 330, 331, 332, 0, 333]), (2, [339, 420, 0, 0, 421, 339, 422, 339, 339, 339, 0, 343, 422, 422]), (9, [241, 0, 0, 401, 423, 241, 424, 241, 241, 0, 425, 245, 424, 424]), (13, [0, 0, 284, 175, 175, 426, 175, 362, 89, 98, 288, 180, 175, 0]), (9, [241, 0, 0, 427, 90, 241, 428, 241, 241, 0, 97, 245, 429, 430]), (12, [0, 91, 304, 305, 305, 431, 305, 406, 94, 432, 309, 310, 0, 0]), (10, [311, 408, 311, 0, 0, 311, 92, 311, 311, 311, 0, 218, 93, 313]), (4, [409, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 322, 412]), (6, [0, 324, 325, 326, 326, 433, 0, 414, 415, 330, 331, 332, 0, 333]), (10, [416, 416, 416, 0, 0, 416, 95, 416, 335, 335, 0, 417, 96, 418]), (4, [409, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 419, 412])]
private def br_3 : List (Nat × List Nat) := [(6, [0, 324, 325, 326, 326, 433, 0, 414, 415, 330, 331, 332, 0, 333]), (2, [339, 420, 0, 0, 434, 339, 435, 339, 339, 339, 0, 343, 435, 435]), (9, [241, 0, 0, 427, 436, 241, 437, 241, 241, 0, 438, 245, 437, 437]), (3, [439, 238, 183, 0, 0, 100, 184, 440, 186, 240, 188, 0, 189, 190]), (5, [0, 397, 394, 101, 395, 0, 0, 297, 397, 397, 396, 397, 441, 442]), (13, [0, 0, 246, 179, 179, 400, 179, 443, 249, 375, 251, 102, 179, 0]), (9, [241, 0, 0, 401, 103, 241, 402, 241, 241, 0, 110, 245, 403, 404]), (12, [0, 104, 201, 202, 202, 405, 202, 444, 205, 264, 207, 107, 0, 0]), (4, [445, 209, 210, 211, 0, 0, 0, 446, 213, 266, 215, 105, 106, 447]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 218, 217, 217]), (6, [0, 448, 220, 221, 221, 379, 0, 449, 224, 271, 226, 448, 0, 450]), (4, [445, 209, 210, 211, 0, 0, 0, 446, 213, 266, 215, 108, 109, 447]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 230, 217, 217]), (6, [0, 448, 220, 221, 221, 379, 0, 449, 224, 271, 226, 448, 0, 450]), (2, [339, 381, 0, 0, 421, 339, 422, 339, 339, 339, 0, 343, 422, 422]), (3, [451, 238, 112, 0, 0, 113, 184, 399, 141, 240, 158, 0, 189, 190]), (1, [290, 0, 0, 0, 452, 290, 290, 290, 290, 290, 453, 183, 290, 290]), (1, [390, 0, 0, 0, 391, 390, 390, 390, 114, 392, 393, 130, 390, 390]), (5, [0, 454, 394, 115, 395, 0, 0, 126, 454, 454, 396, 198, 455, 456]), (13, [0, 0, 284, 175, 175, 400, 175, 362, 116, 125, 288, 180, 175, 0]), (9, [241, 0, 0, 401, 117, 241, 402, 241, 241, 0, 124, 245, 403, 404]), (12, [0, 118, 304, 305, 305, 405, 305, 406, 121, 407, 309, 310, 0, 0]), (10, [311, 408, 311, 0, 0, 311, 119, 311, 311, 311, 0, 218, 120, 313]), (4, [457, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 322, 458]), (6, [0, 324, 325, 326, 326, 413, 0, 414, 415, 330, 331, 332, 0, 333]), (10, [416, 416, 416, 0, 0, 416, 122, 416, 335, 335, 0, 417, 123, 418]), (4, [457, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 419, 458]), (6, [0, 324, 325, 326, 326, 413, 0, 414, 415, 330, 331, 332, 0, 333]), (2, [339, 420, 0, 0, 421, 339, 422, 339, 339, 339, 0, 343, 422, 422]), (9, [241, 0, 0, 401, 423, 241, 424, 241, 241, 0, 425, 245, 424, 424]), (9, [241, 0, 0, 401, 127, 459, 460, 459, 459, 0, 129, 461, 462, 463]), (10, [335, 464, 465, 0, 0, 465, 128, 465, 465, 465, 0, 466, 467, 468])]
private def br_4 : List (Nat × List Nat) := [(4, [469, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 470, 458]), (2, [339, 471, 0, 0, 421, 472, 422, 472, 472, 472, 0, 473, 474, 475]), (5, [0, 476, 394, 131, 395, 0, 0, 477, 476, 476, 396, 198, 478, 479]), (13, [0, 0, 246, 179, 179, 400, 179, 443, 249, 375, 251, 132, 179, 0]), (9, [241, 0, 0, 401, 133, 241, 402, 241, 241, 0, 140, 245, 403, 404]), (12, [0, 134, 201, 202, 202, 405, 202, 444, 205, 264, 207, 137, 0, 0]), (4, [208, 209, 210, 211, 0, 0, 0, 446, 213, 266, 215, 135, 136, 480]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 218, 217, 217]), (6, [0, 481, 220, 221, 221, 222, 0, 449, 224, 271, 226, 227, 0, 228]), (4, [208, 209, 210, 211, 0, 0, 0, 446, 213, 266, 215, 138, 139, 229]), (10, [217, 217, 217, 0, 0, 217, 217, 217, 217, 217, 0, 230, 217, 217]), (6, [0, 481, 220, 221, 221, 231, 0, 449, 224, 271, 226, 232, 0, 233]), (2, [339, 381, 0, 0, 421, 339, 422, 339, 339, 339, 0, 343, 422, 422]), (1, [291, 0, 0, 0, 482, 291, 291, 291, 142, 483, 484, 186, 291, 291]), (5, [0, 454, 485, 143, 486, 0, 0, 154, 454, 454, 487, 198, 455, 456]), (13, [0, 0, 284, 175, 175, 426, 175, 362, 144, 153, 288, 180, 175, 0]), (9, [241, 0, 0, 427, 145, 241, 428, 241, 241, 0, 152, 245, 429, 430]), (12, [0, 146, 304, 305, 305, 431, 305, 406, 149, 432, 309, 310, 0, 0]), (10, [311, 408, 311, 0, 0, 311, 147, 311, 311, 311, 0, 218, 148, 313]), (4, [457, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 322, 458]), (6, [0, 324, 325, 326, 326, 433, 0, 414, 415, 330, 331, 332, 0, 333]), (10, [416, 416, 416, 0, 0, 416, 150, 416, 335, 335, 0, 417, 151, 418]), (4, [457, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 419, 458]), (6, [0, 324, 325, 326, 326, 433, 0, 414, 415, 330, 331, 332, 0, 333]), (2, [339, 420, 0, 0, 434, 339, 435, 339, 339, 339, 0, 343, 435, 435]), (9, [241, 0, 0, 427, 436, 241, 437, 241, 241, 0, 438, 245, 437, 437]), (9, [241, 0, 0, 427, 155, 459, 488, 459, 459, 0, 157, 461, 489, 490]), (10, [335, 464, 465, 0, 0, 465, 156, 465, 465, 465, 0, 466, 467, 468]), (4, [469, 315, 316, 317, 0, 0, 0, 410, 411, 320, 321, 217, 470, 458]), (2, [339, 471, 0, 0, 434, 472, 435, 472, 472, 472, 0, 473, 474, 475]), (1, [292, 0, 0, 0, 491, 292, 292, 292, 292, 292, 393, 188, 292, 292]), (9, [241, 0, 0, 401, 492, 241, 493, 241, 241, 0, 494, 245, 493, 493])]
private def br_5 : List (Nat × List Nat) := [(9, [241, 0, 0, 401, 495, 241, 496, 241, 241, 0, 497, 245, 496, 496]), (2, [339, 498, 0, 0, 499, 339, 498, 339, 339, 339, 0, 343, 498, 498])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(2058, 14325), (2056, 14327), (14410, 1973), (2570, 13813), (14346, 2037), (10250, 6133), (2059, 13428), (2059, 12400), (2059, 12384), (2059, 14324), (2059, 14196), (2059, 13940), (2059, 13424), (12376, 931), (2445, 12402), (2445, 12386), (2445, 13426), (12376, 2979), (14424, 931), (11, 14448), (10, 16373), (12, 15347), (12362, 1973), (138, 14448), (268, 14579), (522, 15861), (1032, 15347), (12298, 2037), (8202, 6133), (477, 2082), (2059, 1076), (2059, 48)]
private def lf_1 : List (Nat × Nat) := [(2059, 1972), (2059, 1844), (477, 2594), (2059, 1072), (91, 2080), (91, 14368), (91, 10272), (4188, 2979), (4184, 2979), (2059, 4192), (4572, 2083), (4444, 2211), (4700, 2211), (5208, 2979), (27, 14432), (26, 14432), (28, 15331), (24, 15331), (154, 14432), (284, 14563), (538, 14432), (1048, 15331), (8605, 6242), (2072, 14311), (4186, 4005), (4509, 2146), (92, 2979), (88, 2979), (4122, 96), (476, 2083), (348, 2211), (604, 2211)]
private def lf_2 : List (Nat × Nat) := [(1112, 2979), (4122, 2144), (4122, 10336), (8218, 6240), (12378, 4005), (6168, 96), (4123, 2144), (4123, 10336), (2060, 13283), (2060, 13299), (2060, 14323), (397, 14450), (10, 14325), (396, 14451), (522, 13813), (12378, 929), (2060, 13297), (2060, 13281), (2060, 14321), (12378, 2977), (12380, 2979), (2060, 12384), (12764, 2083), (12636, 2211), (12888, 2211), (13400, 2979), (12378, 417), (2060, 12785), (2060, 12769), (2060, 13809), (12378, 2465), (2060, 4192)]
private def lf_3 : List (Nat × Nat) := [(4696, 2467), (282, 14432), (536, 14819), (600, 2467), (4568, 2083), (4440, 2211), (4696, 2211), (280, 14563), (536, 14563), (8601, 6242), (4505, 2146), (472, 2083), (344, 2211), (600, 2211), (2186, 13429), (2186, 12401), (12378, 33), (2186, 12385), (2186, 14197), (2186, 13941), (2186, 13425), (12378, 2081), (2444, 12387), (2444, 12403), (2444, 12899), (2444, 13427), (12380, 931), (2186, 12384), (12636, 163), (12892, 163), (13400, 931), (9, 14326)]
private def lf_4 : List (Nat × Nat) := [(12, 13283), (268, 12515), (1032, 13283), (89, 930), (2186, 1076), (2186, 48), (2186, 1072), (89, 2978), (89, 13218), (89, 9122), (2952, 13431), (15304, 1079), (15240, 1143), (11144, 5239), (4188, 931), (4184, 931), (2186, 4192), (4444, 163), (4696, 163), (5208, 931), (6232, 931), (4186, 1957), (13272, 1063), (4186, 10149), (25, 14310), (26, 14309), (28, 13283), (24, 14311), (920, 13415), (284, 12515), (536, 13799), (1048, 13283)]
private def lf_5 : List (Nat × Nat) := [(4122, 2021), (8217, 6118), (90, 14245), (92, 931), (88, 14247), (2186, 96), (984, 13351), (348, 163), (600, 13735), (1112, 931), (2136, 14247), (8282, 6053), (5080, 1063), (12378, 1957), (5080, 3111), (5080, 9255), (5016, 1127), (12378, 933), (14296, 39), (3976, 12407), (3976, 12391), (12378, 2981), (138, 1076), (138, 48), (138, 1072), (904, 13431), (13256, 1079), (13192, 1143), (9096, 5239), (138, 4192), (138, 96), (1928, 12407)]
private def lf_6 : List (Nat × Nat) := [(1928, 12391), (89, 802), (89, 13090), (89, 8994), (2186, 14196), (2186, 13940), (12378, 161), (12508, 803), (12504, 803), (13528, 803), (12378, 2209), (13020, 291), (2440, 13431), (2700, 12659), (14792, 1079), (2700, 13683), (14728, 1143), (10632, 5239), (9, 16374), (89, 15266), (89, 11170), (12892, 2211), (25, 15330), (8217, 7138), (4121, 3042), (4121, 96), (4121, 11234), (14424, 935), (2826, 13557), (2316, 12529), (2316, 12513), (2316, 13553)]
private def lf_7 : List (Nat × Nat) := [(2826, 13429), (2316, 12401), (2316, 12385), (2316, 13425), (2316, 12515), (2316, 12531), (2316, 13027), (2316, 13555), (2826, 1076), (2316, 48), (2316, 1072), (89, 2850), (9, 14198), (136, 14199), (2316, 12384), (2824, 13559), (15176, 1207), (15112, 1271), (11016, 5367), (2316, 4192), (4312, 803), (2316, 4720), (13144, 1191), (25, 14182), (152, 14183), (792, 13543), (8217, 5990), (2316, 96), (216, 14119), (856, 13479), (4952, 1191), (4952, 3239)]
private def lf_8 : List (Nat × Nat) := [(4952, 9383), (4888, 1255), (14168, 167), (3848, 12535), (3848, 12519), (2316, 12912), (2316, 12896), (2316, 13936), (268, 12384), (776, 13559), (13128, 1207), (13064, 1271), (8968, 5367), (268, 4192), (268, 4720), (268, 96), (1800, 12535), (1800, 12519), (268, 12912), (268, 12896), (268, 13936), (9, 16246), (136, 16247), (89, 15138), (89, 11042), (12504, 2851), (4312, 2851), (25, 15202), (152, 15203), (8217, 7010), (4121, 2914), (216, 2851)]
private def lf_9 : List (Nat × Nat) := [(4121, 11106), (137, 13430), (12, 13299), (12, 14323), (217, 802), (217, 13090), (217, 8994), (27, 14180), (8218, 6117), (91, 928), (2889, 1206), (91, 2976), (6921, 1206), (11017, 1206), (857, 1190), (91, 1956), (91, 4004), (857, 13478), (857, 9382), (153, 14182), (12314, 2021), (1881, 166), (91, 932), (91, 2980), (1881, 12454), (1881, 8358), (217, 2850), (349, 2210), (217, 15138), (217, 11042), (8345, 7010), (4249, 2914)]
private def lf_10 : List (Nat × Nat) := [(268, 12531), (268, 13027), (268, 13555), (778, 1076), (268, 48), (268, 1072), (841, 1206), (4873, 1206), (8969, 1206), (1032, 13299), (2316, 12913), (2316, 12897), (2316, 13937), (2316, 13041), (2316, 13025), (2316, 14065), (3080, 13287), (3080, 13303)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 162 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 162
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

private def g_s1 : Graph := extend g_0 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 13 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s2 1 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14424) (b := 931) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2445) (b := 12402) sub' (by decide)
  · exact good_sound (a := 14424) (b := 931) sub' (by decide)
  · exact good_sound (a := 2445) (b := 12386) sub' (by decide)
  · exact good_sound (a := 14424) (b := 931) sub' (by decide)
  · exact good_sound (a := 14424) (b := 931) sub' (by decide)
  · exact good_sound (a := 14424) (b := 931) sub' (by decide)
  · exact good_sound (a := 2445) (b := 13426) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 2445) (b := 12386) sub' (by decide)
  · exact good_sound (a := 2445) (b := 12386) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2059) (b := 13428) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 2059) (b := 12400) sub' (by decide)
  · exact good_sound (a := 2059) (b := 12384) sub' (by decide)
  · exact good_sound (a := 2059) (b := 12384) sub' (by decide)
  · exact good_sound (a := 2059) (b := 14324) sub' (by decide)
  · exact good_sound (a := 2059) (b := 14196) sub' (by decide)
  · exact good_sound (a := 2059) (b := 13940) sub' (by decide)
  · exact good_sound (a := 2059) (b := 13424) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2059) (b := 12384) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_0 11 2

private def g_s4 : Graph := extend g_s3 1 11

private def g_s5 : Graph := extend g_s4 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 16 (extend g_s5 9 3) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12378) (b := 929) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 16 _ sub' cert_2
  · exact good_sound (a := 2060) (b := 13297) sub' (by decide)
  · exact good_sound (a := 12378) (b := 929) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13281) sub' (by decide)
  · exact good_sound (a := 12378) (b := 929) sub' (by decide)
  · exact good_sound (a := 12378) (b := 929) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2060) (b := 14321) sub' (by decide)
  · exact good_sound (a := 12378) (b := 2977) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13281) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13281) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397) (b := 14450) sub' (by decide)
  · exact good_sound (a := 10) (b := 14325) sub' (by decide)
  · exact good_sound (a := 12) (b := 15347) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 12362) (b := 1973) sub' (by decide)
  · exact good_sound (a := 396) (b := 14451) sub' (by decide)
  · exact good_sound (a := 268) (b := 14579) sub' (by decide)
  · exact good_sound (a := 522) (b := 13813) sub' (by decide)
  · exact good_sound (a := 1032) (b := 15347) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12298) (b := 2037) sub' (by decide)
  · exact good_sound (a := 8202) (b := 6133) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2060) (b := 13283) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2060) (b := 13299) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13283) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13283) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13283) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13283) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13283) sub' (by decide)
  · exact good_sound (a := 2060) (b := 14323) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2060) (b := 13283) sub' (by decide)
  · exact good_sound (a := 2060) (b := 13283) sub' (by decide)

private def g_s6 : Graph := extend g_0 11 7

private def g_s7 : Graph := extend g_s6 0 3

private def g_s8 : Graph := extend g_s7 1 7

private def g_s9 : Graph := extend g_s8 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 36 (extend g_s9 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 46 (extend g_s9 3 7) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 14326) sub' (by decide)
  · exact good_sound (a := 10) (b := 14325) sub' (by decide)
  · exact good_sound (a := 12) (b := 13283) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 36 _ sub' cert_3
  · exact good_sound (a := 12362) (b := 1973) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_4
  · exact good_sound (a := 268) (b := 12515) sub' (by decide)
  · exact good_sound (a := 522) (b := 13813) sub' (by decide)
  · exact good_sound (a := 1032) (b := 13283) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12298) (b := 2037) sub' (by decide)
  · exact good_sound (a := 8202) (b := 6133) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12380) (b := 931) sub' (by decide)
  · exact good_sound (a := 12376) (b := 931) sub' (by decide)
  · exact good_sound (a := 12376) (b := 931) sub' (by decide)
  · exact good_sound (a := 2186) (b := 12384) sub' (by decide)
  · exact good_sound (a := 12376) (b := 931) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 12636) (b := 163) sub' (by decide)
  · exact good_sound (a := 12892) (b := 163) sub' (by decide)
  · exact good_sound (a := 13400) (b := 931) sub' (by decide)
  · exact good_sound (a := 14424) (b := 931) sub' (by decide)
  · exact good_sound (a := 12376) (b := 931) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 56 (extend g_s7 1 8) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s7 1 11

private def g_s11 : Graph := extend g_s10 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 62 (extend g_s11 5 3) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 89) (b := 2978) sub' (by decide)
  · exact good_sound (a := 2186) (b := 1076) sub' (by decide)
  · exact sound deg 6 62 _ sub' cert_6
  · exact good_sound (a := 2186) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 89) (b := 2978) sub' (by decide)
  · exact good_sound (a := 89) (b := 2978) sub' (by decide)
  · exact good_sound (a := 89) (b := 2978) sub' (by decide)
  · exact good_sound (a := 2186) (b := 1072) sub' (by decide)
  · exact good_sound (a := 89) (b := 2978) sub' (by decide)
  · exact good_sound (a := 89) (b := 15266) sub' (by decide)
  · exact good_sound (a := 89) (b := 11170) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 16374) sub' (by decide)
  · exact good_sound (a := 10) (b := 14325) sub' (by decide)
  · exact good_sound (a := 12) (b := 15347) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 12362) (b := 1973) sub' (by decide)
  · exact good_sound (a := 396) (b := 14451) sub' (by decide)
  · exact good_sound (a := 268) (b := 14579) sub' (by decide)
  · exact good_sound (a := 522) (b := 13813) sub' (by decide)
  · exact good_sound (a := 1032) (b := 15347) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12298) (b := 2037) sub' (by decide)
  · exact good_sound (a := 8202) (b := 6133) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2444) (b := 12387) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2444) (b := 12403) sub' (by decide)
  · exact good_sound (a := 2444) (b := 12387) sub' (by decide)
  · exact good_sound (a := 2444) (b := 12387) sub' (by decide)
  · exact node_8 deg sub'
  · exact sound deg 5 56 _ sub' cert_5
  · exact good_sound (a := 2444) (b := 12899) sub' (by decide)
  · exact good_sound (a := 2444) (b := 13427) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 2444) (b := 12387) sub' (by decide)
  · exact good_sound (a := 2444) (b := 12387) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2186) (b := 13429) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 2186) (b := 12401) sub' (by decide)
  · exact good_sound (a := 12378) (b := 33) sub' (by decide)
  · exact good_sound (a := 2186) (b := 12385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2186) (b := 14197) sub' (by decide)
  · exact good_sound (a := 2186) (b := 13941) sub' (by decide)
  · exact good_sound (a := 2186) (b := 13425) sub' (by decide)
  · exact good_sound (a := 12378) (b := 2081) sub' (by decide)
  · exact good_sound (a := 2186) (b := 12385) sub' (by decide)
  · exact good_sound (a := 2186) (b := 12385) sub' (by decide)

private def g_s12 : Graph := extend g_0 11 8

private def g_s13 : Graph := extend g_s12 7 3

private def g_s14 : Graph := extend g_s13 0 3

private def g_s15 : Graph := extend g_s14 1 8

private def g_s16 : Graph := extend g_s15 5 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 77 (extend g_s16 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 88 (extend g_s16 3 8) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 14198) sub' (by decide)
  · exact good_sound (a := 10) (b := 14325) sub' (by decide)
  · exact good_sound (a := 12) (b := 13283) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 77 _ sub' cert_7
  · exact good_sound (a := 12362) (b := 1973) sub' (by decide)
  · exact good_sound (a := 136) (b := 14199) sub' (by decide)
  · exact sound deg 6 88 _ sub' cert_8
  · exact good_sound (a := 522) (b := 13813) sub' (by decide)
  · exact good_sound (a := 1032) (b := 13283) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12298) (b := 2037) sub' (by decide)
  · exact good_sound (a := 8202) (b := 6133) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 89) (b := 802) sub' (by decide)
  · exact good_sound (a := 2826) (b := 1076) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 2316) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 89) (b := 930) sub' (by decide)
  · exact good_sound (a := 89) (b := 802) sub' (by decide)
  · exact good_sound (a := 89) (b := 802) sub' (by decide)
  · exact good_sound (a := 2316) (b := 1072) sub' (by decide)
  · exact good_sound (a := 89) (b := 2850) sub' (by decide)
  · exact good_sound (a := 89) (b := 13090) sub' (by decide)
  · exact good_sound (a := 89) (b := 8994) sub' (by decide)

private def g_s17 : Graph := extend g_s14 1 11

private def g_s18 : Graph := extend g_s17 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 101 (extend g_s18 5 3) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 89) (b := 2850) sub' (by decide)
  · exact good_sound (a := 2826) (b := 1076) sub' (by decide)
  · exact sound deg 6 101 _ sub' cert_9
  · exact good_sound (a := 2316) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 89) (b := 2978) sub' (by decide)
  · exact good_sound (a := 89) (b := 2850) sub' (by decide)
  · exact good_sound (a := 89) (b := 2850) sub' (by decide)
  · exact good_sound (a := 2316) (b := 1072) sub' (by decide)
  · exact good_sound (a := 89) (b := 2850) sub' (by decide)
  · exact good_sound (a := 89) (b := 15138) sub' (by decide)
  · exact good_sound (a := 89) (b := 11042) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 16246) sub' (by decide)
  · exact good_sound (a := 10) (b := 14325) sub' (by decide)
  · exact good_sound (a := 12) (b := 15347) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_18 deg sub'
  · exact good_sound (a := 12362) (b := 1973) sub' (by decide)
  · exact good_sound (a := 136) (b := 16247) sub' (by decide)
  · exact good_sound (a := 268) (b := 14579) sub' (by decide)
  · exact good_sound (a := 522) (b := 13813) sub' (by decide)
  · exact good_sound (a := 1032) (b := 15347) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12298) (b := 2037) sub' (by decide)
  · exact good_sound (a := 8202) (b := 6133) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2316) (b := 12531) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 2316) (b := 13027) sub' (by decide)
  · exact good_sound (a := 2316) (b := 13555) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)

private def g_s19 : Graph := extend g_s13 0 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 112 (extend g_s19 3 2) = true := by
  decide +kernel

private def g_s20 : Graph := extend g_s19 3 5

private def g_s21 : Graph := extend g_s20 1 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 115 (extend g_s21 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 126 (extend g_s21 5 7) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 217) (b := 802) sub' (by decide)
  · exact good_sound (a := 2826) (b := 1076) sub' (by decide)
  · exact sound deg 6 115 _ sub' cert_11
  · exact good_sound (a := 2316) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 126 _ sub' cert_12
  · exact good_sound (a := 217) (b := 802) sub' (by decide)
  · exact good_sound (a := 217) (b := 802) sub' (by decide)
  · exact good_sound (a := 2316) (b := 1072) sub' (by decide)
  · exact good_sound (a := 91) (b := 2080) sub' (by decide)
  · exact good_sound (a := 217) (b := 13090) sub' (by decide)
  · exact good_sound (a := 217) (b := 8994) sub' (by decide)

private def g_s22 : Graph := extend g_s20 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 131 (extend g_s22 5 3) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 217) (b := 2850) sub' (by decide)
  · exact good_sound (a := 2826) (b := 1076) sub' (by decide)
  · exact sound deg 6 131 _ sub' cert_13
  · exact good_sound (a := 2316) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 349) (b := 2210) sub' (by decide)
  · exact good_sound (a := 217) (b := 2850) sub' (by decide)
  · exact good_sound (a := 217) (b := 2850) sub' (by decide)
  · exact good_sound (a := 2316) (b := 1072) sub' (by decide)
  · exact good_sound (a := 91) (b := 2080) sub' (by decide)
  · exact good_sound (a := 217) (b := 15138) sub' (by decide)
  · exact good_sound (a := 217) (b := 11042) sub' (by decide)

private theorem node_20 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2316) (b := 12531) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 2316) (b := 13027) sub' (by decide)
  · exact good_sound (a := 2316) (b := 13555) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12515) sub' (by decide)

private def g_s23 : Graph := extend g_s19 3 8

private def g_s24 : Graph := extend g_s23 1 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 143 (extend g_s24 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 154 (extend g_s24 5 7) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 217) (b := 802) sub' (by decide)
  · exact good_sound (a := 778) (b := 1076) sub' (by decide)
  · exact sound deg 6 143 _ sub' cert_14
  · exact good_sound (a := 268) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 154 _ sub' cert_15
  · exact good_sound (a := 217) (b := 802) sub' (by decide)
  · exact good_sound (a := 217) (b := 802) sub' (by decide)
  · exact good_sound (a := 268) (b := 1072) sub' (by decide)
  · exact good_sound (a := 91) (b := 2080) sub' (by decide)
  · exact good_sound (a := 217) (b := 13090) sub' (by decide)
  · exact good_sound (a := 217) (b := 8994) sub' (by decide)

private theorem node_23 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 268) (b := 12515) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 268) (b := 12531) sub' (by decide)
  · exact good_sound (a := 268) (b := 12515) sub' (by decide)
  · exact good_sound (a := 268) (b := 12515) sub' (by decide)
  · exact good_sound (a := 268) (b := 12515) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 268) (b := 13027) sub' (by decide)
  · exact good_sound (a := 268) (b := 13555) sub' (by decide)
  · exact good_sound (a := 268) (b := 14579) sub' (by decide)
  · exact good_sound (a := 268) (b := 12515) sub' (by decide)
  · exact good_sound (a := 268) (b := 12515) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 158 (extend g_s19 3 10) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 137) (b := 13430) sub' (by decide)
  · exact good_sound (a := 10) (b := 14325) sub' (by decide)
  · exact sound deg 2 112 _ sub' cert_10
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_20 deg sub'
  · exact good_sound (a := 12362) (b := 1973) sub' (by decide)
  · exact good_sound (a := 136) (b := 14199) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 522) (b := 13813) sub' (by decide)
  · exact sound deg 2 158 _ sub' cert_16
  · exact absurd (by decide) hn
  · exact good_sound (a := 12298) (b := 2037) sub' (by decide)
  · exact good_sound (a := 8202) (b := 6133) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 159 (extend g_s13 0 9) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2826) (b := 13429) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 2316) (b := 12401) sub' (by decide)
  · exact good_sound (a := 12378) (b := 33) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_19 deg sub'
  · exact sound deg 2 159 _ sub' cert_17
  · exact good_sound (a := 2316) (b := 13425) sub' (by decide)
  · exact good_sound (a := 12378) (b := 2081) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12385) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12385) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 160 (extend g_s12 7 9) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12378) (b := 161) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2826) (b := 13557) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 2316) (b := 12529) sub' (by decide)
  · exact good_sound (a := 12378) (b := 161) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12513) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 160 _ sub' cert_18
  · exact good_sound (a := 2316) (b := 13553) sub' (by decide)
  · exact good_sound (a := 12378) (b := 2209) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12513) sub' (by decide)
  · exact good_sound (a := 2316) (b := 12513) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 161 (extend g_0 11 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2058) (b := 14325) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2056) (b := 14327) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 14410) (b := 1973) sub' (by decide)
  · exact node_6 deg sub'
  · exact node_12 deg sub'
  · exact good_sound (a := 2570) (b := 13813) sub' (by decide)
  · exact sound deg 2 161 _ sub' cert_19
  · exact absurd rfl hne
  · exact good_sound (a := 14346) (b := 2037) sub' (by decide)
  · exact good_sound (a := 10250) (b := 6133) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30220

theorem PEqualNP.Outside.L_lib_30220 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [0, 13], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30220.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

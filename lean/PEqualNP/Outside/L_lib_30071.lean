import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30071

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 13], [6, 14], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 10 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 141, 24, 141, 50, 88, 142, 140, 141, 141, 141, 141]), (5, [0, 2, 143, 144, 7, 0, 0, 145, 146, 147, 144, 9, 10, 14, 148]), (10, [149, 3, 150, 0, 151, 152, 153, 154, 155, 156, 0, 0, 157, 158, 159]), (6, [0, 0, 160, 161, 161, 161, 0, 162, 163, 164, 4, 161, 161, 161, 161]), (9, [165, 0, 0, 165, 165, 165, 165, 165, 165, 0, 5, 165, 165, 165, 165]), (2, [166, 167, 0, 0, 166, 6, 166, 166, 166, 166, 0, 166, 166, 166, 166]), (3, [168, 169, 170, 0, 0, 0, 171, 172, 173, 174, 175, 176, 177, 178, 179]), (3, [180, 181, 182, 0, 0, 0, 183, 184, 185, 186, 187, 8, 188, 189, 190]), (10, [191, 191, 150, 0, 192, 192, 193, 194, 155, 156, 0, 0, 195, 196, 197]), (10, [191, 191, 150, 0, 198, 152, 193, 194, 155, 156, 0, 0, 199, 196, 159]), (3, [180, 181, 182, 0, 0, 0, 183, 184, 185, 186, 187, 11, 12, 189, 190]), (10, [191, 191, 150, 0, 195, 200, 193, 194, 155, 156, 0, 0, 200, 196, 201]), (6, [0, 0, 202, 203, 204, 13, 0, 205, 206, 207, 203, 204, 204, 204, 204]), (14, [208, 208, 209, 210, 211, 0, 0, 208, 208, 208, 210, 211, 211, 211, 0]), (10, [191, 191, 150, 0, 15, 152, 193, 194, 155, 156, 0, 0, 16, 20, 159]), (3, [180, 181, 182, 0, 0, 0, 183, 184, 185, 186, 187, 212, 213, 214, 215]), (3, [180, 181, 182, 0, 0, 0, 183, 184, 185, 186, 187, 216, 17, 217, 218]), (4, [219, 219, 220, 221, 0, 0, 222, 219, 219, 219, 18, 223, 0, 224, 225]), (6, [0, 0, 202, 203, 204, 19, 0, 205, 206, 207, 203, 204, 204, 204, 204]), (14, [208, 208, 209, 210, 211, 0, 0, 208, 208, 208, 210, 211, 211, 211, 0]), (6, [0, 0, 226, 21, 204, 22, 0, 227, 228, 229, 230, 204, 204, 204, 204]), (3, [180, 181, 182, 0, 0, 0, 231, 184, 185, 186, 187, 232, 203, 233, 234]), (14, [208, 208, 235, 23, 211, 0, 0, 208, 208, 208, 236, 211, 211, 211, 0]), (3, [237, 238, 182, 0, 0, 0, 183, 239, 185, 240, 187, 241, 210, 242, 243]), (10, [149, 25, 150, 0, 29, 152, 30, 154, 155, 156, 0, 0, 42, 46, 159]), (6, [0, 0, 244, 245, 245, 245, 0, 246, 247, 248, 26, 245, 245, 245, 245]), (3, [249, 27, 250, 0, 0, 0, 231, 251, 252, 253, 187, 254, 203, 233, 234]), (2, [169, 28, 0, 0, 169, 169, 169, 169, 169, 169, 0, 169, 169, 169, 169]), (9, [165, 0, 0, 165, 165, 165, 165, 165, 165, 0, 167, 165, 165, 165, 165]), (3, [255, 256, 182, 0, 0, 0, 257, 258, 185, 259, 187, 212, 213, 214, 215]), (14, [260, 261, 262, 263, 264, 0, 0, 265, 266, 267, 31, 264, 264, 264, 0]), (3, [255, 268, 182, 0, 0, 0, 32, 258, 185, 259, 187, 269, 210, 242, 243])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 270, 231, 204, 33, 0, 271, 272, 273, 274, 204, 204, 204, 204]), (2, [171, 34, 0, 0, 171, 171, 38, 171, 171, 171, 0, 171, 171, 171, 171]), (9, [167, 0, 0, 167, 275, 167, 35, 167, 167, 0, 167, 275, 275, 275, 276]), (5, [0, 277, 278, 279, 183, 0, 0, 36, 37, 280, 279, 183, 183, 183, 281]), (0, [0, 0, 282, 283, 284, 283, 284, 0, 285, 286, 283, 284, 284, 284, 287]), (7, [288, 0, 289, 288, 290, 288, 290, 0, 0, 291, 288, 290, 290, 290, 292]), (9, [167, 0, 0, 167, 275, 167, 39, 167, 167, 0, 167, 275, 275, 275, 276]), (5, [0, 166, 278, 279, 183, 0, 0, 40, 41, 293, 279, 183, 183, 183, 281]), (0, [0, 0, 294, 283, 284, 283, 284, 0, 295, 296, 283, 284, 284, 284, 287]), (7, [288, 0, 297, 288, 290, 288, 290, 0, 0, 291, 288, 290, 290, 290, 292]), (3, [255, 298, 182, 0, 0, 0, 299, 258, 185, 259, 187, 216, 43, 217, 218]), (4, [300, 301, 220, 221, 0, 0, 302, 303, 304, 305, 44, 223, 0, 224, 225]), (6, [0, 0, 202, 203, 204, 45, 0, 205, 206, 207, 203, 204, 204, 204, 204]), (14, [306, 307, 209, 210, 211, 0, 0, 308, 309, 310, 210, 211, 211, 211, 0]), (6, [0, 0, 226, 47, 204, 48, 0, 227, 228, 229, 230, 204, 204, 204, 204]), (3, [255, 311, 182, 0, 0, 0, 231, 258, 185, 259, 187, 312, 203, 233, 234]), (14, [313, 314, 235, 49, 211, 0, 0, 315, 316, 317, 236, 211, 211, 211, 0]), (3, [237, 238, 182, 0, 0, 0, 318, 239, 185, 240, 187, 241, 210, 242, 243]), (0, [0, 0, 319, 320, 51, 320, 54, 0, 321, 322, 320, 68, 69, 76, 323]), (10, [149, 324, 150, 0, 52, 152, 325, 326, 155, 156, 0, 0, 327, 328, 159]), (3, [53, 329, 182, 0, 0, 0, 330, 331, 185, 332, 187, 333, 334, 335, 336]), (5, [0, 337, 143, 144, 180, 0, 0, 284, 146, 338, 144, 180, 180, 180, 180]), (5, [0, 337, 143, 144, 55, 0, 0, 284, 146, 338, 144, 57, 58, 62, 148]), (3, [180, 329, 182, 0, 0, 0, 339, 331, 185, 332, 187, 56, 340, 341, 342]), (10, [343, 324, 150, 0, 192, 192, 343, 326, 155, 156, 0, 0, 195, 344, 197]), (10, [343, 324, 150, 0, 345, 152, 343, 326, 155, 156, 0, 0, 346, 344, 159]), (3, [180, 329, 182, 0, 0, 0, 339, 331, 185, 332, 187, 59, 60, 341, 342]), (10, [343, 324, 150, 0, 195, 200, 343, 326, 155, 156, 0, 0, 200, 344, 201]), (10, [343, 324, 150, 0, 213, 152, 343, 326, 155, 156, 0, 0, 61, 344, 159]), (14, [347, 348, 209, 210, 264, 0, 0, 348, 348, 348, 210, 264, 264, 264, 0]), (10, [343, 324, 150, 0, 63, 152, 343, 326, 155, 156, 0, 0, 64, 66, 159]), (3, [180, 329, 182, 0, 0, 0, 339, 331, 185, 332, 187, 349, 213, 214, 215])]
private def br_2 : List (Nat × List Nat) := [(3, [180, 329, 182, 0, 0, 0, 339, 331, 185, 332, 187, 350, 65, 217, 218]), (14, [347, 348, 209, 210, 264, 0, 0, 348, 348, 348, 210, 264, 264, 264, 0]), (14, [351, 348, 235, 67, 264, 0, 0, 348, 348, 348, 236, 264, 264, 264, 0]), (3, [180, 329, 182, 0, 0, 0, 339, 331, 185, 332, 187, 352, 210, 242, 243]), (10, [149, 324, 150, 0, 353, 152, 325, 326, 155, 156, 0, 0, 327, 328, 159]), (10, [149, 324, 150, 0, 70, 152, 325, 326, 155, 156, 0, 0, 72, 328, 159]), (3, [71, 329, 182, 0, 0, 0, 330, 331, 185, 332, 187, 354, 213, 335, 336]), (5, [0, 355, 143, 144, 180, 0, 0, 355, 355, 355, 144, 180, 180, 180, 180]), (3, [73, 329, 182, 0, 0, 0, 330, 331, 185, 332, 187, 356, 74, 335, 336]), (5, [0, 355, 143, 144, 180, 0, 0, 355, 355, 355, 144, 180, 180, 180, 180]), (6, [0, 0, 202, 203, 204, 75, 0, 357, 206, 207, 203, 204, 204, 204, 204]), (14, [208, 358, 209, 210, 211, 0, 0, 358, 358, 358, 210, 211, 211, 211, 0]), (10, [149, 324, 150, 0, 77, 152, 325, 326, 155, 156, 0, 0, 79, 83, 159]), (3, [78, 329, 182, 0, 0, 0, 330, 331, 185, 332, 187, 359, 213, 214, 215]), (5, [0, 360, 143, 144, 180, 0, 0, 360, 360, 360, 144, 180, 180, 180, 180]), (3, [80, 329, 182, 0, 0, 0, 330, 331, 185, 332, 187, 361, 81, 217, 218]), (5, [0, 360, 143, 144, 180, 0, 0, 360, 360, 360, 144, 180, 180, 180, 180]), (6, [0, 0, 202, 203, 204, 82, 0, 357, 206, 207, 203, 204, 204, 204, 204]), (14, [208, 358, 209, 210, 211, 0, 0, 358, 358, 358, 210, 211, 211, 211, 0]), (5, [0, 337, 143, 144, 344, 0, 0, 284, 146, 338, 144, 344, 344, 84, 148]), (6, [0, 0, 226, 85, 204, 86, 0, 227, 228, 229, 230, 204, 204, 204, 204]), (3, [180, 329, 182, 0, 0, 0, 231, 331, 185, 332, 187, 352, 203, 233, 234]), (14, [208, 358, 235, 87, 211, 0, 0, 358, 358, 358, 236, 211, 211, 211, 0]), (3, [237, 329, 182, 0, 0, 0, 330, 331, 185, 332, 187, 352, 210, 242, 243]), (7, [362, 0, 363, 362, 89, 362, 93, 0, 0, 108, 362, 114, 115, 125, 364]), (10, [149, 365, 150, 0, 90, 152, 366, 154, 155, 156, 0, 0, 367, 368, 159]), (3, [91, 369, 182, 0, 0, 0, 370, 92, 371, 372, 187, 373, 374, 375, 376]), (5, [0, 377, 143, 144, 180, 0, 0, 378, 290, 379, 144, 180, 180, 180, 180]), (0, [0, 0, 380, 381, 331, 381, 331, 0, 382, 383, 381, 331, 331, 331, 384]), (10, [149, 365, 150, 0, 94, 152, 98, 154, 155, 156, 0, 0, 100, 104, 159]), (14, [385, 386, 387, 95, 264, 0, 0, 388, 386, 386, 389, 264, 264, 264, 0]), (3, [96, 369, 182, 0, 0, 0, 257, 97, 371, 372, 187, 359, 210, 242, 243])]
private def br_3 : List (Nat × List Nat) := [(5, [0, 390, 143, 144, 180, 0, 0, 391, 390, 390, 144, 180, 180, 180, 180]), (0, [0, 0, 380, 381, 331, 381, 331, 0, 392, 393, 381, 331, 331, 331, 384]), (5, [0, 377, 143, 144, 394, 0, 0, 99, 290, 379, 144, 394, 394, 394, 148]), (0, [0, 0, 380, 381, 284, 381, 284, 0, 395, 396, 381, 284, 284, 284, 384]), (14, [347, 386, 397, 101, 264, 0, 0, 398, 386, 386, 399, 264, 264, 264, 0]), (3, [102, 369, 182, 0, 0, 0, 299, 103, 371, 372, 187, 361, 210, 242, 243]), (5, [0, 390, 143, 144, 180, 0, 0, 400, 390, 390, 144, 180, 180, 180, 180]), (0, [0, 0, 380, 381, 331, 381, 331, 0, 401, 402, 381, 331, 331, 331, 384]), (14, [351, 386, 235, 105, 264, 0, 0, 403, 386, 386, 236, 264, 264, 264, 0]), (3, [106, 369, 182, 0, 0, 0, 318, 107, 371, 372, 187, 404, 210, 242, 243]), (5, [0, 390, 143, 144, 180, 0, 0, 405, 390, 390, 144, 180, 180, 180, 180]), (0, [0, 0, 380, 381, 331, 381, 331, 0, 406, 407, 381, 331, 331, 331, 384]), (8, [109, 408, 0, 110, 408, 111, 408, 112, 0, 0, 113, 408, 408, 408, 408]), (10, [409, 410, 150, 0, 411, 412, 413, 409, 414, 415, 0, 0, 416, 417, 418]), (10, [149, 410, 150, 0, 411, 152, 413, 154, 414, 415, 0, 0, 416, 417, 159]), (10, [149, 410, 150, 0, 411, 412, 413, 154, 414, 415, 0, 0, 416, 417, 418]), (10, [409, 410, 150, 0, 411, 412, 413, 419, 414, 415, 0, 0, 416, 417, 418]), (10, [409, 420, 150, 0, 421, 412, 422, 419, 423, 156, 0, 0, 424, 425, 418]), (10, [149, 365, 150, 0, 426, 152, 366, 154, 155, 156, 0, 0, 367, 368, 159]), (10, [149, 365, 150, 0, 116, 152, 366, 154, 155, 156, 0, 0, 120, 368, 159]), (4, [427, 428, 429, 117, 0, 0, 430, 431, 428, 428, 432, 223, 0, 433, 434]), (3, [118, 369, 182, 0, 0, 0, 370, 119, 371, 372, 187, 359, 213, 375, 376]), (5, [0, 435, 143, 144, 180, 0, 0, 378, 435, 435, 144, 180, 180, 180, 180]), (0, [0, 0, 380, 381, 331, 381, 331, 0, 436, 437, 381, 331, 331, 331, 384]), (6, [0, 0, 438, 121, 204, 123, 0, 439, 440, 441, 442, 204, 204, 204, 204]), (3, [122, 369, 182, 0, 0, 0, 231, 443, 371, 372, 187, 444, 203, 233, 234]), (5, [0, 435, 143, 144, 180, 0, 0, 378, 435, 435, 144, 180, 180, 180, 180]), (3, [237, 369, 182, 0, 0, 0, 370, 239, 371, 372, 187, 445, 124, 375, 376]), (14, [208, 446, 209, 210, 211, 0, 0, 358, 446, 446, 210, 211, 211, 211, 0]), (10, [149, 365, 150, 0, 126, 152, 366, 154, 155, 156, 0, 0, 129, 134, 159]), (3, [127, 369, 182, 0, 0, 0, 370, 128, 371, 372, 187, 359, 213, 214, 215]), (5, [0, 447, 143, 144, 180, 0, 0, 378, 447, 447, 144, 180, 180, 180, 180])]
private def br_4 : List (Nat × List Nat) := [(0, [0, 0, 380, 381, 331, 381, 331, 0, 448, 449, 381, 331, 331, 331, 384]), (6, [0, 0, 438, 130, 204, 132, 0, 439, 440, 441, 442, 204, 204, 204, 204]), (3, [131, 369, 182, 0, 0, 0, 231, 450, 371, 372, 187, 361, 203, 233, 234]), (5, [0, 447, 143, 144, 180, 0, 0, 378, 447, 447, 144, 180, 180, 180, 180]), (3, [237, 369, 182, 0, 0, 0, 370, 239, 371, 372, 187, 445, 133, 217, 218]), (14, [208, 446, 209, 210, 211, 0, 0, 358, 446, 446, 210, 211, 211, 211, 0]), (5, [0, 377, 143, 144, 451, 0, 0, 135, 290, 379, 144, 451, 451, 136, 148]), (0, [0, 0, 380, 381, 284, 381, 284, 0, 452, 453, 381, 284, 284, 284, 384]), (6, [0, 0, 226, 137, 204, 138, 0, 439, 228, 229, 230, 204, 204, 204, 204]), (3, [180, 369, 182, 0, 0, 0, 231, 184, 371, 372, 187, 404, 203, 233, 234]), (14, [208, 446, 235, 139, 211, 0, 0, 358, 446, 446, 236, 211, 211, 211, 0]), (3, [237, 369, 182, 0, 0, 0, 370, 239, 371, 372, 187, 241, 210, 242, 243]), (10, [149, 454, 150, 0, 455, 152, 456, 154, 155, 457, 0, 0, 458, 459, 159])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(1453, 30802), (1453, 31314), (1068, 31699), (1064, 31699), (1452, 30803), (1324, 30931), (1580, 30931), (17448, 15315), (1413, 30842), (1028, 31739), (13781, 2090), (1445, 30810), (1477, 30778), (1412, 30843), (1284, 30971), (1540, 30971), (13765, 2106), (9669, 6202), (17829, 14426), (1027, 30844), (1027, 30840), (1027, 31740), (1027, 31612), (1027, 31356), (1030, 31737), (1066, 31701), (1961, 30806), (1929, 30838), (1034, 31733), (1027, 2060), (1098, 31669), (1027, 2956)]
private def lf_1 : List (Nat × Nat) := [(1027, 2828), (1027, 2572), (1032, 31735), (1027, 2056), (13386, 2997), (9290, 7093), (17482, 7093), (1035, 30768), (1034, 30768), (1036, 31731), (1098, 30768), (1162, 30768), (1292, 30963), (1546, 30768), (1032, 31731), (13386, 2096), (9290, 6192), (17482, 6192), (1027, 30776), (1072, 2056), (1091, 30776), (1155, 30776), (5168, 2056), (9283, 6200), (17456, 2056), (13395, 2088), (13379, 2104), (5152, 2056), (21536, 2056), (13388, 2995), (13384, 2995), (1067, 30800)]
private def lf_2 : List (Nat × Nat) := [(13772, 2099), (13644, 2227), (13900, 2227), (1128, 31635), (29708, 3059), (29704, 3059), (1128, 30736), (1075, 2056), (1461, 30794), (1461, 26698), (1461, 18506), (5155, 2056), (5541, 26698), (5541, 18506), (25640, 2963), (5155, 2076), (5155, 2072), (25640, 3027), (1067, 2064), (5541, 26714), (5541, 18522), (9284, 7099), (9668, 6203), (9540, 6331), (9796, 6331), (9280, 7103), (1096, 31667), (9283, 2056), (9288, 7091), (17480, 7091), (25604, 7163), (25600, 7167)]
private def lf_3 : List (Nat × Nat) := [(1035, 30832), (1034, 30832), (1162, 30832), (1546, 30832), (9312, 2056), (25608, 7155), (17416, 15347), (1059, 30812), (1030, 30840), (1059, 31708), (1059, 31580), (1059, 31324), (1122, 2957), (1059, 2060), (1059, 2956), (1059, 2828), (1059, 2572), (1030, 2056), (1421, 30834), (1461, 2058), (1461, 2122), (1420, 30835), (1548, 30963), (1122, 31645), (1477, 30746), (1123, 30748), (1095, 30744), (1067, 30736), (1123, 31644), (1123, 31516), (1123, 31260), (1477, 2058)]
private def lf_4 : List (Nat × Nat) := [(1095, 2056), (1100, 31667), (1484, 30771), (1356, 30899), (1612, 30899), (1088, 31679), (1098, 31665), (18345, 14422), (1066, 31697), (1068, 31697), (1064, 31703), (1485, 31282), (17448, 15319), (1101, 31666), (1065, 30806), (1194, 30801), (1194, 31569), (1194, 31313), (17449, 14422), (1193, 30806), (1229, 31538), (1324, 30929), (1324, 31441), (17577, 14422), (1578, 31189), (1194, 30805), (1194, 31573), (1194, 31317), (1834, 30933), (5541, 2058), (5541, 2122), (5218, 2973)]
private def lf_5 : List (Nat × Nat) := [(5541, 2074), (5541, 2138), (5155, 2972), (5155, 2844), (5155, 2588), (29707, 2160), (29706, 2160), (29834, 2160), (29964, 2291), (30218, 2160), (9669, 2058), (9287, 2056), (25607, 6264), (25606, 6264), (25734, 6264), (25860, 6395), (26116, 6395), (26021, 2122), (1069, 31698), (1065, 31698), (1325, 30930), (1581, 30930), (17449, 15314), (1030, 30841), (1094, 30777), (1154, 30841), (13382, 2105), (9286, 6201), (1034, 30833), (1098, 30769), (1162, 30833), (1546, 30833)]
private def lf_6 : List (Nat × Nat) := [(1073, 2056), (13386, 2097), (9290, 6193), (17482, 6193), (1066, 30801), (1578, 30801), (1097, 30768), (13385, 2096), (9289, 6192), (17481, 6192), (1089, 30776), (9281, 6200), (13393, 2088), (13377, 2104), (30085, 2170), (1129, 31634), (1137, 2056), (5217, 2056), (25989, 6266), (9281, 2056), (13398, 2089), (5169, 2056), (13385, 2994), (5153, 2056), (13764, 2107), (1128, 31634), (1079, 2056), (9289, 7090), (5159, 2056), (1193, 31570), (1197, 31570), (17577, 15186)]
private def lf_7 : List (Nat × Nat) := [(1030, 30969), (1094, 30905), (13382, 2233), (9286, 6329), (1034, 30961), (1098, 30897), (1292, 30961), (1546, 30961), (1201, 2056), (13386, 2225), (9290, 6321), (17482, 6321), (1066, 30929), (1035, 30896), (1578, 30929), (1069, 31570), (1065, 31570), (1333, 2186), (1589, 2186), (17449, 15186), (30101, 2154), (1257, 31506), (29716, 3051), (30100, 2155), (29712, 3055), (1225, 31538), (1460, 2059), (1333, 2250), (1589, 2250), (1217, 30776), (1349, 30906), (1605, 30906)]
private def lf_8 : List (Nat × Nat) := [(29700, 3067), (30084, 2171), (29696, 3071), (5540, 2059), (5413, 2250), (5669, 2250), (25988, 6267), (9409, 2056), (26020, 2059), (9541, 2186), (9797, 2186), (1709, 31058), (1409, 30846), (1030, 31225), (13398, 2473), (1441, 30814), (1094, 31161), (1284, 31483), (1540, 31227), (13382, 2489), (9286, 6585), (17825, 14430), (1408, 30847), (1282, 31485), (13650, 2733), (1346, 31421), (1280, 31487), (13634, 2749), (9538, 6845), (13398, 2217), (1429, 2154), (5289, 2834)]
private def lf_9 : List (Nat × Nat) := [(1044, 31723), (5289, 2898), (1428, 2155), (1040, 31727), (5289, 27474), (5289, 19282), (13513, 2866), (1333, 30922), (1589, 30922), (13380, 3003), (1067, 30928), (13636, 2235), (13892, 2235), (13376, 3007), (13512, 2867), (5281, 2056), (5216, 2056), (1128, 31506), (9417, 6962), (1333, 26826), (1589, 26826), (9416, 6963), (9409, 6200), (9541, 6330), (9797, 6330), (1026, 31741), (13394, 2989), (1090, 31677), (1538, 31229), (13378, 3005), (9282, 7101)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 141 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 141
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 7 (extend g_s1 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_s1 5 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 10 (extend g_s1 5 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 14 (extend g_s1 5 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 1068) (b := 31699) sub' (by decide)
  · exact good_sound (a := 1064) (b := 31699) sub' (by decide)
  · exact sound deg 3 7 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1452) (b := 30803) sub' (by decide)
  · exact good_sound (a := 1324) (b := 30931) sub' (by decide)
  · exact good_sound (a := 1580) (b := 30931) sub' (by decide)
  · exact good_sound (a := 1064) (b := 31699) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact sound deg 4 10 _ sub' cert_3
  · exact sound deg 6 14 _ sub' cert_4
  · exact good_sound (a := 17448) (b := 15315) sub' (by decide)

private def g_s2 : Graph := extend g_0 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 25 (extend g_s2 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 29 (extend g_s2 10 4) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 10 6

private def g_s4 : Graph := extend g_s3 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 32 (extend g_s4 3 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1421) (b := 30834) sub' (by decide)
  · exact good_sound (a := 1477) (b := 2058) sub' (by decide)
  · exact good_sound (a := 1036) (b := 31731) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 32 _ sub' cert_7
  · exact good_sound (a := 1420) (b := 30835) sub' (by decide)
  · exact good_sound (a := 1292) (b := 30963) sub' (by decide)
  · exact good_sound (a := 1548) (b := 30963) sub' (by decide)
  · exact good_sound (a := 1032) (b := 31731) sub' (by decide)
  · exact good_sound (a := 1095) (b := 2056) sub' (by decide)
  · exact good_sound (a := 29704) (b := 3059) sub' (by decide)
  · exact good_sound (a := 25608) (b := 7155) sub' (by decide)
  · exact good_sound (a := 17416) (b := 15347) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1122) (b := 31645) sub' (by decide)
  · exact good_sound (a := 1477) (b := 30746) sub' (by decide)
  · exact good_sound (a := 1123) (b := 30748) sub' (by decide)
  · exact good_sound (a := 1095) (b := 30744) sub' (by decide)
  · exact good_sound (a := 1067) (b := 30736) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1123) (b := 31644) sub' (by decide)
  · exact good_sound (a := 1123) (b := 31516) sub' (by decide)
  · exact good_sound (a := 1123) (b := 31260) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 1067) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1067) (b := 30736) sub' (by decide)
  · exact good_sound (a := 1067) (b := 30736) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 42 (extend g_s2 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 46 (extend g_s2 10 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1413) (b := 30842) sub' (by decide)
  · exact sound deg 5 25 _ sub' cert_5
  · exact good_sound (a := 1028) (b := 31739) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 29 _ sub' cert_6
  · exact good_sound (a := 1445) (b := 30810) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1412) (b := 30843) sub' (by decide)
  · exact good_sound (a := 1284) (b := 30971) sub' (by decide)
  · exact good_sound (a := 1540) (b := 30971) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 42 _ sub' cert_8
  · exact sound deg 4 46 _ sub' cert_9
  · exact good_sound (a := 17829) (b := 14426) sub' (by decide)

private def g_s5 : Graph := extend g_0 1 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 51 (extend g_s5 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 54 (extend g_s5 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 68 (extend g_s5 0 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 69 (extend g_s5 0 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 76 (extend g_s5 0 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1069) (b := 31698) sub' (by decide)
  · exact good_sound (a := 1065) (b := 31698) sub' (by decide)
  · exact sound deg 4 51 _ sub' cert_10
  · exact good_sound (a := 1065) (b := 31698) sub' (by decide)
  · exact sound deg 5 54 _ sub' cert_11
  · exact absurd (by decide) hn
  · exact good_sound (a := 1325) (b := 30930) sub' (by decide)
  · exact good_sound (a := 1581) (b := 30930) sub' (by decide)
  · exact good_sound (a := 1065) (b := 31698) sub' (by decide)
  · exact sound deg 2 68 _ sub' cert_12
  · exact sound deg 5 69 _ sub' cert_13
  · exact sound deg 6 76 _ sub' cert_14
  · exact good_sound (a := 17449) (b := 15314) sub' (by decide)

private def g_s6 : Graph := extend g_0 1 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 89 (extend g_s6 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 93 (extend g_s6 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 108 (extend g_s6 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 114 (extend g_s6 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 5 115 (extend g_s6 7 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 125 (extend g_s6 7 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1193) (b := 31570) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1197) (b := 31570) sub' (by decide)
  · exact good_sound (a := 1193) (b := 31570) sub' (by decide)
  · exact sound deg 4 89 _ sub' cert_15
  · exact good_sound (a := 1193) (b := 31570) sub' (by decide)
  · exact sound deg 5 93 _ sub' cert_16
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 108 _ sub' cert_17
  · exact good_sound (a := 1193) (b := 31570) sub' (by decide)
  · exact sound deg 2 114 _ sub' cert_18
  · exact sound deg 5 115 _ sub' cert_19
  · exact sound deg 6 125 _ sub' cert_20
  · exact good_sound (a := 17577) (b := 15186) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 140 (extend g_0 1 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1453) (b := 30802) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1453) (b := 30802) sub' (by decide)
  · exact node_5 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 1453) (b := 31314) sub' (by decide)
  · exact sound deg 2 140 _ sub' cert_21
  · exact good_sound (a := 1453) (b := 30802) sub' (by decide)
  · exact good_sound (a := 1453) (b := 30802) sub' (by decide)
  · exact good_sound (a := 1453) (b := 30802) sub' (by decide)
  · exact good_sound (a := 1453) (b := 30802) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30071

theorem PEqualNP.Outside.L_lib_30071 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 13], [6, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30071.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

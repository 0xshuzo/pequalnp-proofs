import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29832

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 4], [4, 9], [5, 6], [0, 7], [2, 5], [6, 11], [3, 12], [0, 8], [0, 1], [4, 10], [2, 4], [3, 6], [0, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 4 ∧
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
  a.testBit 3 && b.testBit 4 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 164, 0, 164, 0, 165, 101, 164, 164, 164, 0, 166, 102]), (9, [2, 167, 41, 167, 0, 168, 80, 167, 167, 0, 0, 169, 81]), (2, [3, 170, 0, 170, 171, 0, 0, 170, 170, 170, 172, 173, 22]), (1, [4, 0, 10, 174, 0, 175, 176, 174, 174, 0, 16, 177, 178]), (11, [179, 5, 180, 0, 180, 180, 0, 8, 9, 181, 182, 0, 183]), (8, [0, 0, 184, 185, 6, 186, 187, 185, 0, 188, 189, 190, 191]), (12, [0, 7, 192, 0, 192, 192, 192, 193, 194, 195, 196, 192, 0]), (0, [0, 0, 197, 198, 0, 199, 200, 201, 202, 203, 204, 205, 206]), (8, [0, 0, 207, 185, 207, 207, 208, 207, 0, 209, 210, 207, 211]), (8, [0, 0, 212, 185, 212, 212, 208, 207, 0, 213, 214, 212, 211]), (11, [215, 11, 216, 0, 217, 217, 0, 14, 15, 218, 219, 0, 220]), (8, [0, 0, 184, 185, 12, 186, 187, 185, 0, 221, 189, 190, 191]), (12, [0, 13, 222, 0, 223, 223, 223, 224, 225, 226, 227, 223, 0]), (0, [0, 0, 197, 198, 0, 199, 200, 201, 202, 203, 204, 205, 206]), (8, [0, 0, 228, 185, 229, 229, 208, 229, 0, 230, 231, 229, 211]), (8, [0, 0, 232, 185, 233, 233, 208, 229, 0, 234, 235, 233, 211]), (11, [179, 17, 216, 0, 216, 216, 0, 20, 21, 236, 237, 0, 183]), (8, [0, 0, 184, 185, 18, 186, 187, 185, 0, 221, 189, 190, 191]), (12, [0, 19, 222, 0, 222, 222, 222, 238, 239, 240, 241, 222, 0]), (0, [0, 0, 197, 198, 0, 199, 200, 201, 202, 242, 204, 205, 206]), (8, [0, 0, 228, 185, 228, 228, 208, 228, 0, 243, 244, 228, 211]), (8, [0, 0, 232, 185, 232, 232, 208, 228, 0, 245, 246, 232, 211]), (6, [247, 23, 248, 0, 248, 248, 0, 25, 33, 40, 249, 248, 0]), (0, [0, 0, 250, 251, 0, 252, 24, 253, 254, 255, 256, 257, 258]), (11, [179, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 183]), (3, [0, 264, 265, 0, 26, 266, 267, 0, 268, 269, 270, 271, 272]), (8, [0, 0, 273, 185, 273, 273, 273, 273, 0, 27, 274, 273, 28]), (1, [275, 0, 276, 275, 0, 277, 278, 174, 174, 0, 279, 280, 281]), (11, [191, 191, 216, 0, 216, 216, 0, 29, 32, 191, 237, 0, 183]), (0, [0, 0, 282, 283, 0, 284, 260, 30, 31, 285, 286, 287, 288]), (12, [0, 201, 289, 0, 289, 289, 289, 238, 290, 291, 292, 289, 0]), (12, [0, 202, 293, 0, 293, 293, 293, 238, 238, 294, 295, 293, 0])]
private def br_1 : List (Nat × List Nat) := [(7, [0, 296, 297, 298, 297, 297, 297, 0, 0, 299, 300, 297, 301]), (7, [0, 302, 303, 298, 34, 304, 305, 0, 0, 306, 307, 308, 309]), (0, [0, 0, 310, 311, 0, 312, 35, 313, 36, 314, 315, 316, 317]), (11, [179, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 183]), (11, [179, 318, 319, 0, 319, 319, 0, 320, 37, 321, 322, 0, 183]), (12, [0, 202, 293, 0, 293, 293, 293, 323, 38, 294, 295, 293, 0]), (8, [0, 0, 239, 185, 239, 239, 239, 238, 0, 39, 324, 239, 239]), (1, [325, 0, 326, 325, 0, 327, 328, 329, 174, 0, 330, 331, 332]), (1, [333, 0, 334, 333, 0, 335, 278, 336, 337, 0, 338, 339, 340]), (2, [42, 341, 0, 341, 342, 0, 0, 341, 341, 341, 170, 343, 61]), (1, [43, 0, 49, 174, 0, 175, 176, 174, 174, 0, 55, 177, 178]), (11, [344, 44, 180, 0, 180, 180, 0, 47, 48, 181, 182, 0, 345]), (8, [0, 0, 184, 185, 45, 186, 187, 185, 0, 346, 189, 190, 191]), (12, [0, 46, 192, 0, 192, 192, 192, 193, 194, 195, 196, 192, 0]), (0, [0, 0, 197, 198, 0, 199, 200, 201, 202, 347, 204, 205, 206]), (8, [0, 0, 207, 185, 207, 207, 208, 207, 0, 209, 210, 207, 211]), (8, [0, 0, 212, 185, 212, 212, 208, 207, 0, 213, 214, 212, 211]), (11, [215, 50, 348, 0, 217, 217, 0, 53, 54, 218, 219, 0, 220]), (8, [0, 0, 184, 185, 51, 186, 187, 185, 0, 349, 350, 190, 191]), (12, [0, 52, 351, 0, 223, 223, 223, 224, 225, 226, 227, 223, 0]), (0, [0, 0, 197, 198, 0, 199, 200, 201, 202, 347, 204, 205, 206]), (8, [0, 0, 352, 185, 229, 229, 208, 229, 0, 230, 231, 229, 211]), (8, [0, 0, 353, 185, 233, 233, 208, 229, 0, 234, 235, 233, 211]), (11, [344, 56, 354, 0, 354, 354, 0, 59, 60, 236, 355, 0, 345]), (8, [0, 0, 184, 185, 57, 186, 187, 185, 0, 356, 350, 190, 191]), (12, [0, 58, 357, 0, 357, 357, 357, 358, 359, 240, 360, 357, 0]), (0, [0, 0, 197, 198, 0, 199, 200, 201, 202, 361, 204, 205, 206]), (8, [0, 0, 362, 185, 362, 362, 208, 362, 0, 243, 363, 362, 211]), (8, [0, 0, 364, 185, 364, 364, 208, 362, 0, 245, 365, 364, 211]), (6, [366, 62, 367, 0, 367, 367, 0, 64, 72, 79, 368, 367, 0]), (0, [0, 0, 250, 251, 0, 252, 63, 253, 254, 369, 256, 257, 258]), (11, [344, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 345])]
private def br_2 : List (Nat × List Nat) := [(3, [0, 370, 265, 0, 65, 266, 267, 0, 371, 372, 270, 271, 272]), (8, [0, 0, 373, 185, 373, 373, 373, 373, 0, 66, 374, 373, 67]), (1, [275, 0, 276, 275, 0, 277, 278, 174, 174, 0, 279, 280, 281]), (11, [191, 191, 348, 0, 348, 348, 0, 68, 71, 191, 375, 0, 345]), (0, [0, 0, 282, 283, 0, 284, 260, 69, 70, 376, 286, 287, 288]), (12, [0, 201, 289, 0, 289, 289, 289, 377, 290, 291, 292, 289, 0]), (12, [0, 202, 293, 0, 293, 293, 293, 377, 377, 294, 295, 293, 0]), (7, [0, 378, 379, 298, 379, 379, 379, 0, 0, 380, 381, 379, 301]), (7, [0, 382, 303, 298, 73, 304, 305, 0, 0, 383, 307, 308, 309]), (0, [0, 0, 310, 311, 0, 312, 74, 313, 75, 384, 315, 316, 317]), (11, [344, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 345]), (11, [344, 318, 319, 0, 319, 319, 0, 320, 76, 321, 322, 0, 345]), (12, [0, 202, 293, 0, 293, 293, 293, 323, 77, 294, 295, 293, 0]), (8, [0, 0, 385, 185, 385, 385, 385, 377, 0, 78, 386, 385, 385]), (1, [325, 0, 326, 325, 0, 327, 328, 329, 174, 0, 330, 331, 332]), (1, [333, 0, 334, 333, 0, 335, 278, 336, 337, 0, 338, 339, 340]), (2, [387, 170, 0, 170, 388, 0, 0, 170, 170, 170, 389, 173, 390]), (2, [391, 170, 0, 170, 342, 0, 0, 170, 170, 170, 392, 173, 82]), (6, [393, 83, 367, 0, 367, 367, 0, 85, 93, 100, 394, 367, 0]), (0, [0, 0, 250, 251, 0, 252, 84, 253, 254, 369, 256, 257, 258]), (11, [395, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 183]), (3, [0, 396, 265, 0, 86, 266, 267, 0, 397, 398, 270, 271, 272]), (8, [0, 0, 373, 185, 373, 373, 373, 373, 0, 87, 399, 373, 88]), (1, [275, 0, 276, 275, 0, 277, 278, 174, 174, 0, 279, 280, 281]), (11, [191, 191, 348, 0, 348, 348, 0, 89, 92, 191, 400, 0, 183]), (0, [0, 0, 282, 283, 0, 284, 260, 90, 91, 376, 286, 287, 288]), (12, [0, 201, 289, 0, 289, 289, 289, 377, 290, 291, 292, 289, 0]), (12, [0, 202, 293, 0, 293, 293, 293, 377, 377, 294, 295, 293, 0]), (7, [0, 401, 379, 298, 379, 379, 379, 0, 0, 402, 403, 379, 301]), (7, [0, 404, 303, 298, 94, 304, 305, 0, 0, 405, 307, 308, 309]), (0, [0, 0, 310, 311, 0, 312, 95, 313, 96, 384, 315, 316, 317]), (11, [395, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 183])]
private def br_3 : List (Nat × List Nat) := [(11, [395, 318, 319, 0, 319, 319, 0, 320, 97, 321, 322, 0, 183]), (12, [0, 202, 293, 0, 293, 293, 293, 323, 98, 294, 295, 293, 0]), (8, [0, 0, 385, 185, 385, 385, 385, 377, 0, 99, 406, 385, 385]), (1, [325, 0, 407, 325, 0, 327, 328, 329, 174, 0, 330, 331, 332]), (1, [333, 0, 334, 333, 0, 335, 278, 336, 337, 0, 338, 339, 340]), (2, [408, 170, 0, 170, 409, 0, 0, 170, 170, 170, 170, 173, 410]), (9, [103, 167, 123, 167, 0, 168, 143, 167, 167, 0, 0, 169, 144]), (2, [411, 170, 0, 170, 171, 0, 0, 170, 170, 170, 172, 173, 104]), (6, [412, 105, 248, 0, 248, 248, 0, 107, 115, 122, 249, 248, 0]), (0, [0, 0, 250, 251, 0, 252, 106, 253, 254, 255, 413, 257, 258]), (11, [414, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 183]), (3, [0, 415, 265, 0, 108, 266, 267, 0, 416, 417, 418, 271, 272]), (8, [0, 0, 273, 185, 273, 273, 273, 273, 0, 109, 274, 273, 110]), (1, [275, 0, 276, 275, 0, 277, 278, 174, 174, 0, 419, 280, 281]), (11, [191, 191, 216, 0, 216, 216, 0, 111, 114, 191, 237, 0, 183]), (0, [0, 0, 282, 283, 0, 284, 260, 112, 113, 285, 420, 287, 288]), (12, [0, 201, 289, 0, 289, 289, 289, 238, 290, 291, 292, 289, 0]), (12, [0, 202, 293, 0, 293, 293, 293, 238, 238, 294, 295, 293, 0]), (7, [0, 421, 297, 298, 297, 297, 297, 0, 0, 422, 300, 297, 301]), (7, [0, 423, 303, 298, 116, 304, 305, 0, 0, 424, 425, 308, 309]), (0, [0, 0, 310, 311, 0, 312, 117, 313, 118, 314, 426, 316, 317]), (11, [414, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 183]), (11, [414, 318, 319, 0, 319, 319, 0, 320, 119, 321, 322, 0, 183]), (12, [0, 202, 293, 0, 293, 293, 293, 323, 120, 294, 295, 293, 0]), (8, [0, 0, 239, 185, 239, 239, 239, 238, 0, 121, 324, 239, 239]), (1, [325, 0, 407, 325, 0, 327, 328, 329, 174, 0, 427, 331, 332]), (1, [333, 0, 334, 333, 0, 335, 278, 336, 337, 0, 428, 339, 340]), (2, [411, 341, 0, 341, 429, 0, 0, 341, 341, 341, 170, 343, 124]), (6, [366, 125, 430, 0, 431, 431, 0, 127, 135, 142, 368, 431, 0]), (0, [0, 0, 250, 251, 0, 252, 126, 253, 254, 432, 413, 257, 258]), (11, [344, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 345]), (3, [0, 370, 265, 0, 128, 266, 267, 0, 371, 372, 418, 271, 272])]
private def br_4 : List (Nat × List Nat) := [(8, [0, 0, 433, 185, 434, 434, 434, 434, 0, 129, 374, 434, 130]), (1, [275, 0, 276, 275, 0, 277, 278, 174, 174, 0, 419, 280, 281]), (11, [191, 435, 436, 0, 437, 437, 0, 131, 134, 438, 375, 0, 345]), (0, [0, 0, 282, 283, 0, 284, 260, 132, 133, 439, 420, 287, 288]), (12, [0, 201, 289, 0, 289, 289, 289, 440, 290, 291, 292, 289, 0]), (12, [0, 202, 293, 0, 293, 293, 293, 440, 440, 294, 295, 293, 0]), (7, [0, 378, 441, 298, 442, 442, 442, 0, 0, 380, 381, 442, 301]), (7, [0, 382, 303, 298, 136, 304, 305, 0, 0, 383, 425, 308, 309]), (0, [0, 0, 310, 311, 0, 312, 137, 313, 138, 443, 426, 316, 317]), (11, [344, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 345]), (11, [344, 318, 319, 0, 319, 319, 0, 320, 139, 321, 322, 0, 345]), (12, [0, 202, 293, 0, 293, 293, 293, 323, 140, 294, 295, 293, 0]), (8, [0, 0, 444, 185, 445, 445, 446, 447, 0, 141, 448, 445, 449]), (1, [325, 0, 407, 325, 0, 327, 328, 329, 174, 0, 427, 331, 332]), (1, [333, 0, 334, 333, 0, 335, 278, 336, 337, 0, 428, 339, 340]), (2, [387, 170, 0, 170, 388, 0, 0, 170, 170, 170, 389, 173, 390]), (2, [391, 170, 0, 170, 450, 0, 0, 170, 170, 170, 392, 173, 145]), (6, [393, 146, 451, 0, 451, 451, 0, 148, 156, 163, 394, 451, 0]), (0, [0, 0, 250, 251, 0, 252, 147, 253, 254, 452, 413, 257, 258]), (11, [395, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 183]), (3, [0, 396, 265, 0, 149, 266, 267, 0, 397, 398, 418, 271, 272]), (8, [0, 0, 453, 185, 453, 453, 453, 453, 0, 150, 399, 453, 151]), (1, [275, 0, 276, 275, 0, 277, 278, 174, 174, 0, 419, 280, 281]), (11, [191, 435, 454, 0, 454, 454, 0, 152, 155, 438, 400, 0, 183]), (0, [0, 0, 282, 283, 0, 284, 260, 153, 154, 455, 420, 287, 288]), (12, [0, 201, 289, 0, 289, 289, 289, 456, 290, 291, 292, 289, 0]), (12, [0, 202, 293, 0, 293, 293, 293, 456, 456, 294, 295, 293, 0]), (7, [0, 401, 457, 298, 457, 457, 457, 0, 0, 402, 403, 457, 301]), (7, [0, 404, 303, 298, 157, 304, 305, 0, 0, 405, 425, 308, 309]), (0, [0, 0, 310, 311, 0, 312, 158, 313, 159, 458, 426, 316, 317]), (11, [395, 200, 259, 0, 259, 259, 0, 260, 261, 262, 263, 0, 183]), (11, [395, 318, 319, 0, 319, 319, 0, 320, 160, 321, 322, 0, 183])]
private def br_5 : List (Nat × List Nat) := [(12, [0, 202, 293, 0, 293, 293, 293, 323, 161, 294, 295, 293, 0]), (8, [0, 0, 459, 185, 459, 459, 459, 453, 0, 162, 406, 459, 460]), (1, [325, 0, 407, 325, 0, 327, 328, 329, 174, 0, 427, 331, 332]), (1, [333, 0, 334, 333, 0, 335, 278, 336, 337, 0, 428, 339, 340])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(1930, 6261), (4010, 4181), (3978, 4213), (906, 6261), (2986, 4181), (2954, 4213), (1934, 6257), (523, 20), (523, 1044), (3982, 4209), (394, 6261), (490, 21), (458, 21), (2442, 4213), (4490, 21), (1998, 2097), (11, 2100), (11, 3636), (11, 3124), (1998, 6193), (460, 3635), (392, 7799), (488, 1559), (456, 3639), (1996, 2099), (1484, 2611), (2440, 5751), (4488, 3639), (11, 6260), (11, 6644), (11, 6516), (11, 7796)]
private def lf_1 : List (Nat × Nat) := [(11, 7284), (13, 7794), (9, 7798), (2089, 5718), (73, 3638), (137, 7798), (265, 7798), (521, 6262), (1033, 6774), (2057, 5750), (4105, 3638), (11, 2484), (456, 1559), (11, 4020), (11, 3508), (4488, 1559), (11, 2356), (11, 3892), (11, 3380), (462, 2097), (523, 2100), (15, 2096), (15, 3632), (15, 3120), (462, 6193), (1996, 2098), (523, 6260), (15, 6256), (15, 6640), (15, 6512), (15, 7792), (15, 7280)]
private def lf_2 : List (Nat × Nat) := [(523, 2484), (15, 2480), (15, 4016), (15, 3504), (523, 2356), (15, 2352), (15, 3888), (15, 3376), (1035, 2612), (523, 3124), (523, 6644), (523, 6516), (1035, 6772), (523, 7284), (521, 7286), (1035, 2996), (523, 3508), (1035, 2868), (523, 3380), (6030, 2161), (523, 2164), (523, 3188), (4109, 3698), (9, 3702), (2089, 1622), (137, 3702), (265, 3702), (521, 2166), (1033, 2678), (2057, 1654), (4105, 3702), (73, 2100)]
private def lf_3 : List (Nat × Nat) := [(73, 4022), (73, 3894), (73, 3636), (73, 3124), (5646, 2545), (4108, 4083), (104, 5655), (72, 5655), (5902, 2289), (5644, 2547), (5132, 3059), (2056, 6135), (4104, 4087), (523, 2548), (523, 3572), (11, 4084), (4111, 4080), (2091, 2004), (458, 4117), (1035, 3060), (2059, 2036), (4107, 4084), (77, 4018), (9, 4086), (2089, 2006), (521, 2550), (1033, 3062), (2057, 2038), (4105, 4086), (137, 6260), (137, 8054), (137, 7796)]
private def lf_4 : List (Nat × Nat) := [(137, 7284), (265, 6260), (265, 7796), (265, 7284), (1742, 6449), (523, 2292), (136, 8055), (1740, 6451), (523, 3316), (4232, 3895), (5774, 2417), (4236, 3955), (232, 5655), (200, 5655), (5772, 2419), (5260, 2931), (2184, 6007), (4232, 3959), (4109, 3954), (9, 3958), (2089, 1878), (137, 3958), (521, 2422), (1033, 2934), (2057, 1910), (4105, 3958), (265, 3638), (265, 2100), (265, 2228), (265, 3636), (265, 3124), (265, 6388)]
private def lf_5 : List (Nat × Nat) := [(523, 7540), (11, 8052), (79, 3888), (107, 5908), (75, 7988), (139, 8052), (1035, 7028), (2059, 6004), (4107, 3956), (11, 3700), (4111, 3696), (2091, 1620), (139, 3700), (267, 3700), (1035, 2676), (2059, 1652), (4107, 3700), (910, 6257), (1547, 20), (2958, 4209), (974, 2097), (974, 6193), (972, 2099), (525, 6258), (1547, 2100), (972, 2098), (1484, 2610), (1547, 6260), (1547, 2484), (1547, 2356), (1035, 2100), (527, 3120)]
private def lf_6 : List (Nat × Nat) := [(972, 3123), (1035, 6260), (1035, 6644), (1035, 6516), (527, 7280), (525, 7282), (1035, 2484), (527, 3504), (1035, 2356), (527, 3376), (5006, 2161), (1547, 2164), (4623, 3184), (1545, 2166), (4622, 2545), (4878, 2289), (4620, 2547), (1547, 2548), (4623, 3568), (591, 3120), (1545, 2550), (1547, 6644), (718, 6449), (1547, 2292), (716, 6451), (4623, 3312), (4750, 2417), (4748, 2419), (1545, 2422), (1547, 6516), (591, 3376), (970, 21)]
private def lf_7 : List (Nat × Nat) := [(587, 20), (587, 1044), (970, 4117), (5002, 21), (4619, 1044), (5002, 2165), (4619, 3188), (5002, 2101), (4618, 2549), (4874, 2293), (4616, 2551), (4619, 3572), (4619, 3124), (4746, 2357), (4744, 2359), (4619, 3316), (4746, 2421), (4744, 2423), (4619, 3444), (79, 7984), (1994, 21), (1611, 20), (1994, 4117), (6026, 21), (6026, 2165), (5129, 2678), (6026, 2101), (5642, 2549), (5898, 2293), (5640, 2551), (5128, 3063), (5131, 3060)]
private def lf_8 : List (Nat × Nat) := [(5129, 3062), (5770, 2357), (5768, 2359), (5770, 2421), (5768, 2423), (5256, 2935), (5129, 2934), (5131, 2932), (5131, 2676), (5643, 20), (5643, 2164), (4623, 2160), (4621, 2162), (5643, 2548), (4623, 2544), (4488, 3638), (5643, 2100), (591, 2096), (4488, 3636), (589, 2482), (591, 6576), (5643, 2292), (4623, 2288), (4621, 2418), (5643, 2420), (591, 2352), (4623, 2416), (591, 2480), (591, 7472), (591, 6448), (4619, 20), (4619, 2164)]
private def lf_9 : List (Nat × Nat) := [(4617, 2166), (4619, 2548), (4619, 2100), (4617, 2550), (1615, 6576), (4619, 2292), (4617, 2422), (4619, 2420), (1615, 6448)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 164 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 164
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

private def g_s1 : Graph := extend g_0 10 0

private def g_s2 : Graph := extend g_s1 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 2 0) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 23 (extend g_s3 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 25 (extend g_s3 6 7) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 34 (extend g_s4 7 4) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5774) (b := 2417) sub' (by decide)
  · exact good_sound (a := 4236) (b := 3955) sub' (by decide)
  · exact good_sound (a := 136) (b := 8055) sub' (by decide)
  · exact sound deg 6 34 _ sub' cert_3
  · exact good_sound (a := 232) (b := 5655) sub' (by decide)
  · exact good_sound (a := 200) (b := 5655) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5772) (b := 2419) sub' (by decide)
  · exact good_sound (a := 5260) (b := 2931) sub' (by decide)
  · exact good_sound (a := 2184) (b := 6007) sub' (by decide)
  · exact good_sound (a := 4232) (b := 3959) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 40 (extend g_s3 6 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6030) (b := 2161) sub' (by decide)
  · exact sound deg 3 23 _ sub' cert_1
  · exact good_sound (a := 523) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 523) (b := 2164) sub' (by decide)
  · exact good_sound (a := 523) (b := 2164) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 25 _ sub' cert_2
  · exact node_4 deg sub'
  · exact sound deg 2 40 _ sub' cert_4
  · exact good_sound (a := 523) (b := 3188) sub' (by decide)
  · exact good_sound (a := 523) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 523) (b := 20) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 523) (b := 1044) sub' (by decide)
  · exact good_sound (a := 3982) (b := 4209) sub' (by decide)
  · exact node_3 deg sub'

private def g_s5 : Graph := extend g_s1 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 42 (extend g_s5 2 0) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 62 (extend g_s6 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 64 (extend g_s6 6 7) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 73 (extend g_s7 7 4) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4750) (b := 2417) sub' (by decide)
  · exact good_sound (a := 4236) (b := 3955) sub' (by decide)
  · exact good_sound (a := 136) (b := 8055) sub' (by decide)
  · exact sound deg 6 73 _ sub' cert_8
  · exact good_sound (a := 232) (b := 5655) sub' (by decide)
  · exact good_sound (a := 200) (b := 5655) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4748) (b := 2419) sub' (by decide)
  · exact good_sound (a := 5260) (b := 2931) sub' (by decide)
  · exact good_sound (a := 2184) (b := 6007) sub' (by decide)
  · exact good_sound (a := 4232) (b := 3959) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 79 (extend g_s6 6 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5006) (b := 2161) sub' (by decide)
  · exact sound deg 3 62 _ sub' cert_6
  · exact good_sound (a := 1547) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1547) (b := 2164) sub' (by decide)
  · exact good_sound (a := 1547) (b := 2164) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 64 _ sub' cert_7
  · exact node_7 deg sub'
  · exact sound deg 2 79 _ sub' cert_9
  · exact good_sound (a := 4623) (b := 3184) sub' (by decide)
  · exact good_sound (a := 1547) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 42 _ sub' cert_5
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1547) (b := 20) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 2958) (b := 4209) sub' (by decide)
  · exact node_6 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 80 (extend g_s1 9 6) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s1 9 12

private def g_s9 : Graph := extend g_s8 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 83 (extend g_s9 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 85 (extend g_s9 6 7) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 94 (extend g_s10 7 4) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4746) (b := 2421) sub' (by decide)
  · exact good_sound (a := 4236) (b := 3955) sub' (by decide)
  · exact good_sound (a := 136) (b := 8055) sub' (by decide)
  · exact sound deg 6 94 _ sub' cert_13
  · exact good_sound (a := 232) (b := 5655) sub' (by decide)
  · exact good_sound (a := 200) (b := 5655) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4744) (b := 2423) sub' (by decide)
  · exact good_sound (a := 5260) (b := 2931) sub' (by decide)
  · exact good_sound (a := 2184) (b := 6007) sub' (by decide)
  · exact good_sound (a := 4232) (b := 3959) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 100 (extend g_s9 6 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5002) (b := 2165) sub' (by decide)
  · exact sound deg 3 83 _ sub' cert_11
  · exact good_sound (a := 1547) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1547) (b := 2164) sub' (by decide)
  · exact good_sound (a := 1547) (b := 2164) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 85 _ sub' cert_12
  · exact node_10 deg sub'
  · exact sound deg 2 100 _ sub' cert_14
  · exact good_sound (a := 4619) (b := 3188) sub' (by decide)
  · exact good_sound (a := 1547) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5002) (b := 21) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1547) (b := 20) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 4619) (b := 1044) sub' (by decide)
  · exact good_sound (a := 3982) (b := 4209) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 906) (b := 6261) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 906) (b := 6261) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2986) (b := 4181) sub' (by decide)
  · exact sound deg 2 80 _ sub' cert_10
  · exact good_sound (a := 906) (b := 6261) sub' (by decide)
  · exact good_sound (a := 906) (b := 6261) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2954) (b := 4213) sub' (by decide)
  · exact node_8 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 101 (extend g_0 10 6) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_0 10 12

private def g_s12 : Graph := extend g_s11 9 0

private def g_s13 : Graph := extend g_s12 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 105 (extend g_s13 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 107 (extend g_s13 6 7) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 116 (extend g_s14 7 4) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5770) (b := 2421) sub' (by decide)
  · exact good_sound (a := 4236) (b := 3955) sub' (by decide)
  · exact good_sound (a := 136) (b := 8055) sub' (by decide)
  · exact sound deg 6 116 _ sub' cert_18
  · exact good_sound (a := 232) (b := 5655) sub' (by decide)
  · exact good_sound (a := 200) (b := 5655) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5768) (b := 2423) sub' (by decide)
  · exact good_sound (a := 5256) (b := 2935) sub' (by decide)
  · exact good_sound (a := 2184) (b := 6007) sub' (by decide)
  · exact good_sound (a := 4232) (b := 3959) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 122 (extend g_s13 6 9) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6026) (b := 2165) sub' (by decide)
  · exact sound deg 3 105 _ sub' cert_16
  · exact good_sound (a := 523) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 523) (b := 2164) sub' (by decide)
  · exact good_sound (a := 523) (b := 2164) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 107 _ sub' cert_17
  · exact node_14 deg sub'
  · exact sound deg 2 122 _ sub' cert_19
  · exact good_sound (a := 523) (b := 3188) sub' (by decide)
  · exact good_sound (a := 523) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6026) (b := 21) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 523) (b := 20) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 523) (b := 1044) sub' (by decide)
  · exact good_sound (a := 3982) (b := 4209) sub' (by decide)
  · exact node_13 deg sub'

private def g_s15 : Graph := extend g_s11 9 2

private def g_s16 : Graph := extend g_s15 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 125 (extend g_s16 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 127 (extend g_s16 6 7) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s16 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 6 136 (extend g_s17 7 4) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4750) (b := 2417) sub' (by decide)
  · exact good_sound (a := 4236) (b := 3955) sub' (by decide)
  · exact good_sound (a := 136) (b := 8055) sub' (by decide)
  · exact sound deg 6 136 _ sub' cert_22
  · exact good_sound (a := 232) (b := 5655) sub' (by decide)
  · exact good_sound (a := 200) (b := 5655) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4748) (b := 2419) sub' (by decide)
  · exact good_sound (a := 5256) (b := 2935) sub' (by decide)
  · exact good_sound (a := 2184) (b := 6007) sub' (by decide)
  · exact good_sound (a := 4232) (b := 3959) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 142 (extend g_s16 6 9) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5006) (b := 2161) sub' (by decide)
  · exact sound deg 3 125 _ sub' cert_20
  · exact good_sound (a := 5643) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4623) (b := 2160) sub' (by decide)
  · exact good_sound (a := 4623) (b := 2160) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 127 _ sub' cert_21
  · exact node_17 deg sub'
  · exact sound deg 2 142 _ sub' cert_23
  · exact good_sound (a := 4623) (b := 3184) sub' (by decide)
  · exact good_sound (a := 4623) (b := 2160) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_15 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6026) (b := 21) sub' (by decide)
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact good_sound (a := 5643) (b := 20) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact good_sound (a := 910) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 2958) (b := 4209) sub' (by decide)
  · exact node_16 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 143 (extend g_s11 9 6) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s11 9 12

private def g_s19 : Graph := extend g_s18 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 146 (extend g_s19 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 148 (extend g_s19 6 7) = true := by
  decide +kernel

private def g_s20 : Graph := extend g_s19 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 6 157 (extend g_s20 7 4) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4746) (b := 2421) sub' (by decide)
  · exact good_sound (a := 4236) (b := 3955) sub' (by decide)
  · exact good_sound (a := 136) (b := 8055) sub' (by decide)
  · exact sound deg 6 157 _ sub' cert_27
  · exact good_sound (a := 232) (b := 5655) sub' (by decide)
  · exact good_sound (a := 200) (b := 5655) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4744) (b := 2423) sub' (by decide)
  · exact good_sound (a := 5256) (b := 2935) sub' (by decide)
  · exact good_sound (a := 2184) (b := 6007) sub' (by decide)
  · exact good_sound (a := 4232) (b := 3959) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 163 (extend g_s19 6 9) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5002) (b := 2165) sub' (by decide)
  · exact sound deg 3 146 _ sub' cert_25
  · exact good_sound (a := 4619) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4619) (b := 2164) sub' (by decide)
  · exact good_sound (a := 4619) (b := 2164) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 148 _ sub' cert_26
  · exact node_20 deg sub'
  · exact sound deg 2 163 _ sub' cert_28
  · exact good_sound (a := 4619) (b := 3188) sub' (by decide)
  · exact good_sound (a := 4619) (b := 2164) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_18 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5002) (b := 21) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 4619) (b := 20) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 1934) (b := 6257) sub' (by decide)
  · exact good_sound (a := 4619) (b := 1044) sub' (by decide)
  · exact good_sound (a := 3982) (b := 4209) sub' (by decide)
  · exact node_19 deg sub'

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_12 deg sub'
  · exact good_sound (a := 906) (b := 6261) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 906) (b := 6261) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2986) (b := 4181) sub' (by decide)
  · exact sound deg 2 143 _ sub' cert_24
  · exact good_sound (a := 906) (b := 6261) sub' (by decide)
  · exact good_sound (a := 906) (b := 6261) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2954) (b := 4213) sub' (by decide)
  · exact node_18 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 1930) (b := 6261) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1930) (b := 6261) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4010) (b := 4181) sub' (by decide)
  · exact sound deg 2 101 _ sub' cert_15
  · exact good_sound (a := 1930) (b := 6261) sub' (by decide)
  · exact good_sound (a := 1930) (b := 6261) sub' (by decide)
  · exact good_sound (a := 1930) (b := 6261) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3978) (b := 4213) sub' (by decide)
  · exact node_11 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29832

theorem PEqualNP.Outside.L_lib_29832 : let N : List (List ℕ) := [[1, 4], [4, 9], [5, 6], [0, 7], [2, 5], [6, 11], [3, 12], [0, 8], [0, 1], [4, 10], [2, 4], [3, 6], [0, 3]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29832.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

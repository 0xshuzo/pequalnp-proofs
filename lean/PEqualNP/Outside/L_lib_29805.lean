import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29805

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 5], [5, 6], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 12], [3, 4], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 6 ∧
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
  a.testBit 2 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [172, 1, 173, 169, 0, 0, 0, 174, 175, 170, 171, 173, 173, 176]), (8, [177, 0, 0, 178, 2, 179, 177, 177, 0, 180, 181, 39, 78, 182]), (6, [0, 0, 3, 183, 184, 185, 0, 186, 187, 188, 189, 190, 191, 192]), (12, [193, 194, 195, 0, 0, 196, 4, 197, 198, 199, 200, 195, 0, 201]), (11, [202, 203, 204, 0, 5, 205, 22, 206, 207, 208, 209, 0, 0, 210]), (7, [211, 0, 6, 212, 16, 213, 211, 0, 0, 214, 215, 216, 217, 218]), (0, [0, 0, 7, 219, 10, 220, 221, 0, 13, 222, 223, 224, 225, 226]), (3, [8, 227, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 235, 9]), (13, [0, 236, 237, 237, 238, 237, 0, 239, 240, 241, 242, 243, 244, 0]), (5, [245, 246, 247, 247, 248, 0, 0, 249, 250, 251, 252, 253, 254, 0]), (13, [0, 236, 237, 237, 11, 237, 0, 255, 256, 241, 242, 243, 244, 0]), (3, [238, 227, 228, 0, 0, 0, 238, 257, 258, 232, 233, 234, 235, 12]), (5, [245, 246, 247, 247, 248, 0, 0, 259, 260, 251, 252, 253, 254, 0]), (3, [14, 227, 228, 0, 0, 0, 261, 262, 263, 232, 233, 234, 235, 15]), (13, [0, 236, 237, 237, 238, 237, 0, 264, 240, 241, 242, 243, 244, 0]), (5, [265, 246, 247, 247, 248, 0, 0, 266, 250, 251, 252, 253, 254, 0]), (13, [0, 236, 237, 237, 17, 237, 0, 19, 267, 241, 242, 243, 244, 0]), (3, [238, 227, 228, 0, 0, 0, 238, 238, 268, 232, 233, 234, 235, 18]), (5, [265, 246, 247, 247, 248, 0, 0, 249, 269, 251, 252, 253, 254, 0]), (0, [0, 0, 20, 219, 270, 220, 221, 0, 271, 222, 223, 224, 225, 226]), (3, [239, 227, 228, 0, 0, 0, 229, 230, 268, 232, 233, 234, 235, 21]), (5, [272, 246, 247, 247, 248, 0, 0, 249, 269, 251, 252, 253, 254, 0]), (7, [211, 0, 23, 273, 33, 213, 211, 0, 0, 274, 275, 216, 217, 218]), (0, [0, 0, 24, 276, 27, 220, 221, 0, 30, 277, 278, 224, 225, 226]), (3, [25, 227, 228, 0, 0, 0, 279, 280, 281, 232, 233, 234, 235, 26]), (13, [0, 236, 237, 237, 282, 237, 0, 283, 284, 241, 242, 243, 244, 0]), (5, [285, 246, 247, 247, 286, 0, 0, 287, 288, 251, 252, 253, 254, 0]), (13, [0, 236, 237, 237, 28, 237, 0, 255, 256, 241, 242, 243, 244, 0]), (3, [282, 227, 228, 0, 0, 0, 282, 257, 258, 232, 233, 234, 235, 29]), (5, [285, 246, 247, 247, 286, 0, 0, 259, 260, 251, 252, 253, 254, 0]), (3, [31, 227, 228, 0, 0, 0, 289, 262, 290, 232, 233, 234, 235, 32]), (13, [0, 236, 237, 237, 282, 237, 0, 264, 284, 241, 242, 243, 244, 0])]
private def br_1 : List (Nat × List Nat) := [(5, [291, 246, 247, 247, 286, 0, 0, 266, 288, 251, 252, 253, 254, 0]), (13, [0, 236, 237, 237, 34, 237, 0, 36, 267, 241, 242, 243, 244, 0]), (3, [282, 227, 228, 0, 0, 0, 282, 282, 268, 232, 233, 234, 235, 35]), (5, [291, 246, 247, 247, 286, 0, 0, 287, 269, 251, 252, 253, 254, 0]), (0, [0, 0, 37, 276, 270, 220, 221, 0, 271, 277, 278, 224, 225, 226]), (3, [283, 227, 228, 0, 0, 0, 279, 280, 268, 232, 233, 234, 235, 38]), (5, [292, 246, 247, 247, 286, 0, 0, 287, 269, 251, 252, 253, 254, 0]), (2, [293, 294, 0, 0, 295, 296, 40, 297, 298, 299, 300, 0, 301, 302]), (6, [0, 0, 41, 183, 184, 185, 0, 303, 304, 188, 189, 190, 191, 192]), (7, [211, 0, 42, 273, 59, 213, 211, 0, 0, 274, 275, 60, 77, 218]), (12, [305, 43, 195, 0, 0, 306, 305, 305, 305, 57, 58, 305, 0, 307]), (0, [0, 0, 44, 308, 309, 220, 221, 0, 48, 310, 311, 52, 56, 226]), (10, [45, 312, 0, 0, 313, 46, 312, 314, 315, 312, 0, 316, 317, 47]), (13, [0, 318, 319, 319, 319, 319, 0, 320, 321, 322, 323, 324, 325, 0]), (3, [326, 327, 328, 0, 0, 0, 279, 329, 330, 331, 332, 333, 334, 335]), (5, [336, 337, 338, 338, 339, 0, 0, 340, 341, 342, 343, 344, 345, 0]), (10, [49, 346, 0, 0, 347, 50, 346, 348, 349, 346, 0, 350, 351, 51]), (13, [0, 318, 319, 319, 319, 319, 0, 352, 321, 322, 323, 324, 325, 0]), (3, [353, 327, 328, 0, 0, 0, 289, 354, 330, 331, 332, 333, 334, 355]), (5, [356, 337, 338, 338, 339, 0, 0, 357, 341, 342, 343, 344, 345, 0]), (10, [53, 346, 0, 0, 347, 54, 346, 358, 349, 346, 0, 350, 351, 55]), (13, [0, 318, 319, 319, 319, 319, 0, 359, 360, 322, 323, 324, 325, 0]), (3, [353, 327, 328, 0, 0, 0, 279, 361, 362, 331, 332, 333, 334, 355]), (5, [356, 337, 338, 338, 339, 0, 0, 363, 364, 342, 343, 344, 345, 0]), (11, [365, 366, 367, 0, 368, 369, 365, 365, 365, 370, 371, 0, 0, 372]), (1, [373, 0, 0, 374, 375, 376, 377, 373, 378, 0, 379, 380, 381, 382]), (9, [383, 384, 0, 385, 386, 387, 384, 383, 388, 0, 0, 389, 390, 391]), (12, [305, 392, 195, 0, 0, 306, 305, 305, 305, 393, 394, 305, 0, 307]), (12, [305, 61, 195, 0, 0, 306, 305, 305, 305, 75, 76, 305, 0, 307]), (0, [0, 0, 62, 308, 309, 220, 221, 0, 66, 310, 311, 70, 74, 226]), (10, [63, 312, 0, 0, 313, 64, 312, 314, 315, 312, 0, 316, 317, 65]), (13, [0, 318, 319, 319, 319, 319, 0, 395, 360, 322, 323, 324, 325, 0])]
private def br_2 : List (Nat × List Nat) := [(3, [326, 327, 328, 0, 0, 0, 279, 396, 362, 331, 332, 333, 334, 335]), (5, [336, 337, 338, 338, 339, 0, 0, 397, 364, 342, 343, 344, 345, 0]), (10, [67, 398, 0, 0, 399, 68, 398, 400, 401, 398, 0, 402, 403, 69]), (13, [0, 318, 319, 319, 319, 319, 0, 395, 360, 322, 323, 324, 325, 0]), (3, [404, 327, 328, 0, 0, 0, 289, 405, 362, 331, 332, 333, 334, 406]), (5, [407, 337, 338, 338, 339, 0, 0, 397, 364, 342, 343, 344, 345, 0]), (10, [71, 408, 0, 0, 409, 72, 408, 358, 410, 408, 0, 411, 412, 73]), (13, [0, 318, 319, 319, 319, 319, 0, 413, 360, 322, 323, 324, 325, 0]), (3, [414, 327, 328, 0, 0, 0, 279, 415, 362, 331, 332, 333, 334, 416]), (5, [417, 337, 338, 338, 339, 0, 0, 418, 364, 342, 343, 344, 345, 0]), (11, [365, 366, 367, 0, 368, 369, 365, 365, 365, 370, 371, 0, 0, 372]), (1, [373, 0, 0, 374, 419, 376, 420, 373, 421, 0, 379, 422, 423, 382]), (9, [383, 424, 0, 385, 425, 387, 424, 383, 426, 0, 0, 427, 428, 391]), (11, [365, 429, 367, 0, 430, 369, 365, 365, 365, 431, 432, 0, 0, 372]), (11, [202, 433, 367, 0, 434, 205, 79, 206, 207, 435, 436, 0, 0, 210]), (2, [293, 437, 0, 0, 438, 296, 80, 297, 298, 439, 440, 0, 124, 302]), (6, [0, 0, 81, 183, 184, 185, 0, 441, 442, 188, 189, 443, 191, 192]), (7, [211, 0, 82, 273, 101, 213, 211, 0, 0, 274, 275, 444, 102, 218]), (12, [445, 83, 195, 0, 0, 446, 445, 445, 445, 99, 100, 305, 0, 447]), (0, [0, 0, 84, 308, 309, 220, 221, 0, 88, 310, 311, 448, 92, 226]), (3, [85, 449, 450, 0, 0, 0, 279, 280, 281, 451, 452, 453, 86, 87]), (13, [0, 454, 455, 455, 282, 455, 0, 283, 284, 456, 457, 458, 282, 0]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 317, 462]), (5, [285, 463, 464, 464, 286, 0, 0, 287, 288, 465, 466, 467, 286, 0]), (3, [89, 449, 450, 0, 0, 0, 289, 468, 290, 451, 452, 453, 90, 91]), (13, [0, 454, 455, 455, 282, 455, 0, 469, 284, 456, 457, 458, 282, 0]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 351, 462]), (5, [291, 463, 464, 464, 286, 0, 0, 470, 288, 465, 466, 467, 286, 0]), (13, [0, 454, 455, 455, 93, 455, 0, 471, 472, 456, 457, 458, 96, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 473, 474, 451, 452, 453, 94, 95]), (10, [459, 459, 0, 0, 460, 460, 459, 459, 459, 459, 0, 461, 475, 460]), (5, [285, 463, 464, 464, 286, 0, 0, 476, 477, 465, 466, 467, 286, 0])]
private def br_3 : List (Nat × List Nat) := [(3, [282, 449, 450, 0, 0, 0, 282, 473, 474, 451, 452, 453, 97, 98]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 351, 462]), (5, [285, 463, 464, 464, 286, 0, 0, 476, 477, 465, 466, 467, 286, 0]), (1, [373, 0, 0, 374, 375, 376, 377, 373, 378, 0, 379, 478, 381, 382]), (9, [383, 384, 0, 385, 386, 387, 384, 383, 388, 0, 0, 479, 390, 391]), (12, [445, 392, 195, 0, 0, 446, 445, 445, 445, 393, 394, 305, 0, 447]), (12, [445, 103, 195, 0, 0, 446, 445, 445, 445, 122, 123, 305, 0, 447]), (0, [0, 0, 104, 308, 309, 220, 221, 0, 108, 310, 311, 448, 115, 226]), (3, [105, 449, 450, 0, 0, 0, 279, 280, 480, 451, 452, 453, 106, 107]), (13, [0, 454, 455, 455, 282, 455, 0, 283, 481, 456, 457, 458, 282, 0]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 317, 462]), (5, [285, 463, 464, 464, 286, 0, 0, 287, 482, 465, 466, 467, 286, 0]), (13, [0, 454, 455, 455, 109, 455, 0, 483, 481, 456, 457, 458, 112, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 484, 480, 451, 452, 453, 110, 111]), (10, [459, 459, 0, 0, 460, 460, 459, 459, 459, 459, 0, 461, 475, 460]), (5, [291, 463, 464, 464, 286, 0, 0, 485, 482, 465, 466, 467, 286, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 484, 480, 451, 452, 453, 113, 114]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 403, 462]), (5, [291, 463, 464, 464, 286, 0, 0, 485, 482, 465, 466, 467, 286, 0]), (13, [0, 454, 455, 455, 116, 455, 0, 486, 481, 456, 457, 458, 119, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 487, 480, 451, 452, 453, 117, 118]), (10, [459, 459, 0, 0, 460, 460, 459, 459, 459, 459, 0, 461, 475, 460]), (5, [285, 463, 464, 464, 286, 0, 0, 488, 482, 465, 466, 467, 286, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 487, 480, 451, 452, 453, 120, 121]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 489, 462]), (5, [285, 463, 464, 464, 286, 0, 0, 488, 482, 465, 466, 467, 286, 0]), (1, [373, 0, 0, 374, 419, 376, 420, 373, 490, 0, 379, 491, 423, 382]), (9, [383, 424, 0, 385, 425, 387, 424, 383, 492, 0, 0, 493, 428, 391]), (7, [211, 0, 125, 273, 145, 213, 211, 0, 0, 274, 275, 444, 146, 218]), (6, [0, 0, 126, 183, 184, 185, 0, 441, 442, 188, 189, 443, 191, 192]), (12, [445, 127, 494, 0, 0, 446, 445, 445, 445, 143, 144, 305, 0, 447]), (0, [0, 0, 128, 308, 309, 220, 221, 0, 132, 310, 311, 448, 136, 226])]
private def br_4 : List (Nat × List Nat) := [(3, [129, 449, 450, 0, 0, 0, 279, 280, 281, 451, 452, 453, 130, 131]), (13, [0, 454, 455, 455, 282, 455, 0, 283, 284, 456, 457, 458, 282, 0]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 317, 462]), (5, [285, 463, 464, 464, 286, 0, 0, 287, 288, 465, 466, 467, 286, 0]), (3, [133, 449, 450, 0, 0, 0, 289, 468, 290, 451, 452, 453, 134, 135]), (13, [0, 454, 455, 455, 282, 455, 0, 469, 284, 456, 457, 458, 282, 0]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 351, 462]), (5, [291, 463, 464, 464, 286, 0, 0, 470, 288, 465, 466, 467, 286, 0]), (13, [0, 454, 455, 455, 137, 455, 0, 471, 472, 456, 457, 458, 140, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 473, 474, 451, 452, 453, 138, 139]), (10, [459, 459, 0, 0, 460, 460, 459, 459, 459, 459, 0, 461, 475, 460]), (5, [285, 463, 464, 464, 286, 0, 0, 476, 477, 465, 466, 467, 286, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 473, 474, 451, 452, 453, 141, 142]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 351, 462]), (5, [285, 463, 464, 464, 286, 0, 0, 476, 477, 465, 466, 467, 286, 0]), (1, [373, 0, 0, 374, 375, 376, 377, 373, 378, 0, 379, 478, 381, 382]), (9, [383, 384, 0, 385, 386, 387, 384, 383, 388, 0, 0, 479, 390, 391]), (12, [445, 392, 494, 0, 0, 446, 445, 445, 445, 393, 394, 305, 0, 447]), (6, [0, 0, 147, 183, 184, 185, 0, 441, 442, 188, 189, 443, 191, 192]), (12, [445, 148, 494, 0, 0, 446, 445, 445, 445, 167, 168, 305, 0, 447]), (0, [0, 0, 149, 308, 309, 220, 221, 0, 153, 310, 311, 448, 160, 226]), (3, [150, 449, 450, 0, 0, 0, 279, 280, 480, 451, 452, 453, 151, 152]), (13, [0, 454, 455, 455, 282, 455, 0, 283, 481, 456, 457, 458, 282, 0]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 317, 462]), (5, [285, 463, 464, 464, 286, 0, 0, 287, 482, 465, 466, 467, 286, 0]), (13, [0, 454, 455, 455, 154, 455, 0, 483, 481, 456, 457, 458, 157, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 484, 480, 451, 452, 453, 155, 156]), (10, [459, 459, 0, 0, 460, 460, 459, 459, 459, 459, 0, 461, 475, 460]), (5, [291, 463, 464, 464, 286, 0, 0, 485, 482, 465, 466, 467, 286, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 484, 480, 451, 452, 453, 158, 159]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 403, 462]), (5, [291, 463, 464, 464, 286, 0, 0, 485, 482, 465, 466, 467, 286, 0])]
private def br_5 : List (Nat × List Nat) := [(13, [0, 454, 455, 455, 161, 455, 0, 486, 481, 456, 457, 458, 164, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 487, 480, 451, 452, 453, 162, 163]), (10, [459, 459, 0, 0, 460, 460, 459, 459, 459, 459, 0, 461, 475, 460]), (5, [285, 463, 464, 464, 286, 0, 0, 488, 482, 465, 466, 467, 286, 0]), (3, [282, 449, 450, 0, 0, 0, 282, 487, 480, 451, 452, 453, 165, 166]), (10, [459, 459, 0, 0, 460, 334, 459, 459, 459, 459, 0, 461, 489, 462]), (5, [285, 463, 464, 464, 286, 0, 0, 488, 482, 465, 466, 467, 286, 0]), (1, [373, 0, 0, 374, 419, 376, 420, 373, 490, 0, 379, 491, 423, 382]), (9, [383, 424, 0, 385, 425, 387, 424, 383, 492, 0, 0, 493, 428, 391]), (10, [495, 495, 0, 0, 496, 497, 495, 495, 495, 495, 0, 498, 499, 500]), (1, [501, 0, 0, 502, 419, 503, 501, 501, 501, 0, 504, 422, 423, 505]), (9, [506, 506, 0, 507, 425, 508, 506, 506, 506, 0, 0, 427, 428, 509])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(6549, 9834), (6164, 10219), (6548, 9835), (6420, 9963), (14741, 1642), (30, 449), (6166, 8681), (30, 8673), (6166, 10217), (6166, 9705), (30, 8641), (6166, 8296), (8239, 80), (30, 8288), (8239, 464), (8239, 336), (6166, 9832), (6166, 9320), (8239, 6224), (8239, 4176), (30, 8256), (6533, 9850), (6150, 8689), (6148, 10235), (14757, 1626), (6532, 9851), (6404, 9979), (6660, 8689), (7172, 8689), (14725, 1658), (2437, 9850), (2054, 8689)]
private def lf_1 : List (Nat × Nat) := [(2052, 10235), (10661, 1626), (2436, 9851), (2308, 9979), (2564, 8689), (3076, 8689), (10629, 1658), (30, 193), (2070, 8425), (30, 8417), (2070, 9961), (2070, 9449), (30, 6337), (30, 4289), (30, 8385), (2070, 8297), (30, 8289), (30, 65), (2070, 9833), (2070, 9321), (30, 6209), (30, 4161), (30, 8257), (14, 8689), (12, 8689), (10293, 1610), (10293, 1994), (10293, 1866), (524, 8689), (1036, 8689), (2060, 8689), (4108, 8689)]
private def lf_2 : List (Nat × Nat) := [(8238, 465), (8236, 465), (10292, 1995), (10420, 1611), (10548, 1739), (8748, 465), (9260, 465), (10284, 465), (12332, 465), (2101, 9802), (46, 465), (44, 465), (2100, 10187), (2228, 9803), (2356, 9931), (556, 465), (1068, 465), (2092, 465), (4140, 465), (8364, 81), (8492, 81), (140, 8305), (268, 8305), (172, 81), (300, 81), (10421, 1610), (140, 8561), (10421, 1866), (8364, 337), (2229, 9802), (172, 337), (8492, 209)]
private def lf_3 : List (Nat × Nat) := [(268, 8433), (300, 209), (8366, 81), (8366, 337), (2101, 10186), (6166, 8425), (6166, 9961), (6166, 9449), (6166, 8297), (6166, 9833), (6166, 9321), (14389, 1610), (14389, 1994), (14389, 1866), (14388, 1995), (14516, 1611), (14644, 1739), (6197, 9802), (6196, 10187), (6324, 9803), (6452, 9931), (14517, 1610), (14517, 1866), (6325, 9802), (6197, 10186), (389, 9850), (6, 14841), (22, 14825), (8613, 1626), (388, 9851), (260, 9979), (516, 14841)]
private def lf_4 : List (Nat × Nat) := [(1028, 14841), (4118, 10729), (8581, 1658), (8239, 6608), (8239, 6480), (30, 6593), (30, 14817), (30, 14785), (6150, 8313), (6150, 8305), (6150, 9849), (6150, 9337), (8253, 1602), (8237, 1618), (8253, 8130), (8253, 8002), (8253, 7746), (8253, 5698), (8238, 6609), (8252, 8131), (8380, 1603), (8508, 1731), (8748, 6609), (9260, 6609), (10300, 1987), (12348, 1987), (13, 9826), (14, 14833), (12, 16371), (140, 9827), (268, 9955), (524, 14833)]
private def lf_5 : List (Nat × Nat) := [(1036, 14833), (2060, 10211), (4108, 10211), (8205, 1634), (61, 9794), (46, 6609), (44, 16339), (60, 16323), (188, 9795), (316, 9923), (556, 6609), (1068, 6609), (2108, 10179), (4156, 10179), (8381, 1602), (8365, 1618), (8509, 1730), (8381, 8002), (8381, 7746), (8381, 5698), (8380, 8003), (141, 9826), (140, 16243), (8333, 1634), (189, 9794), (188, 16195), (10301, 1986), (8380, 7747), (8508, 7875), (140, 15987), (268, 16115), (188, 15939)]
private def lf_6 : List (Nat × Nat) := [(316, 16067), (30, 2497), (2054, 12409), (2052, 14331), (2070, 12393), (30, 10721), (2564, 12409), (3076, 12409), (30, 10689), (6660, 451), (6660, 8699), (8365, 82), (6660, 8675), (8381, 66), (8381, 322), (6660, 9723), (8365, 6226), (8365, 4178), (6660, 8643), (7172, 963), (8381, 578), (7172, 9211), (8365, 594), (7172, 9187), (8381, 834), (8365, 6738), (8365, 4690), (7172, 9155), (6150, 8433), (6660, 8433), (7172, 8433), (8636, 1603)]
private def lf_7 : List (Nat × Nat) := [(396, 9827), (444, 9795), (8509, 1602), (8493, 1618), (8509, 7874), (10429, 1858), (8509, 7746), (8509, 5698), (269, 9826), (142, 14705), (8461, 1634), (317, 9794), (10301, 1602), (10285, 1618), (10301, 1858), (8637, 7746), (10301, 5698), (8636, 7747), (2061, 9826), (142, 14449), (10253, 1634), (2109, 9794), (444, 15939), (8621, 82), (8637, 66), (10429, 322), (8621, 6226), (8621, 4178), (8637, 578), (8621, 594), (10429, 834), (8621, 6738)]
private def lf_8 : List (Nat × Nat) := [(8621, 4690), (2054, 12537), (2070, 12521), (2564, 12537), (3076, 12537), (2054, 12793), (2070, 12777), (2564, 12793), (3076, 12793), (6, 12793), (22, 12777), (516, 12793), (1028, 12793), (8239, 4560), (8239, 4432), (30, 2112), (30, 2241), (30, 4545), (30, 12769), (30, 12737), (30, 2113), (14, 12785), (12, 12785), (524, 12785), (1036, 12785), (2060, 12785), (8238, 4561), (8236, 4561), (8748, 4561), (9260, 4561), (10284, 4561), (4108, 1987)]
private def lf_9 : List (Nat × Nat) := [(4108, 10227), (4108, 4035), (4108, 10179), (46, 4561), (44, 4561), (556, 4561), (1068, 4561), (2092, 4561), (140, 12657), (8364, 4433), (172, 4433), (8364, 4177), (8492, 4177), (140, 12401), (268, 12401), (8252, 6083), (172, 4177), (300, 4177), (8381, 2114), (8381, 2626), (268, 12529), (8492, 4305), (300, 4305), (8366, 4433), (142, 12657), (174, 4433), (8366, 4177), (142, 12401), (174, 4177), (8637, 5698), (12477, 322), (8637, 2114)]
private def lf_10 : List (Nat × Nat) := [(12477, 834), (8637, 2626), (4100, 10235), (28, 1987), (8621, 1618), (28, 10211), (8621, 7762), (8621, 5714), (28, 10179), (540, 451), (6676, 8683), (540, 8675), (6676, 9707), (540, 8643), (1052, 963), (7188, 9195), (1052, 9187), (1052, 9155)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 172 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 172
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

private def g_s1 : Graph := extend g_0 4 1

private def g_s2 : Graph := extend g_s1 8 4

private def g_s3 : Graph := extend g_s2 6 2

private def g_s4 : Graph := extend g_s3 12 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 5 (extend g_s4 11 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 22 (extend g_s4 11 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 9850) sub' (by decide)
  · exact good_sound (a := 2054) (b := 8689) sub' (by decide)
  · exact good_sound (a := 2052) (b := 10235) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 5 _ sub' cert_0
  · exact good_sound (a := 10661) (b := 1626) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_1
  · exact good_sound (a := 2436) (b := 9851) sub' (by decide)
  · exact good_sound (a := 2308) (b := 9979) sub' (by decide)
  · exact good_sound (a := 2564) (b := 8689) sub' (by decide)
  · exact good_sound (a := 3076) (b := 8689) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10629) (b := 1658) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6533) (b := 9850) sub' (by decide)
  · exact good_sound (a := 6150) (b := 8689) sub' (by decide)
  · exact good_sound (a := 6148) (b := 10235) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 14757) (b := 1626) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 6532) (b := 9851) sub' (by decide)
  · exact good_sound (a := 6404) (b := 9979) sub' (by decide)
  · exact good_sound (a := 6660) (b := 8689) sub' (by decide)
  · exact good_sound (a := 7172) (b := 8689) sub' (by decide)
  · exact good_sound (a := 6148) (b := 10235) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14725) (b := 1658) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact good_sound (a := 8239) (b := 80) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8239) (b := 464) sub' (by decide)
  · exact good_sound (a := 8239) (b := 336) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9832) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact good_sound (a := 8239) (b := 6224) sub' (by decide)
  · exact good_sound (a := 8239) (b := 4176) sub' (by decide)
  · exact good_sound (a := 30) (b := 8256) sub' (by decide)

private def g_s5 : Graph := extend g_s1 8 11

private def g_s6 : Graph := extend g_s5 2 6

private def g_s7 : Graph := extend g_s6 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 42 (extend g_s7 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 59 (extend g_s7 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 60 (extend g_s7 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 77 (extend g_s7 7 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 42 _ sub' cert_2
  · exact good_sound (a := 6166) (b := 8425) sub' (by decide)
  · exact sound deg 2 59 _ sub' cert_3
  · exact good_sound (a := 30) (b := 8417) sub' (by decide)
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6166) (b := 9961) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9449) sub' (by decide)
  · exact sound deg 5 60 _ sub' cert_4
  · exact sound deg 2 77 _ sub' cert_5
  · exact good_sound (a := 30) (b := 8385) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact good_sound (a := 8239) (b := 80) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8239) (b := 6608) sub' (by decide)
  · exact good_sound (a := 8239) (b := 6480) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9832) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact good_sound (a := 8239) (b := 6224) sub' (by decide)
  · exact good_sound (a := 8239) (b := 4176) sub' (by decide)
  · exact good_sound (a := 30) (b := 8256) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 9850) sub' (by decide)
  · exact good_sound (a := 6) (b := 14841) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 14825) sub' (by decide)
  · exact good_sound (a := 8613) (b := 1626) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 388) (b := 9851) sub' (by decide)
  · exact good_sound (a := 260) (b := 9979) sub' (by decide)
  · exact good_sound (a := 516) (b := 14841) sub' (by decide)
  · exact good_sound (a := 1028) (b := 14841) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4118) (b := 10729) sub' (by decide)
  · exact good_sound (a := 8581) (b := 1658) sub' (by decide)

private def g_s8 : Graph := extend g_s1 8 12

private def g_s9 : Graph := extend g_s8 11 6

private def g_s10 : Graph := extend g_s9 2 6

private def g_s11 : Graph := extend g_s10 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 82 (extend g_s11 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 101 (extend g_s11 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 102 (extend g_s11 7 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 82 _ sub' cert_6
  · exact good_sound (a := 6166) (b := 8425) sub' (by decide)
  · exact sound deg 2 101 _ sub' cert_7
  · exact good_sound (a := 30) (b := 8417) sub' (by decide)
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6166) (b := 9961) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9449) sub' (by decide)
  · exact good_sound (a := 30) (b := 2241) sub' (by decide)
  · exact sound deg 6 102 _ sub' cert_8
  · exact good_sound (a := 30) (b := 8385) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact good_sound (a := 8239) (b := 80) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8239) (b := 4560) sub' (by decide)
  · exact good_sound (a := 8239) (b := 4432) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9832) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact good_sound (a := 30) (b := 2112) sub' (by decide)
  · exact good_sound (a := 8239) (b := 4176) sub' (by decide)
  · exact good_sound (a := 30) (b := 8256) sub' (by decide)

private def g_s12 : Graph := extend g_s9 2 12

private def g_s13 : Graph := extend g_s12 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 126 (extend g_s13 6 2) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 126 _ sub' cert_9
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact good_sound (a := 8239) (b := 80) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8239) (b := 4560) sub' (by decide)
  · exact good_sound (a := 8239) (b := 4432) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9832) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact good_sound (a := 30) (b := 2112) sub' (by decide)
  · exact good_sound (a := 8239) (b := 4176) sub' (by decide)
  · exact good_sound (a := 30) (b := 8256) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 145 (extend g_s12 7 4) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s12 7 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 147 (extend g_s14 6 2) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 147 _ sub' cert_11
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact good_sound (a := 8239) (b := 80) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8239) (b := 4560) sub' (by decide)
  · exact good_sound (a := 8239) (b := 4432) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9832) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact good_sound (a := 30) (b := 2112) sub' (by decide)
  · exact good_sound (a := 8239) (b := 4176) sub' (by decide)
  · exact good_sound (a := 30) (b := 8256) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 6166) (b := 8425) sub' (by decide)
  · exact sound deg 2 145 _ sub' cert_10
  · exact good_sound (a := 30) (b := 8417) sub' (by decide)
  · exact good_sound (a := 30) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6166) (b := 9961) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9449) sub' (by decide)
  · exact good_sound (a := 30) (b := 2241) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 30) (b := 8385) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 9850) sub' (by decide)
  · exact good_sound (a := 6) (b := 12793) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 12777) sub' (by decide)
  · exact good_sound (a := 8613) (b := 1626) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 388) (b := 9851) sub' (by decide)
  · exact good_sound (a := 260) (b := 9979) sub' (by decide)
  · exact good_sound (a := 516) (b := 12793) sub' (by decide)
  · exact good_sound (a := 1028) (b := 12793) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 8581) (b := 1658) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2437) (b := 9850) sub' (by decide)
  · exact good_sound (a := 2054) (b := 12793) sub' (by decide)
  · exact good_sound (a := 2052) (b := 14331) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2070) (b := 12777) sub' (by decide)
  · exact good_sound (a := 10661) (b := 1626) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2436) (b := 9851) sub' (by decide)
  · exact good_sound (a := 2308) (b := 9979) sub' (by decide)
  · exact good_sound (a := 2564) (b := 12793) sub' (by decide)
  · exact good_sound (a := 3076) (b := 12793) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10629) (b := 1658) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6166) (b := 8681) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 30) (b := 8673) sub' (by decide)
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact good_sound (a := 30) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6166) (b := 10217) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9705) sub' (by decide)
  · exact node_5 deg sub'
  · exact node_8 deg sub'
  · exact good_sound (a := 30) (b := 8641) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 169 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 170 (extend g_0 4 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 171 (extend g_0 4 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6549) (b := 9834) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 6164) (b := 10219) sub' (by decide)
  · exact sound deg 2 169 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6548) (b := 9835) sub' (by decide)
  · exact good_sound (a := 6420) (b := 9963) sub' (by decide)
  · exact sound deg 2 170 _ sub' cert_13
  · exact sound deg 2 171 _ sub' cert_14
  · exact good_sound (a := 6164) (b := 10219) sub' (by decide)
  · exact good_sound (a := 6164) (b := 10219) sub' (by decide)
  · exact good_sound (a := 14741) (b := 1642) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29805

theorem PEqualNP.Outside.L_lib_29805 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 6], [6, 13], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 12], [3, 4], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29805.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

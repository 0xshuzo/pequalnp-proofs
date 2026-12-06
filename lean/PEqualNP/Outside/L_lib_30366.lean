import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30366

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[4, 7], [2, 5], [3, 12], [0, 6], [1, 5], [2, 10], [0, 4], [4, 8], [1, 9], [1, 4], [2, 11], [2, 3], [3, 13], [3, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 5 ∧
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
  a.testBit 4 && b.testBit 5 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [0, 1, 50, 0, 61, 220, 0, 66, 95, 197, 220, 220, 199, 208]), (4, [221, 0, 222, 2, 0, 0, 223, 224, 225, 226, 4, 34, 227, 228]), (6, [0, 229, 230, 3, 0, 230, 0, 231, 232, 233, 230, 230, 230, 230]), (13, [234, 235, 235, 0, 235, 236, 0, 237, 238, 239, 236, 236, 235, 0]), (11, [240, 5, 0, 0, 241, 242, 243, 244, 245, 246, 242, 0, 247, 248]), (10, [249, 6, 0, 23, 250, 251, 252, 253, 254, 255, 0, 0, 256, 257]), (6, [0, 258, 259, 7, 0, 259, 0, 260, 261, 262, 10, 16, 259, 259]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 8, 9, 235, 0]), (1, [264, 0, 0, 265, 266, 0, 267, 268, 269, 270, 271, 272, 273, 274]), (1, [264, 0, 0, 265, 266, 0, 267, 268, 269, 270, 275, 272, 276, 277]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 11, 15, 235, 0]), (1, [264, 0, 0, 278, 266, 0, 267, 268, 269, 270, 12, 272, 13, 14]), (9, [279, 0, 279, 279, 0, 279, 279, 279, 279, 0, 280, 281, 279, 279]), (2, [282, 283, 0, 0, 283, 284, 285, 286, 287, 288, 284, 284, 0, 289]), (12, [290, 291, 291, 0, 291, 292, 293, 294, 295, 296, 292, 292, 0, 0]), (1, [264, 0, 0, 278, 266, 0, 267, 268, 269, 270, 297, 272, 276, 277]), (5, [298, 299, 0, 300, 17, 0, 301, 302, 303, 304, 0, 305, 306, 307]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 18, 19, 235, 0]), (1, [264, 0, 0, 278, 266, 0, 267, 268, 269, 270, 275, 308, 309, 310]), (1, [264, 0, 0, 278, 266, 0, 267, 268, 269, 270, 275, 20, 21, 22]), (9, [311, 0, 311, 311, 0, 311, 311, 311, 311, 0, 311, 280, 311, 311]), (2, [282, 283, 0, 0, 283, 284, 285, 286, 287, 288, 284, 284, 0, 289]), (12, [290, 291, 291, 0, 291, 292, 293, 294, 295, 296, 292, 292, 0, 0]), (6, [0, 312, 313, 24, 0, 313, 0, 314, 315, 316, 26, 317, 313, 313]), (13, [234, 235, 235, 0, 235, 318, 0, 237, 238, 239, 25, 319, 235, 0]), (1, [264, 0, 0, 265, 266, 0, 267, 268, 269, 270, 320, 272, 321, 322]), (13, [234, 235, 235, 0, 235, 318, 0, 237, 238, 239, 27, 319, 235, 0]), (12, [290, 291, 291, 0, 291, 323, 28, 294, 295, 296, 31, 324, 0, 0]), (1, [264, 0, 0, 278, 266, 0, 267, 268, 269, 270, 29, 272, 30, 293]), (9, [325, 0, 326, 325, 0, 325, 326, 325, 325, 0, 325, 325, 326, 327]), (2, [282, 283, 0, 0, 283, 284, 285, 286, 287, 288, 284, 328, 0, 289]), (1, [264, 0, 0, 278, 266, 0, 267, 268, 269, 270, 32, 272, 33, 292])]
private def br_1 : List (Nat × List Nat) := [(9, [280, 0, 326, 280, 0, 280, 326, 280, 280, 0, 280, 280, 326, 326]), (2, [282, 283, 0, 0, 283, 284, 285, 286, 287, 288, 284, 328, 0, 289]), (11, [329, 35, 0, 0, 330, 242, 331, 332, 333, 334, 242, 0, 335, 336]), (6, [0, 337, 338, 36, 0, 338, 0, 339, 340, 341, 338, 38, 338, 338]), (13, [234, 235, 235, 0, 235, 342, 0, 237, 238, 239, 342, 37, 235, 0]), (1, [264, 0, 0, 265, 266, 0, 267, 268, 269, 270, 320, 272, 276, 277]), (13, [234, 235, 235, 0, 235, 342, 0, 237, 238, 239, 342, 39, 235, 0]), (12, [290, 291, 291, 0, 291, 343, 40, 294, 295, 296, 343, 45, 0, 0]), (10, [344, 345, 0, 346, 41, 251, 347, 348, 349, 350, 0, 0, 44, 351]), (1, [264, 0, 0, 278, 266, 0, 267, 268, 269, 270, 275, 42, 43, 293]), (9, [311, 0, 311, 311, 0, 311, 311, 311, 311, 0, 311, 325, 311, 311]), (2, [282, 283, 0, 0, 283, 284, 285, 286, 287, 288, 284, 284, 0, 289]), (2, [352, 353, 0, 0, 353, 354, 355, 356, 357, 358, 354, 359, 0, 360]), (10, [361, 362, 0, 363, 46, 251, 364, 365, 366, 367, 0, 0, 49, 368]), (1, [264, 0, 0, 278, 266, 0, 267, 268, 269, 270, 275, 47, 48, 292]), (9, [311, 0, 311, 311, 0, 311, 311, 311, 311, 0, 311, 280, 311, 311]), (2, [282, 283, 0, 0, 283, 284, 285, 286, 287, 288, 284, 284, 0, 289]), (2, [352, 353, 0, 0, 353, 354, 355, 356, 357, 358, 354, 359, 0, 360]), (1, [369, 0, 0, 51, 370, 0, 371, 372, 373, 374, 59, 60, 375, 376]), (4, [377, 0, 222, 52, 0, 0, 223, 378, 379, 226, 54, 57, 227, 228]), (6, [0, 229, 380, 53, 0, 380, 0, 231, 232, 233, 380, 380, 380, 380]), (13, [234, 235, 235, 0, 235, 381, 0, 237, 238, 239, 381, 381, 235, 0]), (5, [382, 383, 0, 300, 55, 0, 384, 385, 386, 387, 0, 388, 389, 390]), (6, [0, 258, 380, 56, 0, 380, 0, 260, 261, 262, 380, 380, 380, 380]), (13, [234, 235, 235, 0, 235, 381, 0, 237, 238, 239, 381, 381, 235, 0]), (6, [0, 337, 380, 58, 0, 380, 0, 339, 340, 341, 380, 380, 380, 380]), (13, [234, 235, 235, 0, 235, 381, 0, 237, 238, 239, 381, 381, 235, 0]), (11, [391, 392, 0, 0, 392, 242, 393, 394, 395, 396, 242, 0, 397, 398]), (11, [399, 400, 0, 0, 400, 242, 401, 402, 403, 404, 242, 0, 405, 406]), (4, [62, 0, 222, 407, 0, 0, 223, 63, 64, 226, 408, 409, 227, 228]), (6, [0, 410, 411, 411, 0, 411, 0, 412, 413, 414, 411, 411, 411, 411]), (0, [0, 415, 416, 416, 0, 416, 416, 0, 417, 418, 416, 416, 416, 416])]
private def br_2 : List (Nat × List Nat) := [(7, [419, 420, 421, 419, 0, 419, 421, 0, 0, 65, 419, 419, 421, 421]), (8, [422, 0, 423, 422, 424, 422, 425, 422, 0, 0, 422, 422, 426, 427]), (9, [280, 0, 67, 280, 0, 280, 74, 280, 280, 0, 280, 280, 81, 88]), (4, [428, 0, 222, 68, 0, 0, 223, 69, 70, 226, 72, 73, 227, 228]), (0, [0, 429, 430, 431, 0, 431, 430, 0, 432, 433, 431, 431, 430, 430]), (0, [0, 415, 416, 416, 0, 416, 416, 0, 417, 418, 416, 416, 416, 416]), (7, [419, 420, 421, 419, 0, 419, 421, 0, 0, 71, 419, 419, 421, 421]), (8, [422, 0, 423, 422, 424, 422, 425, 422, 0, 0, 422, 422, 426, 427]), (0, [0, 434, 435, 431, 0, 431, 435, 0, 436, 437, 431, 431, 435, 435]), (0, [0, 438, 439, 431, 0, 431, 439, 0, 440, 441, 431, 431, 439, 439]), (4, [428, 0, 222, 75, 0, 0, 223, 76, 77, 226, 79, 80, 227, 228]), (0, [0, 429, 430, 431, 0, 431, 430, 0, 432, 433, 431, 431, 430, 430]), (0, [0, 415, 416, 416, 0, 416, 416, 0, 417, 418, 416, 416, 416, 416]), (7, [419, 420, 421, 419, 0, 419, 421, 0, 0, 78, 419, 419, 421, 421]), (8, [422, 0, 423, 422, 424, 422, 425, 422, 0, 0, 422, 422, 426, 427]), (0, [0, 434, 435, 431, 0, 431, 435, 0, 436, 437, 431, 431, 435, 435]), (0, [0, 438, 439, 431, 0, 431, 439, 0, 440, 441, 431, 431, 439, 439]), (4, [428, 0, 222, 82, 0, 0, 223, 83, 84, 226, 86, 87, 227, 228]), (0, [0, 429, 430, 431, 0, 431, 430, 0, 432, 433, 431, 431, 430, 430]), (0, [0, 415, 416, 416, 0, 416, 416, 0, 417, 418, 416, 416, 416, 416]), (7, [419, 420, 421, 419, 0, 419, 421, 0, 0, 85, 419, 419, 421, 421]), (8, [422, 0, 423, 422, 424, 422, 425, 422, 0, 0, 422, 422, 426, 427]), (0, [0, 434, 435, 431, 0, 431, 435, 0, 436, 437, 431, 431, 435, 435]), (0, [0, 438, 439, 431, 0, 431, 439, 0, 440, 441, 431, 431, 439, 439]), (4, [428, 0, 222, 89, 0, 0, 223, 90, 91, 226, 93, 94, 227, 228]), (0, [0, 429, 430, 431, 0, 431, 430, 0, 432, 433, 431, 431, 430, 430]), (0, [0, 415, 416, 416, 0, 416, 416, 0, 417, 418, 416, 416, 416, 416]), (7, [419, 420, 421, 419, 0, 419, 421, 0, 0, 92, 419, 419, 421, 421]), (8, [422, 0, 423, 422, 424, 422, 425, 422, 0, 0, 422, 422, 426, 427]), (0, [0, 434, 435, 431, 0, 431, 435, 0, 436, 437, 431, 431, 435, 435]), (0, [0, 438, 439, 431, 0, 431, 439, 0, 440, 441, 431, 431, 439, 439]), (4, [442, 0, 222, 96, 0, 0, 223, 443, 98, 226, 100, 159, 227, 228])]
private def br_3 : List (Nat × List Nat) := [(6, [0, 229, 230, 97, 0, 230, 0, 231, 232, 233, 230, 230, 230, 230]), (13, [234, 235, 235, 0, 235, 236, 0, 237, 238, 239, 236, 236, 235, 0]), (7, [419, 420, 421, 419, 0, 419, 421, 0, 0, 99, 419, 419, 421, 421]), (8, [422, 0, 423, 422, 424, 422, 425, 422, 0, 0, 422, 422, 426, 427]), (7, [419, 444, 445, 419, 0, 419, 445, 0, 0, 101, 419, 419, 445, 445]), (11, [446, 102, 0, 0, 241, 447, 243, 448, 146, 246, 447, 0, 247, 248]), (6, [0, 258, 259, 103, 0, 259, 0, 260, 261, 262, 116, 131, 259, 259]), (0, [0, 449, 450, 431, 0, 431, 450, 0, 104, 110, 431, 431, 450, 450]), (10, [451, 105, 0, 108, 250, 452, 252, 453, 454, 255, 0, 0, 256, 257]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 106, 107, 235, 0]), (1, [264, 0, 0, 381, 266, 0, 267, 268, 269, 270, 271, 272, 273, 274]), (1, [264, 0, 0, 381, 266, 0, 267, 268, 269, 270, 275, 272, 276, 277]), (13, [234, 235, 235, 0, 235, 318, 0, 237, 238, 239, 109, 319, 235, 0]), (1, [264, 0, 0, 381, 266, 0, 267, 268, 269, 270, 320, 272, 321, 322]), (10, [451, 111, 0, 114, 250, 452, 252, 453, 454, 255, 0, 0, 256, 257]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 112, 113, 235, 0]), (1, [264, 0, 0, 381, 266, 0, 267, 268, 269, 270, 271, 272, 273, 274]), (1, [264, 0, 0, 381, 266, 0, 267, 268, 269, 270, 275, 272, 276, 277]), (13, [234, 235, 235, 0, 235, 318, 0, 237, 238, 239, 115, 319, 235, 0]), (1, [264, 0, 0, 381, 266, 0, 267, 268, 269, 270, 320, 272, 321, 322]), (0, [0, 449, 450, 431, 0, 431, 450, 0, 117, 124, 431, 431, 450, 450]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 118, 122, 235, 0]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 119, 272, 120, 121]), (8, [422, 0, 455, 422, 456, 422, 455, 422, 0, 0, 422, 422, 455, 455]), (2, [282, 283, 0, 0, 283, 457, 458, 286, 287, 288, 457, 457, 0, 459]), (12, [290, 291, 291, 0, 291, 460, 461, 294, 295, 296, 460, 460, 0, 0]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 123, 272, 276, 277]), (8, [422, 0, 455, 422, 456, 422, 455, 422, 0, 0, 422, 422, 455, 455]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 125, 129, 235, 0]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 126, 272, 127, 128]), (8, [422, 0, 455, 422, 456, 422, 455, 422, 0, 0, 422, 422, 455, 455]), (2, [282, 283, 0, 0, 283, 457, 458, 286, 287, 288, 457, 457, 0, 459])]
private def br_4 : List (Nat × List Nat) := [(12, [290, 291, 291, 0, 291, 460, 461, 294, 295, 296, 460, 460, 0, 0]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 130, 272, 276, 277]), (8, [422, 0, 455, 422, 456, 422, 455, 422, 0, 0, 422, 422, 455, 455]), (5, [298, 299, 0, 300, 132, 0, 301, 302, 303, 304, 0, 305, 306, 307]), (10, [462, 133, 0, 317, 463, 452, 252, 464, 465, 466, 0, 0, 256, 257]), (0, [0, 449, 450, 431, 0, 431, 450, 0, 134, 140, 431, 431, 450, 450]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 135, 136, 235, 0]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 275, 308, 309, 310]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 275, 137, 138, 139]), (8, [467, 0, 467, 467, 456, 467, 467, 467, 0, 0, 467, 422, 467, 467]), (2, [282, 283, 0, 0, 283, 457, 458, 286, 287, 288, 457, 457, 0, 459]), (12, [290, 291, 291, 0, 291, 460, 461, 294, 295, 296, 460, 460, 0, 0]), (13, [234, 235, 235, 0, 235, 263, 0, 237, 238, 239, 141, 142, 235, 0]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 275, 308, 309, 310]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 275, 143, 144, 145]), (8, [467, 0, 467, 467, 456, 467, 467, 467, 0, 0, 467, 422, 467, 467]), (2, [282, 283, 0, 0, 283, 457, 458, 286, 287, 288, 457, 457, 0, 459]), (12, [290, 291, 291, 0, 291, 460, 461, 294, 295, 296, 460, 460, 0, 0]), (8, [468, 0, 147, 422, 469, 470, 471, 472, 0, 0, 470, 470, 473, 474]), (5, [298, 299, 0, 300, 148, 0, 475, 302, 303, 304, 0, 476, 477, 478]), (0, [0, 449, 450, 431, 0, 431, 450, 0, 149, 154, 431, 431, 450, 450]), (6, [0, 258, 259, 479, 0, 259, 0, 260, 261, 262, 150, 152, 259, 259]), (1, [480, 0, 0, 481, 482, 0, 483, 484, 269, 485, 151, 486, 487, 488]), (9, [489, 0, 490, 280, 0, 491, 492, 493, 491, 0, 491, 491, 494, 495]), (9, [489, 0, 153, 280, 0, 491, 492, 493, 491, 0, 491, 491, 494, 495]), (1, [496, 0, 0, 497, 498, 0, 499, 500, 501, 485, 490, 502, 503, 504]), (6, [0, 258, 259, 479, 0, 259, 0, 260, 261, 262, 155, 157, 259, 259]), (1, [480, 0, 0, 481, 482, 0, 483, 505, 269, 485, 156, 486, 487, 488]), (9, [489, 0, 490, 280, 0, 491, 492, 493, 491, 0, 491, 491, 494, 495]), (9, [489, 0, 158, 280, 0, 491, 492, 493, 491, 0, 491, 491, 494, 495]), (1, [496, 0, 0, 497, 498, 0, 499, 500, 501, 485, 490, 502, 503, 504]), (7, [419, 506, 507, 419, 0, 419, 507, 0, 0, 160, 419, 419, 507, 507])]
private def br_5 : List (Nat × List Nat) := [(6, [0, 337, 338, 161, 0, 338, 0, 339, 340, 341, 338, 164, 338, 338]), (11, [508, 162, 0, 0, 330, 447, 331, 509, 510, 334, 447, 0, 335, 336]), (13, [234, 235, 235, 0, 235, 342, 0, 237, 238, 239, 342, 163, 235, 0]), (1, [264, 0, 0, 381, 266, 0, 267, 268, 269, 270, 320, 272, 276, 277]), (0, [0, 511, 512, 431, 0, 431, 512, 0, 165, 181, 431, 431, 512, 512]), (13, [234, 235, 235, 0, 235, 342, 0, 237, 238, 239, 342, 166, 235, 0]), (11, [513, 167, 0, 0, 330, 447, 514, 515, 178, 334, 447, 0, 516, 517]), (12, [290, 291, 291, 0, 291, 343, 168, 294, 295, 296, 343, 173, 0, 0]), (10, [344, 345, 0, 346, 169, 452, 347, 348, 349, 350, 0, 0, 172, 351]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 275, 170, 171, 461]), (8, [467, 0, 467, 467, 518, 467, 467, 467, 0, 0, 467, 519, 467, 467]), (2, [282, 283, 0, 0, 283, 520, 458, 286, 287, 288, 520, 520, 0, 521]), (2, [352, 353, 0, 0, 353, 354, 355, 356, 357, 358, 354, 359, 0, 360]), (10, [361, 362, 0, 363, 174, 452, 364, 365, 366, 367, 0, 0, 177, 368]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 275, 175, 176, 460]), (8, [467, 0, 467, 467, 518, 467, 467, 467, 0, 0, 467, 422, 467, 467]), (2, [282, 283, 0, 0, 283, 522, 458, 286, 287, 288, 522, 457, 0, 459]), (2, [352, 353, 0, 0, 353, 354, 355, 356, 357, 358, 354, 359, 0, 360]), (8, [468, 0, 179, 422, 523, 470, 524, 472, 0, 0, 470, 470, 525, 526]), (9, [489, 0, 180, 280, 0, 491, 492, 493, 491, 0, 491, 491, 494, 495]), (1, [496, 0, 0, 497, 498, 0, 499, 500, 501, 485, 490, 502, 503, 504]), (13, [234, 235, 235, 0, 235, 342, 0, 237, 238, 239, 342, 182, 235, 0]), (11, [513, 183, 0, 0, 330, 447, 514, 515, 194, 334, 447, 0, 516, 517]), (12, [290, 291, 291, 0, 291, 343, 184, 294, 295, 296, 343, 189, 0, 0]), (10, [344, 345, 0, 346, 185, 452, 347, 348, 349, 350, 0, 0, 188, 351]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 275, 186, 187, 461]), (8, [467, 0, 467, 467, 518, 467, 467, 467, 0, 0, 467, 519, 467, 467]), (2, [282, 283, 0, 0, 283, 520, 458, 286, 287, 288, 520, 520, 0, 521]), (2, [352, 353, 0, 0, 353, 354, 355, 356, 357, 358, 354, 359, 0, 360]), (10, [361, 362, 0, 363, 190, 452, 364, 365, 366, 367, 0, 0, 193, 368]), (1, [264, 0, 0, 380, 266, 0, 267, 268, 269, 270, 275, 191, 192, 460]), (8, [467, 0, 467, 467, 518, 467, 467, 467, 0, 0, 467, 422, 467, 467])]
private def br_6 : List (Nat × List Nat) := [(2, [282, 283, 0, 0, 283, 522, 458, 286, 287, 288, 522, 457, 0, 459]), (2, [352, 353, 0, 0, 353, 354, 355, 356, 357, 358, 354, 359, 0, 360]), (8, [468, 0, 195, 422, 523, 470, 524, 472, 0, 0, 470, 470, 525, 526]), (9, [489, 0, 196, 280, 0, 491, 492, 493, 491, 0, 491, 491, 494, 495]), (1, [496, 0, 0, 497, 498, 0, 499, 500, 501, 485, 490, 502, 503, 504]), (4, [527, 0, 222, 528, 0, 0, 223, 529, 198, 226, 530, 531, 227, 228]), (8, [422, 0, 532, 422, 533, 422, 534, 422, 0, 0, 422, 422, 535, 536]), (2, [537, 538, 0, 0, 538, 200, 539, 540, 541, 542, 201, 204, 0, 543]), (1, [369, 0, 0, 544, 370, 0, 371, 372, 373, 374, 545, 546, 284, 376]), (1, [369, 0, 0, 544, 370, 0, 371, 372, 373, 374, 202, 546, 284, 376]), (4, [377, 0, 222, 547, 0, 0, 223, 378, 379, 226, 203, 354, 548, 228]), (11, [391, 392, 0, 0, 392, 447, 393, 394, 395, 396, 447, 0, 247, 398]), (1, [369, 0, 0, 544, 370, 0, 371, 372, 373, 374, 205, 206, 284, 376]), (10, [549, 550, 0, 551, 550, 552, 553, 554, 555, 556, 0, 0, 551, 551]), (11, [399, 400, 0, 0, 400, 447, 401, 402, 403, 404, 447, 0, 207, 406]), (4, [377, 0, 222, 547, 0, 0, 223, 378, 379, 226, 247, 335, 548, 228]), (4, [377, 0, 222, 209, 0, 0, 223, 378, 379, 226, 210, 217, 227, 228]), (12, [557, 558, 558, 0, 558, 559, 560, 561, 562, 563, 559, 559, 0, 0]), (11, [564, 211, 0, 0, 241, 447, 243, 565, 566, 246, 447, 0, 247, 248]), (10, [567, 212, 0, 215, 250, 452, 252, 568, 569, 255, 0, 0, 256, 257]), (12, [557, 558, 558, 0, 558, 570, 560, 561, 562, 563, 213, 214, 0, 0]), (1, [369, 0, 0, 571, 370, 0, 371, 372, 373, 374, 572, 400, 573, 292]), (1, [369, 0, 0, 571, 370, 0, 371, 372, 373, 374, 550, 400, 574, 292]), (12, [557, 558, 558, 0, 558, 323, 560, 561, 562, 563, 216, 575, 0, 0]), (1, [369, 0, 0, 571, 370, 0, 371, 372, 373, 374, 392, 400, 576, 292]), (11, [577, 218, 0, 0, 330, 447, 331, 578, 579, 334, 447, 0, 335, 336]), (12, [557, 558, 558, 0, 558, 343, 560, 561, 562, 563, 343, 219, 0, 0]), (1, [369, 0, 0, 571, 370, 0, 371, 372, 373, 374, 392, 400, 574, 292])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5, br_6]

private def lf_0 : List (Nat × Nat) := [(12374, 3112), (17, 15406), (12372, 4011), (80, 16303), (144, 15406), (784, 15406), (528, 15855), (12368, 4015), (8272, 8111), (25, 15462), (25, 15460), (25, 16358), (25, 16230), (25, 15974), (12311, 3176), (12310, 3176), (25, 15396), (12438, 3176), (12566, 3176), (12822, 3176), (3089, 12334), (3088, 13295), (30, 3104), (3152, 13231), (3216, 12334), (3856, 12334), (3600, 12783), (15440, 943), (11344, 5039), (1041, 12334), (1040, 13295), (30, 1056)]
private def lf_1 : List (Nat × Nat) := [(1104, 13231), (1168, 12334), (1808, 12334), (1552, 12783), (13392, 943), (9296, 5039), (3097, 12390), (3097, 12388), (3097, 13286), (3097, 13158), (3097, 12902), (3097, 12324), (19, 15468), (26, 15396), (18, 15468), (82, 15396), (146, 15468), (274, 15468), (530, 15468), (1042, 12396), (2066, 13420), (13330, 108), (9234, 4204), (1042, 14444), (14354, 1132), (10258, 5228), (26, 15460), (1042, 13293), (12374, 4009), (1042, 15341), (23, 3176), (22, 3176)]
private def lf_2 : List (Nat × Nat) := [(4122, 3108), (4122, 3172), (150, 3176), (278, 3176), (534, 3176), (4122, 11364), (4119, 3176), (4118, 3176), (8218, 7204), (8218, 7268), (4246, 3176), (4374, 3176), (4630, 3176), (1042, 14372), (1116, 931), (1053, 34), (13396, 939), (1053, 2146), (1053, 930), (1053, 802), (1053, 546), (1053, 2082), (1053, 14434), (1053, 10338), (2066, 13348), (13330, 2156), (9234, 6252), (2066, 14317), (1049, 12390), (1049, 12388), (1049, 13286), (1049, 13158)]
private def lf_3 : List (Nat × Nat) := [(1049, 12902), (1049, 14438), (1049, 12324), (14358, 1128), (3090, 12396), (15378, 108), (11282, 4204), (1049, 4132), (6166, 1128), (4182, 4009), (1050, 13285), (4182, 12201), (2070, 1128), (2065, 13358), (2064, 14319), (2128, 14255), (2192, 13358), (2832, 13358), (2576, 13807), (14416, 1967), (10320, 6063), (2073, 13414), (2073, 13412), (2073, 14310), (2073, 14182), (2073, 13926), (2073, 13348), (2073, 5156), (2140, 1955), (2077, 1058), (6228, 1963), (14356, 2019)]
private def lf_4 : List (Nat × Nat) := [(2077, 1954), (2077, 1826), (2077, 1570), (6228, 10155), (23, 15464), (22, 15464), (2073, 1060), (2132, 14251), (150, 15464), (278, 15464), (534, 15464), (2068, 14315), (10260, 6123), (6164, 1955), (6164, 1058), (6164, 2027), (6164, 2019), (6164, 1954), (6164, 1826), (6164, 1570), (6164, 10219), (19, 15404), (18, 15404), (82, 15404), (146, 15404), (274, 15404), (530, 15404), (12370, 3116), (8274, 7212), (17, 15404), (144, 15404), (784, 15404)]
private def lf_5 : List (Nat × Nat) := [(27, 15460), (27, 15396), (1052, 931), (1052, 34), (1052, 995), (1052, 930), (1052, 802), (1052, 546), (13396, 2987), (1052, 13283), (1052, 9187), (3091, 12332), (3090, 12332), (3154, 12332), (3218, 12332), (3346, 12332), (3602, 12332), (15442, 44), (11346, 4140), (2067, 13356), (2066, 13356), (2130, 13356), (2194, 13356), (2322, 13356), (2578, 13356), (14418, 1068), (10322, 5164), (24, 16359), (3096, 13287), (2072, 14311), (17, 15470), (17, 15468)]
private def lf_6 : List (Nat × Nat) := [(17, 16366), (17, 16238), (17, 15982), (144, 15471), (144, 15469), (144, 16239), (144, 15983), (12374, 3241), (784, 15599), (784, 15597), (12374, 3497), (12628, 3755), (272, 16111), (336, 16047), (12624, 3759), (8528, 7855), (17, 16302), (152, 15463), (152, 15461), (12374, 3113), (152, 16231), (152, 15975), (3224, 12391), (3224, 12389), (3224, 13159), (3224, 12903), (2200, 13415), (2200, 13413), (2200, 14183), (2200, 13927), (17, 16174), (144, 16174)]
private def lf_7 : List (Nat × Nat) := [(3864, 12519), (3864, 12517), (3089, 13102), (31, 3104), (3216, 13102), (3864, 12391), (3864, 12389), (1041, 13166), (31, 1056), (1168, 13167), (1808, 12396), (3090, 12781), (3352, 13031), (4123, 3108), (4123, 3172), (4123, 11364), (8274, 7204), (8219, 7268), (1041, 15214), (1040, 15343), (1168, 15214), (1808, 14446), (1552, 14831), (2066, 13805), (94, 3489), (3344, 13039), (31, 3360), (3408, 12975), (31, 3488), (15696, 687), (11600, 4783), (1308, 739)]
private def lf_8 : List (Nat × Nat) := [(1053, 2850), (1308, 13027), (1308, 8931), (3856, 12396), (19, 15724), (27, 15716), (18, 15853), (82, 15789), (146, 15725), (530, 15853), (2322, 13420), (12370, 3501), (8274, 7597), (94, 4001), (3346, 13037), (31, 3872), (31, 3936), (31, 4000), (31, 16224), (31, 12128), (19, 16236), (27, 16228), (18, 16365), (82, 16301), (146, 16237), (274, 16109), (2322, 14061), (12370, 4013), (8274, 8109), (146, 15724), (2840, 13543), (2840, 13541)]
private def lf_9 : List (Nat × Nat) := [(2065, 14190), (2192, 14190), (2832, 13420), (2840, 13415), (2840, 13413), (2065, 14126), (31, 3168), (2192, 14191), (31, 15456), (31, 11360), (2328, 14055), (4182, 3497), (4178, 3108), (4178, 11300), (6162, 1060), (2320, 14063), (31, 3424), (31, 15712), (31, 11616), (17, 15918), (536, 15847), (144, 15918), (3608, 12775), (2584, 13799), (12628, 3626), (272, 15918), (336, 15918), (12624, 3630), (8528, 7726), (23, 15400), (22, 15400), (86, 15400)]
private def lf_10 : List (Nat × Nat) := [(150, 15400), (278, 15400), (534, 15400), (8278, 7208), (27, 3108), (3099, 36), (2075, 1060), (25, 3108), (4120, 3108), (1043, 14380), (1042, 14380), (2070, 13352), (2070, 1056), (1106, 14380), (1170, 14380), (1298, 14380), (1554, 14380), (4119, 11304), (4118, 11304), (25, 7204), (4182, 11304), (4246, 11304), (4374, 11304), (4630, 11304), (3089, 12332), (3216, 12332), (3856, 12332), (1041, 12332), (1168, 12332), (1808, 12332), (3097, 4132), (27, 7204)]
private def lf_11 : List (Nat × Nat) := [(1042, 12332), (5138, 8236), (6162, 9260), (6166, 9256), (7186, 8236), (2065, 13356), (2192, 13356), (2832, 13356)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 220 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 220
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

private def g_s1 : Graph := extend g_0 3 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 4 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 4 10

private def g_s3 : Graph := extend g_s2 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s3 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 23 (extend g_s3 10 3) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1041) (b := 12334) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact sound deg 6 23 _ sub' cert_2
  · exact good_sound (a := 1040) (b := 13295) sub' (by decide)
  · exact good_sound (a := 30) (b := 1056) sub' (by decide)
  · exact good_sound (a := 1104) (b := 13231) sub' (by decide)
  · exact good_sound (a := 1168) (b := 12334) sub' (by decide)
  · exact good_sound (a := 1808) (b := 12334) sub' (by decide)
  · exact good_sound (a := 1552) (b := 12783) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13392) (b := 943) sub' (by decide)
  · exact good_sound (a := 9296) (b := 5039) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3089) (b := 12334) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3088) (b := 13295) sub' (by decide)
  · exact good_sound (a := 30) (b := 3104) sub' (by decide)
  · exact good_sound (a := 3152) (b := 13231) sub' (by decide)
  · exact good_sound (a := 3216) (b := 12334) sub' (by decide)
  · exact good_sound (a := 3856) (b := 12334) sub' (by decide)
  · exact good_sound (a := 3600) (b := 12783) sub' (by decide)
  · exact good_sound (a := 30) (b := 3104) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15440) (b := 943) sub' (by decide)
  · exact good_sound (a := 11344) (b := 5039) sub' (by decide)

private def g_s4 : Graph := extend g_s1 4 11

private def g_s5 : Graph := extend g_s4 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 36 (extend g_s5 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 38 (extend g_s5 6 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2073) (b := 13414) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)
  · exact sound deg 3 36 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2073) (b := 14310) sub' (by decide)
  · exact good_sound (a := 2073) (b := 14182) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13926) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)
  · exact sound deg 6 38 _ sub' cert_4
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2065) (b := 13358) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2064) (b := 14319) sub' (by decide)
  · exact good_sound (a := 30) (b := 3104) sub' (by decide)
  · exact good_sound (a := 2128) (b := 14255) sub' (by decide)
  · exact good_sound (a := 2192) (b := 13358) sub' (by decide)
  · exact good_sound (a := 2832) (b := 13358) sub' (by decide)
  · exact good_sound (a := 2576) (b := 13807) sub' (by decide)
  · exact good_sound (a := 30) (b := 3104) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14416) (b := 1967) sub' (by decide)
  · exact good_sound (a := 10320) (b := 6063) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17) (b := 15406) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12372) (b := 4011) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 80) (b := 16303) sub' (by decide)
  · exact good_sound (a := 144) (b := 15406) sub' (by decide)
  · exact good_sound (a := 784) (b := 15406) sub' (by decide)
  · exact good_sound (a := 528) (b := 15855) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 12368) (b := 4015) sub' (by decide)
  · exact good_sound (a := 8272) (b := 8111) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 50 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 61 (extend g_0 3 4) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_0 3 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 67 (extend g_s6 9 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 74 (extend g_s6 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 81 (extend g_s6 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 88 (extend g_s6 9 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12374) (b := 4009) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 67 _ sub' cert_7
  · exact good_sound (a := 12374) (b := 4009) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12374) (b := 4009) sub' (by decide)
  · exact sound deg 4 74 _ sub' cert_8
  · exact good_sound (a := 12374) (b := 4009) sub' (by decide)
  · exact good_sound (a := 12374) (b := 4009) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12374) (b := 4009) sub' (by decide)
  · exact good_sound (a := 12374) (b := 4009) sub' (by decide)
  · exact sound deg 4 81 _ sub' cert_9
  · exact sound deg 4 88 _ sub' cert_10

private def g_s7 : Graph := extend g_0 3 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 96 (extend g_s7 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 98 (extend g_s7 4 8) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 4 10

private def g_s9 : Graph := extend g_s8 7 9

private def g_s10 : Graph := extend g_s9 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 103 (extend g_s10 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 116 (extend g_s10 6 10) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 132 (extend g_s11 5 4) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1116) (b := 931) sub' (by decide)
  · exact good_sound (a := 1053) (b := 34) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13396) (b := 939) sub' (by decide)
  · exact sound deg 6 132 _ sub' cert_15
  · exact absurd rfl hne
  · exact good_sound (a := 1053) (b := 2146) sub' (by decide)
  · exact good_sound (a := 1053) (b := 930) sub' (by decide)
  · exact good_sound (a := 1053) (b := 802) sub' (by decide)
  · exact good_sound (a := 1053) (b := 546) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1053) (b := 2082) sub' (by decide)
  · exact good_sound (a := 1053) (b := 14434) sub' (by decide)
  · exact good_sound (a := 1053) (b := 10338) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3097) (b := 12390) sub' (by decide)
  · exact good_sound (a := 3097) (b := 12388) sub' (by decide)
  · exact sound deg 5 103 _ sub' cert_13
  · exact absurd (by decide) hn
  · exact good_sound (a := 3097) (b := 12388) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3097) (b := 13286) sub' (by decide)
  · exact good_sound (a := 3097) (b := 13158) sub' (by decide)
  · exact good_sound (a := 3097) (b := 12902) sub' (by decide)
  · exact sound deg 5 116 _ sub' cert_14
  · exact node_11 deg sub'
  · exact good_sound (a := 3097) (b := 12388) sub' (by decide)
  · exact good_sound (a := 3097) (b := 12388) sub' (by decide)

private def g_s12 : Graph := extend g_s9 11 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 147 (extend g_s12 8 2) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 94) (b := 3489) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 147 _ sub' cert_16
  · exact good_sound (a := 12374) (b := 3497) sub' (by decide)
  · exact good_sound (a := 3344) (b := 13039) sub' (by decide)
  · exact good_sound (a := 31) (b := 3360) sub' (by decide)
  · exact good_sound (a := 3408) (b := 12975) sub' (by decide)
  · exact good_sound (a := 31) (b := 3488) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 31) (b := 3360) sub' (by decide)
  · exact good_sound (a := 31) (b := 3360) sub' (by decide)
  · exact good_sound (a := 15696) (b := 687) sub' (by decide)
  · exact good_sound (a := 11600) (b := 4783) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3089) (b := 13102) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3088) (b := 13295) sub' (by decide)
  · exact good_sound (a := 31) (b := 3104) sub' (by decide)
  · exact good_sound (a := 3152) (b := 13231) sub' (by decide)
  · exact good_sound (a := 3216) (b := 13102) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 3600) (b := 12783) sub' (by decide)
  · exact good_sound (a := 31) (b := 3104) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15440) (b := 943) sub' (by decide)
  · exact good_sound (a := 11344) (b := 5039) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact good_sound (a := 3864) (b := 12519) sub' (by decide)
  · exact good_sound (a := 3864) (b := 12517) sub' (by decide)
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact good_sound (a := 3864) (b := 12517) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact good_sound (a := 3864) (b := 12517) sub' (by decide)
  · exact good_sound (a := 3864) (b := 12517) sub' (by decide)

private def g_s13 : Graph := extend g_s7 4 11

private def g_s14 : Graph := extend g_s13 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 161 (extend g_s14 6 3) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 6 11

private def g_s16 : Graph := extend g_s15 0 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 166 (extend g_s16 13 11) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12311) (b := 3176) sub' (by decide)
  · exact good_sound (a := 12310) (b := 3176) sub' (by decide)
  · exact good_sound (a := 12310) (b := 3176) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12310) (b := 3176) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13348) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12438) (b := 3176) sub' (by decide)
  · exact good_sound (a := 12566) (b := 3176) sub' (by decide)
  · exact good_sound (a := 12822) (b := 3176) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13348) sub' (by decide)
  · exact sound deg 6 166 _ sub' cert_18
  · exact good_sound (a := 12310) (b := 3176) sub' (by decide)
  · exact absurd rfl hne

private def g_s17 : Graph := extend g_s15 0 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 182 (extend g_s17 13 11) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12311) (b := 3176) sub' (by decide)
  · exact good_sound (a := 12310) (b := 3176) sub' (by decide)
  · exact good_sound (a := 12310) (b := 3176) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12310) (b := 3176) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13348) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12438) (b := 3176) sub' (by decide)
  · exact good_sound (a := 12566) (b := 3176) sub' (by decide)
  · exact good_sound (a := 12822) (b := 3176) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13348) sub' (by decide)
  · exact sound deg 6 182 _ sub' cert_19
  · exact good_sound (a := 12310) (b := 3176) sub' (by decide)
  · exact absurd rfl hne

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 2840) (b := 13415) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13413) sub' (by decide)
  · exact good_sound (a := 12374) (b := 3113) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12374) (b := 3113) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13413) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact node_17 deg sub'
  · exact good_sound (a := 12374) (b := 3113) sub' (by decide)
  · exact good_sound (a := 12374) (b := 3113) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13413) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13413) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2073) (b := 13414) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)
  · exact sound deg 4 161 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2073) (b := 14310) sub' (by decide)
  · exact good_sound (a := 2073) (b := 14182) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13926) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)
  · exact good_sound (a := 2073) (b := 13412) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13543) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13541) sub' (by decide)
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13541) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact good_sound (a := 12374) (b := 3241) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13541) sub' (by decide)
  · exact good_sound (a := 2840) (b := 13541) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17) (b := 16174) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12372) (b := 4011) sub' (by decide)
  · exact sound deg 3 96 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 80) (b := 16303) sub' (by decide)
  · exact good_sound (a := 144) (b := 16174) sub' (by decide)
  · exact sound deg 3 98 _ sub' cert_12
  · exact good_sound (a := 528) (b := 15855) sub' (by decide)
  · exact node_8 deg sub'
  · exact node_13 deg sub'
  · exact good_sound (a := 12368) (b := 4015) sub' (by decide)
  · exact good_sound (a := 8272) (b := 8111) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 197 (extend g_0 3 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 5 199 (extend g_0 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 6 208 (extend g_0 3 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact sound deg 6 50 _ sub' cert_5
  · exact absurd rfl hne
  · exact sound deg 4 61 _ sub' cert_6
  · exact good_sound (a := 12374) (b := 3112) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact node_7 deg sub'
  · exact sound deg 3 197 _ sub' cert_20
  · exact good_sound (a := 12374) (b := 3112) sub' (by decide)
  · exact good_sound (a := 12374) (b := 3112) sub' (by decide)
  · exact sound deg 5 199 _ sub' cert_21
  · exact sound deg 6 208 _ sub' cert_22

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30366

theorem PEqualNP.Outside.L_lib_30366 : let N : List (List ℕ) := [[4, 7], [2, 5], [3, 12], [0, 6], [1, 5], [2, 10], [0, 4], [4, 8], [1, 9], [1, 4], [2, 11], [2, 3], [3, 13], [3, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30366.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

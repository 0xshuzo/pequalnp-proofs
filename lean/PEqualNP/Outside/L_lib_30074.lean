import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30074

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 14], [5, 6], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 13], [4, 5], [4, 12]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 14 ∧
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
  a.testBit 10 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [147, 1, 148, 0, 0, 149, 2, 150, 151, 152, 153, 0, 154, 155, 3]), (6, [0, 0, 156, 157, 158, 158, 0, 159, 160, 161, 162, 162, 158, 158, 158]), (4, [163, 164, 165, 166, 0, 0, 0, 167, 168, 169, 170, 170, 171, 172, 171]), (9, [173, 0, 0, 174, 4, 173, 76, 173, 173, 0, 137, 175, 173, 173, 173]), (10, [176, 177, 178, 0, 5, 179, 180, 181, 182, 183, 0, 0, 184, 185, 41]), (4, [186, 6, 187, 7, 0, 0, 0, 188, 189, 190, 191, 170, 8, 192, 40]), (6, [0, 0, 193, 194, 195, 196, 0, 197, 198, 199, 195, 200, 196, 196, 196]), (1, [201, 0, 0, 0, 202, 201, 201, 201, 201, 201, 202, 203, 201, 201, 201]), (3, [204, 205, 206, 0, 0, 207, 208, 209, 210, 211, 212, 213, 9, 26, 0]), (14, [214, 215, 216, 217, 0, 218, 219, 220, 221, 222, 10, 223, 0, 25, 0]), (2, [224, 11, 0, 0, 17, 224, 21, 224, 224, 224, 0, 225, 224, 224, 224]), (6, [0, 0, 193, 226, 226, 12, 0, 227, 228, 229, 226, 230, 13, 231, 232]), (13, [233, 234, 234, 235, 0, 0, 236, 237, 238, 239, 235, 240, 241, 0, 241]), (5, [0, 242, 242, 243, 14, 0, 0, 15, 16, 244, 243, 245, 246, 246, 246]), (13, [247, 248, 248, 235, 0, 0, 249, 250, 251, 252, 235, 253, 254, 0, 254]), (0, [0, 0, 255, 256, 256, 257, 256, 0, 258, 259, 256, 260, 257, 257, 257]), (7, [261, 0, 262, 263, 263, 261, 263, 0, 0, 264, 263, 265, 261, 261, 261]), (5, [0, 266, 267, 243, 18, 0, 0, 19, 20, 268, 243, 245, 246, 246, 246]), (13, [269, 270, 271, 235, 0, 0, 272, 273, 274, 275, 235, 253, 254, 0, 254]), (0, [0, 0, 276, 277, 278, 257, 278, 0, 279, 280, 277, 260, 257, 257, 257]), (7, [261, 0, 281, 282, 283, 261, 283, 0, 0, 284, 282, 265, 261, 261, 261]), (5, [0, 266, 267, 243, 22, 0, 0, 23, 24, 268, 243, 245, 246, 246, 246]), (13, [249, 249, 249, 235, 0, 0, 249, 249, 249, 249, 235, 253, 254, 0, 254]), (0, [0, 0, 276, 277, 278, 257, 278, 0, 279, 280, 277, 260, 257, 257, 257]), (7, [261, 0, 281, 282, 283, 261, 283, 0, 0, 284, 282, 265, 261, 261, 261]), (12, [285, 286, 287, 288, 289, 0, 290, 291, 292, 293, 288, 294, 0, 0, 295]), (12, [296, 297, 298, 299, 300, 0, 301, 302, 303, 304, 27, 294, 0, 0, 295]), (14, [289, 289, 289, 289, 0, 289, 289, 289, 289, 289, 28, 305, 0, 289, 0]), (2, [224, 29, 0, 0, 32, 224, 36, 224, 224, 224, 0, 225, 224, 224, 224]), (6, [0, 0, 193, 226, 226, 30, 0, 227, 228, 229, 226, 230, 31, 231, 306]), (13, [233, 234, 234, 307, 0, 0, 236, 237, 238, 239, 307, 240, 241, 0, 241]), (13, [308, 309, 309, 307, 0, 0, 310, 311, 312, 313, 307, 314, 315, 0, 315])]
private def br_1 : List (Nat × List Nat) := [(5, [0, 316, 317, 318, 33, 0, 0, 34, 35, 319, 318, 245, 246, 246, 246]), (13, [320, 321, 322, 307, 0, 0, 323, 324, 325, 326, 307, 253, 254, 0, 254]), (0, [0, 0, 327, 328, 329, 257, 329, 0, 330, 331, 328, 260, 257, 257, 257]), (7, [261, 0, 332, 333, 334, 261, 334, 0, 0, 335, 333, 265, 261, 261, 261]), (5, [0, 316, 317, 318, 37, 0, 0, 38, 39, 319, 318, 245, 246, 246, 246]), (13, [249, 249, 249, 307, 0, 0, 249, 249, 249, 249, 307, 253, 254, 0, 254]), (0, [0, 0, 327, 328, 329, 257, 329, 0, 330, 331, 328, 260, 257, 257, 257]), (7, [261, 0, 332, 333, 334, 261, 334, 0, 0, 335, 333, 265, 261, 261, 261]), (3, [204, 205, 206, 0, 0, 207, 208, 209, 210, 211, 212, 213, 336, 337, 0]), (4, [163, 42, 165, 43, 0, 0, 0, 167, 168, 338, 170, 170, 44, 172, 75]), (6, [0, 0, 156, 339, 162, 196, 0, 159, 160, 340, 162, 200, 196, 196, 196]), (1, [201, 0, 0, 0, 341, 201, 201, 201, 201, 201, 341, 203, 201, 201, 201]), (14, [342, 343, 344, 345, 0, 346, 347, 348, 349, 350, 45, 223, 0, 74, 0]), (3, [204, 205, 206, 0, 0, 207, 208, 209, 210, 211, 212, 213, 46, 61, 0]), (2, [224, 47, 0, 0, 53, 224, 57, 224, 224, 224, 0, 225, 224, 224, 224]), (6, [0, 0, 156, 226, 226, 48, 0, 227, 228, 229, 226, 230, 49, 231, 232]), (13, [233, 234, 234, 235, 0, 0, 236, 237, 238, 239, 235, 240, 241, 0, 241]), (5, [0, 242, 242, 243, 50, 0, 0, 51, 52, 351, 243, 245, 246, 246, 246]), (13, [247, 248, 248, 235, 0, 0, 249, 250, 251, 252, 235, 253, 254, 0, 254]), (0, [0, 0, 352, 256, 256, 257, 256, 0, 258, 259, 256, 260, 257, 257, 257]), (7, [261, 0, 353, 263, 263, 261, 263, 0, 0, 264, 263, 265, 261, 261, 261]), (5, [0, 266, 267, 243, 54, 0, 0, 55, 56, 268, 243, 245, 246, 246, 246]), (13, [269, 270, 271, 235, 0, 0, 272, 273, 274, 275, 235, 253, 254, 0, 254]), (0, [0, 0, 276, 277, 278, 257, 278, 0, 279, 280, 277, 260, 257, 257, 257]), (7, [261, 0, 281, 282, 283, 261, 283, 0, 0, 284, 282, 265, 261, 261, 261]), (5, [0, 266, 267, 243, 58, 0, 0, 59, 60, 268, 243, 245, 246, 246, 246]), (13, [249, 249, 249, 235, 0, 0, 249, 249, 249, 249, 235, 253, 254, 0, 254]), (0, [0, 0, 276, 277, 278, 257, 278, 0, 279, 280, 277, 260, 257, 257, 257]), (7, [261, 0, 281, 282, 283, 261, 283, 0, 0, 284, 282, 265, 261, 261, 261]), (12, [296, 354, 355, 356, 300, 0, 357, 302, 303, 304, 62, 294, 0, 0, 295]), (2, [224, 63, 0, 0, 66, 224, 70, 224, 224, 224, 0, 225, 224, 224, 224]), (6, [0, 0, 156, 226, 226, 64, 0, 227, 228, 229, 226, 230, 65, 231, 306])]
private def br_2 : List (Nat × List Nat) := [(13, [233, 234, 234, 307, 0, 0, 236, 237, 238, 239, 307, 240, 241, 0, 241]), (13, [308, 309, 309, 307, 0, 0, 310, 311, 312, 313, 307, 314, 315, 0, 315]), (5, [0, 316, 317, 318, 67, 0, 0, 68, 69, 319, 318, 245, 246, 246, 246]), (13, [320, 321, 322, 307, 0, 0, 323, 324, 325, 326, 307, 253, 254, 0, 254]), (0, [0, 0, 327, 328, 329, 257, 329, 0, 330, 331, 328, 260, 257, 257, 257]), (7, [261, 0, 332, 333, 334, 261, 334, 0, 0, 335, 333, 265, 261, 261, 261]), (5, [0, 316, 317, 318, 71, 0, 0, 72, 73, 319, 318, 245, 246, 246, 246]), (13, [249, 249, 249, 307, 0, 0, 249, 249, 249, 249, 307, 253, 254, 0, 254]), (0, [0, 0, 327, 328, 329, 257, 329, 0, 330, 331, 328, 260, 257, 257, 257]), (7, [261, 0, 332, 333, 334, 261, 334, 0, 0, 335, 333, 265, 261, 261, 261]), (12, [358, 354, 355, 356, 359, 0, 357, 360, 361, 362, 359, 294, 0, 0, 295]), (3, [204, 205, 206, 0, 0, 207, 208, 209, 210, 211, 212, 213, 336, 337, 0]), (4, [163, 363, 364, 365, 0, 0, 0, 167, 168, 169, 365, 366, 77, 367, 136]), (10, [368, 177, 178, 0, 78, 369, 370, 371, 182, 183, 0, 0, 184, 185, 107]), (14, [372, 215, 373, 217, 0, 374, 372, 372, 372, 372, 79, 223, 0, 106, 0]), (3, [204, 205, 206, 0, 0, 207, 375, 209, 210, 211, 212, 213, 80, 93, 0]), (2, [224, 81, 0, 0, 85, 224, 89, 224, 224, 224, 0, 225, 224, 224, 224]), (6, [0, 0, 193, 226, 226, 82, 0, 227, 228, 229, 226, 230, 83, 231, 232]), (13, [233, 234, 234, 235, 0, 0, 376, 237, 238, 239, 235, 240, 241, 0, 241]), (13, [84, 377, 377, 235, 0, 0, 310, 378, 379, 380, 235, 314, 315, 0, 315]), (5, [0, 381, 382, 249, 249, 0, 0, 383, 384, 385, 249, 386, 246, 246, 246]), (5, [0, 266, 267, 243, 86, 0, 0, 87, 88, 268, 243, 245, 246, 246, 246]), (13, [387, 270, 271, 235, 0, 0, 387, 387, 387, 387, 235, 253, 254, 0, 254]), (0, [0, 0, 276, 277, 278, 257, 278, 0, 279, 280, 277, 260, 257, 257, 257]), (7, [261, 0, 281, 282, 283, 261, 283, 0, 0, 284, 282, 265, 261, 261, 261]), (5, [0, 266, 267, 243, 90, 0, 0, 91, 92, 268, 243, 245, 246, 246, 246]), (13, [249, 249, 249, 235, 0, 0, 249, 249, 249, 249, 235, 253, 254, 0, 254]), (0, [0, 0, 276, 277, 278, 257, 278, 0, 279, 280, 277, 260, 257, 257, 257]), (7, [261, 0, 281, 282, 283, 261, 283, 0, 0, 284, 282, 265, 261, 261, 261]), (2, [224, 94, 0, 0, 97, 224, 102, 224, 224, 224, 0, 225, 224, 224, 224]), (6, [0, 0, 193, 226, 226, 95, 0, 227, 228, 229, 226, 230, 96, 231, 306]), (13, [233, 234, 234, 307, 0, 0, 376, 237, 238, 239, 307, 240, 241, 0, 241])]
private def br_3 : List (Nat × List Nat) := [(13, [308, 377, 377, 307, 0, 0, 310, 378, 379, 380, 307, 314, 315, 0, 315]), (12, [388, 389, 390, 299, 300, 0, 301, 391, 392, 393, 98, 294, 0, 0, 295]), (5, [0, 316, 317, 318, 99, 0, 0, 100, 101, 319, 318, 245, 246, 246, 246]), (13, [387, 321, 322, 307, 0, 0, 387, 387, 387, 387, 307, 253, 254, 0, 254]), (0, [0, 0, 327, 328, 329, 257, 329, 0, 330, 331, 328, 260, 257, 257, 257]), (7, [261, 0, 332, 333, 334, 261, 334, 0, 0, 335, 333, 265, 261, 261, 261]), (5, [0, 316, 317, 318, 103, 0, 0, 104, 105, 319, 318, 245, 246, 246, 246]), (13, [249, 249, 249, 307, 0, 0, 249, 249, 249, 249, 307, 253, 254, 0, 254]), (0, [0, 0, 327, 328, 329, 257, 329, 0, 330, 331, 328, 260, 257, 257, 257]), (7, [261, 0, 332, 333, 334, 261, 334, 0, 0, 335, 333, 265, 261, 261, 261]), (12, [285, 394, 395, 396, 396, 0, 301, 291, 292, 397, 396, 294, 0, 0, 295]), (14, [372, 343, 398, 345, 0, 374, 372, 372, 372, 372, 108, 223, 0, 135, 0]), (3, [204, 205, 206, 0, 0, 207, 375, 209, 210, 211, 212, 213, 109, 122, 0]), (2, [224, 110, 0, 0, 114, 224, 118, 224, 224, 224, 0, 225, 224, 224, 224]), (6, [0, 0, 156, 226, 226, 111, 0, 227, 228, 229, 226, 230, 112, 231, 232]), (13, [233, 234, 234, 235, 0, 0, 399, 237, 238, 239, 235, 240, 241, 0, 241]), (13, [113, 377, 377, 235, 0, 0, 310, 378, 379, 380, 235, 314, 315, 0, 315]), (5, [0, 381, 382, 249, 249, 0, 0, 400, 401, 402, 249, 386, 246, 246, 246]), (5, [0, 266, 267, 243, 115, 0, 0, 116, 117, 268, 243, 245, 246, 246, 246]), (13, [387, 270, 271, 235, 0, 0, 387, 387, 387, 387, 235, 253, 254, 0, 254]), (0, [0, 0, 276, 277, 278, 257, 278, 0, 279, 280, 277, 260, 257, 257, 257]), (7, [261, 0, 281, 282, 283, 261, 283, 0, 0, 284, 282, 265, 261, 261, 261]), (5, [0, 266, 267, 243, 119, 0, 0, 120, 121, 268, 243, 245, 246, 246, 246]), (13, [249, 249, 249, 235, 0, 0, 249, 249, 249, 249, 235, 253, 254, 0, 254]), (0, [0, 0, 276, 277, 278, 257, 278, 0, 279, 280, 277, 260, 257, 257, 257]), (7, [261, 0, 281, 282, 283, 261, 283, 0, 0, 284, 282, 265, 261, 261, 261]), (2, [224, 123, 0, 0, 126, 224, 131, 224, 224, 224, 0, 225, 224, 224, 224]), (6, [0, 0, 156, 226, 226, 124, 0, 227, 228, 229, 226, 230, 125, 231, 306]), (13, [233, 234, 234, 307, 0, 0, 399, 237, 238, 239, 307, 240, 241, 0, 241]), (13, [308, 377, 377, 307, 0, 0, 310, 378, 379, 380, 307, 314, 315, 0, 315]), (12, [388, 389, 390, 356, 300, 0, 357, 391, 392, 393, 127, 294, 0, 0, 295]), (5, [0, 316, 317, 318, 128, 0, 0, 129, 130, 319, 318, 245, 246, 246, 246])]
private def br_4 : List (Nat × List Nat) := [(13, [387, 321, 322, 307, 0, 0, 387, 387, 387, 387, 307, 253, 254, 0, 254]), (0, [0, 0, 327, 328, 329, 257, 329, 0, 330, 331, 328, 260, 257, 257, 257]), (7, [261, 0, 332, 333, 334, 261, 334, 0, 0, 335, 333, 265, 261, 261, 261]), (5, [0, 316, 317, 318, 132, 0, 0, 133, 134, 319, 318, 245, 246, 246, 246]), (13, [249, 249, 249, 307, 0, 0, 249, 249, 249, 249, 307, 253, 254, 0, 254]), (0, [0, 0, 327, 328, 329, 257, 329, 0, 330, 331, 328, 260, 257, 257, 257]), (7, [261, 0, 332, 333, 334, 261, 334, 0, 0, 335, 333, 265, 261, 261, 261]), (12, [358, 394, 395, 396, 396, 0, 357, 360, 361, 403, 396, 294, 0, 0, 295]), (3, [204, 205, 206, 0, 0, 207, 375, 209, 210, 211, 212, 213, 336, 337, 0]), (2, [224, 138, 0, 0, 142, 224, 144, 224, 224, 224, 0, 225, 224, 224, 224]), (3, [404, 139, 140, 0, 0, 405, 141, 406, 407, 408, 409, 410, 411, 412, 0]), (6, [0, 0, 156, 226, 413, 413, 0, 227, 228, 229, 226, 414, 413, 413, 413]), (1, [415, 0, 0, 0, 415, 415, 415, 415, 415, 415, 341, 416, 415, 415, 415]), (4, [417, 418, 418, 419, 0, 0, 0, 420, 421, 422, 419, 423, 375, 424, 375]), (3, [404, 425, 143, 0, 0, 405, 426, 406, 407, 408, 409, 410, 411, 412, 0]), (1, [415, 0, 0, 0, 415, 415, 415, 415, 415, 415, 341, 416, 415, 415, 415]), (3, [404, 425, 145, 0, 0, 405, 146, 406, 407, 408, 409, 410, 411, 412, 0]), (1, [415, 0, 0, 0, 415, 415, 415, 415, 415, 415, 341, 416, 415, 415, 415]), (4, [417, 427, 165, 419, 0, 0, 0, 420, 421, 422, 419, 423, 375, 424, 375])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(3461, 28794), (3076, 29691), (3493, 28762), (3460, 28795), (3332, 28923), (3588, 28923), (3072, 29695), (7589, 16474), (11685, 16474), (3156, 29611), (3078, 28792), (3078, 28784), (3540, 28715), (3412, 28843), (3668, 28843), (3152, 29615), (3477, 28778), (3525, 28698), (3092, 29675), (3143, 28696), (3476, 28779), (3348, 28907), (3604, 28907), (3088, 29679), (3143, 28688), (11280, 21487), (1114, 29601), (3158, 29609), (1114, 31649), (1413, 28794), (1030, 29681), (1028, 29691)]
private def lf_1 : List (Nat × Nat) := [(1445, 28762), (1094, 29617), (1412, 28795), (1284, 28923), (1540, 28923), (5541, 16474), (9637, 16474), (1429, 28778), (1044, 29675), (1428, 28779), (1300, 28907), (1552, 29167), (1040, 29679), (9232, 21487), (1108, 29611), (1046, 28776), (1104, 29615), (1050, 28768), (1492, 28715), (1364, 28843), (1616, 29103), (1050, 30816), (1048, 29667), (1106, 29613), (1048, 31715), (1035, 28688), (1034, 29681), (1036, 29681), (1067, 28688), (1098, 29617), (1162, 28688), (1292, 28688)]
private def lf_2 : List (Nat × Nat) := [(1546, 28688), (1032, 29681), (3080, 29681), (13328, 17295), (1461, 16394), (1969, 16396), (1079, 16392), (13328, 17391), (1461, 16458), (13328, 17294), (13328, 17166), (1461, 16906), (1083, 18432), (1114, 29605), (1114, 31653), (1112, 29607), (2008, 28711), (1880, 28839), (1624, 29095), (3160, 29607), (9304, 21415), (5163, 16464), (1144, 29575), (1144, 28678), (13320, 17399), (1977, 28742), (1144, 29574), (1144, 29446), (1144, 29190), (1144, 30720), (1144, 28672), (2009, 28710)]
private def lf_3 : List (Nat × Nat) := [(5160, 17367), (1493, 29226), (1114, 30752), (1114, 28704), (1080, 29575), (1080, 28678), (1080, 29639), (1080, 29574), (1080, 29446), (1080, 29190), (1080, 30720), (1080, 28672), (1109, 29610), (1113, 29606), (1114, 28705), (1881, 28838), (1625, 29094), (1114, 30753), (1114, 28833), (1237, 29482), (1241, 29478), (1753, 28966), (1114, 30881), (5162, 17365), (5164, 17361), (5674, 16853), (13323, 16432), (13322, 17397), (13324, 17393), (13386, 17333), (13450, 16432), (13580, 16432)]
private def lf_4 : List (Nat × Nat) := [(13834, 16885), (5290, 16469), (5161, 16470), (5290, 16465), (5290, 17237), (5290, 16981), (5930, 16597), (5289, 16470), (5420, 16593), (5420, 17105), (5525, 24682), (5130, 25585), (5132, 25585), (5128, 25585), (5136, 25583), (5194, 25521), (5524, 24683), (5396, 24811), (1461, 21002), (1083, 22528), (1083, 20480), (9322, 21393), (1461, 20490), (1969, 20492), (1079, 20488), (9259, 20496), (1461, 20554), (9259, 21392), (9259, 21264), (9259, 21008), (5144, 18432), (9259, 16464)]
private def lf_5 : List (Nat × Nat) := [(9224, 21495), (9227, 20592), (1977, 28678), (1083, 28736), (9354, 20592), (9484, 20592), (9738, 20592), (1083, 30720), (1083, 28672), (9258, 17365), (9260, 17361), (9256, 17367), (9770, 16853), (9227, 20528), (9226, 21493), (9228, 21489), (9290, 21429), (9354, 20528), (9484, 20528), (9738, 20981), (9386, 16469), (9257, 16470), (9386, 16465), (9386, 17237), (9386, 16981), (10026, 16597), (9385, 16470), (9516, 16593), (9516, 17105), (5163, 16400), (9259, 16400), (3600, 29167)]
private def lf_6 : List (Nat × Nat) := [(3094, 28776), (3664, 29103), (3154, 29613), (15376, 17295), (3509, 16394), (4017, 16396), (3127, 16392), (15376, 17391), (3509, 16458), (15376, 17294), (15376, 17166), (3509, 16906), (3541, 29226), (3157, 29610), (3285, 29482), (3509, 20490), (4017, 20492), (3127, 20488), (3509, 20554), (7573, 24682), (7184, 25583), (7572, 24683), (7444, 24811), (3509, 21002), (1050, 29665), (1052, 29665), (1048, 29665), (3096, 29665), (9240, 21473), (1031, 28688), (1063, 28688), (1095, 28688)]
private def lf_7 : List (Nat × Nat) := [(1158, 28688), (13336, 17345), (2033, 16396), (13336, 17377), (1098, 28688), (1461, 28746), (2041, 28678), (1083, 29632), (1083, 29504), (1083, 29248), (1082, 29633), (1084, 29633), (1460, 28683), (1332, 28811), (1588, 28811), (3128, 29639), (1080, 29633), (9322, 21397), (10217, 20502), (9259, 20500), (9259, 21396), (9259, 21268), (9259, 21012), (5146, 25569), (5148, 25569), (5144, 25569), (1461, 21066), (4081, 16396), (3509, 28746), (3508, 28683), (3380, 28811), (3636, 28811)]
private def lf_8 : List (Nat × Nat) := [(3509, 21066), (1929, 28790), (1961, 28758), (1928, 28791), (1800, 28919), (1544, 29175), (1032, 29687), (3080, 29687), (6057, 16470), (10153, 16470), (1034, 28784), (1034, 30832), (1036, 29683), (1036, 31731), (1945, 28774), (1993, 28694), (1048, 29671), (1944, 28775), (1816, 28903), (1560, 29159), (3096, 29671), (9240, 21479), (1034, 29685), (1098, 29621), (1050, 29669)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 147 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 147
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 11 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 14

private def g_s2 : Graph := extend g_s1 9 4

private def g_s3 : Graph := extend g_s2 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 7 (extend g_s3 4 3) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 4 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 9 (extend g_s4 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 26 (extend g_s4 3 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1035) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1034) (b := 29681) sub' (by decide)
  · exact good_sound (a := 1036) (b := 29681) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1067) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1098) (b := 29617) sub' (by decide)
  · exact good_sound (a := 1162) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1292) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1546) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1032) (b := 29681) sub' (by decide)
  · exact good_sound (a := 3080) (b := 29681) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_4
  · exact sound deg 6 26 _ sub' cert_5
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 40 (extend g_s3 4 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1429) (b := 28778) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact good_sound (a := 1044) (b := 29675) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1428) (b := 28779) sub' (by decide)
  · exact good_sound (a := 1300) (b := 28907) sub' (by decide)
  · exact good_sound (a := 1552) (b := 29167) sub' (by decide)
  · exact good_sound (a := 1040) (b := 29679) sub' (by decide)
  · exact good_sound (a := 3088) (b := 29679) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 9232) (b := 21487) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_6

private def g_s5 : Graph := extend g_s2 10 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 42 (extend g_s5 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 43 (extend g_s5 4 3) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 12

private def g_s7 : Graph := extend g_s6 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 46 (extend g_s7 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 61 (extend g_s7 3 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1035) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1034) (b := 29681) sub' (by decide)
  · exact good_sound (a := 1036) (b := 29681) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1067) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1098) (b := 29617) sub' (by decide)
  · exact good_sound (a := 1162) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1292) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1546) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1032) (b := 29681) sub' (by decide)
  · exact good_sound (a := 3080) (b := 29681) sub' (by decide)
  · exact sound deg 5 46 _ sub' cert_9
  · exact sound deg 5 61 _ sub' cert_10
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 74 (extend g_s6 14 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15376) (b := 17295) sub' (by decide)
  · exact good_sound (a := 3509) (b := 16394) sub' (by decide)
  · exact good_sound (a := 4017) (b := 16396) sub' (by decide)
  · exact good_sound (a := 3127) (b := 16392) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 15376) (b := 17391) sub' (by decide)
  · exact good_sound (a := 3509) (b := 16458) sub' (by decide)
  · exact good_sound (a := 15376) (b := 17294) sub' (by decide)
  · exact good_sound (a := 15376) (b := 17166) sub' (by decide)
  · exact good_sound (a := 3509) (b := 16906) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 1083) (b := 18432) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 74 _ sub' cert_11
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 75 (extend g_s5 4 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3477) (b := 28778) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_7
  · exact good_sound (a := 3092) (b := 29675) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3476) (b := 28779) sub' (by decide)
  · exact good_sound (a := 3348) (b := 28907) sub' (by decide)
  · exact good_sound (a := 3600) (b := 29167) sub' (by decide)
  · exact good_sound (a := 3088) (b := 29679) sub' (by decide)
  · exact good_sound (a := 3088) (b := 29679) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 11280) (b := 21487) sub' (by decide)
  · exact sound deg 2 75 _ sub' cert_12

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1413) (b := 28794) sub' (by decide)
  · exact good_sound (a := 1030) (b := 29681) sub' (by decide)
  · exact good_sound (a := 1028) (b := 29691) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 1445) (b := 28762) sub' (by decide)
  · exact good_sound (a := 1094) (b := 29617) sub' (by decide)
  · exact good_sound (a := 1412) (b := 28795) sub' (by decide)
  · exact good_sound (a := 1284) (b := 28923) sub' (by decide)
  · exact good_sound (a := 1540) (b := 28923) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5541) (b := 16474) sub' (by decide)
  · exact good_sound (a := 9637) (b := 16474) sub' (by decide)
  · exact node_5 deg sub'

private def g_s8 : Graph := extend g_s1 9 6

private def g_s9 : Graph := extend g_s8 4 12

private def g_s10 : Graph := extend g_s9 10 4

private def g_s11 : Graph := extend g_s10 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 80 (extend g_s11 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 93 (extend g_s11 3 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1035) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1034) (b := 29681) sub' (by decide)
  · exact good_sound (a := 1036) (b := 29681) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1067) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1098) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1162) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1292) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1546) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1032) (b := 29681) sub' (by decide)
  · exact good_sound (a := 3080) (b := 29681) sub' (by decide)
  · exact sound deg 5 80 _ sub' cert_13
  · exact sound deg 5 93 _ sub' cert_14
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 106 (extend g_s10 14 13) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact good_sound (a := 1461) (b := 16394) sub' (by decide)
  · exact good_sound (a := 2033) (b := 16396) sub' (by decide)
  · exact good_sound (a := 1079) (b := 16392) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13336) (b := 17377) sub' (by decide)
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 1083) (b := 18432) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 106 _ sub' cert_15
  · exact absurd rfl hne

private def g_s12 : Graph := extend g_s9 10 14

private def g_s13 : Graph := extend g_s12 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 109 (extend g_s13 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 122 (extend g_s13 3 13) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1035) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1034) (b := 29681) sub' (by decide)
  · exact good_sound (a := 1036) (b := 29681) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1067) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1098) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1162) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1292) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1546) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1032) (b := 29681) sub' (by decide)
  · exact good_sound (a := 3080) (b := 29681) sub' (by decide)
  · exact sound deg 5 109 _ sub' cert_16
  · exact sound deg 5 122 _ sub' cert_17
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 135 (extend g_s12 14 13) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact good_sound (a := 3509) (b := 16394) sub' (by decide)
  · exact good_sound (a := 4081) (b := 16396) sub' (by decide)
  · exact good_sound (a := 3127) (b := 16392) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13336) (b := 17377) sub' (by decide)
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact good_sound (a := 13336) (b := 17345) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 1083) (b := 18432) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 135 _ sub' cert_18
  · exact absurd rfl hne

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1031) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1030) (b := 29681) sub' (by decide)
  · exact good_sound (a := 1028) (b := 29691) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 1063) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1095) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1158) (b := 28688) sub' (by decide)
  · exact good_sound (a := 1284) (b := 28923) sub' (by decide)
  · exact good_sound (a := 1540) (b := 28923) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5541) (b := 16474) sub' (by decide)
  · exact good_sound (a := 9637) (b := 16474) sub' (by decide)
  · exact node_12 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 136 (extend g_s8 4 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3477) (b := 28778) sub' (by decide)
  · exact good_sound (a := 1050) (b := 29665) sub' (by decide)
  · exact good_sound (a := 1052) (b := 29665) sub' (by decide)
  · exact good_sound (a := 1048) (b := 29665) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3476) (b := 28779) sub' (by decide)
  · exact good_sound (a := 3348) (b := 28907) sub' (by decide)
  · exact good_sound (a := 3604) (b := 28907) sub' (by decide)
  · exact good_sound (a := 1048) (b := 29665) sub' (by decide)
  · exact good_sound (a := 3096) (b := 29665) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 9240) (b := 21473) sub' (by decide)
  · exact sound deg 2 136 _ sub' cert_19

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 137 (extend g_s1 9 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1114) (b := 29601) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3158) (b := 29609) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1114) (b := 29601) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 1114) (b := 29601) sub' (by decide)
  · exact good_sound (a := 1114) (b := 29601) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 137 _ sub' cert_20
  · exact good_sound (a := 1114) (b := 31649) sub' (by decide)
  · exact good_sound (a := 1114) (b := 29601) sub' (by decide)
  · exact good_sound (a := 1114) (b := 29601) sub' (by decide)
  · exact good_sound (a := 1114) (b := 29601) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3461) (b := 28794) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 3076) (b := 29691) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3493) (b := 28762) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 3460) (b := 28795) sub' (by decide)
  · exact good_sound (a := 3332) (b := 28923) sub' (by decide)
  · exact good_sound (a := 3588) (b := 28923) sub' (by decide)
  · exact good_sound (a := 3072) (b := 29695) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7589) (b := 16474) sub' (by decide)
  · exact good_sound (a := 11685) (b := 16474) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30074

theorem PEqualNP.Outside.L_lib_30074 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 14], [5, 6], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 13], [4, 5], [4, 12]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30074.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

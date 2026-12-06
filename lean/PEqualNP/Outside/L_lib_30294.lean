import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30294

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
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
  a.testBit 2 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 142, 0, 0, 142, 88, 142, 143, 144, 145, 0, 142, 142, 121, 142]), (1, [2, 0, 0, 26, 146, 50, 146, 147, 148, 149, 0, 146, 146, 72, 146]), (2, [150, 3, 0, 0, 4, 151, 7, 152, 153, 154, 155, 0, 8, 156, 21]), (9, [157, 0, 0, 157, 157, 157, 157, 157, 157, 0, 158, 157, 157, 157, 157]), (3, [5, 159, 160, 0, 0, 0, 161, 162, 163, 164, 165, 166, 167, 6, 168]), (13, [0, 169, 170, 170, 171, 171, 0, 172, 173, 174, 175, 171, 171, 0, 176]), (5, [177, 178, 179, 179, 180, 0, 0, 181, 182, 183, 184, 180, 180, 0, 185]), (13, [0, 186, 170, 170, 187, 170, 0, 172, 173, 174, 175, 187, 187, 0, 188]), (13, [0, 189, 170, 170, 190, 170, 0, 172, 173, 174, 175, 190, 9, 0, 191]), (3, [171, 192, 160, 0, 0, 0, 193, 162, 163, 164, 165, 194, 10, 20, 195]), (4, [196, 196, 11, 197, 0, 0, 198, 196, 196, 196, 196, 199, 0, 19, 200]), (11, [201, 201, 12, 0, 0, 202, 203, 201, 201, 201, 201, 0, 202, 202, 204]), (5, [13, 205, 179, 179, 206, 0, 0, 181, 182, 183, 184, 206, 16, 0, 207]), (14, [0, 0, 208, 208, 209, 14, 209, 210, 211, 212, 213, 209, 209, 214, 0]), (12, [215, 215, 216, 217, 218, 0, 0, 215, 215, 215, 215, 218, 0, 219, 15]), (6, [0, 220, 221, 221, 222, 221, 0, 223, 224, 225, 226, 222, 222, 227, 0]), (12, [228, 17, 216, 217, 229, 0, 0, 230, 231, 232, 233, 229, 0, 234, 18]), (14, [0, 0, 215, 215, 235, 215, 215, 236, 237, 238, 239, 235, 235, 240, 0]), (6, [0, 220, 221, 221, 241, 221, 0, 223, 224, 225, 226, 241, 241, 242, 0]), (5, [243, 205, 244, 244, 206, 0, 0, 245, 246, 247, 248, 206, 249, 0, 207]), (5, [250, 205, 179, 179, 180, 0, 0, 181, 182, 183, 184, 180, 180, 0, 207]), (6, [0, 251, 22, 252, 241, 252, 0, 253, 254, 255, 256, 241, 241, 252, 0]), (9, [257, 0, 0, 257, 257, 257, 257, 257, 257, 0, 258, 257, 257, 257, 23]), (12, [221, 221, 24, 259, 260, 0, 0, 221, 221, 221, 221, 260, 0, 261, 221]), (13, [0, 262, 170, 170, 263, 170, 0, 172, 173, 174, 175, 263, 263, 0, 25]), (14, [0, 0, 264, 265, 235, 265, 235, 266, 267, 268, 269, 235, 235, 265, 0]), (2, [150, 27, 0, 0, 28, 151, 31, 152, 153, 154, 155, 0, 32, 156, 45]), (9, [157, 0, 0, 157, 157, 157, 157, 157, 157, 0, 158, 157, 157, 157, 157]), (3, [29, 159, 160, 0, 0, 0, 161, 162, 163, 164, 270, 166, 167, 30, 168]), (13, [0, 169, 170, 170, 171, 171, 0, 172, 173, 174, 271, 171, 171, 0, 176]), (5, [177, 178, 179, 179, 180, 0, 0, 181, 182, 183, 272, 180, 180, 0, 185]), (13, [0, 186, 170, 170, 187, 170, 0, 172, 173, 174, 273, 187, 187, 0, 188])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 189, 170, 170, 190, 170, 0, 172, 173, 174, 274, 190, 33, 0, 191]), (3, [171, 192, 160, 0, 0, 0, 193, 162, 163, 164, 275, 194, 34, 44, 195]), (4, [196, 196, 35, 197, 0, 0, 198, 196, 196, 196, 196, 199, 0, 43, 200]), (11, [201, 201, 36, 0, 0, 202, 203, 201, 201, 201, 201, 0, 202, 202, 204]), (5, [37, 205, 179, 179, 206, 0, 0, 181, 182, 183, 276, 206, 40, 0, 207]), (14, [0, 0, 208, 208, 209, 38, 209, 210, 211, 212, 277, 209, 209, 214, 0]), (12, [215, 215, 216, 217, 218, 0, 0, 215, 215, 215, 215, 218, 0, 219, 39]), (6, [0, 220, 221, 221, 222, 221, 0, 223, 224, 225, 278, 222, 222, 227, 0]), (12, [228, 41, 216, 217, 229, 0, 0, 230, 231, 232, 279, 229, 0, 234, 42]), (14, [0, 0, 215, 215, 235, 215, 215, 236, 237, 238, 280, 235, 235, 240, 0]), (6, [0, 220, 221, 221, 241, 221, 0, 223, 224, 225, 278, 241, 241, 242, 0]), (5, [243, 205, 244, 244, 206, 0, 0, 245, 246, 247, 281, 206, 249, 0, 207]), (5, [250, 205, 179, 179, 180, 0, 0, 181, 182, 183, 282, 180, 180, 0, 207]), (6, [0, 251, 46, 252, 241, 252, 0, 253, 254, 255, 256, 241, 241, 252, 0]), (9, [257, 0, 0, 257, 257, 257, 257, 257, 257, 0, 258, 257, 257, 257, 47]), (12, [221, 221, 48, 259, 260, 0, 0, 221, 221, 221, 221, 260, 0, 261, 221]), (13, [0, 262, 170, 170, 263, 170, 0, 172, 173, 174, 283, 263, 263, 0, 49]), (14, [0, 0, 264, 265, 235, 265, 235, 266, 267, 268, 284, 235, 235, 265, 0]), (2, [150, 51, 0, 0, 52, 151, 53, 152, 153, 154, 155, 0, 54, 156, 66]), (9, [157, 0, 0, 157, 157, 157, 157, 157, 157, 0, 158, 157, 157, 157, 157]), (3, [285, 159, 160, 0, 0, 0, 161, 162, 163, 164, 165, 166, 167, 286, 168]), (13, [0, 186, 170, 170, 187, 170, 0, 172, 173, 174, 273, 187, 187, 0, 188]), (3, [285, 287, 160, 0, 0, 0, 288, 162, 163, 164, 165, 289, 55, 286, 290]), (13, [0, 291, 170, 170, 292, 170, 0, 172, 173, 174, 274, 292, 56, 0, 293]), (4, [196, 196, 57, 197, 0, 0, 198, 196, 196, 196, 196, 199, 0, 65, 200]), (11, [202, 202, 58, 0, 0, 202, 202, 202, 202, 202, 202, 0, 202, 202, 202]), (5, [59, 294, 179, 179, 206, 0, 0, 181, 182, 183, 276, 206, 62, 0, 295]), (14, [0, 0, 208, 208, 209, 60, 209, 210, 211, 212, 213, 209, 209, 214, 0]), (12, [215, 215, 216, 217, 218, 0, 0, 215, 215, 215, 215, 218, 0, 219, 61]), (6, [0, 296, 221, 221, 222, 221, 0, 223, 224, 225, 297, 222, 222, 227, 0]), (12, [298, 63, 216, 217, 229, 0, 0, 230, 231, 232, 233, 229, 0, 234, 64]), (14, [0, 0, 215, 215, 235, 215, 215, 236, 237, 238, 213, 235, 235, 240, 0])]
private def br_2 : List (Nat × List Nat) := [(6, [0, 296, 221, 221, 241, 221, 0, 223, 224, 225, 297, 241, 241, 242, 0]), (5, [243, 294, 244, 244, 206, 0, 0, 245, 246, 247, 276, 206, 249, 0, 295]), (6, [0, 251, 67, 252, 241, 252, 0, 253, 254, 255, 256, 241, 241, 252, 0]), (3, [285, 299, 160, 0, 0, 0, 300, 162, 163, 164, 165, 301, 302, 286, 68]), (9, [303, 0, 0, 257, 303, 303, 303, 303, 303, 0, 304, 303, 303, 303, 69]), (12, [221, 221, 70, 259, 260, 0, 0, 221, 221, 221, 221, 260, 0, 261, 221]), (13, [0, 262, 170, 170, 195, 170, 0, 172, 173, 174, 283, 195, 195, 0, 71]), (14, [0, 0, 264, 305, 235, 265, 235, 266, 267, 268, 306, 235, 235, 265, 0]), (5, [307, 73, 244, 244, 75, 0, 0, 245, 246, 247, 248, 77, 78, 0, 85]), (2, [150, 74, 0, 0, 178, 151, 308, 152, 153, 154, 155, 0, 205, 156, 309]), (9, [157, 0, 0, 157, 157, 157, 157, 157, 157, 0, 158, 157, 157, 157, 157]), (2, [150, 310, 0, 0, 76, 151, 311, 152, 153, 154, 155, 0, 312, 156, 313]), (3, [285, 314, 160, 0, 0, 0, 315, 162, 163, 164, 165, 316, 206, 180, 317]), (2, [150, 310, 0, 0, 318, 151, 311, 152, 153, 154, 155, 0, 312, 156, 313]), (2, [150, 310, 0, 0, 79, 151, 311, 152, 153, 154, 155, 0, 80, 156, 313]), (3, [285, 314, 160, 0, 0, 0, 315, 162, 163, 164, 165, 319, 167, 180, 317]), (3, [285, 314, 160, 0, 0, 0, 315, 162, 163, 164, 165, 320, 81, 180, 317]), (4, [249, 249, 82, 321, 0, 0, 249, 249, 249, 249, 249, 322, 0, 249, 249]), (11, [323, 323, 83, 0, 0, 202, 323, 323, 323, 323, 323, 0, 202, 323, 323]), (13, [0, 291, 170, 170, 292, 170, 0, 172, 173, 174, 274, 292, 84, 0, 293]), (12, [298, 324, 216, 217, 229, 0, 0, 325, 326, 327, 233, 229, 0, 234, 328]), (14, [0, 0, 329, 329, 235, 329, 235, 330, 331, 332, 333, 235, 235, 86, 0]), (2, [150, 334, 0, 0, 185, 151, 335, 152, 153, 154, 155, 0, 207, 156, 87]), (13, [0, 336, 170, 170, 263, 170, 0, 172, 173, 174, 337, 263, 263, 0, 265]), (2, [150, 89, 0, 0, 90, 151, 91, 152, 153, 154, 93, 0, 94, 156, 114]), (9, [157, 0, 0, 157, 157, 157, 157, 157, 157, 0, 158, 157, 157, 157, 157]), (3, [338, 159, 160, 0, 0, 0, 161, 162, 163, 164, 270, 166, 167, 339, 168]), (13, [0, 186, 92, 187, 187, 187, 0, 340, 341, 342, 273, 187, 187, 0, 188]), (9, [343, 0, 0, 344, 343, 344, 343, 343, 343, 0, 345, 343, 343, 344, 343]), (1, [155, 0, 0, 155, 155, 155, 155, 155, 155, 155, 0, 155, 155, 155, 155]), (3, [338, 287, 160, 0, 0, 0, 288, 162, 163, 164, 346, 289, 95, 339, 290]), (13, [0, 347, 96, 190, 292, 292, 0, 348, 349, 350, 351, 292, 97, 0, 352])]
private def br_3 : List (Nat × List Nat) := [(9, [343, 0, 0, 353, 343, 354, 343, 343, 343, 0, 355, 343, 343, 354, 343]), (4, [356, 357, 98, 197, 0, 0, 358, 359, 360, 361, 362, 199, 0, 113, 363]), (11, [202, 202, 99, 0, 0, 202, 202, 202, 202, 202, 202, 0, 202, 202, 202]), (5, [100, 364, 104, 312, 206, 0, 0, 365, 366, 367, 368, 206, 105, 0, 369]), (14, [0, 0, 208, 208, 209, 101, 209, 210, 211, 212, 103, 209, 209, 214, 0]), (12, [370, 371, 216, 217, 218, 0, 0, 230, 231, 232, 372, 218, 0, 219, 102]), (6, [0, 373, 302, 302, 222, 374, 0, 375, 376, 377, 378, 222, 222, 227, 0]), (1, [213, 0, 0, 277, 379, 213, 379, 380, 381, 382, 0, 379, 379, 307, 379]), (9, [383, 0, 0, 353, 383, 354, 383, 383, 383, 0, 355, 383, 383, 384, 383]), (9, [354, 0, 0, 353, 354, 354, 106, 354, 354, 0, 355, 354, 107, 354, 111]), (12, [370, 385, 216, 217, 229, 0, 0, 230, 231, 232, 386, 229, 0, 234, 387]), (12, [388, 108, 216, 217, 229, 0, 0, 389, 390, 391, 109, 229, 0, 234, 110]), (14, [0, 0, 208, 208, 235, 371, 235, 266, 267, 268, 392, 235, 235, 371, 0]), (1, [233, 0, 0, 279, 146, 233, 146, 147, 148, 149, 0, 146, 146, 233, 146]), (6, [0, 393, 394, 394, 241, 394, 0, 395, 396, 397, 398, 241, 241, 399, 0]), (12, [370, 385, 216, 217, 229, 0, 0, 230, 231, 232, 386, 229, 0, 234, 112]), (6, [0, 393, 394, 394, 241, 394, 0, 395, 396, 377, 398, 241, 241, 399, 0]), (5, [243, 364, 400, 312, 206, 0, 0, 365, 366, 367, 368, 206, 400, 0, 369]), (6, [0, 251, 115, 252, 241, 252, 0, 253, 254, 255, 256, 241, 241, 252, 0]), (3, [338, 299, 160, 0, 0, 0, 300, 162, 163, 164, 401, 301, 302, 339, 116]), (9, [303, 0, 0, 257, 303, 303, 303, 303, 303, 0, 304, 303, 303, 303, 117]), (12, [394, 402, 118, 259, 260, 0, 0, 394, 394, 394, 403, 260, 0, 404, 394]), (13, [0, 262, 343, 343, 195, 343, 0, 405, 406, 407, 283, 195, 195, 0, 119]), (14, [0, 0, 264, 305, 235, 408, 235, 266, 267, 268, 120, 235, 235, 409, 0]), (1, [269, 0, 0, 284, 146, 306, 146, 147, 148, 149, 0, 146, 146, 306, 146]), (2, [150, 122, 0, 0, 123, 151, 125, 152, 153, 154, 126, 0, 127, 156, 134]), (9, [157, 0, 0, 157, 157, 157, 157, 157, 157, 0, 158, 157, 157, 157, 157]), (3, [338, 159, 160, 0, 0, 0, 161, 162, 163, 164, 270, 166, 167, 124, 168]), (5, [410, 178, 244, 244, 180, 0, 0, 245, 246, 247, 411, 180, 180, 0, 185]), (5, [410, 308, 244, 244, 311, 0, 0, 245, 246, 247, 412, 311, 311, 0, 335]), (1, [155, 0, 0, 155, 155, 155, 155, 155, 155, 155, 0, 155, 155, 155, 155]), (5, [410, 205, 244, 244, 312, 0, 0, 245, 246, 247, 276, 312, 128, 0, 207])]
private def br_4 : List (Nat × List Nat) := [(3, [338, 314, 160, 0, 0, 0, 315, 162, 163, 164, 413, 320, 129, 180, 317]), (4, [249, 249, 130, 321, 0, 0, 249, 249, 249, 249, 249, 322, 0, 249, 249]), (11, [323, 323, 131, 0, 0, 202, 323, 323, 323, 323, 323, 0, 202, 323, 323]), (13, [0, 347, 132, 190, 292, 292, 0, 348, 349, 350, 351, 292, 133, 0, 352]), (9, [343, 0, 0, 353, 343, 354, 343, 343, 343, 0, 355, 343, 343, 354, 343]), (12, [370, 414, 216, 217, 229, 0, 0, 415, 416, 417, 418, 229, 0, 234, 419]), (5, [410, 309, 244, 244, 313, 0, 0, 245, 246, 247, 420, 313, 313, 0, 135]), (6, [0, 421, 136, 252, 241, 252, 0, 422, 423, 424, 425, 241, 241, 426, 0]), (9, [427, 0, 0, 257, 427, 257, 427, 427, 427, 0, 428, 427, 427, 429, 137]), (3, [338, 430, 160, 0, 0, 0, 431, 162, 163, 164, 432, 301, 433, 434, 138]), (12, [261, 261, 139, 259, 260, 0, 0, 261, 261, 261, 261, 260, 0, 261, 261]), (13, [0, 262, 343, 343, 195, 343, 0, 405, 406, 407, 283, 195, 195, 0, 140]), (14, [0, 0, 264, 305, 235, 329, 235, 266, 267, 268, 141, 235, 235, 435, 0]), (1, [269, 0, 0, 284, 146, 306, 146, 147, 148, 149, 0, 146, 146, 333, 146])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(8365, 23634), (8493, 24274), (8365, 24402), (8365, 24146), (8365, 22610), (8493, 23250), (8365, 23378), (8365, 23122), (133, 31866), (8357, 23642), (132, 32635), (260, 32507), (516, 32251), (1028, 31739), (8325, 23674), (6, 31737), (6, 32761), (245, 3082), (12, 32755), (8373, 19530), (140, 32627), (268, 32499), (524, 32243), (1036, 31731), (245, 2056), (8373, 23626), (245, 19466), (4309, 11306), (8236, 24531), (141, 14384), (8364, 24403), (8492, 24275)]
private def lf_1 : List (Nat × Nat) := [(8748, 24019), (9260, 23507), (4309, 27690), (181, 27722), (4309, 3114), (44, 24531), (8333, 6192), (172, 24403), (300, 24275), (556, 24019), (1068, 23507), (4309, 19498), (197, 15418), (197, 14392), (197, 31802), (4293, 11322), (4293, 10296), (4293, 27706), (14, 14384), (205, 14384), (12324, 2056), (16398, 14384), (12332, 3987), (12324, 2072), (12332, 20435), (237, 2064), (12332, 20371), (28, 3971), (28, 32739), (28, 20419), (28, 20355), (4293, 3130)]
private def lf_2 : List (Nat × Nat) := [(4301, 2096), (4293, 19514), (20556, 12211), (173, 22608), (20684, 12083), (20812, 11955), (21068, 11699), (21580, 11187), (173, 30800), (16492, 8083), (4100, 28667), (4108, 28659), (173, 6160), (173, 14352), (20613, 11386), (108, 24467), (173, 6224), (236, 24339), (364, 24211), (620, 23955), (1132, 23443), (173, 14416), (4229, 27770), (237, 6160), (4236, 28531), (4364, 28403), (4620, 28147), (5132, 27635), (237, 14352), (8365, 22608), (16620, 7955), (16748, 7827)]
private def lf_3 : List (Nat × Nat) := [(17004, 7571), (17516, 7059), (24684, 8083), (8365, 6224), (8300, 24467), (4261, 27738), (44, 32723), (172, 32595), (300, 32467), (556, 32211), (1068, 31699), (4140, 28627), (4261, 27722), (16517, 15482), (16390, 14456), (16645, 16122), (16517, 16250), (16517, 15994), (16390, 15480), (16390, 15353), (16390, 16377), (16390, 6168), (108, 6160), (108, 32659), (8238, 23505), (16390, 14392), (16388, 16379), (24620, 8147), (8493, 23248), (8365, 23376), (8365, 23120), (25644, 7123)]
private def lf_4 : List (Nat × Nat) := [(245, 3080), (9268, 2955), (1076, 27595), (197, 15416), (4293, 11320), (1036, 14384), (4293, 3128), (21572, 11195), (5188, 11195), (5124, 27643), (4102, 27768), (5156, 27611), (5156, 27595), (9260, 23505), (17412, 15355), (141, 30834), (8333, 22642), (4325, 3082), (12453, 19530), (4325, 2056), (4325, 19466), (4301, 10290), (4301, 10288), (4301, 26674), (4301, 2098), (4301, 18482), (20621, 10354), (5196, 11187), (4237, 26738), (16517, 3082), (76, 16307), (16390, 2056)]
private def lf_5 : List (Nat × Nat) := [(4172, 12211), (16398, 15345), (16398, 16369), (16396, 16371), (17420, 15347), (173, 30802), (197, 7226), (16517, 7226), (6, 6200), (197, 6200), (4293, 2104), (16390, 6200), (14, 6192), (205, 6192), (52, 2056), (16398, 6192), (4309, 2088), (4148, 2056), (4132, 2056), (4132, 2072), (4140, 2064), (28, 28611), (237, 14354), (365, 14994), (237, 15122), (237, 14866), (237, 30738), (16428, 16339), (16556, 16211), (16684, 16083), (16940, 15827), (17452, 15315)]
private def lf_6 : List (Nat × Nat) := [(6, 30840), (197, 23610), (16517, 15418), (16390, 15416), (141, 31858), (8333, 23666), (325, 16058), (197, 16186), (197, 15930), (8236, 23505), (16454, 15289), (16454, 16313), (4325, 3080), (4301, 11314), (4429, 11954), (4301, 12082), (4301, 11826), (4301, 11312), (4301, 27698), (20550, 11193), (20558, 11185), (20558, 12209), (12324, 3995), (12324, 3098), (12324, 20443), (12324, 3994), (12324, 3866), (12324, 3610), (12324, 3096), (12324, 20379), (4301, 3122), (4429, 3762)]
private def lf_7 : List (Nat × Nat) := [(4301, 3890), (4301, 3634), (4301, 3120), (4301, 19506), (4237, 27762), (4110, 26736), (5132, 26736), (20621, 11378), (20494, 10352), (4300, 12083), (4428, 11955), (4684, 11699), (20494, 11376), (173, 22610), (301, 23250), (173, 23378), (173, 23122), (44, 23505), (44, 31697), (4110, 27633), (5132, 27633), (20494, 11249), (16494, 7057), (365, 6800), (237, 6928), (237, 6672), (4110, 27760), (110, 23441), (108, 23441), (236, 23313), (364, 23185), (8365, 6736)]
private def lf_8 : List (Nat × Nat) := [(1132, 23441), (8300, 23441), (4132, 28635), (16390, 3080), (16517, 7194), (16390, 7192), (108, 31633), (8364, 23377), (8492, 23249), (16525, 15922), (24612, 8155), (24588, 8179), (173, 31826), (4309, 3112), (197, 7224), (1036, 6192), (237, 15378), (365, 16018), (237, 16146), (237, 15890), (237, 15376), (237, 31762), (16390, 7224), (16557, 15442), (16685, 16082), (16557, 16210), (16557, 15954), (16430, 15440), (16430, 14416), (16430, 7121), (16430, 16337), (16430, 15313)]
private def lf_9 : List (Nat × Nat) := [(14, 31729), (76, 32691), (1036, 31729), (4172, 28595), (8268, 23473), (24580, 8187)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 142 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 142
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

private def g_s1 : Graph := extend g_0 10 0

private def g_s2 : Graph := extend g_s1 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_s2 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_s2 2 6) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 2 12

private def g_s4 : Graph := extend g_s3 13 12

private def g_s5 : Graph := extend g_s4 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 11 (extend g_s5 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 19 (extend g_s5 4 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_3
  · exact good_sound (a := 12324) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12332) (b := 20435) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 237) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 19 _ sub' cert_4
  · exact good_sound (a := 12332) (b := 20371) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 20 (extend g_s4 3 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 14384) sub' (by decide)
  · exact good_sound (a := 14) (b := 14384) sub' (by decide)
  · exact good_sound (a := 12) (b := 32755) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 205) (b := 14384) sub' (by decide)
  · exact good_sound (a := 140) (b := 32627) sub' (by decide)
  · exact good_sound (a := 268) (b := 32499) sub' (by decide)
  · exact good_sound (a := 524) (b := 32243) sub' (by decide)
  · exact good_sound (a := 1036) (b := 31731) sub' (by decide)
  · exact good_sound (a := 12324) (b := 2056) sub' (by decide)
  · exact node_5 deg sub'
  · exact sound deg 2 20 _ sub' cert_5
  · exact good_sound (a := 16398) (b := 14384) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4293) (b := 11322) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact good_sound (a := 4293) (b := 10296) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8364) (b := 24403) sub' (by decide)
  · exact good_sound (a := 8492) (b := 24275) sub' (by decide)
  · exact good_sound (a := 8748) (b := 24019) sub' (by decide)
  · exact good_sound (a := 9260) (b := 23507) sub' (by decide)
  · exact good_sound (a := 4293) (b := 10296) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 4293) (b := 27706) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 21 (extend g_s2 2 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 8357) (b := 23642) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact good_sound (a := 132) (b := 32635) sub' (by decide)
  · exact good_sound (a := 260) (b := 32507) sub' (by decide)
  · exact good_sound (a := 516) (b := 32251) sub' (by decide)
  · exact good_sound (a := 1028) (b := 31739) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 8325) (b := 23674) sub' (by decide)
  · exact sound deg 6 21 _ sub' cert_6

private def g_s6 : Graph := extend g_s1 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 27 (extend g_s6 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 28 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 31 (extend g_s6 2 6) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 2 12

private def g_s8 : Graph := extend g_s7 13 12

private def g_s9 : Graph := extend g_s8 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 35 (extend g_s9 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 43 (extend g_s9 4 13) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_10
  · exact good_sound (a := 12324) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12332) (b := 20435) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 237) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 43 _ sub' cert_11
  · exact good_sound (a := 12332) (b := 20371) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 44 (extend g_s8 3 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 14384) sub' (by decide)
  · exact good_sound (a := 14) (b := 14384) sub' (by decide)
  · exact good_sound (a := 12) (b := 32755) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 205) (b := 14384) sub' (by decide)
  · exact good_sound (a := 140) (b := 32627) sub' (by decide)
  · exact good_sound (a := 268) (b := 32499) sub' (by decide)
  · exact good_sound (a := 524) (b := 32243) sub' (by decide)
  · exact good_sound (a := 1036) (b := 14384) sub' (by decide)
  · exact good_sound (a := 12324) (b := 2056) sub' (by decide)
  · exact node_9 deg sub'
  · exact sound deg 2 44 _ sub' cert_12
  · exact good_sound (a := 16398) (b := 14384) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4293) (b := 11322) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact good_sound (a := 4293) (b := 10296) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8364) (b := 24403) sub' (by decide)
  · exact good_sound (a := 8492) (b := 24275) sub' (by decide)
  · exact good_sound (a := 8748) (b := 24019) sub' (by decide)
  · exact good_sound (a := 4293) (b := 11320) sub' (by decide)
  · exact good_sound (a := 4293) (b := 10296) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 4293) (b := 27706) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 45 (extend g_s6 2 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 28 _ sub' cert_8
  · exact good_sound (a := 8357) (b := 23642) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_9
  · exact good_sound (a := 132) (b := 32635) sub' (by decide)
  · exact good_sound (a := 260) (b := 32507) sub' (by decide)
  · exact good_sound (a := 516) (b := 32251) sub' (by decide)
  · exact good_sound (a := 1028) (b := 31739) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 8325) (b := 23674) sub' (by decide)
  · exact sound deg 6 45 _ sub' cert_13

private def g_s10 : Graph := extend g_s1 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 51 (extend g_s10 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 52 (extend g_s10 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 53 (extend g_s10 2 6) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 2 12

private def g_s12 : Graph := extend g_s11 3 12

private def g_s13 : Graph := extend g_s12 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 57 (extend g_s13 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 65 (extend g_s13 4 13) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact sound deg 6 57 _ sub' cert_17
  · exact good_sound (a := 12324) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12332) (b := 20435) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 12332) (b := 3987) sub' (by decide)
  · exact good_sound (a := 237) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 65 _ sub' cert_18
  · exact good_sound (a := 12332) (b := 20371) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4301) (b := 10290) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact good_sound (a := 4301) (b := 10288) sub' (by decide)
  · exact good_sound (a := 8236) (b := 24531) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8364) (b := 24403) sub' (by decide)
  · exact good_sound (a := 8492) (b := 24275) sub' (by decide)
  · exact good_sound (a := 8748) (b := 24019) sub' (by decide)
  · exact good_sound (a := 4293) (b := 11320) sub' (by decide)
  · exact good_sound (a := 4301) (b := 10288) sub' (by decide)
  · exact node_13 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 4301) (b := 26674) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 30834) sub' (by decide)
  · exact good_sound (a := 4325) (b := 3082) sub' (by decide)
  · exact good_sound (a := 12) (b := 32755) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12453) (b := 19530) sub' (by decide)
  · exact good_sound (a := 140) (b := 32627) sub' (by decide)
  · exact good_sound (a := 268) (b := 32499) sub' (by decide)
  · exact good_sound (a := 524) (b := 32243) sub' (by decide)
  · exact good_sound (a := 1036) (b := 31731) sub' (by decide)
  · exact good_sound (a := 4325) (b := 2056) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 8333) (b := 22642) sub' (by decide)
  · exact good_sound (a := 4325) (b := 19466) sub' (by decide)

private def g_s14 : Graph := extend g_s10 2 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 67 (extend g_s14 6 2) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16517) (b := 15482) sub' (by decide)
  · exact sound deg 6 67 _ sub' cert_19
  · exact good_sound (a := 16390) (b := 14456) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 16390) (b := 14456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16645) (b := 16122) sub' (by decide)
  · exact good_sound (a := 16517) (b := 16250) sub' (by decide)
  · exact good_sound (a := 16517) (b := 15994) sub' (by decide)
  · exact good_sound (a := 16390) (b := 15480) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 16390) (b := 14456) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_14
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 52 _ sub' cert_15
  · exact good_sound (a := 8357) (b := 23642) sub' (by decide)
  · exact sound deg 2 53 _ sub' cert_16
  · exact good_sound (a := 132) (b := 32635) sub' (by decide)
  · exact good_sound (a := 260) (b := 32507) sub' (by decide)
  · exact good_sound (a := 516) (b := 32251) sub' (by decide)
  · exact good_sound (a := 1028) (b := 31739) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 8325) (b := 23674) sub' (by decide)
  · exact node_14 deg sub'

private def g_s15 : Graph := extend g_s1 1 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 73 (extend g_s15 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 75 (extend g_s15 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 77 (extend g_s15 5 11) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s15 5 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 79 (extend g_s16 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 6 80 (extend g_s16 2 12) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact good_sound (a := 6) (b := 6200) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 79 _ sub' cert_23
  · exact good_sound (a := 8357) (b := 23642) sub' (by decide)
  · exact good_sound (a := 197) (b := 6200) sub' (by decide)
  · exact good_sound (a := 132) (b := 32635) sub' (by decide)
  · exact good_sound (a := 260) (b := 32507) sub' (by decide)
  · exact good_sound (a := 516) (b := 32251) sub' (by decide)
  · exact good_sound (a := 1028) (b := 31739) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 80 _ sub' cert_24
  · exact good_sound (a := 8325) (b := 23674) sub' (by decide)
  · exact good_sound (a := 16390) (b := 6200) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 4 85 (extend g_s15 5 14) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 173) (b := 30802) sub' (by decide)
  · exact sound deg 3 73 _ sub' cert_20
  · exact good_sound (a := 44) (b := 32723) sub' (by decide)
  · exact good_sound (a := 44) (b := 32723) sub' (by decide)
  · exact sound deg 3 75 _ sub' cert_21
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 172) (b := 32595) sub' (by decide)
  · exact good_sound (a := 300) (b := 32467) sub' (by decide)
  · exact good_sound (a := 556) (b := 32211) sub' (by decide)
  · exact good_sound (a := 1068) (b := 31699) sub' (by decide)
  · exact sound deg 2 77 _ sub' cert_22
  · exact node_16 deg sub'
  · exact absurd (by decide) hn
  · exact sound deg 4 85 _ sub' cert_25

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 8365) (b := 22610) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 8365) (b := 22610) sub' (by decide)
  · exact good_sound (a := 8493) (b := 23250) sub' (by decide)
  · exact good_sound (a := 8365) (b := 23378) sub' (by decide)
  · exact good_sound (a := 8365) (b := 23122) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8365) (b := 22610) sub' (by decide)
  · exact good_sound (a := 8365) (b := 22610) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 8365) (b := 22610) sub' (by decide)

private def g_s17 : Graph := extend g_0 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 89 (extend g_s17 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 90 (extend g_s17 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 3 91 (extend g_s17 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 93 (extend g_s17 2 10) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 2 12

private def g_s19 : Graph := extend g_s18 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 96 (extend g_s19 13 2) = true := by
  decide +kernel

private def g_s20 : Graph := extend g_s19 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 6 98 (extend g_s20 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 113 (extend g_s20 4 13) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12324) (b := 3995) sub' (by decide)
  · exact good_sound (a := 12324) (b := 3098) sub' (by decide)
  · exact sound deg 6 98 _ sub' cert_31
  · exact good_sound (a := 12324) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12324) (b := 20443) sub' (by decide)
  · exact good_sound (a := 12324) (b := 3994) sub' (by decide)
  · exact good_sound (a := 12324) (b := 3866) sub' (by decide)
  · exact good_sound (a := 12324) (b := 3610) sub' (by decide)
  · exact good_sound (a := 12324) (b := 3096) sub' (by decide)
  · exact good_sound (a := 237) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 113 _ sub' cert_32
  · exact good_sound (a := 12324) (b := 20379) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4301) (b := 11314) sub' (by decide)
  · exact sound deg 2 96 _ sub' cert_30
  · exact good_sound (a := 4293) (b := 10296) sub' (by decide)
  · exact good_sound (a := 4301) (b := 10288) sub' (by decide)
  · exact good_sound (a := 4301) (b := 10288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4429) (b := 11954) sub' (by decide)
  · exact good_sound (a := 4301) (b := 12082) sub' (by decide)
  · exact good_sound (a := 4301) (b := 11826) sub' (by decide)
  · exact good_sound (a := 4301) (b := 11312) sub' (by decide)
  · exact good_sound (a := 4301) (b := 10288) sub' (by decide)
  · exact node_20 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 4301) (b := 27698) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 31858) sub' (by decide)
  · exact good_sound (a := 4325) (b := 3082) sub' (by decide)
  · exact good_sound (a := 12) (b := 32755) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12453) (b := 19530) sub' (by decide)
  · exact good_sound (a := 140) (b := 32627) sub' (by decide)
  · exact good_sound (a := 268) (b := 32499) sub' (by decide)
  · exact good_sound (a := 524) (b := 32243) sub' (by decide)
  · exact good_sound (a := 4325) (b := 3080) sub' (by decide)
  · exact good_sound (a := 4325) (b := 2056) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 8333) (b := 23666) sub' (by decide)
  · exact good_sound (a := 4325) (b := 19466) sub' (by decide)

private def g_s21 : Graph := extend g_s17 2 14

private def g_s22 : Graph := extend g_s21 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 6 116 (extend g_s22 3 14) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 31858) sub' (by decide)
  · exact good_sound (a := 16517) (b := 3082) sub' (by decide)
  · exact good_sound (a := 12) (b := 32755) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 76) (b := 16307) sub' (by decide)
  · exact good_sound (a := 140) (b := 32627) sub' (by decide)
  · exact good_sound (a := 268) (b := 32499) sub' (by decide)
  · exact good_sound (a := 524) (b := 32243) sub' (by decide)
  · exact good_sound (a := 16390) (b := 3080) sub' (by decide)
  · exact good_sound (a := 16390) (b := 2056) sub' (by decide)
  · exact good_sound (a := 4172) (b := 12211) sub' (by decide)
  · exact good_sound (a := 8333) (b := 23666) sub' (by decide)
  · exact sound deg 6 116 _ sub' cert_33

private theorem node_21 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16517) (b := 15482) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 16390) (b := 14456) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 16390) (b := 14456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16645) (b := 16122) sub' (by decide)
  · exact good_sound (a := 16517) (b := 16250) sub' (by decide)
  · exact good_sound (a := 16517) (b := 15994) sub' (by decide)
  · exact good_sound (a := 16390) (b := 15480) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 16390) (b := 14456) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_17 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact sound deg 2 89 _ sub' cert_26
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 90 _ sub' cert_27
  · exact good_sound (a := 8357) (b := 23642) sub' (by decide)
  · exact sound deg 3 91 _ sub' cert_28
  · exact good_sound (a := 132) (b := 32635) sub' (by decide)
  · exact good_sound (a := 260) (b := 32507) sub' (by decide)
  · exact good_sound (a := 516) (b := 32251) sub' (by decide)
  · exact sound deg 2 93 _ sub' cert_29
  · exact absurd (by decide) hn
  · exact node_18 deg sub'
  · exact good_sound (a := 8325) (b := 23674) sub' (by decide)
  · exact node_21 deg sub'

private def g_s23 : Graph := extend g_0 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 122 (extend g_s23 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 3 123 (extend g_s23 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 125 (extend g_s23 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 126 (extend g_s23 2 10) = true := by
  decide +kernel

private def g_s24 : Graph := extend g_s23 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 6 128 (extend g_s24 5 12) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 173) (b := 31826) sub' (by decide)
  · exact good_sound (a := 4293) (b := 3130) sub' (by decide)
  · exact good_sound (a := 44) (b := 32723) sub' (by decide)
  · exact good_sound (a := 44) (b := 32723) sub' (by decide)
  · exact good_sound (a := 4293) (b := 2104) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 172) (b := 32595) sub' (by decide)
  · exact good_sound (a := 300) (b := 32467) sub' (by decide)
  · exact good_sound (a := 556) (b := 32211) sub' (by decide)
  · exact good_sound (a := 4293) (b := 3128) sub' (by decide)
  · exact good_sound (a := 4293) (b := 2104) sub' (by decide)
  · exact sound deg 6 128 _ sub' cert_38
  · exact absurd (by decide) hn
  · exact good_sound (a := 4293) (b := 19514) sub' (by decide)

private def g_s25 : Graph := extend g_s23 2 14

private def g_s26 : Graph := extend g_s25 5 14

private def g_s27 : Graph := extend g_s26 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 6 137 (extend g_s27 9 14) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16430) (b := 7121) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16390) (b := 15353) sub' (by decide)
  · exact good_sound (a := 16430) (b := 7121) sub' (by decide)
  · exact good_sound (a := 16390) (b := 15353) sub' (by decide)
  · exact good_sound (a := 16430) (b := 7121) sub' (by decide)
  · exact good_sound (a := 16430) (b := 7121) sub' (by decide)
  · exact good_sound (a := 16430) (b := 7121) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16430) (b := 16337) sub' (by decide)
  · exact good_sound (a := 16430) (b := 7121) sub' (by decide)
  · exact good_sound (a := 16430) (b := 7121) sub' (by decide)
  · exact good_sound (a := 16430) (b := 15313) sub' (by decide)
  · exact sound deg 6 137 _ sub' cert_39

private theorem node_26 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16557) (b := 15442) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 16390) (b := 14456) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 16390) (b := 14456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16685) (b := 16082) sub' (by decide)
  · exact good_sound (a := 16557) (b := 16210) sub' (by decide)
  · exact good_sound (a := 16557) (b := 15954) sub' (by decide)
  · exact good_sound (a := 16430) (b := 15440) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 8365) (b := 6224) sub' (by decide)
  · exact good_sound (a := 16430) (b := 14416) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_25 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 173) (b := 31826) sub' (by decide)
  · exact good_sound (a := 16517) (b := 7226) sub' (by decide)
  · exact good_sound (a := 44) (b := 32723) sub' (by decide)
  · exact good_sound (a := 44) (b := 32723) sub' (by decide)
  · exact good_sound (a := 16390) (b := 6200) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 172) (b := 32595) sub' (by decide)
  · exact good_sound (a := 300) (b := 32467) sub' (by decide)
  · exact good_sound (a := 556) (b := 32211) sub' (by decide)
  · exact good_sound (a := 16390) (b := 7224) sub' (by decide)
  · exact good_sound (a := 16390) (b := 6200) sub' (by decide)
  · exact good_sound (a := 16390) (b := 6200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_26 deg sub'

private theorem node_23 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact sound deg 2 122 _ sub' cert_34
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 123 _ sub' cert_35
  · exact good_sound (a := 8357) (b := 23642) sub' (by decide)
  · exact sound deg 2 125 _ sub' cert_36
  · exact good_sound (a := 132) (b := 32635) sub' (by decide)
  · exact good_sound (a := 260) (b := 32507) sub' (by decide)
  · exact good_sound (a := 516) (b := 32251) sub' (by decide)
  · exact sound deg 2 126 _ sub' cert_37
  · exact absurd (by decide) hn
  · exact node_24 deg sub'
  · exact good_sound (a := 8325) (b := 23674) sub' (by decide)
  · exact node_25 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 8365) (b := 23634) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8365) (b := 23634) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 8365) (b := 23634) sub' (by decide)
  · exact good_sound (a := 8493) (b := 24274) sub' (by decide)
  · exact good_sound (a := 8365) (b := 24402) sub' (by decide)
  · exact good_sound (a := 8365) (b := 24146) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8365) (b := 23634) sub' (by decide)
  · exact good_sound (a := 8365) (b := 23634) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 8365) (b := 23634) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30294

theorem PEqualNP.Outside.L_lib_30294 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30294.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

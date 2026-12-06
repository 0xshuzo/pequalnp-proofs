import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30259

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [5, 6], [6, 13], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 0, 158, 1, 159, 2, 160, 161, 162, 163, 164, 165, 3, 157, 160, 0]), (1, [166, 0, 0, 0, 167, 168, 169, 166, 166, 170, 171, 172, 166, 166, 169, 169]), (3, [173, 173, 173, 0, 0, 0, 174, 173, 173, 173, 173, 175, 173, 173, 174, 174]), (4, [176, 4, 176, 71, 0, 0, 113, 176, 176, 176, 176, 0, 176, 176, 155, 156]), (14, [0, 5, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 19, 70, 0, 0]), (10, [187, 6, 187, 0, 0, 188, 12, 187, 187, 187, 0, 189, 187, 187, 18, 190]), (9, [191, 0, 0, 192, 193, 194, 7, 191, 191, 0, 10, 195, 191, 191, 11, 196]), (13, [0, 197, 197, 198, 199, 200, 0, 8, 9, 201, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 206, 207, 208, 209, 210, 0, 211, 212, 213, 214, 215, 215, 216, 217]), (7, [218, 0, 219, 220, 221, 222, 218, 0, 0, 223, 224, 225, 226, 226, 227, 228]), (2, [229, 230, 0, 0, 231, 232, 230, 229, 229, 229, 0, 233, 229, 229, 230, 234]), (13, [0, 235, 236, 198, 199, 200, 0, 237, 238, 239, 236, 202, 203, 0, 204, 205]), (9, [191, 0, 0, 192, 193, 194, 13, 191, 191, 0, 16, 195, 191, 191, 17, 196]), (13, [0, 197, 197, 198, 199, 200, 0, 14, 15, 240, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 241, 207, 242, 209, 210, 0, 211, 212, 243, 214, 215, 215, 216, 217]), (7, [218, 0, 244, 220, 245, 222, 218, 0, 0, 223, 246, 225, 226, 226, 227, 228]), (2, [229, 230, 0, 0, 231, 232, 230, 229, 229, 229, 0, 233, 229, 229, 230, 234]), (13, [0, 247, 236, 198, 199, 200, 0, 237, 238, 239, 236, 202, 203, 0, 204, 205]), (13, [0, 248, 249, 250, 251, 252, 0, 253, 254, 255, 256, 257, 258, 0, 259, 260]), (10, [261, 20, 261, 0, 0, 262, 44, 261, 261, 261, 0, 263, 261, 261, 68, 69]), (6, [0, 21, 264, 265, 266, 267, 0, 268, 269, 270, 271, 272, 30, 37, 0, 38]), (9, [273, 0, 0, 274, 275, 276, 22, 273, 273, 0, 29, 277, 273, 273, 278, 279]), (11, [280, 23, 280, 26, 280, 0, 0, 280, 280, 280, 280, 0, 280, 280, 281, 282]), (13, [0, 197, 197, 198, 199, 200, 0, 24, 25, 201, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 206, 283, 208, 284, 210, 0, 211, 212, 213, 214, 285, 285, 216, 217]), (7, [218, 0, 219, 286, 221, 287, 218, 0, 0, 223, 224, 225, 288, 288, 227, 228]), (13, [0, 197, 197, 198, 198, 200, 0, 27, 28, 201, 197, 198, 203, 0, 204, 205]), (0, [0, 0, 206, 207, 208, 284, 210, 0, 211, 212, 213, 214, 285, 285, 216, 217]), (7, [218, 0, 219, 220, 221, 287, 218, 0, 0, 223, 224, 225, 288, 288, 227, 228]), (2, [289, 290, 0, 0, 291, 292, 290, 289, 289, 289, 0, 293, 289, 289, 234, 294]), (9, [295, 0, 0, 296, 297, 298, 31, 295, 295, 0, 34, 299, 295, 295, 35, 36]), (13, [0, 197, 197, 198, 199, 200, 0, 32, 33, 201, 197, 202, 203, 0, 204, 205])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 206, 207, 208, 209, 210, 0, 211, 212, 213, 214, 300, 300, 216, 217]), (7, [218, 0, 219, 220, 221, 222, 218, 0, 0, 223, 224, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 303, 304, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 235, 236, 198, 199, 200, 0, 237, 238, 239, 236, 202, 203, 0, 204, 205]), (13, [0, 235, 306, 198, 199, 200, 0, 307, 308, 309, 306, 202, 203, 0, 204, 205]), (12, [310, 311, 311, 311, 311, 312, 0, 313, 314, 315, 311, 316, 0, 0, 317, 318]), (9, [295, 0, 0, 296, 297, 298, 39, 295, 295, 0, 42, 299, 295, 295, 319, 43]), (13, [0, 197, 197, 198, 199, 200, 0, 40, 41, 201, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 206, 207, 208, 209, 210, 0, 211, 212, 213, 214, 300, 300, 216, 217]), (7, [218, 0, 219, 220, 221, 222, 218, 0, 0, 223, 224, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 303, 304, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 235, 306, 198, 199, 200, 0, 307, 308, 309, 306, 202, 203, 0, 204, 205]), (6, [0, 45, 320, 265, 321, 267, 0, 322, 323, 324, 325, 272, 54, 61, 0, 62]), (9, [273, 0, 0, 274, 275, 276, 46, 273, 273, 0, 53, 277, 273, 273, 278, 279]), (11, [280, 47, 280, 50, 280, 0, 0, 280, 280, 280, 280, 0, 280, 280, 281, 282]), (13, [0, 197, 197, 198, 199, 200, 0, 48, 49, 240, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 241, 283, 242, 284, 210, 0, 211, 212, 243, 214, 285, 285, 216, 217]), (7, [218, 0, 244, 286, 245, 287, 218, 0, 0, 223, 246, 225, 288, 288, 227, 228]), (13, [0, 197, 197, 198, 198, 200, 0, 51, 52, 240, 197, 198, 203, 0, 204, 205]), (0, [0, 0, 241, 207, 242, 284, 210, 0, 211, 212, 243, 214, 285, 285, 216, 217]), (7, [218, 0, 244, 220, 245, 287, 218, 0, 0, 223, 246, 225, 288, 288, 227, 228]), (2, [289, 290, 0, 0, 291, 292, 290, 289, 289, 289, 0, 293, 289, 289, 234, 294]), (9, [295, 0, 0, 296, 297, 298, 55, 295, 295, 0, 58, 299, 295, 295, 59, 60]), (13, [0, 197, 197, 198, 199, 200, 0, 56, 57, 240, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 241, 207, 242, 209, 210, 0, 211, 212, 243, 214, 300, 300, 216, 217]), (7, [218, 0, 244, 220, 245, 222, 218, 0, 0, 223, 246, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 303, 304, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 247, 236, 198, 199, 200, 0, 237, 238, 239, 236, 202, 203, 0, 204, 205]), (13, [0, 247, 306, 198, 199, 200, 0, 307, 308, 309, 306, 202, 203, 0, 204, 205]), (12, [310, 311, 311, 311, 311, 312, 0, 313, 314, 315, 311, 316, 0, 0, 317, 318]), (9, [295, 0, 0, 296, 297, 298, 63, 295, 295, 0, 66, 299, 295, 295, 319, 67]), (13, [0, 197, 197, 198, 199, 200, 0, 64, 65, 240, 197, 202, 203, 0, 204, 205])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 241, 207, 242, 209, 210, 0, 211, 212, 243, 214, 300, 300, 216, 217]), (7, [218, 0, 244, 220, 245, 222, 218, 0, 0, 223, 246, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 303, 304, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 247, 306, 198, 199, 200, 0, 307, 308, 309, 306, 202, 203, 0, 204, 205]), (13, [0, 248, 249, 250, 251, 252, 0, 253, 254, 255, 256, 257, 258, 0, 259, 260]), (13, [0, 326, 327, 250, 328, 252, 0, 329, 330, 331, 332, 257, 258, 0, 259, 260]), (12, [333, 334, 335, 336, 335, 337, 0, 338, 339, 340, 335, 341, 0, 0, 342, 343]), (10, [261, 72, 261, 0, 0, 262, 104, 261, 261, 261, 0, 263, 261, 261, 111, 112]), (6, [0, 73, 264, 344, 344, 267, 0, 268, 269, 270, 271, 272, 82, 97, 0, 98]), (9, [273, 0, 0, 274, 274, 276, 74, 273, 273, 0, 81, 277, 273, 273, 278, 279]), (11, [280, 75, 280, 78, 280, 0, 0, 280, 280, 280, 280, 0, 280, 280, 281, 282]), (13, [0, 197, 197, 198, 198, 200, 0, 76, 77, 201, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 206, 345, 345, 284, 210, 0, 211, 212, 213, 214, 285, 285, 216, 217]), (7, [218, 0, 219, 346, 346, 287, 218, 0, 0, 223, 224, 225, 288, 288, 227, 228]), (13, [0, 197, 197, 198, 198, 200, 0, 79, 80, 201, 197, 198, 203, 0, 204, 205]), (0, [0, 0, 206, 345, 345, 284, 210, 0, 211, 212, 213, 214, 285, 285, 216, 217]), (7, [218, 0, 219, 346, 346, 287, 218, 0, 0, 223, 224, 225, 288, 288, 227, 228]), (2, [289, 290, 0, 0, 347, 348, 290, 289, 289, 289, 0, 293, 289, 289, 234, 294]), (14, [0, 83, 177, 349, 349, 180, 181, 182, 183, 184, 185, 186, 89, 96, 0, 0]), (9, [191, 0, 0, 192, 192, 194, 84, 191, 191, 0, 87, 195, 191, 191, 88, 196]), (13, [0, 197, 197, 198, 198, 200, 0, 85, 86, 201, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 206, 345, 345, 209, 210, 0, 211, 212, 213, 214, 215, 215, 216, 217]), (7, [218, 0, 219, 346, 346, 222, 218, 0, 0, 223, 224, 225, 226, 226, 227, 228]), (2, [229, 230, 0, 0, 350, 351, 230, 229, 229, 229, 0, 233, 229, 229, 230, 234]), (13, [0, 235, 236, 198, 198, 200, 0, 237, 238, 239, 236, 202, 203, 0, 204, 205]), (9, [295, 0, 0, 296, 296, 298, 90, 295, 295, 0, 93, 299, 295, 295, 94, 95]), (13, [0, 197, 197, 198, 198, 200, 0, 91, 92, 201, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 206, 345, 345, 209, 210, 0, 211, 212, 213, 214, 300, 300, 216, 217]), (7, [218, 0, 219, 346, 346, 222, 218, 0, 0, 223, 224, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 352, 353, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 235, 236, 198, 198, 200, 0, 237, 238, 239, 236, 202, 203, 0, 204, 205]), (13, [0, 235, 306, 198, 198, 200, 0, 307, 308, 309, 306, 202, 203, 0, 204, 205])]
private def br_3 : List (Nat × List Nat) := [(12, [333, 334, 335, 354, 354, 355, 0, 338, 339, 340, 335, 356, 0, 0, 357, 358]), (12, [310, 311, 311, 359, 359, 312, 0, 313, 314, 315, 311, 316, 0, 0, 317, 318]), (9, [295, 0, 0, 296, 296, 298, 99, 295, 295, 0, 102, 299, 295, 295, 319, 103]), (13, [0, 197, 197, 198, 198, 200, 0, 100, 101, 201, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 206, 345, 345, 209, 210, 0, 211, 212, 213, 214, 300, 300, 216, 217]), (7, [218, 0, 219, 346, 346, 222, 218, 0, 0, 223, 224, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 352, 353, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 235, 306, 198, 198, 200, 0, 307, 308, 309, 306, 202, 203, 0, 204, 205]), (9, [295, 0, 0, 296, 296, 298, 105, 295, 295, 0, 108, 299, 295, 295, 109, 110]), (13, [0, 197, 360, 198, 198, 200, 0, 106, 107, 240, 361, 202, 203, 0, 204, 205]), (0, [0, 0, 241, 362, 242, 209, 210, 0, 211, 212, 243, 214, 300, 300, 216, 217]), (7, [218, 0, 244, 363, 245, 222, 218, 0, 0, 364, 246, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 352, 353, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 247, 365, 198, 198, 200, 0, 237, 238, 239, 366, 202, 203, 0, 204, 205]), (13, [0, 247, 367, 198, 198, 200, 0, 307, 308, 309, 368, 202, 203, 0, 204, 205]), (13, [0, 248, 249, 369, 369, 252, 0, 253, 254, 255, 256, 257, 258, 0, 259, 260]), (13, [0, 326, 327, 370, 370, 252, 0, 329, 330, 331, 332, 257, 258, 0, 259, 260]), (10, [261, 114, 261, 0, 0, 262, 146, 261, 261, 261, 0, 263, 261, 261, 153, 154]), (6, [0, 115, 371, 344, 372, 373, 0, 374, 375, 376, 377, 272, 124, 139, 0, 140]), (9, [273, 0, 0, 274, 275, 276, 116, 273, 273, 0, 123, 277, 273, 273, 278, 279]), (11, [280, 117, 280, 120, 280, 0, 0, 280, 280, 280, 280, 0, 280, 280, 281, 282]), (13, [0, 197, 197, 198, 199, 200, 0, 118, 119, 378, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 379, 345, 380, 284, 210, 0, 211, 212, 381, 214, 285, 285, 216, 217]), (7, [218, 0, 382, 346, 383, 287, 218, 0, 0, 223, 384, 225, 288, 288, 227, 228]), (13, [0, 197, 197, 198, 198, 200, 0, 121, 122, 378, 197, 198, 203, 0, 204, 205]), (0, [0, 0, 379, 345, 380, 284, 210, 0, 211, 212, 381, 214, 285, 285, 216, 217]), (7, [218, 0, 382, 346, 383, 287, 218, 0, 0, 223, 384, 225, 288, 288, 227, 228]), (2, [289, 290, 0, 0, 291, 292, 290, 289, 289, 289, 0, 293, 289, 289, 234, 294]), (14, [0, 125, 385, 349, 386, 387, 181, 388, 389, 390, 391, 186, 131, 138, 0, 0]), (9, [191, 0, 0, 192, 193, 194, 126, 191, 191, 0, 129, 195, 191, 191, 130, 196]), (13, [0, 197, 197, 198, 199, 200, 0, 127, 128, 378, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 379, 345, 380, 392, 210, 0, 211, 212, 381, 214, 215, 215, 216, 217])]
private def br_4 : List (Nat × List Nat) := [(7, [218, 0, 382, 346, 383, 393, 218, 0, 0, 223, 384, 225, 226, 226, 227, 228]), (2, [229, 230, 0, 0, 231, 232, 230, 229, 229, 229, 0, 233, 229, 229, 230, 234]), (13, [0, 394, 236, 198, 199, 200, 0, 237, 238, 239, 236, 202, 203, 0, 204, 205]), (9, [295, 0, 0, 296, 297, 298, 132, 295, 295, 0, 135, 299, 295, 295, 136, 137]), (13, [0, 197, 197, 198, 199, 200, 0, 133, 134, 378, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 379, 345, 380, 392, 210, 0, 211, 212, 381, 214, 300, 300, 216, 217]), (7, [218, 0, 382, 346, 383, 393, 218, 0, 0, 223, 384, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 303, 304, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 394, 236, 198, 199, 200, 0, 237, 238, 239, 236, 202, 203, 0, 204, 205]), (13, [0, 394, 306, 198, 199, 200, 0, 307, 308, 309, 306, 202, 203, 0, 204, 205]), (12, [333, 395, 335, 354, 396, 355, 0, 338, 339, 397, 335, 356, 0, 0, 357, 358]), (12, [310, 311, 311, 359, 398, 312, 0, 313, 314, 315, 311, 316, 0, 0, 317, 318]), (9, [295, 0, 0, 296, 297, 298, 141, 295, 295, 0, 144, 299, 295, 295, 319, 145]), (13, [0, 197, 197, 198, 199, 200, 0, 142, 143, 378, 197, 202, 203, 0, 204, 205]), (0, [0, 0, 379, 345, 380, 392, 210, 0, 211, 212, 381, 214, 300, 300, 216, 217]), (7, [218, 0, 382, 346, 383, 393, 218, 0, 0, 223, 384, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 303, 304, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 394, 306, 198, 199, 200, 0, 307, 308, 309, 306, 202, 203, 0, 204, 205]), (9, [295, 0, 0, 296, 297, 298, 147, 295, 295, 0, 150, 299, 295, 295, 151, 152]), (13, [0, 197, 360, 198, 199, 200, 0, 148, 149, 240, 361, 202, 203, 0, 204, 205]), (0, [0, 0, 241, 362, 380, 399, 210, 0, 211, 212, 243, 214, 300, 300, 216, 217]), (7, [218, 0, 244, 363, 383, 400, 218, 0, 0, 364, 246, 225, 301, 301, 227, 228]), (2, [302, 234, 0, 0, 303, 304, 234, 302, 302, 302, 0, 305, 302, 302, 234, 234]), (13, [0, 247, 365, 198, 199, 200, 0, 237, 238, 239, 366, 202, 203, 0, 204, 205]), (13, [0, 247, 367, 198, 199, 200, 0, 307, 308, 309, 368, 202, 203, 0, 204, 205]), (13, [0, 394, 249, 250, 251, 252, 0, 253, 254, 255, 256, 257, 258, 0, 259, 260]), (13, [0, 394, 327, 250, 328, 252, 0, 329, 330, 331, 332, 257, 258, 0, 259, 260]), (13, [0, 235, 401, 402, 403, 404, 0, 405, 406, 407, 408, 409, 410, 0, 411, 412]), (13, [0, 235, 413, 402, 414, 404, 0, 415, 416, 417, 418, 419, 410, 0, 411, 412]), (12, [420, 334, 421, 422, 423, 424, 0, 425, 426, 340, 427, 428, 0, 0, 429, 430])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(52308, 13227), (51280, 14255), (49216, 16319), (52692, 12331), (52564, 12459), (52820, 12459), (52304, 13231), (51264, 14271), (49256, 13187), (51282, 14253), (51288, 13219), (49218, 16317), (49730, 15805), (52306, 13229), (51266, 14269), (49248, 14223), (49226, 16309), (51274, 14261), (49258, 14229), (19540, 13227), (16488, 14231), (18512, 14255), (16480, 14239), (16448, 16319), (19924, 12331), (19796, 12459), (20052, 12459), (19536, 13231), (18496, 14271), (16474, 14213), (16474, 14245), (16474, 16293)]
private def lf_1 : List (Nat × Nat) := [(16474, 46981), (17478, 13185), (17478, 15289), (17478, 15281), (17478, 13217), (17478, 15265), (17478, 45953), (961, 15422), (1095, 14392), (1095, 14384), (1095, 12320), (3541, 12842), (1095, 14368), (1095, 12288), (1095, 61440), (1095, 45056), (3157, 13226), (105, 14230), (113, 14214), (97, 14238), (65, 16318), (833, 15550), (577, 15806), (3153, 13230), (2113, 14270), (17478, 12289), (16449, 16318), (32833, 16318), (193, 16190), (3285, 13098), (233, 14102), (241, 14086)]
private def lf_2 : List (Nat × Nat) := [(225, 14110), (705, 15678), (3281, 13102), (2241, 14142), (17478, 12417), (16577, 16190), (32961, 16190), (16474, 13189), (16454, 16313), (16470, 14249), (16474, 13221), (18502, 14265), (49222, 16313), (3541, 12330), (17345, 15422), (1095, 62336), (1095, 62208), (1095, 61952), (1477, 14906), (1093, 15290), (2129, 14254), (1089, 15294), (1221, 15162), (2257, 14126), (1217, 15166), (1477, 14394), (17861, 14394), (91, 62468), (1111, 12328), (17479, 14384), (95, 12320), (91, 63364)]
private def lf_3 : List (Nat × Nat) := [(91, 63236), (91, 62980), (95, 62464), (95, 14368), (95, 12288), (95, 61440), (95, 45056), (49242, 14213), (49242, 14245), (49242, 16293), (3156, 13227), (104, 14231), (112, 14215), (96, 14239), (3540, 12331), (3412, 12459), (3668, 12459), (3152, 13231), (2112, 14271), (1094, 13185), (1094, 15289), (1094, 15281), (1094, 13217), (1094, 15265), (1094, 62337), (1094, 45953), (106, 16277), (106, 65429), (106, 49045), (105, 16278), (97, 16286), (1094, 12289)]
private def lf_4 : List (Nat × Nat) := [(233, 16150), (225, 16158), (1094, 12417), (90, 13189), (70, 16313), (86, 14249), (90, 13221), (2118, 14265), (32838, 16313), (50246, 13185), (50246, 15289), (50246, 15281), (50246, 13217), (50246, 15265), (50246, 12289), (50246, 12417), (49242, 13189), (49238, 14249), (49242, 13221), (51270, 14265), (33729, 15422), (1095, 45952), (1095, 45824), (1095, 45568), (8256, 8127), (8256, 7230), (8256, 4128), (8256, 8126), (8256, 7998), (8256, 7742), (8256, 6176), (8256, 57279)]
private def lf_5 : List (Nat × Nat) := [(8256, 40895), (33862, 29569), (1092, 15291), (2128, 14255), (1476, 14395), (1348, 14523), (1604, 14523), (1088, 15295), (34245, 14394), (91, 46084), (33863, 14384), (91, 46980), (91, 46852), (91, 46596), (95, 46080), (24640, 8127), (3541, 4138), (24640, 7230), (1111, 4136), (95, 4128), (24640, 8126), (24640, 7998), (3541, 4650), (95, 6176), (95, 53248), (95, 36864), (88, 14215), (89, 14214), (217, 14086), (2134, 14249), (102, 14233), (16472, 14215)]
private def lf_6 : List (Nat × Nat) := [(18518, 14249), (16486, 14233), (51286, 14249), (49254, 14233), (1095, 6200), (1095, 4128), (1095, 6176), (1095, 53248), (1095, 36864), (8256, 6200), (961, 15420), (961, 15416), (50246, 14393), (50246, 14521), (705, 15676), (17345, 15420), (17345, 15416), (33729, 15420), (33729, 15416), (17479, 14392), (33863, 14392), (1108, 13227), (80, 14255), (96, 14215), (1492, 12331), (1364, 12459), (1620, 12459), (1104, 13231), (1493, 12842), (1109, 13226), (81, 14254), (1105, 13230)]
private def lf_7 : List (Nat × Nat) := [(1237, 13098), (209, 14126), (1233, 13102), (17492, 13227), (16464, 14255), (16480, 14215), (17876, 12331), (17748, 12459), (18004, 12459), (17488, 13231), (97, 14214), (225, 14086), (1493, 12330), (1493, 4138), (1095, 6192), (1493, 4650), (8256, 6192), (50246, 12321), (50246, 12449), (107, 62484), (3159, 12328), (111, 61456), (2143, 12320), (107, 63380), (107, 63252), (107, 62996), (111, 62480), (16479, 14368), (111, 12288), (111, 61440), (111, 45056), (107, 46100)]
private def lf_8 : List (Nat × Nat) := [(111, 45072), (107, 46996), (107, 46868), (107, 46612), (111, 46096), (32863, 14368), (57408, 8127), (57408, 7228), (3159, 4136), (57408, 6192), (2143, 4128), (57408, 8126), (57408, 7998), (57408, 7224), (57408, 6176), (3541, 53290), (3541, 36906)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 158 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 158
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 15 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 15 12

private def g_s2 : Graph := extend g_s1 4 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 5 (extend g_s2 14 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 14 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 20 (extend g_s3 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 44 (extend g_s3 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 68 (extend g_s3 10 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 69 (extend g_s3 10 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact sound deg 6 20 _ sub' cert_3
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 49242) (b := 14245) sub' (by decide)
  · exact sound deg 6 44 _ sub' cert_4
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49242) (b := 16293) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact sound deg 2 68 _ sub' cert_5
  · exact sound deg 2 69 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 70 (extend g_s2 14 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 5 5 _ sub' cert_2
  · exact good_sound (a := 19540) (b := 13227) sub' (by decide)
  · exact good_sound (a := 16488) (b := 14231) sub' (by decide)
  · exact good_sound (a := 18512) (b := 14255) sub' (by decide)
  · exact good_sound (a := 16480) (b := 14239) sub' (by decide)
  · exact good_sound (a := 16448) (b := 16319) sub' (by decide)
  · exact good_sound (a := 19924) (b := 12331) sub' (by decide)
  · exact good_sound (a := 19796) (b := 12459) sub' (by decide)
  · exact good_sound (a := 20052) (b := 12459) sub' (by decide)
  · exact good_sound (a := 19536) (b := 13231) sub' (by decide)
  · exact good_sound (a := 18496) (b := 14271) sub' (by decide)
  · exact node_3 deg sub'
  · exact sound deg 2 70 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private def g_s4 : Graph := extend g_s1 4 3

private def g_s5 : Graph := extend g_s4 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 73 (extend g_s5 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 82 (extend g_s5 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 97 (extend g_s5 6 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 98 (extend g_s5 6 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 5 73 _ sub' cert_8
  · exact good_sound (a := 3156) (b := 13227) sub' (by decide)
  · exact good_sound (a := 88) (b := 14215) sub' (by decide)
  · exact good_sound (a := 88) (b := 14215) sub' (by decide)
  · exact good_sound (a := 96) (b := 14239) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3540) (b := 12331) sub' (by decide)
  · exact good_sound (a := 3412) (b := 12459) sub' (by decide)
  · exact good_sound (a := 3668) (b := 12459) sub' (by decide)
  · exact good_sound (a := 3152) (b := 13231) sub' (by decide)
  · exact good_sound (a := 2112) (b := 14271) sub' (by decide)
  · exact sound deg 5 82 _ sub' cert_9
  · exact sound deg 2 97 _ sub' cert_10
  · exact absurd (by decide) hn
  · exact sound deg 4 98 _ sub' cert_11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 104 (extend g_s4 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 111 (extend g_s4 10 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 112 (extend g_s4 10 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 49242) (b := 14245) sub' (by decide)
  · exact sound deg 4 104 _ sub' cert_12
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49242) (b := 16293) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact sound deg 2 111 _ sub' cert_13
  · exact sound deg 2 112 _ sub' cert_14

private def g_s6 : Graph := extend g_s1 4 6

private def g_s7 : Graph := extend g_s6 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 115 (extend g_s7 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 124 (extend g_s7 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 139 (extend g_s7 6 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 140 (extend g_s7 6 15) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 5 115 _ sub' cert_15
  · exact good_sound (a := 1108) (b := 13227) sub' (by decide)
  · exact good_sound (a := 88) (b := 14215) sub' (by decide)
  · exact good_sound (a := 80) (b := 14255) sub' (by decide)
  · exact good_sound (a := 96) (b := 14215) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1492) (b := 12331) sub' (by decide)
  · exact good_sound (a := 1364) (b := 12459) sub' (by decide)
  · exact good_sound (a := 1620) (b := 12459) sub' (by decide)
  · exact good_sound (a := 1104) (b := 13231) sub' (by decide)
  · exact good_sound (a := 2112) (b := 14271) sub' (by decide)
  · exact sound deg 5 124 _ sub' cert_16
  · exact sound deg 2 139 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact sound deg 4 140 _ sub' cert_18

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 146 (extend g_s6 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 153 (extend g_s6 10 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 154 (extend g_s6 10 15) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 49242) (b := 14245) sub' (by decide)
  · exact sound deg 4 146 _ sub' cert_19
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49242) (b := 16293) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact good_sound (a := 49242) (b := 14213) sub' (by decide)
  · exact sound deg 2 153 _ sub' cert_20
  · exact sound deg 2 154 _ sub' cert_21

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 155 (extend g_s1 4 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 156 (extend g_s1 4 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49258) (b := 14229) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 49258) (b := 14229) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 49258) (b := 14229) sub' (by decide)
  · exact good_sound (a := 49258) (b := 14229) sub' (by decide)
  · exact good_sound (a := 49258) (b := 14229) sub' (by decide)
  · exact good_sound (a := 49258) (b := 14229) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 49258) (b := 14229) sub' (by decide)
  · exact good_sound (a := 49258) (b := 14229) sub' (by decide)
  · exact sound deg 2 155 _ sub' cert_22
  · exact sound deg 2 156 _ sub' cert_23

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 157 (extend g_0 15 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 52308) (b := 13227) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 51280) (b := 14255) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 49216) (b := 16319) sub' (by decide)
  · exact good_sound (a := 52692) (b := 12331) sub' (by decide)
  · exact good_sound (a := 52564) (b := 12459) sub' (by decide)
  · exact good_sound (a := 52820) (b := 12459) sub' (by decide)
  · exact good_sound (a := 52304) (b := 13231) sub' (by decide)
  · exact good_sound (a := 51264) (b := 14271) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 2 157 _ sub' cert_24
  · exact good_sound (a := 49216) (b := 16319) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30259

theorem PEqualNP.Outside.L_lib_30259 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [5, 6], [6, 13], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30259.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

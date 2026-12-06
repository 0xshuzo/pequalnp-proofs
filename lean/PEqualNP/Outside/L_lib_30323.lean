import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30323

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 13 ∧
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
  a.testBit 2 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [0, 153, 0, 1, 70, 154, 155, 156, 157, 158, 153, 153, 0, 153, 153, 153]), (11, [0, 159, 2, 40, 52, 160, 161, 162, 163, 164, 159, 0, 0, 159, 159, 159]), (10, [3, 165, 0, 12, 21, 166, 167, 168, 169, 170, 0, 0, 30, 165, 165, 165]), (2, [0, 4, 0, 171, 172, 173, 174, 175, 176, 177, 5, 178, 179, 0, 6, 9]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 190, 190]), (1, [191, 0, 0, 191, 191, 191, 191, 191, 191, 191, 0, 192, 193, 191, 191, 191]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 194, 195, 196, 197, 7, 198]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 8, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 0]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 216, 217, 218, 219, 10, 198]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 11, 228, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 13, 239, 240, 15, 16, 198]), (1, [14, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 248, 249, 250, 250, 250]), (2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 178, 179, 0, 194, 216]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 178, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 178, 179, 0, 17, 19]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 18, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 20, 228, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 22, 258, 259, 24, 25, 198]), (1, [23, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 248, 249, 250, 250, 250]), (2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 178, 179, 0, 194, 216]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 178, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 178, 179, 0, 26, 28]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 27, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 29, 228, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 31, 260, 33, 34, 35, 198]), (1, [32, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 248, 249, 250, 250, 250])]
private def br_1 : List (Nat × List Nat) := [(2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 261, 179, 0, 194, 216]), (2, [0, 189, 0, 262, 172, 263, 174, 264, 176, 177, 265, 261, 179, 0, 196, 218]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 261, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 261, 179, 0, 36, 38]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 37, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 39, 266, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 41, 43, 267, 45, 46, 198]), (1, [42, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 248, 249, 250, 250, 250]), (2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 268, 179, 0, 194, 216]), (2, [0, 188, 0, 269, 172, 270, 174, 271, 176, 177, 272, 44, 179, 0, 195, 217]), (10, [273, 274, 0, 239, 258, 275, 276, 277, 278, 279, 0, 0, 260, 274, 274, 274]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 280, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 280, 179, 0, 47, 49]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 48, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 0]), (9, [281, 0, 0, 281, 281, 281, 281, 281, 281, 0, 282, 283, 284, 281, 50, 51]), (15, [0, 0, 220, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 0]), (15, [0, 0, 220, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 0]), (0, [0, 0, 180, 0, 181, 182, 183, 184, 185, 186, 53, 55, 285, 57, 58, 198]), (1, [54, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 248, 249, 250, 250, 250]), (2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 286, 179, 0, 194, 216]), (2, [0, 188, 0, 269, 172, 270, 174, 271, 176, 177, 272, 56, 179, 0, 195, 217]), (10, [287, 274, 0, 239, 258, 275, 276, 277, 278, 279, 0, 0, 260, 274, 274, 274]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 288, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 288, 179, 0, 59, 61]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 60, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 215, 0]), (3, [289, 0, 289, 0, 0, 62, 290, 291, 292, 293, 294, 295, 296, 297, 69, 298]), (4, [299, 300, 0, 299, 0, 0, 63, 301, 302, 303, 300, 300, 304, 300, 300, 300]), (5, [305, 0, 305, 305, 306, 0, 0, 64, 307, 308, 309, 310, 311, 306, 68, 312])]
private def br_2 : List (Nat × List Nat) := [(6, [313, 314, 0, 313, 314, 313, 0, 0, 65, 315, 314, 314, 316, 314, 314, 314]), (7, [317, 0, 317, 317, 318, 317, 318, 0, 0, 66, 319, 320, 321, 318, 67, 322]), (8, [323, 324, 0, 323, 324, 323, 324, 323, 0, 0, 324, 324, 325, 324, 324, 324]), (15, [0, 0, 220, 326, 327, 328, 329, 330, 226, 227, 331, 332, 333, 215, 215, 0]), (15, [0, 0, 220, 334, 335, 336, 224, 225, 226, 227, 337, 338, 339, 215, 215, 0]), (15, [0, 0, 220, 340, 222, 223, 224, 225, 226, 227, 341, 342, 343, 215, 215, 0]), (10, [71, 165, 0, 96, 105, 166, 167, 168, 169, 170, 0, 0, 129, 165, 165, 165]), (11, [0, 159, 72, 79, 89, 160, 161, 162, 163, 164, 159, 0, 0, 159, 159, 159]), (2, [0, 73, 0, 171, 172, 173, 174, 175, 176, 177, 74, 178, 179, 0, 75, 77]), (9, [344, 0, 0, 344, 344, 344, 344, 344, 344, 0, 345, 346, 347, 344, 344, 344]), (1, [191, 0, 0, 191, 191, 191, 191, 191, 191, 191, 0, 192, 193, 191, 191, 191]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 76, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 348, 349, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 78, 228, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (0, [0, 0, 180, 0, 351, 352, 183, 184, 185, 186, 80, 82, 267, 83, 84, 198]), (1, [81, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 248, 353, 250, 250, 250]), (2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 273, 179, 0, 194, 216]), (2, [0, 188, 0, 269, 172, 270, 174, 271, 176, 177, 272, 273, 179, 0, 195, 217]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 273, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 273, 179, 0, 85, 87]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 86, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 88, 354, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (2, [0, 90, 0, 171, 172, 173, 174, 175, 176, 177, 91, 287, 179, 0, 92, 94]), (9, [344, 0, 0, 344, 344, 344, 344, 344, 344, 0, 345, 346, 347, 344, 344, 344]), (1, [191, 0, 0, 191, 191, 191, 191, 191, 191, 191, 0, 192, 193, 191, 191, 191]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 93, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 348, 349, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 95, 355, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238])]
private def br_3 : List (Nat × List Nat) := [(0, [0, 0, 180, 0, 356, 357, 183, 184, 185, 186, 97, 239, 240, 99, 100, 198]), (1, [98, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 358, 353, 250, 250, 250]), (2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 273, 179, 0, 194, 216]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 273, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 273, 179, 0, 101, 103]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 102, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 349, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 104, 354, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (11, [0, 159, 106, 113, 122, 160, 161, 162, 163, 164, 159, 0, 0, 159, 159, 159]), (2, [0, 107, 0, 171, 172, 173, 174, 175, 176, 177, 108, 178, 179, 0, 109, 111]), (9, [344, 0, 0, 344, 344, 344, 344, 344, 344, 0, 345, 346, 347, 344, 344, 344]), (1, [191, 0, 0, 191, 191, 191, 191, 191, 191, 191, 0, 192, 193, 191, 191, 191]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 110, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 348, 349, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 112, 228, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (0, [0, 0, 180, 0, 351, 352, 183, 184, 185, 186, 114, 258, 267, 116, 117, 198]), (1, [115, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 248, 353, 250, 250, 250]), (2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 273, 179, 0, 194, 216]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 273, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 273, 179, 0, 118, 120]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 119, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 121, 354, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (2, [0, 123, 0, 171, 172, 173, 174, 175, 176, 177, 124, 273, 179, 0, 125, 127]), (9, [344, 0, 0, 344, 344, 344, 344, 344, 344, 0, 345, 346, 347, 344, 344, 344]), (1, [191, 0, 0, 191, 191, 191, 191, 191, 191, 191, 0, 192, 193, 191, 191, 191]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 126, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 348, 349, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 128, 354, 229, 215, 215, 0])]
private def br_4 : List (Nat × List Nat) := [(1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (11, [0, 159, 130, 137, 146, 160, 161, 162, 163, 164, 159, 0, 0, 159, 159, 159]), (2, [0, 131, 0, 171, 172, 173, 174, 175, 176, 177, 132, 261, 179, 0, 133, 135]), (9, [344, 0, 0, 344, 344, 344, 344, 344, 344, 0, 345, 346, 347, 344, 344, 344]), (1, [191, 0, 0, 191, 191, 191, 191, 191, 191, 191, 0, 192, 193, 191, 191, 191]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 134, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 348, 349, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 136, 266, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (0, [0, 0, 180, 0, 351, 352, 183, 184, 185, 186, 138, 359, 267, 140, 141, 198]), (1, [139, 0, 0, 241, 242, 243, 244, 245, 246, 247, 0, 248, 353, 250, 250, 250]), (2, [0, 187, 0, 251, 172, 252, 174, 253, 176, 177, 191, 268, 179, 0, 194, 216]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 280, 179, 0, 197, 219]), (2, [0, 190, 0, 254, 172, 255, 174, 256, 176, 177, 257, 280, 179, 0, 142, 144]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 143, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 145, 360, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238]), (2, [0, 147, 0, 171, 172, 173, 174, 175, 176, 177, 148, 361, 179, 0, 149, 151]), (9, [344, 0, 0, 344, 344, 344, 344, 344, 344, 0, 345, 346, 347, 344, 344, 344]), (1, [191, 0, 0, 191, 191, 191, 191, 191, 191, 191, 0, 192, 193, 191, 191, 191]), (9, [199, 0, 0, 199, 199, 199, 199, 199, 199, 0, 200, 201, 202, 199, 150, 203]), (15, [0, 0, 204, 205, 206, 207, 208, 209, 210, 211, 348, 349, 350, 215, 215, 0]), (15, [0, 0, 220, 221, 222, 223, 224, 225, 226, 227, 152, 362, 229, 215, 215, 0]), (1, [230, 0, 0, 230, 230, 231, 232, 233, 234, 235, 0, 236, 237, 238, 238, 238])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(29, 64514), (29, 65506), (29, 65474), (29, 65410), (29, 65282), (29, 65026), (29, 60418), (29, 61410), (29, 61378), (29, 61314), (29, 61186), (29, 60930), (29, 58370), (29, 59362), (29, 59330), (29, 59266), (29, 59138), (29, 58882), (28, 64515), (20, 64523), (100, 64523), (68, 64571), (388, 64571), (260, 64763), (516, 64763), (2052, 59387), (4100, 61435), (5, 65530), (21, 64522), (101, 64522), (69, 64570), (389, 64570)]
private def lf_1 : List (Nat × Nat) := [(261, 64762), (517, 64762), (6, 64513), (6, 63489), (6, 61441), (6, 57345), (1028, 58363), (1028, 64507), (1028, 62459), (16390, 15361), (16390, 14337), (16390, 12289), (16390, 8193), (32773, 32762), (16390, 9209), (16390, 16377), (16390, 15353), (16390, 13305), (16390, 41977), (49156, 16379), (7, 58360), (7, 58352), (7, 58336), (7, 58304), (7, 58240), (7, 58112), (7, 57856), (7, 65528), (7, 64504), (7, 62456), (7, 57344), (32774, 15361)]
private def lf_2 : List (Nat × Nat) := [(32774, 14337), (32774, 12289), (32774, 8193), (32772, 32763), (32796, 31747), (32788, 31755), (32868, 31755), (32836, 31803), (33156, 31803), (33028, 31995), (33284, 31995), (34820, 26619), (36868, 28667), (33796, 25595), (29, 58338), (29, 58306), (29, 58242), (29, 58114), (29, 57858), (33796, 31739), (33796, 29691), (29, 57346), (2053, 59386), (4101, 59386), (1029, 58362), (1029, 58354), (1029, 58338), (1029, 58306), (1029, 58242), (1029, 58114), (1029, 57858), (1029, 64506)]
private def lf_3 : List (Nat × Nat) := [(1029, 62458), (1029, 57346), (14, 64513), (38, 64513), (134, 64513), (14, 57345), (38, 57345), (134, 57345), (1028, 57345), (2053, 59378), (4101, 59378), (2053, 63482), (2052, 63483), (14, 61441), (38, 61441), (134, 61441), (1028, 61441), (34820, 30715), (4101, 61434), (6148, 58363), (14, 63489), (38, 63489), (134, 63489), (1028, 63489), (6148, 59387), (2053, 58370), (2053, 59362), (2053, 59330), (2053, 59266), (2053, 59138), (2053, 58882), (6148, 57345)]
private def lf_4 : List (Nat × Nat) := [(32774, 9209), (32774, 16377), (32774, 15353), (32774, 13305), (4101, 61426), (2068, 57355), (2068, 58379), (2068, 57345), (13, 61426), (77, 60466), (397, 60466), (269, 60658), (525, 60658), (32774, 15369), (32774, 14345), (4109, 61426), (32774, 8201), (32781, 28658), (32774, 8217), (109, 60434), (109, 61330), (109, 61202), (109, 60946), (32774, 12313), (45, 61394), (32774, 8249), (301, 60626), (557, 60626), (32774, 15417), (32774, 14393), (4141, 61394), (32813, 28626)]
private def lf_5 : List (Nat × Nat) := [(32774, 8313), (429, 60498), (429, 61010), (32774, 12409), (173, 61266), (32774, 8441), (32774, 15609), (32774, 14585), (4269, 61266), (32941, 28498), (32774, 8697), (685, 60754), (32774, 12793), (7, 57592), (7, 57584), (7, 57568), (7, 57536), (7, 57472), (7, 64760), (7, 63736), (7, 61688), (7, 57400), (7, 57392), (7, 57376), (7, 64568), (7, 63544), (7, 61496), (7, 57352), (7, 64520), (7, 63496), (7, 61448), (6, 58361)]
private def lf_6 : List (Nat × Nat) := [(6, 65529), (6, 64505), (6, 62457), (7, 65520), (7, 64496), (7, 62448), (21, 60426), (101, 60426), (1029, 62450), (38916, 26619), (34836, 25611), (21, 58378), (101, 58378), (1029, 64498), (2053, 63474), (34844, 29699), (2068, 62475), (34836, 29707)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 153 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 153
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

private def g_s1 : Graph := extend g_0 12 3

private def g_s2 : Graph := extend g_s1 11 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 12 (extend g_s2 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 21 (extend g_s2 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 30 (extend g_s2 10 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 3 _ sub' cert_0
  · exact good_sound (a := 29) (b := 58370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 12 _ sub' cert_1
  · exact sound deg 5 21 _ sub' cert_2
  · exact good_sound (a := 29) (b := 59362) sub' (by decide)
  · exact good_sound (a := 29) (b := 59330) sub' (by decide)
  · exact good_sound (a := 29) (b := 59266) sub' (by decide)
  · exact good_sound (a := 29) (b := 59138) sub' (by decide)
  · exact good_sound (a := 29) (b := 58882) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 30 _ sub' cert_3
  · exact good_sound (a := 29) (b := 58370) sub' (by decide)
  · exact good_sound (a := 29) (b := 58370) sub' (by decide)
  · exact good_sound (a := 29) (b := 58370) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 40 (extend g_s1 11 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 11 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 53 (extend g_s3 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 55 (extend g_s3 0 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 57 (extend g_s3 0 13) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 0 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 59 (extend g_s4 2 14) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 62 (extend g_s5 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 69 (extend g_s5 3 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13) (b := 61426) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13) (b := 61426) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 62 _ sub' cert_9
  · exact good_sound (a := 77) (b := 60466) sub' (by decide)
  · exact good_sound (a := 397) (b := 60466) sub' (by decide)
  · exact good_sound (a := 269) (b := 60658) sub' (by decide)
  · exact good_sound (a := 525) (b := 60658) sub' (by decide)
  · exact good_sound (a := 32774) (b := 15369) sub' (by decide)
  · exact good_sound (a := 32774) (b := 14345) sub' (by decide)
  · exact good_sound (a := 4109) (b := 61426) sub' (by decide)
  · exact good_sound (a := 32774) (b := 8201) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_10
  · exact good_sound (a := 32781) (b := 28658) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 6) (b := 57345) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14) (b := 57345) sub' (by decide)
  · exact good_sound (a := 20) (b := 64523) sub' (by decide)
  · exact good_sound (a := 38) (b := 57345) sub' (by decide)
  · exact good_sound (a := 68) (b := 64571) sub' (by decide)
  · exact good_sound (a := 134) (b := 57345) sub' (by decide)
  · exact good_sound (a := 260) (b := 64763) sub' (by decide)
  · exact good_sound (a := 516) (b := 64763) sub' (by decide)
  · exact good_sound (a := 1028) (b := 57345) sub' (by decide)
  · exact good_sound (a := 2068) (b := 57345) sub' (by decide)
  · exact good_sound (a := 4100) (b := 61435) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 59 _ sub' cert_8
  · exact node_5 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5) (b := 65530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 21) (b := 64522) sub' (by decide)
  · exact good_sound (a := 101) (b := 64522) sub' (by decide)
  · exact good_sound (a := 69) (b := 64570) sub' (by decide)
  · exact good_sound (a := 389) (b := 64570) sub' (by decide)
  · exact good_sound (a := 261) (b := 64762) sub' (by decide)
  · exact good_sound (a := 517) (b := 64762) sub' (by decide)
  · exact sound deg 3 53 _ sub' cert_5
  · exact sound deg 3 55 _ sub' cert_6
  · exact good_sound (a := 4101) (b := 61426) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_7
  · exact node_4 deg sub'
  · exact good_sound (a := 32773) (b := 32762) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 5 40 _ sub' cert_4
  · exact node_3 deg sub'
  · exact good_sound (a := 29) (b := 61410) sub' (by decide)
  · exact good_sound (a := 29) (b := 61378) sub' (by decide)
  · exact good_sound (a := 29) (b := 61314) sub' (by decide)
  · exact good_sound (a := 29) (b := 61186) sub' (by decide)
  · exact good_sound (a := 29) (b := 60930) sub' (by decide)
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)

private def g_s6 : Graph := extend g_0 12 4

private def g_s7 : Graph := extend g_s6 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 72 (extend g_s7 11 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 79 (extend g_s7 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 89 (extend g_s7 11 4) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)
  · exact sound deg 4 72 _ sub' cert_11
  · exact sound deg 5 79 _ sub' cert_12
  · exact sound deg 4 89 _ sub' cert_13
  · exact good_sound (a := 29) (b := 61410) sub' (by decide)
  · exact good_sound (a := 29) (b := 61378) sub' (by decide)
  · exact good_sound (a := 29) (b := 61314) sub' (by decide)
  · exact good_sound (a := 29) (b := 61186) sub' (by decide)
  · exact good_sound (a := 29) (b := 60930) sub' (by decide)
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)
  · exact good_sound (a := 29) (b := 60418) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 96 (extend g_s6 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 105 (extend g_s6 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 129 (extend g_s6 10 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 29) (b := 58370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 96 _ sub' cert_14
  · exact sound deg 6 105 _ sub' cert_15
  · exact good_sound (a := 29) (b := 59362) sub' (by decide)
  · exact good_sound (a := 29) (b := 59330) sub' (by decide)
  · exact good_sound (a := 29) (b := 59266) sub' (by decide)
  · exact good_sound (a := 29) (b := 59138) sub' (by decide)
  · exact good_sound (a := 29) (b := 58882) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 129 _ sub' cert_16
  · exact good_sound (a := 29) (b := 58370) sub' (by decide)
  · exact good_sound (a := 29) (b := 58370) sub' (by decide)
  · exact good_sound (a := 29) (b := 58370) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 64514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 29) (b := 65506) sub' (by decide)
  · exact good_sound (a := 29) (b := 65474) sub' (by decide)
  · exact good_sound (a := 29) (b := 65410) sub' (by decide)
  · exact good_sound (a := 29) (b := 65282) sub' (by decide)
  · exact good_sound (a := 29) (b := 65026) sub' (by decide)
  · exact good_sound (a := 29) (b := 64514) sub' (by decide)
  · exact good_sound (a := 29) (b := 64514) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29) (b := 64514) sub' (by decide)
  · exact good_sound (a := 29) (b := 64514) sub' (by decide)
  · exact good_sound (a := 29) (b := 64514) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30323

theorem PEqualNP.Outside.L_lib_30323 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30323.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

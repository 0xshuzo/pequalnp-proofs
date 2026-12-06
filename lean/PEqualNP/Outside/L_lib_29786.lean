import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29786

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [3, 11], [1, 10], [12, 13], [5, 6], [0, 6], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [1, 3], [3, 4], [4, 5, 13], [4, 5], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 143, 0, 1, 143, 72, 143, 144, 145, 146, 117, 143, 147, 148, 0]), (6, [0, 149, 2, 21, 149, 39, 0, 150, 151, 152, 49, 149, 153, 154, 0]), (9, [155, 0, 0, 156, 3, 157, 6, 155, 158, 0, 159, 9, 160, 161, 162]), (5, [0, 163, 164, 163, 4, 0, 0, 165, 166, 5, 167, 163, 163, 163, 168]), (13, [169, 170, 169, 169, 0, 0, 171, 169, 172, 173, 169, 170, 174, 0, 175]), (10, [176, 0, 176, 0, 177, 178, 179, 176, 180, 181, 0, 182, 183, 184, 185]), (4, [7, 186, 187, 188, 0, 0, 0, 189, 190, 191, 192, 186, 193, 194, 195]), (5, [0, 196, 197, 196, 196, 0, 0, 198, 199, 8, 200, 196, 196, 196, 201]), (10, [176, 0, 176, 0, 202, 178, 179, 176, 180, 181, 0, 203, 204, 205, 185]), (1, [10, 0, 206, 0, 207, 20, 208, 209, 210, 211, 212, 0, 213, 214, 215]), (4, [216, 186, 11, 14, 0, 0, 0, 216, 190, 191, 18, 186, 193, 194, 217]), (10, [218, 0, 218, 0, 219, 178, 12, 218, 220, 181, 0, 221, 222, 223, 13]), (5, [0, 224, 225, 224, 224, 0, 0, 226, 227, 179, 228, 224, 224, 224, 229]), (5, [0, 230, 231, 230, 230, 0, 0, 232, 233, 185, 231, 230, 230, 230, 231]), (10, [218, 0, 218, 0, 15, 178, 234, 218, 220, 181, 0, 17, 183, 184, 235]), (5, [0, 236, 225, 236, 16, 0, 0, 237, 238, 177, 228, 236, 236, 236, 239]), (13, [169, 240, 169, 169, 0, 0, 171, 169, 172, 173, 169, 240, 174, 0, 175]), (11, [241, 242, 241, 0, 0, 243, 244, 241, 245, 246, 241, 0, 247, 248, 249]), (10, [218, 0, 218, 0, 219, 178, 19, 218, 220, 181, 0, 221, 222, 223, 250]), (5, [0, 224, 225, 224, 224, 0, 0, 226, 227, 179, 228, 224, 224, 224, 229]), (13, [251, 252, 253, 251, 0, 0, 254, 251, 251, 251, 255, 251, 256, 0, 257]), (9, [155, 0, 0, 156, 22, 157, 25, 155, 158, 0, 159, 28, 160, 161, 258]), (5, [0, 163, 164, 163, 23, 0, 0, 165, 166, 24, 167, 163, 163, 163, 168]), (13, [169, 170, 169, 169, 0, 0, 171, 169, 172, 173, 169, 170, 174, 0, 175]), (10, [176, 0, 176, 0, 177, 178, 179, 176, 180, 181, 0, 182, 183, 184, 259]), (4, [26, 186, 187, 188, 0, 0, 0, 189, 190, 191, 192, 186, 193, 194, 195]), (5, [0, 196, 197, 196, 196, 0, 0, 198, 199, 27, 200, 196, 196, 196, 201]), (10, [176, 0, 176, 0, 202, 178, 179, 176, 180, 181, 0, 203, 204, 205, 259]), (1, [29, 0, 206, 0, 207, 38, 208, 209, 210, 211, 212, 0, 213, 214, 215]), (4, [216, 186, 30, 32, 0, 0, 0, 216, 190, 191, 36, 186, 193, 194, 260]), (10, [218, 0, 218, 0, 219, 178, 31, 218, 220, 181, 0, 221, 222, 223, 261]), (5, [0, 224, 225, 224, 224, 0, 0, 226, 227, 179, 228, 224, 224, 224, 229])]
private def br_1 : List (Nat × List Nat) := [(10, [218, 0, 218, 0, 33, 178, 234, 218, 220, 181, 0, 35, 183, 184, 261]), (5, [0, 236, 225, 236, 34, 0, 0, 237, 238, 177, 228, 236, 236, 236, 239]), (13, [169, 240, 169, 169, 0, 0, 171, 169, 172, 173, 169, 240, 174, 0, 175]), (11, [241, 242, 241, 0, 0, 243, 244, 241, 245, 246, 241, 0, 247, 248, 262]), (10, [218, 0, 218, 0, 219, 178, 37, 218, 220, 181, 0, 221, 222, 223, 261]), (5, [0, 224, 225, 224, 224, 0, 0, 226, 227, 179, 228, 224, 224, 224, 229]), (13, [251, 252, 253, 251, 0, 0, 254, 251, 251, 251, 255, 251, 256, 0, 263]), (9, [155, 0, 0, 156, 40, 157, 41, 155, 158, 0, 159, 44, 160, 161, 258]), (13, [264, 170, 264, 264, 0, 0, 265, 264, 266, 267, 264, 170, 268, 0, 269]), (4, [42, 186, 187, 188, 0, 0, 0, 189, 190, 191, 192, 186, 193, 194, 195]), (5, [0, 196, 197, 196, 196, 0, 0, 198, 199, 43, 200, 196, 196, 196, 201]), (10, [176, 0, 176, 0, 202, 178, 179, 176, 180, 181, 0, 203, 204, 205, 259]), (13, [264, 252, 264, 264, 0, 0, 254, 264, 266, 267, 264, 45, 268, 0, 269]), (1, [46, 0, 270, 0, 271, 272, 272, 209, 210, 211, 273, 0, 274, 214, 275]), (10, [218, 0, 218, 0, 240, 178, 276, 218, 220, 181, 0, 47, 183, 184, 261]), (4, [221, 186, 221, 48, 0, 0, 0, 221, 190, 191, 221, 186, 193, 194, 277]), (11, [241, 242, 241, 0, 0, 278, 278, 241, 245, 246, 241, 0, 279, 280, 262]), (2, [281, 0, 0, 282, 50, 283, 57, 281, 284, 285, 0, 59, 286, 287, 288]), (4, [289, 186, 289, 51, 0, 0, 0, 289, 290, 291, 54, 292, 293, 294, 295]), (5, [0, 296, 52, 296, 53, 0, 0, 297, 298, 299, 300, 296, 296, 296, 301]), (9, [155, 0, 0, 156, 164, 157, 197, 155, 158, 0, 159, 225, 160, 161, 162]), (13, [169, 302, 169, 302, 0, 0, 303, 169, 304, 305, 306, 302, 302, 0, 307]), (5, [0, 296, 55, 296, 56, 0, 0, 297, 298, 299, 300, 296, 296, 296, 301]), (9, [155, 0, 0, 156, 164, 157, 197, 155, 158, 0, 159, 225, 160, 161, 162]), (10, [218, 0, 218, 0, 219, 178, 224, 218, 308, 309, 0, 221, 222, 223, 230]), (5, [0, 310, 58, 310, 310, 0, 0, 311, 312, 313, 314, 310, 310, 310, 315]), (9, [155, 0, 0, 156, 164, 157, 197, 155, 158, 0, 159, 225, 160, 161, 162]), (4, [292, 186, 292, 60, 0, 0, 0, 292, 190, 191, 66, 186, 193, 194, 316]), (11, [317, 242, 317, 0, 0, 318, 319, 317, 245, 246, 61, 0, 320, 321, 322]), (9, [155, 0, 0, 323, 324, 157, 192, 155, 158, 0, 159, 62, 160, 161, 325]), (1, [63, 0, 326, 0, 327, 328, 329, 330, 331, 332, 333, 0, 334, 335, 336]), (10, [218, 0, 218, 0, 64, 178, 234, 218, 220, 181, 0, 241, 183, 184, 235])]
private def br_2 : List (Nat × List Nat) := [(5, [0, 236, 225, 236, 65, 0, 0, 237, 238, 177, 337, 236, 236, 236, 239]), (13, [169, 240, 169, 169, 0, 0, 171, 169, 172, 173, 169, 240, 174, 0, 175]), (11, [317, 242, 317, 0, 0, 318, 338, 317, 245, 246, 67, 0, 320, 321, 322]), (9, [155, 0, 0, 156, 324, 157, 192, 155, 158, 0, 159, 68, 160, 161, 325]), (1, [69, 0, 206, 0, 327, 339, 340, 330, 331, 332, 341, 0, 342, 343, 215]), (5, [0, 344, 225, 344, 70, 0, 0, 345, 346, 347, 337, 71, 344, 344, 348]), (10, [218, 0, 218, 0, 219, 178, 224, 218, 220, 181, 0, 241, 222, 223, 230]), (10, [218, 0, 218, 0, 219, 178, 224, 218, 220, 181, 0, 241, 222, 223, 230]), (6, [0, 149, 73, 84, 149, 94, 0, 150, 151, 152, 105, 149, 153, 154, 0]), (9, [155, 0, 0, 156, 74, 157, 75, 155, 158, 0, 159, 78, 160, 161, 162]), (13, [349, 170, 349, 349, 0, 0, 265, 349, 350, 351, 349, 170, 352, 0, 353]), (4, [76, 186, 187, 188, 0, 0, 0, 189, 190, 191, 192, 186, 193, 194, 195]), (5, [0, 196, 197, 196, 196, 0, 0, 198, 199, 77, 200, 196, 196, 196, 201]), (13, [354, 355, 354, 354, 0, 0, 356, 354, 357, 351, 354, 355, 358, 0, 359]), (13, [349, 252, 349, 349, 0, 0, 254, 349, 350, 351, 349, 79, 352, 0, 263]), (1, [80, 0, 270, 0, 360, 361, 361, 209, 210, 211, 273, 0, 362, 214, 361]), (10, [218, 0, 218, 0, 240, 363, 276, 218, 220, 181, 0, 81, 364, 83, 365]), (4, [221, 186, 221, 82, 0, 0, 0, 221, 190, 191, 221, 186, 193, 194, 217]), (11, [241, 242, 241, 0, 0, 366, 366, 241, 245, 246, 241, 0, 367, 368, 366]), (4, [223, 186, 223, 369, 0, 0, 0, 223, 190, 191, 223, 186, 193, 194, 217]), (9, [155, 0, 0, 156, 85, 157, 86, 155, 158, 0, 159, 89, 160, 161, 258]), (13, [349, 170, 349, 349, 0, 0, 265, 349, 350, 351, 349, 170, 352, 0, 353]), (4, [87, 186, 187, 188, 0, 0, 0, 189, 190, 191, 192, 186, 193, 194, 195]), (5, [0, 196, 197, 196, 196, 0, 0, 198, 199, 88, 200, 196, 196, 196, 201]), (10, [176, 0, 176, 0, 202, 370, 179, 176, 180, 181, 0, 203, 204, 205, 259]), (13, [349, 252, 349, 349, 0, 0, 254, 349, 350, 351, 349, 90, 352, 0, 263]), (1, [91, 0, 270, 0, 360, 361, 361, 209, 210, 211, 273, 0, 362, 214, 361]), (10, [218, 0, 218, 0, 240, 370, 276, 218, 220, 181, 0, 92, 371, 372, 261]), (4, [221, 186, 221, 93, 0, 0, 0, 221, 190, 191, 221, 186, 193, 194, 277]), (11, [241, 242, 241, 0, 0, 366, 366, 241, 245, 246, 241, 0, 367, 368, 366]), (9, [155, 0, 0, 156, 95, 157, 96, 155, 158, 0, 159, 99, 160, 161, 258]), (13, [349, 170, 349, 349, 0, 0, 265, 349, 350, 351, 349, 170, 352, 0, 269])]
private def br_3 : List (Nat × List Nat) := [(4, [97, 186, 187, 188, 0, 0, 0, 189, 190, 191, 192, 186, 193, 194, 195]), (5, [0, 196, 197, 196, 196, 0, 0, 198, 199, 98, 200, 196, 196, 196, 201]), (13, [354, 355, 354, 354, 0, 0, 356, 354, 357, 351, 354, 355, 358, 0, 373]), (13, [349, 252, 349, 349, 0, 0, 254, 349, 350, 351, 349, 100, 352, 0, 269]), (1, [101, 0, 270, 0, 360, 361, 361, 209, 210, 211, 273, 0, 362, 214, 361]), (10, [218, 0, 218, 0, 240, 363, 276, 218, 220, 181, 0, 102, 364, 104, 261]), (4, [221, 186, 221, 103, 0, 0, 0, 221, 190, 191, 221, 186, 193, 194, 277]), (11, [241, 242, 241, 0, 0, 366, 366, 241, 245, 246, 241, 0, 367, 368, 366]), (4, [223, 186, 223, 369, 0, 0, 0, 223, 190, 191, 223, 186, 193, 194, 374]), (9, [155, 0, 0, 156, 106, 157, 107, 155, 158, 0, 159, 110, 160, 161, 325]), (13, [349, 170, 349, 349, 0, 0, 265, 349, 350, 351, 349, 170, 352, 0, 353]), (4, [108, 186, 187, 188, 0, 0, 0, 189, 190, 191, 192, 186, 193, 194, 195]), (2, [281, 0, 0, 282, 289, 375, 109, 281, 284, 285, 0, 292, 293, 294, 288]), (5, [0, 310, 197, 310, 310, 0, 0, 311, 312, 313, 314, 310, 310, 310, 315]), (13, [349, 252, 349, 349, 0, 0, 254, 349, 350, 351, 349, 111, 352, 0, 263]), (1, [112, 0, 270, 0, 360, 361, 361, 209, 210, 211, 273, 0, 362, 214, 361]), (2, [281, 0, 0, 282, 302, 375, 376, 281, 284, 285, 0, 113, 377, 378, 288]), (4, [292, 186, 292, 114, 0, 0, 0, 292, 190, 191, 116, 186, 193, 194, 316]), (10, [218, 0, 218, 0, 240, 379, 234, 218, 220, 181, 0, 115, 380, 369, 235]), (11, [317, 242, 317, 0, 0, 366, 366, 317, 245, 246, 241, 0, 367, 368, 366]), (10, [218, 0, 218, 0, 219, 363, 276, 218, 220, 181, 0, 221, 222, 223, 365]), (2, [281, 0, 0, 381, 118, 283, 121, 281, 284, 285, 0, 123, 286, 287, 139]), (5, [0, 296, 119, 296, 120, 0, 0, 297, 298, 299, 300, 296, 296, 296, 382]), (9, [155, 0, 0, 156, 164, 157, 197, 155, 158, 0, 159, 225, 160, 161, 383]), (13, [169, 302, 169, 302, 0, 0, 303, 169, 304, 305, 306, 302, 302, 0, 384]), (5, [0, 310, 122, 310, 310, 0, 0, 311, 312, 313, 314, 310, 310, 310, 385]), (9, [155, 0, 0, 156, 164, 157, 197, 155, 158, 0, 159, 225, 160, 161, 383]), (1, [124, 0, 137, 0, 386, 138, 387, 209, 210, 211, 341, 0, 388, 389, 390]), (4, [292, 186, 292, 125, 0, 0, 0, 292, 190, 191, 130, 186, 193, 194, 135]), (11, [317, 242, 317, 0, 0, 318, 319, 317, 245, 246, 126, 0, 320, 321, 391]), (9, [155, 0, 0, 323, 324, 157, 192, 155, 158, 0, 159, 127, 160, 161, 392]), (10, [393, 0, 393, 0, 128, 379, 234, 393, 394, 395, 0, 396, 380, 369, 235])]
private def br_4 : List (Nat × List Nat) := [(5, [0, 236, 225, 236, 129, 0, 0, 237, 238, 177, 337, 236, 236, 236, 397]), (13, [169, 240, 169, 169, 0, 0, 171, 169, 172, 173, 169, 240, 174, 0, 175]), (11, [317, 242, 317, 0, 0, 318, 338, 317, 245, 246, 131, 0, 320, 321, 398]), (9, [155, 0, 0, 156, 324, 157, 192, 155, 158, 0, 159, 132, 160, 161, 392]), (5, [0, 344, 225, 344, 133, 0, 0, 345, 346, 347, 337, 134, 344, 344, 397]), (10, [399, 0, 399, 0, 400, 401, 224, 399, 402, 403, 0, 404, 405, 406, 230]), (10, [399, 0, 399, 0, 407, 401, 224, 399, 402, 403, 0, 408, 409, 410, 230]), (6, [0, 149, 136, 411, 149, 411, 0, 150, 151, 152, 316, 149, 153, 154, 0]), (9, [155, 0, 0, 156, 412, 157, 195, 155, 158, 0, 159, 217, 160, 161, 162]), (9, [155, 0, 0, 156, 413, 157, 414, 155, 158, 0, 159, 206, 160, 161, 415]), (13, [416, 417, 416, 416, 0, 0, 418, 416, 419, 420, 421, 416, 422, 0, 423]), (6, [0, 424, 140, 424, 424, 424, 0, 425, 426, 427, 288, 424, 424, 424, 0]), (5, [0, 428, 141, 428, 428, 0, 0, 429, 430, 431, 432, 428, 428, 428, 142]), (9, [155, 0, 0, 156, 168, 157, 201, 155, 158, 0, 159, 231, 160, 161, 162]), (9, [155, 0, 0, 156, 168, 157, 201, 155, 158, 0, 159, 231, 160, 161, 162])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(5293, 18514), (5421, 19154), (5293, 19282), (5293, 19026), (9389, 22610), (5293, 26706), (5293, 2130), (5421, 2770), (5293, 2898), (5293, 2642), (9389, 6226), (5293, 10322), (641, 31870), (5033, 19542), (929, 31838), (897, 31870), (6057, 18518), (5025, 27742), (9121, 23646), (17281, 15486), (977, 14378), (977, 15406), (849, 15534), (721, 15662), (977, 15402), (977, 31790), (9357, 2098), (945, 14346), (13517, 2098), (13709, 2098), (13965, 2098), (13453, 2098)]
private def lf_1 : List (Nat × Nat) := [(29837, 2098), (1157, 31354), (1237, 14890), (1189, 30810), (1221, 14906), (1413, 31354), (1669, 30842), (3285, 12842), (5285, 26714), (9381, 22618), (17541, 14906), (5293, 2066), (961, 15390), (961, 14362), (5421, 2706), (5293, 2834), (5293, 2578), (961, 15386), (9389, 6162), (5293, 10258), (961, 31774), (961, 14394), (961, 15422), (833, 15550), (705, 15678), (961, 15418), (961, 31806), (1173, 31338), (3221, 29290), (5269, 27242), (9365, 23146), (7081, 1030)]
private def lf_2 : List (Nat × Nat) := [(7081, 17494), (7081, 17478), (5421, 642), (5293, 770), (5293, 514), (7081, 1026), (11177, 21590), (7081, 25686), (7081, 17414), (2961, 29806), (19345, 13422), (1157, 30842), (1173, 30826), (1413, 30842), (3221, 28778), (5269, 26730), (9365, 22634), (1221, 14394), (3025, 13358), (1349, 15034), (1221, 15162), (3025, 13354), (1221, 30778), (17541, 14394), (3025, 29742), (17669, 15034), (17541, 15162), (1221, 14362), (17541, 14362), (1237, 14378), (1365, 15018), (1237, 15146)]
private def lf_3 : List (Nat × Nat) := [(1237, 30762), (1205, 14346), (3205, 28794), (5277, 2050), (3237, 28762), (3269, 12314), (5277, 2818), (5277, 2562), (7333, 24666), (11429, 20570), (19589, 12314), (20369, 12398), (11145, 17510), (2993, 12298), (2993, 13326), (2993, 29774), (16265, 16486), (15241, 17510), (31625, 1126), (17281, 14458), (17541, 14970), (19345, 12394), (17541, 14458), (19589, 12410), (2993, 29710), (9357, 2162), (945, 31822), (13709, 2162), (13965, 2162), (13453, 2162), (29837, 2162), (11145, 1030)]
private def lf_4 : List (Nat × Nat) := [(15501, 114), (15501, 98), (11145, 1026), (11405, 4210), (11145, 17414), (1221, 14346), (19605, 12394), (5277, 2146), (9373, 6242), (5277, 10338), (133, 31866), (4269, 3154), (165, 31834), (389, 31866), (645, 31866), (4261, 27738), (8357, 23642), (16517, 15482), (149, 31850), (405, 31850), (661, 31850), (2197, 29802), (4245, 27754), (8341, 23658), (16533, 15466), (213, 14378), (341, 15018), (213, 15146), (213, 14890), (213, 15402), (213, 30762), (181, 14346)]
private def lf_5 : List (Nat × Nat) := [(181, 31818), (181, 15114), (181, 14858), (181, 15370), (181, 30730), (1429, 30826), (1685, 30826), (197, 14394), (325, 15034), (197, 15162), (197, 14906), (197, 15418), (197, 30778), (18581, 13418), (2181, 29818), (2213, 29786), (2245, 12314), (6309, 25690), (10405, 21594), (18565, 13434), (5017, 3074), (945, 3074), (17281, 15482), (7065, 1030), (6317, 1106), (6301, 1122), (6301, 1090), (5405, 642), (5277, 770), (5277, 514), (6301, 1026), (10397, 5218)]
private def lf_6 : List (Nat × Nat) := [(6301, 9314), (7065, 17414), (2261, 13354), (2245, 13338), (8089, 16486), (6317, 1090), (6317, 1026), (10413, 5202), (6317, 9298), (2261, 12330), (2389, 12970), (2261, 13098), (2261, 12842), (2261, 28714), (9357, 18546), (13709, 18546), (13965, 18546), (13453, 18546), (945, 31758), (9357, 19058), (961, 14346), (13517, 2610), (13709, 19058), (13453, 19058), (29837, 2610), (15501, 16498), (15501, 16482), (11405, 20594), (1189, 14346), (5285, 10250), (17541, 14346), (5277, 18530)]
private def lf_7 : List (Nat × Nat) := [(9373, 22626), (5277, 26722), (9381, 6170), (1189, 14426), (5285, 10330), (9381, 6234), (29837, 2674), (25749, 6250), (165, 15450), (197, 14346), (4261, 11354), (8357, 7258), (1189, 14362), (5285, 10266), (4269, 19538), (213, 31786), (17281, 15422), (181, 31754), (197, 31802), (6317, 17490), (6317, 17474), (10413, 21586), (6317, 25682), (6317, 17410), (18565, 12314), (17281, 15386), (1157, 14362), (1413, 14362), (1669, 14362), (3205, 12314), (2261, 29738), (18565, 13338)]
private def lf_8 : List (Nat × Nat) := [(1157, 14394), (3985, 28782), (4001, 28766), (1413, 14394), (1669, 14394), (3205, 12346), (8081, 24686), (12177, 20590), (1173, 14378), (3969, 28798), (5269, 10282), (9365, 6186), (18581, 12394), (17297, 15470), (945, 1030), (961, 1030), (17281, 1030), (10381, 17506), (2229, 12298), (2229, 29770), (14733, 17506), (14989, 17506), (2229, 13322), (14477, 17506), (2229, 29706), (16517, 14458), (16645, 15098), (16517, 15226), (16517, 14970), (16517, 14394), (16645, 15034), (16517, 15162)]
private def lf_9 : List (Nat × Nat) := [(16517, 14906), (16517, 15418)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 143 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 143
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

private def g_s1 : Graph := extend g_0 14 3

private def g_s2 : Graph := extend g_s1 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 3 (extend g_s2 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 6 (extend g_s2 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 9 (extend g_s2 9 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5033) (b := 19542) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_0
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 4 6 _ sub' cert_1
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6057) (b := 18518) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_2
  · exact good_sound (a := 5025) (b := 27742) sub' (by decide)
  · exact good_sound (a := 9121) (b := 23646) sub' (by decide)
  · exact good_sound (a := 17281) (b := 15486) sub' (by decide)

private def g_s3 : Graph := extend g_s1 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 22 (extend g_s3 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 25 (extend g_s3 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 28 (extend g_s3 9 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5033) (b := 19542) sub' (by decide)
  · exact sound deg 3 22 _ sub' cert_3
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 4 25 _ sub' cert_4
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6057) (b := 18518) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_5
  · exact good_sound (a := 5025) (b := 27742) sub' (by decide)
  · exact good_sound (a := 9121) (b := 23646) sub' (by decide)
  · exact good_sound (a := 17281) (b := 14458) sub' (by decide)

private def g_s4 : Graph := extend g_s1 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 40 (extend g_s4 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 41 (extend g_s4 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 44 (extend g_s4 9 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5033) (b := 19542) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_6
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 4 41 _ sub' cert_7
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6057) (b := 18518) sub' (by decide)
  · exact sound deg 6 44 _ sub' cert_8
  · exact good_sound (a := 5025) (b := 27742) sub' (by decide)
  · exact good_sound (a := 9121) (b := 23646) sub' (by decide)
  · exact good_sound (a := 17281) (b := 14458) sub' (by decide)

private def g_s5 : Graph := extend g_s1 6 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 50 (extend g_s5 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 57 (extend g_s5 2 6) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 2 11

private def g_s7 : Graph := extend g_s6 4 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 61 (extend g_s7 11 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2181) (b := 29818) sub' (by decide)
  · exact good_sound (a := 5277) (b := 2050) sub' (by decide)
  · exact good_sound (a := 2181) (b := 29818) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 29786) sub' (by decide)
  · exact good_sound (a := 2245) (b := 12314) sub' (by decide)
  · exact good_sound (a := 2181) (b := 29818) sub' (by decide)
  · exact good_sound (a := 5277) (b := 2818) sub' (by decide)
  · exact good_sound (a := 5277) (b := 2562) sub' (by decide)
  · exact sound deg 6 61 _ sub' cert_11
  · exact absurd rfl hne
  · exact good_sound (a := 6309) (b := 25690) sub' (by decide)
  · exact good_sound (a := 10405) (b := 21594) sub' (by decide)
  · exact good_sound (a := 18565) (b := 13434) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 66 (extend g_s6 4 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2197) (b := 29802) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2066) sub' (by decide)
  · exact good_sound (a := 2197) (b := 29802) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2197) (b := 29802) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2834) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2578) sub' (by decide)
  · exact sound deg 6 66 _ sub' cert_12
  · exact good_sound (a := 5293) (b := 2066) sub' (by decide)
  · exact good_sound (a := 9389) (b := 6162) sub' (by decide)
  · exact good_sound (a := 5293) (b := 10258) sub' (by decide)
  · exact good_sound (a := 18581) (b := 13418) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 4269) (b := 3154) sub' (by decide)
  · exact sound deg 4 50 _ sub' cert_9
  · exact good_sound (a := 165) (b := 31834) sub' (by decide)
  · exact sound deg 3 57 _ sub' cert_10
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact good_sound (a := 389) (b := 31866) sub' (by decide)
  · exact good_sound (a := 645) (b := 31866) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 4261) (b := 27738) sub' (by decide)
  · exact good_sound (a := 8357) (b := 23642) sub' (by decide)
  · exact good_sound (a := 16517) (b := 15482) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5293) (b := 2130) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 5293) (b := 2130) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 5421) (b := 2770) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2898) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2642) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 5293) (b := 2130) sub' (by decide)
  · exact good_sound (a := 9389) (b := 6226) sub' (by decide)
  · exact good_sound (a := 5293) (b := 10322) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s8 : Graph := extend g_0 14 5

private def g_s9 : Graph := extend g_s8 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 74 (extend g_s9 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 75 (extend g_s9 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 78 (extend g_s9 9 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5033) (b := 19542) sub' (by decide)
  · exact sound deg 2 74 _ sub' cert_13
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 4 75 _ sub' cert_14
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6057) (b := 18518) sub' (by decide)
  · exact sound deg 6 78 _ sub' cert_15
  · exact good_sound (a := 5025) (b := 27742) sub' (by decide)
  · exact good_sound (a := 9121) (b := 23646) sub' (by decide)
  · exact good_sound (a := 17281) (b := 15486) sub' (by decide)

private def g_s10 : Graph := extend g_s8 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 85 (extend g_s10 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 86 (extend g_s10 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 89 (extend g_s10 9 11) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5033) (b := 19542) sub' (by decide)
  · exact sound deg 2 85 _ sub' cert_16
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 4 86 _ sub' cert_17
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6057) (b := 18518) sub' (by decide)
  · exact sound deg 6 89 _ sub' cert_18
  · exact good_sound (a := 5025) (b := 27742) sub' (by decide)
  · exact good_sound (a := 9121) (b := 23646) sub' (by decide)
  · exact good_sound (a := 17281) (b := 14458) sub' (by decide)

private def g_s11 : Graph := extend g_s8 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 95 (extend g_s11 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 96 (extend g_s11 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 99 (extend g_s11 9 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5033) (b := 19542) sub' (by decide)
  · exact sound deg 2 95 _ sub' cert_19
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 4 96 _ sub' cert_20
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6057) (b := 18518) sub' (by decide)
  · exact sound deg 6 99 _ sub' cert_21
  · exact good_sound (a := 5025) (b := 27742) sub' (by decide)
  · exact good_sound (a := 9121) (b := 23646) sub' (by decide)
  · exact good_sound (a := 17281) (b := 14458) sub' (by decide)

private def g_s12 : Graph := extend g_s8 6 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 106 (extend g_s12 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 4 107 (extend g_s12 9 6) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 6 111 (extend g_s13 13 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9357) (b := 18546) sub' (by decide)
  · exact good_sound (a := 2993) (b := 12298) sub' (by decide)
  · exact good_sound (a := 9357) (b := 18546) sub' (by decide)
  · exact good_sound (a := 9357) (b := 18546) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2993) (b := 29774) sub' (by decide)
  · exact good_sound (a := 9357) (b := 18546) sub' (by decide)
  · exact good_sound (a := 13709) (b := 18546) sub' (by decide)
  · exact good_sound (a := 13965) (b := 18546) sub' (by decide)
  · exact good_sound (a := 9357) (b := 18546) sub' (by decide)
  · exact sound deg 6 111 _ sub' cert_24
  · exact good_sound (a := 13453) (b := 18546) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2993) (b := 29710) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5033) (b := 19542) sub' (by decide)
  · exact sound deg 2 106 _ sub' cert_22
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact sound deg 4 107 _ sub' cert_23
  · exact good_sound (a := 641) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6057) (b := 18518) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 5025) (b := 27742) sub' (by decide)
  · exact good_sound (a := 9121) (b := 23646) sub' (by decide)
  · exact good_sound (a := 17281) (b := 15482) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5293) (b := 2130) sub' (by decide)
  · exact node_9 deg sub'
  · exact node_10 deg sub'
  · exact good_sound (a := 5293) (b := 2130) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 5421) (b := 2770) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2898) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2642) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 5293) (b := 2130) sub' (by decide)
  · exact good_sound (a := 9389) (b := 6226) sub' (by decide)
  · exact good_sound (a := 5293) (b := 10322) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s14 : Graph := extend g_0 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 118 (extend g_s14 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 121 (extend g_s14 2 6) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 2 11

private def g_s16 : Graph := extend g_s15 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 6 125 (extend g_s16 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 5 130 (extend g_s16 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 3 135 (extend g_s16 4 14) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2197) (b := 29802) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2066) sub' (by decide)
  · exact good_sound (a := 2197) (b := 29802) sub' (by decide)
  · exact sound deg 6 125 _ sub' cert_27
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2197) (b := 29802) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2834) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2578) sub' (by decide)
  · exact sound deg 5 130 _ sub' cert_28
  · exact good_sound (a := 5293) (b := 2066) sub' (by decide)
  · exact good_sound (a := 9389) (b := 6162) sub' (by decide)
  · exact good_sound (a := 5293) (b := 10258) sub' (by decide)
  · exact sound deg 3 135 _ sub' cert_29

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 137 (extend g_s15 1 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 138 (extend g_s15 1 5) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_16 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 137 _ sub' cert_30
  · exact absurd (by decide) hn
  · exact good_sound (a := 6317) (b := 17490) sub' (by decide)
  · exact sound deg 2 138 _ sub' cert_31
  · exact good_sound (a := 6317) (b := 17474) sub' (by decide)
  · exact good_sound (a := 5421) (b := 642) sub' (by decide)
  · exact good_sound (a := 5293) (b := 770) sub' (by decide)
  · exact good_sound (a := 5293) (b := 514) sub' (by decide)
  · exact good_sound (a := 6317) (b := 1026) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10413) (b := 21586) sub' (by decide)
  · exact good_sound (a := 6317) (b := 25682) sub' (by decide)
  · exact good_sound (a := 6317) (b := 17410) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 4 139 (extend g_s14 2 14) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 4269) (b := 19538) sub' (by decide)
  · exact sound deg 3 118 _ sub' cert_25
  · exact good_sound (a := 165) (b := 31834) sub' (by decide)
  · exact sound deg 3 121 _ sub' cert_26
  · exact good_sound (a := 133) (b := 31866) sub' (by decide)
  · exact good_sound (a := 389) (b := 31866) sub' (by decide)
  · exact good_sound (a := 645) (b := 31866) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_15 deg sub'
  · exact good_sound (a := 4261) (b := 27738) sub' (by decide)
  · exact good_sound (a := 8357) (b := 23642) sub' (by decide)
  · exact sound deg 4 139 _ sub' cert_32

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5293) (b := 18514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 5293) (b := 18514) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 5293) (b := 18514) sub' (by decide)
  · exact good_sound (a := 5421) (b := 19154) sub' (by decide)
  · exact good_sound (a := 5293) (b := 19282) sub' (by decide)
  · exact good_sound (a := 5293) (b := 19026) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 5293) (b := 18514) sub' (by decide)
  · exact good_sound (a := 9389) (b := 22610) sub' (by decide)
  · exact good_sound (a := 5293) (b := 26706) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29786

theorem PEqualNP.Outside.L_lib_29786 : let N : List (List ℕ) := [[7, 8], [3, 11], [1, 10], [12, 13], [5, 6], [0, 6], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [1, 3], [3, 4], [4, 5, 13], [4, 5], [0, 2]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29786.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

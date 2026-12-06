import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29998

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 14 ∧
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
  a.testBit 11 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [124, 0, 0, 124, 124, 124, 124, 124, 124, 0, 125, 124, 126, 1, 66]), (14, [0, 0, 127, 128, 129, 130, 131, 132, 133, 134, 2, 3, 135, 136, 0]), (1, [137, 0, 0, 138, 139, 140, 141, 142, 143, 144, 0, 137, 145, 146, 147]), (7, [148, 0, 4, 148, 148, 148, 148, 0, 0, 20, 149, 148, 150, 37, 53]), (10, [5, 151, 0, 6, 8, 152, 153, 154, 155, 156, 0, 0, 14, 157, 151]), (2, [0, 158, 0, 159, 160, 161, 162, 163, 164, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 168, 0, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 7]), (2, [0, 158, 0, 179, 160, 180, 162, 163, 164, 165, 158, 166, 167, 0, 158]), (3, [181, 0, 182, 0, 0, 9, 183, 184, 185, 186, 187, 181, 188, 189, 12]), (4, [190, 191, 0, 190, 0, 0, 10, 192, 193, 194, 195, 190, 196, 197, 191]), (2, [0, 158, 0, 11, 198, 199, 162, 163, 164, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 200, 0, 201, 202, 203, 204, 205, 206, 207, 176, 177, 208, 179]), (2, [0, 158, 0, 13, 209, 210, 162, 163, 164, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 200, 0, 201, 202, 203, 204, 205, 206, 207, 176, 177, 208, 179]), (12, [0, 211, 0, 15, 16, 212, 213, 214, 215, 216, 211, 217, 0, 218, 211]), (0, [0, 0, 219, 0, 220, 221, 222, 223, 224, 225, 175, 226, 227, 228, 229]), (3, [230, 0, 231, 0, 0, 17, 232, 233, 234, 235, 187, 230, 236, 237, 238]), (4, [239, 240, 0, 239, 0, 0, 18, 241, 242, 243, 195, 239, 196, 244, 240]), (5, [245, 0, 246, 245, 247, 0, 0, 19, 248, 249, 250, 245, 251, 252, 253]), (6, [254, 255, 0, 254, 254, 256, 0, 0, 257, 258, 259, 254, 260, 261, 255]), (10, [21, 151, 0, 22, 24, 152, 153, 154, 155, 156, 0, 0, 30, 157, 151]), (2, [0, 158, 0, 159, 160, 161, 162, 262, 263, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 168, 0, 169, 170, 171, 264, 265, 174, 175, 176, 177, 178, 23]), (2, [0, 158, 0, 179, 160, 180, 162, 266, 263, 165, 158, 166, 167, 0, 158]), (3, [181, 0, 182, 0, 0, 25, 183, 267, 268, 186, 187, 181, 188, 189, 28]), (4, [190, 191, 0, 190, 0, 0, 26, 192, 193, 194, 195, 190, 196, 197, 191]), (2, [0, 158, 0, 27, 198, 199, 162, 262, 263, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 200, 0, 201, 202, 203, 269, 270, 206, 207, 176, 177, 208, 179]), (2, [0, 158, 0, 29, 209, 210, 162, 271, 263, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 200, 0, 201, 202, 203, 269, 270, 206, 207, 176, 177, 208, 179]), (12, [0, 211, 0, 31, 32, 212, 213, 214, 215, 216, 211, 217, 0, 218, 211]), (0, [0, 0, 219, 0, 220, 221, 222, 272, 273, 225, 175, 226, 227, 228, 229])]
private def br_1 : List (Nat × List Nat) := [(3, [230, 0, 231, 0, 0, 33, 232, 274, 275, 235, 187, 230, 236, 237, 238]), (4, [239, 240, 0, 239, 0, 0, 34, 241, 242, 243, 195, 239, 196, 244, 240]), (5, [245, 0, 246, 245, 247, 0, 0, 35, 276, 249, 250, 245, 251, 252, 253]), (6, [254, 277, 0, 254, 254, 256, 0, 0, 36, 278, 259, 254, 260, 279, 277]), (8, [280, 281, 0, 280, 280, 280, 280, 282, 0, 0, 283, 280, 284, 285, 281]), (10, [38, 151, 0, 39, 41, 152, 153, 154, 155, 156, 0, 0, 47, 157, 151]), (2, [0, 286, 0, 159, 160, 161, 162, 262, 287, 288, 286, 166, 289, 0, 286]), (0, [0, 0, 168, 0, 169, 170, 171, 290, 291, 292, 175, 176, 177, 178, 40]), (2, [0, 286, 0, 179, 160, 180, 162, 266, 287, 288, 286, 166, 289, 0, 286]), (3, [181, 0, 182, 0, 0, 42, 183, 293, 294, 295, 187, 181, 188, 189, 45]), (4, [190, 191, 0, 190, 0, 0, 43, 192, 193, 194, 195, 190, 196, 197, 191]), (2, [0, 286, 0, 44, 296, 297, 162, 262, 287, 288, 286, 166, 289, 0, 286]), (0, [0, 0, 200, 0, 298, 299, 203, 300, 301, 302, 207, 176, 177, 208, 179]), (2, [0, 286, 0, 46, 209, 210, 162, 271, 287, 288, 286, 166, 289, 0, 286]), (0, [0, 0, 200, 0, 298, 299, 203, 300, 301, 302, 207, 176, 177, 208, 179]), (12, [0, 211, 0, 48, 49, 212, 213, 214, 215, 216, 211, 217, 0, 218, 211]), (0, [0, 0, 219, 0, 220, 221, 222, 303, 304, 305, 175, 226, 227, 228, 229]), (3, [230, 0, 231, 0, 0, 50, 232, 306, 307, 308, 187, 230, 236, 237, 238]), (4, [239, 240, 0, 239, 0, 0, 51, 241, 242, 243, 195, 239, 196, 244, 240]), (5, [245, 0, 246, 245, 247, 0, 0, 52, 309, 310, 250, 245, 251, 252, 253]), (6, [254, 311, 0, 254, 254, 256, 0, 0, 312, 313, 259, 254, 260, 279, 311]), (10, [54, 151, 0, 55, 57, 152, 153, 154, 155, 156, 0, 0, 63, 157, 151]), (2, [0, 158, 0, 159, 160, 161, 162, 262, 164, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 168, 0, 169, 170, 171, 264, 173, 174, 175, 176, 177, 178, 56]), (2, [0, 158, 0, 179, 160, 180, 162, 266, 164, 165, 158, 166, 167, 0, 158]), (3, [181, 0, 182, 0, 0, 58, 183, 267, 185, 186, 187, 181, 188, 189, 61]), (4, [190, 191, 0, 190, 0, 0, 59, 192, 193, 194, 195, 190, 196, 197, 191]), (2, [0, 158, 0, 60, 198, 199, 162, 262, 164, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 200, 0, 201, 202, 203, 269, 205, 206, 207, 176, 177, 208, 179]), (2, [0, 158, 0, 62, 209, 210, 162, 271, 164, 165, 158, 166, 167, 0, 158]), (0, [0, 0, 200, 0, 201, 202, 203, 269, 205, 206, 207, 176, 177, 208, 179]), (12, [0, 211, 0, 64, 65, 212, 213, 214, 215, 216, 211, 217, 0, 218, 211])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 219, 0, 220, 221, 222, 272, 224, 225, 175, 226, 227, 228, 229]), (13, [0, 314, 315, 316, 317, 317, 317, 317, 318, 319, 320, 315, 315, 0, 0]), (8, [321, 67, 0, 321, 321, 321, 321, 321, 0, 0, 283, 321, 284, 86, 105]), (14, [0, 0, 127, 322, 323, 324, 325, 326, 327, 328, 68, 69, 135, 136, 0]), (1, [137, 0, 0, 138, 139, 140, 141, 142, 329, 144, 0, 137, 145, 146, 147]), (10, [70, 151, 0, 71, 73, 330, 331, 332, 333, 334, 0, 0, 79, 157, 151]), (13, [0, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 336, 336, 0, 0]), (0, [0, 0, 345, 0, 169, 170, 171, 264, 173, 346, 175, 176, 177, 178, 72]), (13, [0, 335, 336, 347, 338, 348, 340, 349, 342, 343, 344, 336, 336, 0, 0]), (3, [181, 0, 350, 0, 0, 74, 183, 267, 185, 351, 187, 181, 188, 189, 77]), (4, [190, 191, 0, 190, 0, 0, 75, 352, 353, 354, 195, 190, 196, 197, 191]), (13, [0, 335, 336, 76, 355, 356, 340, 341, 342, 343, 344, 336, 336, 0, 0]), (0, [0, 0, 357, 0, 358, 359, 203, 269, 205, 360, 207, 176, 177, 361, 347]), (13, [0, 335, 336, 78, 362, 363, 340, 364, 342, 343, 344, 336, 336, 0, 0]), (0, [0, 0, 357, 0, 358, 359, 203, 269, 205, 360, 207, 176, 177, 361, 347]), (12, [0, 211, 0, 80, 81, 365, 366, 367, 368, 369, 211, 217, 0, 218, 211]), (0, [0, 0, 370, 0, 220, 221, 222, 272, 224, 371, 175, 226, 227, 228, 229]), (3, [230, 0, 372, 0, 0, 82, 232, 274, 234, 373, 187, 230, 236, 237, 238]), (4, [239, 240, 0, 239, 0, 0, 83, 374, 375, 376, 195, 239, 196, 244, 240]), (5, [245, 0, 377, 245, 247, 0, 0, 84, 248, 378, 250, 245, 251, 252, 253]), (6, [254, 277, 0, 254, 254, 256, 0, 0, 85, 379, 259, 254, 260, 279, 277]), (7, [380, 0, 381, 380, 380, 380, 382, 0, 0, 281, 149, 380, 150, 312, 383]), (14, [0, 0, 127, 128, 129, 130, 131, 132, 133, 328, 87, 88, 135, 136, 0]), (1, [137, 0, 0, 138, 139, 140, 141, 142, 143, 144, 0, 137, 145, 146, 147]), (10, [89, 151, 0, 90, 92, 152, 153, 154, 155, 334, 0, 0, 98, 157, 151]), (2, [0, 384, 0, 159, 160, 161, 162, 262, 164, 385, 384, 166, 386, 0, 384]), (0, [0, 0, 168, 0, 169, 170, 171, 264, 173, 387, 175, 176, 177, 178, 91]), (2, [0, 384, 0, 179, 160, 180, 162, 266, 164, 385, 384, 166, 386, 0, 384]), (3, [181, 0, 182, 0, 0, 93, 183, 267, 185, 388, 187, 181, 188, 189, 96]), (4, [190, 191, 0, 190, 0, 0, 94, 192, 193, 354, 195, 190, 196, 197, 191]), (2, [0, 384, 0, 95, 389, 390, 162, 262, 164, 385, 384, 166, 386, 0, 384]), (0, [0, 0, 200, 0, 391, 392, 203, 269, 205, 393, 207, 176, 177, 208, 179])]
private def br_3 : List (Nat × List Nat) := [(2, [0, 384, 0, 97, 209, 210, 162, 271, 164, 385, 384, 166, 386, 0, 384]), (0, [0, 0, 200, 0, 391, 392, 203, 269, 205, 393, 207, 176, 177, 208, 179]), (12, [0, 211, 0, 99, 100, 212, 213, 214, 215, 369, 211, 217, 0, 218, 211]), (0, [0, 0, 219, 0, 220, 221, 222, 272, 224, 394, 175, 226, 227, 228, 229]), (3, [230, 0, 231, 0, 0, 101, 232, 274, 234, 395, 187, 230, 236, 237, 238]), (4, [239, 240, 0, 239, 0, 0, 102, 241, 242, 376, 195, 239, 196, 244, 240]), (5, [245, 0, 246, 245, 247, 0, 0, 103, 248, 396, 250, 245, 251, 252, 253]), (6, [254, 277, 0, 254, 254, 256, 0, 0, 104, 379, 259, 254, 260, 279, 277]), (7, [380, 0, 257, 380, 380, 380, 382, 0, 0, 285, 149, 380, 150, 312, 397]), (14, [0, 0, 127, 322, 323, 324, 325, 326, 327, 328, 106, 107, 135, 136, 0]), (1, [137, 0, 0, 138, 139, 140, 141, 142, 143, 144, 0, 137, 145, 146, 147]), (10, [108, 151, 0, 109, 111, 330, 331, 332, 333, 334, 0, 0, 117, 157, 151]), (13, [0, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 336, 336, 0, 0]), (0, [0, 0, 345, 0, 169, 170, 171, 264, 173, 346, 175, 176, 177, 178, 110]), (13, [0, 335, 336, 347, 338, 348, 340, 349, 342, 343, 344, 336, 336, 0, 0]), (3, [181, 0, 350, 0, 0, 112, 183, 267, 185, 351, 187, 181, 188, 189, 115]), (4, [190, 191, 0, 190, 0, 0, 113, 352, 353, 354, 195, 190, 196, 197, 191]), (13, [0, 335, 336, 114, 355, 356, 340, 341, 342, 343, 344, 336, 336, 0, 0]), (0, [0, 0, 357, 0, 358, 359, 203, 269, 205, 360, 207, 176, 177, 361, 347]), (13, [0, 335, 336, 116, 362, 363, 340, 364, 342, 343, 344, 336, 336, 0, 0]), (0, [0, 0, 357, 0, 358, 359, 203, 269, 205, 360, 207, 176, 177, 361, 347]), (12, [0, 211, 0, 118, 119, 365, 366, 367, 368, 369, 211, 217, 0, 218, 211]), (0, [0, 0, 370, 0, 220, 221, 222, 272, 224, 371, 175, 226, 227, 228, 229]), (3, [230, 0, 372, 0, 0, 120, 232, 274, 234, 373, 187, 230, 236, 237, 238]), (4, [239, 240, 0, 239, 0, 0, 121, 374, 375, 376, 195, 239, 196, 244, 240]), (5, [245, 0, 377, 245, 247, 0, 0, 122, 248, 378, 250, 245, 251, 252, 253]), (6, [254, 277, 0, 254, 254, 256, 0, 0, 123, 379, 259, 254, 260, 279, 277]), (7, [380, 0, 381, 380, 380, 380, 382, 0, 0, 281, 149, 380, 150, 312, 397])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(3065, 25606), (4089, 24582), (7161, 25606), (3075, 24580), (2055, 25592), (2055, 25584), (2055, 25568), (2055, 25536), (2055, 25472), (2055, 25344), (2055, 25088), (3075, 28676), (2055, 24576), (2051, 25604), (2059, 25604), (2099, 25604), (2083, 25604), (2243, 25604), (2179, 25604), (2819, 25604), (2563, 25604), (6147, 25604), (2077, 24578), (2077, 16386), (2297, 25606), (3321, 24582), (6393, 25606), (2077, 17410), (2077, 26594), (2077, 26562), (2077, 26498), (2077, 26370)]
private def lf_1 : List (Nat × Nat) := [(2077, 26114), (2077, 25602), (11257, 17414), (6172, 17411), (6164, 17419), (6244, 17419), (6212, 17467), (6276, 17467), (6404, 17659), (6660, 17659), (6148, 26619), (11257, 21510), (2053, 26618), (2069, 17418), (2149, 17418), (2117, 17466), (2181, 17466), (2309, 17658), (2565, 17658), (3073, 24582), (2049, 26622), (6145, 26622), (10241, 18426), (6158, 16385), (6182, 16385), (2057, 26614), (2061, 26610), (2125, 17458), (2189, 17458), (2317, 17650), (2573, 17650), (3081, 24582)]
private def lf_2 : List (Nat × Nat) := [(6153, 26614), (10249, 18418), (2073, 25606), (2157, 17426), (2157, 26514), (2157, 26386), (2157, 26130), (3097, 24582), (6169, 25606), (2157, 25618), (11241, 17430), (11225, 17446), (2053, 26610), (11249, 17422), (11233, 17438), (2117, 17458), (2181, 17458), (2309, 17650), (2565, 17650), (3073, 25598), (10241, 18430), (6164, 16393), (6182, 16393), (2077, 21506), (2077, 30690), (2077, 30658), (2077, 30594), (2077, 30466), (2077, 30210), (6144, 26623), (2077, 29698), (2053, 30714)]
private def lf_3 : List (Nat × Nat) := [(2069, 21514), (2149, 21514), (2117, 21562), (2181, 21562), (2309, 21754), (2565, 21754), (2049, 30718), (6145, 25606), (10241, 22522), (7178, 16385), (2057, 30710), (2061, 30706), (2125, 21554), (2189, 21554), (2317, 21746), (2573, 21746), (6153, 25606), (10249, 22514), (7218, 16393), (2073, 29702), (2157, 21522), (2157, 30610), (2157, 30482), (2157, 30226), (2157, 29714), (2089, 30678), (2093, 30674), (2105, 29702), (2349, 21714), (2605, 21714), (3129, 24582), (6201, 25606)]
private def lf_4 : List (Nat × Nat) := [(10281, 22482), (7378, 16425), (2137, 29702), (2221, 21586), (2169, 29702), (2221, 30546), (2221, 30290), (3193, 24582), (6265, 25606), (2221, 29778), (6532, 17467), (11001, 17670), (2437, 17466), (2309, 26362), (6278, 16385), (2445, 17458), (2317, 26354), (2437, 17458), (2309, 26354), (6278, 16393), (2437, 21562), (2309, 30458), (2445, 21554), (2317, 30450), (2349, 30418), (2477, 21586), (2477, 30290), (2477, 29778), (2425, 29702), (2733, 21842), (2553, 29702), (3577, 24582)]
private def lf_5 : List (Nat × Nat) := [(6649, 25606), (2733, 30034), (10489, 17414), (10489, 18182), (10489, 17926), (10489, 21510), (10369, 17466), (2309, 25850), (2565, 25850), (10377, 17458), (2317, 25842), (2573, 25842), (10473, 17430), (10457, 17446), (10481, 17422), (10465, 17438), (10369, 17534), (2309, 25842), (2565, 25842), (10369, 21562), (2309, 29946), (2565, 29946), (10377, 21554), (2317, 29938), (2573, 29938), (2349, 29906), (2605, 29906), (10409, 21586), (10409, 22354), (10409, 22098), (14342, 16633), (14340, 16633)]
private def lf_6 : List (Nat × Nat) := [(15352, 17415), (15344, 17423), (14596, 16633), (14852, 16633), (15364, 16633), (2553, 25606), (2055, 17400), (2055, 17392), (2055, 17376), (2055, 17344), (2055, 17280), (2055, 17152), (2055, 16896), (2307, 25604), (2077, 18402), (2077, 18370), (2077, 18306), (2077, 18178), (2077, 17922), (14342, 17401), (14340, 18427), (14364, 17411), (14356, 17419), (14436, 17419), (14404, 17467), (14724, 17467), (14596, 17659), (14852, 17915), (15364, 17401), (2053, 18426), (2565, 17914), (14350, 16385)]
private def lf_7 : List (Nat × Nat) := [(14374, 16385), (14470, 16385), (2061, 18418), (2573, 17906), (2157, 18322), (2157, 18194), (2157, 17938), (14356, 17385), (14374, 17369), (2053, 18418), (14350, 17393), (14350, 17377), (2565, 17906), (10241, 18418), (14356, 16393), (14374, 16393), (14470, 16393), (2077, 22498), (2077, 22466), (2077, 22402), (2077, 22274), (2077, 22018), (2053, 22522), (2565, 22010), (2061, 22514), (2573, 22002), (2157, 22418), (2157, 22290), (2157, 22034), (2093, 22482), (2605, 21970), (2477, 22098)]
private def lf_8 : List (Nat × Nat) := [(2233, 29702), (2221, 22354), (2297, 29702), (7506, 16553), (10745, 17414), (10745, 17926), (10745, 21510), (2565, 26106), (2573, 26098), (10729, 17430), (10713, 17446), (10737, 17422), (10721, 17438), (2565, 26098), (2565, 30202), (2573, 30194), (2605, 30162), (8018, 16553)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 124 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 124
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

private def g_s1 : Graph := extend g_0 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 14 10) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 14 11

private def g_s3 : Graph := extend g_s2 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s3 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 6 (extend g_s3 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 8 (extend g_s3 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 14 (extend g_s3 10 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 5 _ sub' cert_1
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 6 _ sub' cert_2
  · exact sound deg 5 8 _ sub' cert_3
  · exact good_sound (a := 2077) (b := 26594) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26562) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26498) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26370) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26114) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 14 _ sub' cert_4
  · exact good_sound (a := 2077) (b := 25602) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)

private def g_s4 : Graph := extend g_s2 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 21 (extend g_s4 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 22 (extend g_s4 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 24 (extend g_s4 10 4) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 31 (extend g_s5 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 32 (extend g_s5 12 4) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 31 _ sub' cert_8
  · exact sound deg 6 32 _ sub' cert_9
  · exact good_sound (a := 2077) (b := 30690) sub' (by decide)
  · exact good_sound (a := 2077) (b := 30658) sub' (by decide)
  · exact good_sound (a := 2077) (b := 30594) sub' (by decide)
  · exact good_sound (a := 2077) (b := 30466) sub' (by decide)
  · exact good_sound (a := 2077) (b := 30210) sub' (by decide)
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)
  · exact good_sound (a := 6144) (b := 26623) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2077) (b := 29698) sub' (by decide)
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 21 _ sub' cert_5
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 22 _ sub' cert_6
  · exact sound deg 5 24 _ sub' cert_7
  · exact good_sound (a := 2077) (b := 26594) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26562) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26498) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26370) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26114) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 2077) (b := 25602) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)

private def g_s6 : Graph := extend g_s2 7 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 38 (extend g_s6 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 39 (extend g_s6 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 41 (extend g_s6 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 47 (extend g_s6 10 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 38 _ sub' cert_10
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 39 _ sub' cert_11
  · exact sound deg 5 41 _ sub' cert_12
  · exact good_sound (a := 2077) (b := 26594) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26562) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26498) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26370) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26114) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 47 _ sub' cert_13
  · exact good_sound (a := 2077) (b := 25602) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 53 (extend g_s2 7 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2297) (b := 25606) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 2297) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2297) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2297) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2297) (b := 25606) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 3321) (b := 24582) sub' (by decide)
  · exact good_sound (a := 2297) (b := 25606) sub' (by decide)
  · exact good_sound (a := 6393) (b := 25606) sub' (by decide)
  · exact node_6 deg sub'
  · exact sound deg 6 53 _ sub' cert_14

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3075) (b := 24580) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25592) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25584) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25568) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25536) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25344) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25088) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact node_2 deg sub'
  · exact good_sound (a := 3075) (b := 28676) sub' (by decide)
  · exact good_sound (a := 2055) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private def g_s7 : Graph := extend g_0 9 14

private def g_s8 : Graph := extend g_s7 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 68 (extend g_s8 14 10) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 70 (extend g_s9 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 71 (extend g_s9 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 5 73 (extend g_s9 10 4) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 80 (extend g_s10 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 81 (extend g_s10 12 4) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 80 _ sub' cert_19
  · exact sound deg 6 81 _ sub' cert_20
  · exact good_sound (a := 2077) (b := 22498) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22466) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22402) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22274) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22018) sub' (by decide)
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)
  · exact good_sound (a := 6144) (b := 26623) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2077) (b := 29698) sub' (by decide)
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 70 _ sub' cert_16
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 71 _ sub' cert_17
  · exact sound deg 5 73 _ sub' cert_18
  · exact good_sound (a := 2077) (b := 18402) sub' (by decide)
  · exact good_sound (a := 2077) (b := 18370) sub' (by decide)
  · exact good_sound (a := 2077) (b := 18306) sub' (by decide)
  · exact good_sound (a := 2077) (b := 18178) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17922) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 2077) (b := 25602) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3075) (b := 24580) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17400) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17392) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17376) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17344) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17280) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17152) sub' (by decide)
  · exact good_sound (a := 2055) (b := 16896) sub' (by decide)
  · exact sound deg 2 68 _ sub' cert_15
  · exact node_9 deg sub'
  · exact good_sound (a := 3075) (b := 28676) sub' (by decide)
  · exact good_sound (a := 2055) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private def g_s11 : Graph := extend g_s7 8 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 87 (extend g_s11 14 10) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 89 (extend g_s12 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 90 (extend g_s12 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 5 92 (extend g_s12 10 4) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 99 (extend g_s13 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 100 (extend g_s13 12 4) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 99 _ sub' cert_25
  · exact sound deg 6 100 _ sub' cert_26
  · exact good_sound (a := 2077) (b := 30690) sub' (by decide)
  · exact good_sound (a := 2077) (b := 30658) sub' (by decide)
  · exact good_sound (a := 2077) (b := 30594) sub' (by decide)
  · exact good_sound (a := 2077) (b := 30466) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22018) sub' (by decide)
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)
  · exact good_sound (a := 6144) (b := 26623) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2077) (b := 29698) sub' (by decide)
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 89 _ sub' cert_22
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 90 _ sub' cert_23
  · exact sound deg 5 92 _ sub' cert_24
  · exact good_sound (a := 2077) (b := 26594) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26562) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26498) sub' (by decide)
  · exact good_sound (a := 2077) (b := 26370) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17922) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 2077) (b := 25602) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3075) (b := 24580) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25592) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25584) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25568) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25536) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25472) sub' (by decide)
  · exact good_sound (a := 2055) (b := 25344) sub' (by decide)
  · exact good_sound (a := 2055) (b := 16896) sub' (by decide)
  · exact sound deg 2 87 _ sub' cert_21
  · exact node_12 deg sub'
  · exact good_sound (a := 3075) (b := 28676) sub' (by decide)
  · exact good_sound (a := 2055) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private def g_s14 : Graph := extend g_s7 8 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 106 (extend g_s14 14 10) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 108 (extend g_s15 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 3 109 (extend g_s15 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 5 111 (extend g_s15 10 4) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s15 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 118 (extend g_s16 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 6 119 (extend g_s16 12 4) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 118 _ sub' cert_31
  · exact sound deg 6 119 _ sub' cert_32
  · exact good_sound (a := 2077) (b := 22498) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22466) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22402) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22274) sub' (by decide)
  · exact good_sound (a := 2077) (b := 22018) sub' (by decide)
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)
  · exact good_sound (a := 6144) (b := 26623) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2077) (b := 29698) sub' (by decide)
  · exact good_sound (a := 2077) (b := 21506) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 108 _ sub' cert_28
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 109 _ sub' cert_29
  · exact sound deg 5 111 _ sub' cert_30
  · exact good_sound (a := 2077) (b := 18402) sub' (by decide)
  · exact good_sound (a := 2077) (b := 18370) sub' (by decide)
  · exact good_sound (a := 2077) (b := 18306) sub' (by decide)
  · exact good_sound (a := 2077) (b := 18178) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17922) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 2077) (b := 25602) sub' (by decide)
  · exact good_sound (a := 2077) (b := 17410) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3075) (b := 24580) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17400) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17392) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17376) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17344) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17280) sub' (by decide)
  · exact good_sound (a := 2055) (b := 17152) sub' (by decide)
  · exact good_sound (a := 2055) (b := 16896) sub' (by decide)
  · exact sound deg 2 106 _ sub' cert_27
  · exact node_15 deg sub'
  · exact good_sound (a := 3075) (b := 28676) sub' (by decide)
  · exact good_sound (a := 2055) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2553) (b := 25606) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 2553) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2553) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2553) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2553) (b := 25606) sub' (by decide)
  · exact good_sound (a := 2553) (b := 25606) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3577) (b := 24582) sub' (by decide)
  · exact good_sound (a := 2553) (b := 25606) sub' (by decide)
  · exact good_sound (a := 6649) (b := 25606) sub' (by decide)
  · exact node_11 deg sub'
  · exact node_14 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3065) (b := 25606) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3065) (b := 25606) sub' (by decide)
  · exact good_sound (a := 3065) (b := 25606) sub' (by decide)
  · exact good_sound (a := 3065) (b := 25606) sub' (by decide)
  · exact good_sound (a := 3065) (b := 25606) sub' (by decide)
  · exact good_sound (a := 3065) (b := 25606) sub' (by decide)
  · exact good_sound (a := 3065) (b := 25606) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4089) (b := 24582) sub' (by decide)
  · exact good_sound (a := 3065) (b := 25606) sub' (by decide)
  · exact good_sound (a := 7161) (b := 25606) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29998

theorem PEqualNP.Outside.L_lib_29998 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [0, 2], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29998.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

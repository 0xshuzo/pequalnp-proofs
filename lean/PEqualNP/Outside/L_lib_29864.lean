import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29864

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 13 ∧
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
  a.testBit 8 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [115, 0, 0, 115, 115, 115, 115, 0, 115, 115, 116, 117, 1, 44]), (13, [0, 0, 118, 119, 120, 121, 122, 123, 2, 43, 124, 125, 126, 0]), (6, [127, 3, 0, 127, 127, 127, 0, 0, 127, 127, 128, 129, 27, 35]), (11, [0, 130, 0, 4, 5, 131, 132, 133, 134, 134, 134, 0, 15, 17]), (0, [0, 0, 135, 0, 136, 137, 138, 139, 140, 140, 141, 142, 143, 144]), (3, [145, 0, 146, 0, 0, 6, 147, 148, 145, 145, 149, 150, 151, 152]), (0, [0, 0, 153, 0, 7, 11, 154, 155, 140, 140, 141, 142, 156, 157]), (12, [0, 8, 10, 158, 159, 159, 159, 159, 159, 159, 159, 159, 0, 0]), (4, [160, 161, 0, 160, 0, 0, 9, 162, 163, 164, 165, 166, 167, 160]), (5, [168, 0, 169, 168, 168, 0, 0, 170, 171, 172, 173, 174, 175, 168]), (1, [176, 0, 0, 176, 176, 176, 176, 176, 0, 177, 178, 179, 180, 176]), (12, [0, 12, 14, 158, 159, 159, 159, 159, 159, 159, 159, 159, 0, 0]), (4, [160, 161, 0, 160, 0, 0, 13, 162, 181, 164, 165, 166, 167, 160]), (5, [168, 0, 169, 168, 168, 0, 0, 170, 182, 172, 173, 174, 175, 168]), (1, [176, 0, 0, 176, 176, 176, 176, 176, 0, 177, 178, 179, 183, 176]), (12, [0, 184, 16, 158, 159, 185, 186, 187, 188, 188, 188, 188, 0, 0]), (1, [176, 0, 0, 176, 176, 176, 176, 176, 0, 177, 178, 179, 183, 176]), (1, [18, 0, 0, 19, 21, 189, 190, 191, 0, 192, 193, 194, 183, 195]), (2, [0, 196, 0, 197, 198, 199, 200, 201, 202, 203, 204, 205, 0, 206]), (0, [0, 0, 207, 0, 208, 209, 210, 211, 207, 212, 213, 214, 215, 20]), (2, [0, 196, 0, 216, 198, 217, 200, 201, 202, 203, 204, 205, 0, 206]), (3, [218, 0, 218, 0, 0, 22, 219, 220, 218, 221, 222, 223, 224, 25]), (4, [181, 225, 0, 181, 0, 0, 23, 226, 181, 227, 228, 229, 230, 225]), (2, [0, 196, 0, 24, 231, 232, 200, 201, 202, 203, 204, 205, 0, 206]), (0, [0, 0, 233, 0, 234, 235, 236, 237, 233, 238, 239, 240, 241, 216]), (2, [0, 196, 0, 26, 242, 243, 200, 201, 202, 203, 204, 205, 0, 206]), (0, [0, 0, 233, 0, 234, 235, 236, 237, 233, 238, 239, 240, 241, 216]), (2, [0, 196, 0, 28, 30, 32, 34, 244, 245, 246, 247, 248, 0, 249]), (0, [0, 0, 29, 0, 234, 235, 250, 251, 252, 253, 254, 255, 256, 216]), (1, [197, 0, 0, 207, 233, 257, 258, 259, 0, 260, 261, 262, 263, 264]), (1, [198, 0, 0, 198, 31, 265, 266, 267, 0, 268, 269, 270, 271, 198]), (3, [242, 0, 218, 0, 0, 231, 272, 273, 218, 274, 275, 276, 277, 242])]
private def br_1 : List (Nat × List Nat) := [(1, [199, 0, 0, 199, 33, 189, 190, 191, 0, 278, 279, 280, 183, 195]), (4, [281, 282, 0, 281, 0, 0, 232, 283, 284, 285, 286, 287, 288, 281]), (1, [200, 0, 0, 200, 200, 200, 190, 289, 0, 290, 291, 292, 293, 200]), (2, [0, 196, 0, 36, 38, 40, 42, 294, 245, 246, 247, 248, 0, 206]), (0, [0, 0, 37, 0, 234, 235, 250, 251, 252, 253, 254, 255, 256, 216]), (1, [197, 0, 0, 207, 233, 257, 258, 259, 0, 260, 261, 262, 263, 264]), (1, [198, 0, 0, 198, 39, 265, 266, 267, 0, 268, 269, 270, 271, 198]), (3, [242, 0, 218, 0, 0, 231, 272, 273, 218, 274, 275, 276, 277, 242]), (1, [199, 0, 0, 199, 41, 189, 190, 191, 0, 278, 279, 280, 183, 195]), (4, [281, 282, 0, 281, 0, 0, 232, 283, 284, 285, 286, 287, 288, 281]), (1, [200, 0, 0, 200, 200, 200, 190, 289, 0, 290, 291, 292, 293, 200]), (11, [0, 130, 0, 295, 296, 297, 298, 299, 134, 300, 300, 0, 301, 300]), (6, [127, 45, 0, 127, 127, 127, 0, 0, 127, 127, 128, 129, 75, 85]), (13, [0, 0, 118, 302, 303, 304, 305, 306, 46, 74, 124, 125, 126, 0]), (11, [0, 130, 0, 47, 48, 131, 132, 133, 134, 134, 134, 0, 58, 63]), (0, [0, 0, 135, 0, 136, 137, 138, 139, 140, 140, 141, 142, 143, 144]), (3, [145, 0, 146, 0, 0, 49, 147, 148, 145, 145, 149, 150, 151, 152]), (0, [0, 0, 153, 0, 50, 54, 154, 155, 140, 140, 141, 142, 156, 157]), (4, [163, 161, 0, 181, 0, 0, 51, 162, 163, 163, 307, 308, 52, 53]), (5, [171, 0, 169, 171, 309, 0, 0, 170, 171, 171, 310, 311, 175, 312]), (2, [0, 196, 0, 234, 313, 288, 314, 315, 245, 246, 247, 248, 0, 316]), (12, [0, 317, 318, 319, 320, 321, 322, 323, 318, 324, 325, 326, 0, 0]), (4, [181, 161, 0, 181, 0, 0, 55, 162, 181, 181, 307, 308, 56, 57]), (5, [182, 0, 169, 171, 309, 0, 0, 170, 182, 182, 310, 311, 175, 312]), (2, [0, 196, 0, 327, 313, 288, 314, 315, 245, 246, 247, 248, 0, 316]), (12, [0, 317, 318, 328, 320, 321, 322, 323, 318, 324, 325, 326, 0, 0]), (12, [0, 317, 318, 59, 61, 185, 186, 329, 318, 324, 325, 326, 0, 0]), (0, [0, 0, 330, 0, 319, 328, 331, 332, 252, 333, 334, 335, 60, 336]), (1, [337, 0, 0, 215, 241, 338, 339, 340, 0, 341, 342, 343, 183, 344]), (1, [345, 0, 0, 345, 62, 346, 347, 348, 0, 341, 342, 343, 183, 195]), (3, [349, 0, 349, 0, 0, 320, 219, 220, 349, 350, 351, 352, 224, 353]), (1, [64, 0, 0, 65, 67, 346, 347, 348, 0, 192, 193, 194, 183, 195])]
private def br_2 : List (Nat × List Nat) := [(12, [0, 317, 176, 337, 345, 354, 355, 356, 176, 357, 358, 359, 0, 0]), (0, [0, 0, 360, 0, 208, 209, 210, 211, 360, 361, 362, 363, 215, 66]), (12, [0, 317, 176, 336, 345, 364, 355, 356, 176, 357, 358, 359, 0, 0]), (3, [349, 0, 349, 0, 0, 68, 219, 220, 349, 350, 351, 352, 224, 72]), (4, [181, 225, 0, 181, 0, 0, 69, 365, 181, 227, 228, 229, 230, 225]), (5, [366, 0, 366, 366, 309, 0, 0, 367, 366, 368, 369, 370, 371, 70]), (12, [0, 317, 176, 71, 320, 372, 355, 356, 176, 357, 358, 359, 0, 0]), (0, [0, 0, 373, 0, 319, 328, 236, 237, 373, 374, 375, 376, 241, 336]), (12, [0, 317, 176, 73, 353, 377, 355, 356, 176, 357, 358, 359, 0, 0]), (0, [0, 0, 373, 0, 319, 328, 236, 237, 373, 374, 375, 376, 241, 336]), (11, [0, 130, 0, 378, 379, 380, 381, 382, 134, 300, 300, 0, 301, 300]), (13, [0, 0, 118, 119, 120, 121, 122, 306, 76, 84, 124, 125, 126, 0]), (2, [0, 196, 0, 77, 79, 81, 83, 244, 245, 246, 247, 248, 0, 249]), (0, [0, 0, 78, 0, 234, 235, 250, 383, 252, 253, 254, 255, 256, 216]), (1, [197, 0, 0, 207, 233, 257, 258, 384, 0, 260, 261, 262, 263, 264]), (1, [198, 0, 0, 198, 80, 265, 266, 385, 0, 268, 269, 270, 271, 198]), (3, [242, 0, 218, 0, 0, 231, 272, 386, 218, 274, 275, 276, 277, 242]), (1, [199, 0, 0, 199, 82, 189, 190, 348, 0, 278, 279, 280, 183, 195]), (4, [281, 282, 0, 281, 0, 0, 232, 387, 284, 285, 286, 287, 288, 281]), (1, [200, 0, 0, 200, 200, 200, 190, 388, 0, 290, 291, 292, 293, 200]), (11, [0, 130, 0, 295, 296, 297, 298, 382, 134, 300, 300, 0, 301, 300]), (13, [0, 0, 118, 302, 303, 304, 305, 306, 86, 114, 124, 125, 126, 0]), (11, [0, 130, 0, 87, 88, 131, 389, 133, 134, 134, 134, 0, 98, 103]), (0, [0, 0, 135, 0, 136, 137, 138, 139, 140, 140, 141, 142, 143, 144]), (3, [145, 0, 146, 0, 0, 89, 147, 148, 145, 145, 149, 150, 151, 152]), (0, [0, 0, 153, 0, 90, 94, 154, 155, 140, 140, 141, 142, 156, 157]), (12, [0, 317, 318, 319, 320, 91, 93, 390, 318, 324, 325, 326, 0, 0]), (1, [354, 0, 0, 391, 92, 392, 393, 394, 0, 395, 396, 397, 398, 399]), (4, [321, 225, 0, 321, 0, 0, 372, 365, 400, 227, 228, 229, 230, 225]), (1, [355, 0, 0, 391, 355, 392, 393, 394, 0, 401, 402, 403, 404, 399]), (12, [0, 317, 318, 328, 320, 95, 97, 390, 318, 324, 325, 326, 0, 0]), (1, [354, 0, 0, 209, 96, 346, 347, 348, 0, 395, 396, 397, 189, 195])]
private def br_3 : List (Nat × List Nat) := [(4, [321, 225, 0, 405, 0, 0, 372, 365, 284, 227, 228, 229, 230, 225]), (1, [355, 0, 0, 209, 355, 346, 347, 348, 0, 401, 402, 403, 190, 195]), (12, [0, 317, 318, 99, 101, 185, 406, 390, 318, 324, 325, 326, 0, 0]), (0, [0, 0, 330, 0, 319, 328, 331, 332, 252, 333, 334, 335, 100, 336]), (1, [337, 0, 0, 215, 241, 338, 339, 340, 0, 341, 342, 343, 183, 344]), (1, [345, 0, 0, 345, 102, 346, 347, 348, 0, 341, 342, 343, 183, 195]), (3, [349, 0, 349, 0, 0, 320, 219, 220, 349, 350, 351, 352, 224, 353]), (1, [104, 0, 0, 105, 107, 346, 347, 348, 0, 192, 193, 194, 183, 195]), (12, [0, 317, 176, 337, 345, 354, 355, 356, 176, 357, 358, 359, 0, 0]), (0, [0, 0, 360, 0, 208, 209, 210, 211, 360, 361, 362, 363, 215, 106]), (12, [0, 317, 176, 336, 345, 364, 355, 356, 176, 357, 358, 359, 0, 0]), (3, [349, 0, 349, 0, 0, 108, 219, 220, 349, 350, 351, 352, 224, 112]), (4, [181, 225, 0, 181, 0, 0, 109, 365, 181, 227, 228, 229, 230, 225]), (5, [366, 0, 366, 366, 309, 0, 0, 367, 366, 368, 369, 370, 371, 110]), (12, [0, 317, 176, 111, 320, 372, 355, 356, 176, 357, 358, 359, 0, 0]), (0, [0, 0, 373, 0, 319, 328, 236, 237, 373, 374, 375, 376, 241, 336]), (12, [0, 317, 176, 113, 353, 377, 355, 356, 176, 357, 358, 359, 0, 0]), (0, [0, 0, 373, 0, 319, 328, 236, 237, 373, 374, 375, 376, 241, 336]), (11, [0, 130, 0, 378, 379, 380, 381, 382, 134, 300, 300, 0, 301, 300])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(1017, 12294), (4089, 12294), (3065, 12294), (771, 12292), (263, 12536), (263, 12528), (263, 12512), (263, 12480), (263, 12416), (771, 15364), (771, 14340), (263, 12288), (889, 12294), (3961, 12294), (2937, 12294), (3842, 12541), (3874, 12317), (3906, 12317), (3970, 12413), (3840, 12543), (3850, 12293), (3850, 12533), (3850, 12517), (3850, 12485), (3850, 12421), (769, 12294), (3841, 12294), (2817, 12294), (3850, 12289), (3850, 8193), (777, 12294), (3890, 12301)]
private def lf_1 : List (Nat × Nat) := [(3890, 12493), (3890, 12429), (3849, 12294), (2825, 12294), (3890, 12297), (3890, 8201), (3890, 12293), (3890, 12485), (3890, 12421), (3890, 12289), (3890, 8193), (8184, 8199), (8176, 8207), (4358, 8217), (3858, 12525), (3986, 12397), (785, 12294), (4358, 11801), (4358, 11289), (4358, 10265), (7954, 8429), (4358, 8249), (3922, 12333), (3922, 12461), (809, 12294), (4358, 11833), (4358, 11321), (4358, 10297), (3922, 12329), (4356, 8443), (4356, 12027), (4356, 11515)]
private def lf_2 : List (Nat × Nat) := [(4356, 10491), (277, 12290), (793, 12294), (801, 12294), (285, 12290), (7938, 8445), (7970, 8221), (8002, 8221), (8064, 8319), (7936, 8447), (285, 12514), (285, 12482), (285, 12418), (285, 11778), (285, 11266), (285, 10242), (285, 8194), (262, 12537), (284, 8195), (276, 8203), (356, 8203), (324, 8251), (388, 8315), (260, 12539), (1796, 12539), (1284, 12539), (2308, 12539), (5113, 8198), (261, 12538), (277, 8202), (357, 8202), (325, 8250)]
private def lf_3 : List (Nat × Nat) := [(389, 8314), (773, 12538), (1285, 12538), (2309, 12538), (4357, 8442), (270, 8193), (294, 8193), (269, 12530), (333, 8242), (397, 8306), (781, 12530), (1293, 12530), (2317, 12530), (4365, 8434), (365, 8210), (365, 12434), (365, 11794), (365, 11282), (365, 10258), (365, 12306), (276, 12521), (294, 12505), (261, 12530), (270, 12529), (270, 12513), (325, 8242), (389, 8306), (773, 12530), (1285, 12530), (2309, 12530), (4357, 8434), (276, 8201)]
private def lf_4 : List (Nat × Nat) := [(294, 8201), (388, 12409), (260, 12537), (1796, 12537), (1284, 12537), (2308, 12537), (4985, 8198), (270, 12481), (270, 12417), (769, 12542), (270, 11777), (270, 11265), (270, 10241), (270, 12289), (261, 12514), (261, 12482), (261, 12418), (284, 11779), (284, 11267), (284, 10243), (261, 12290), (261, 8194), (276, 12523), (276, 12491), (276, 12427), (276, 11787), (276, 11275), (276, 10251), (276, 12299), (276, 12489), (276, 12425), (276, 11785)]
private def lf_5 : List (Nat × Nat) := [(276, 11273), (276, 10249), (276, 12297), (356, 11787), (356, 11275), (356, 10251), (294, 8217), (356, 8219), (294, 12441), (793, 12518), (294, 11801), (294, 11289), (294, 10265), (294, 12313), (324, 12475), (324, 11835), (324, 11323), (324, 10299), (324, 12347), (388, 8313), (263, 16120), (263, 16112), (263, 16096), (263, 16064), (263, 16000), (263, 11776), (263, 15872), (263, 8440), (263, 8432), (263, 8416), (263, 8384), (263, 8320)]
private def lf_6 : List (Nat × Nat) := [(3865, 12294), (2841, 12294), (825, 12294), (3897, 12294), (2873, 12294), (3922, 8233), (276, 8425), (324, 12313), (388, 12313), (4889, 8198), (4358, 8441), (4356, 8441), (4366, 8433), (4372, 8425), (4390, 8217), (4420, 8217), (4484, 8217), (5892, 8441), (5380, 8441), (6404, 8441), (270, 8417), (4366, 8417), (8066, 8317), (7946, 8197), (4366, 8385), (4366, 8321), (4366, 11777), (4366, 11265), (4366, 10241), (4366, 8193), (4380, 8195), (4357, 8418)]
private def lf_7 : List (Nat × Nat) := [(4357, 8386), (4357, 8322), (285, 15874), (285, 15362), (285, 14338), (4357, 8194), (4372, 8203), (285, 8418), (285, 8386), (285, 8322), (269, 8434), (781, 8434), (1293, 8434), (2317, 8434), (4372, 8201), (4452, 8203), (4420, 8251), (4484, 8315), (5892, 8443), (5380, 8443), (6404, 8443), (261, 8442), (773, 8442), (1285, 8442), (2309, 8442), (4390, 8193), (365, 8338), (301, 8402), (429, 8274), (813, 8402), (1325, 8402), (2349, 8402)]
private def lf_8 : List (Nat × Nat) := [(4397, 8402), (4390, 8409), (261, 8434), (773, 8434), (1285, 8434), (2309, 8434), (4390, 8201), (263, 12024), (263, 12016), (263, 12000), (263, 11968), (263, 11904), (270, 8321), (261, 8322), (276, 8331), (276, 8329), (294, 8345), (324, 8379), (4034, 12317), (4484, 8313), (277, 8426), (277, 8418), (277, 8386), (277, 8322), (4452, 11787), (4452, 11275), (4452, 10251), (277, 12514), (277, 8194), (785, 12518), (4420, 11835), (4420, 11323)]
private def lf_9 : List (Nat × Nat) := [(4420, 10299), (277, 12482), (357, 8218), (8130, 8221)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 115 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 115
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

private def g_s1 : Graph := extend g_0 7 12

private def g_s2 : Graph := extend g_s1 13 8

private def g_s3 : Graph := extend g_s2 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 4 (extend g_s3 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s3 11 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 15 (extend g_s3 11 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 17 (extend g_s3 11 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3842) (b := 12541) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 4 _ sub' cert_0
  · exact sound deg 6 5 _ sub' cert_1
  · exact good_sound (a := 3874) (b := 12317) sub' (by decide)
  · exact good_sound (a := 3906) (b := 12317) sub' (by decide)
  · exact good_sound (a := 3970) (b := 12413) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 15 _ sub' cert_2
  · exact sound deg 6 17 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 27 (extend g_s2 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 35 (extend g_s2 6 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact good_sound (a := 3961) (b := 12294) sub' (by decide)
  · exact good_sound (a := 2937) (b := 12294) sub' (by decide)
  · exact sound deg 4 27 _ sub' cert_4
  · exact sound deg 4 35 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 43 (extend g_s1 13 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 771) (b := 12292) sub' (by decide)
  · exact good_sound (a := 263) (b := 12536) sub' (by decide)
  · exact good_sound (a := 263) (b := 12528) sub' (by decide)
  · exact good_sound (a := 263) (b := 12512) sub' (by decide)
  · exact good_sound (a := 263) (b := 12480) sub' (by decide)
  · exact good_sound (a := 263) (b := 12416) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 2 43 _ sub' cert_6
  · exact good_sound (a := 771) (b := 15364) sub' (by decide)
  · exact good_sound (a := 771) (b := 14340) sub' (by decide)
  · exact good_sound (a := 263) (b := 12288) sub' (by decide)
  · exact absurd rfl hne

private def g_s4 : Graph := extend g_0 7 13

private def g_s5 : Graph := extend g_s4 6 1

private def g_s6 : Graph := extend g_s5 13 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 47 (extend g_s6 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 48 (extend g_s6 11 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 58 (extend g_s6 11 12) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 64 (extend g_s7 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 65 (extend g_s7 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 67 (extend g_s7 1 4) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 64 _ sub' cert_10
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 65 _ sub' cert_11
  · exact sound deg 6 67 _ sub' cert_12
  · exact good_sound (a := 285) (b := 8418) sub' (by decide)
  · exact good_sound (a := 285) (b := 8386) sub' (by decide)
  · exact good_sound (a := 285) (b := 8322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 285) (b := 11778) sub' (by decide)
  · exact good_sound (a := 285) (b := 11266) sub' (by decide)
  · exact good_sound (a := 285) (b := 10242) sub' (by decide)
  · exact good_sound (a := 285) (b := 12290) sub' (by decide)
  · exact good_sound (a := 285) (b := 8194) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3842) (b := 12541) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 47 _ sub' cert_7
  · exact sound deg 5 48 _ sub' cert_8
  · exact good_sound (a := 3874) (b := 12317) sub' (by decide)
  · exact good_sound (a := 3906) (b := 12317) sub' (by decide)
  · exact good_sound (a := 3970) (b := 12413) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 58 _ sub' cert_9
  · exact node_7 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 74 (extend g_s5 13 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 771) (b := 12292) sub' (by decide)
  · exact good_sound (a := 263) (b := 8440) sub' (by decide)
  · exact good_sound (a := 263) (b := 8432) sub' (by decide)
  · exact good_sound (a := 263) (b := 8416) sub' (by decide)
  · exact good_sound (a := 263) (b := 8384) sub' (by decide)
  · exact good_sound (a := 263) (b := 8320) sub' (by decide)
  · exact node_6 deg sub'
  · exact sound deg 2 74 _ sub' cert_13
  · exact good_sound (a := 771) (b := 15364) sub' (by decide)
  · exact good_sound (a := 771) (b := 14340) sub' (by decide)
  · exact good_sound (a := 263) (b := 12288) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 75 (extend g_s4 6 12) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s4 6 13

private def g_s9 : Graph := extend g_s8 13 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 87 (extend g_s9 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 88 (extend g_s9 11 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 98 (extend g_s9 11 12) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 104 (extend g_s10 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 105 (extend g_s10 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 107 (extend g_s10 1 4) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 104 _ sub' cert_18
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 105 _ sub' cert_19
  · exact sound deg 6 107 _ sub' cert_20
  · exact good_sound (a := 285) (b := 8418) sub' (by decide)
  · exact good_sound (a := 285) (b := 8386) sub' (by decide)
  · exact good_sound (a := 285) (b := 8322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 285) (b := 11778) sub' (by decide)
  · exact good_sound (a := 285) (b := 11266) sub' (by decide)
  · exact good_sound (a := 285) (b := 10242) sub' (by decide)
  · exact good_sound (a := 285) (b := 12290) sub' (by decide)
  · exact good_sound (a := 285) (b := 8194) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3842) (b := 12541) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 87 _ sub' cert_15
  · exact sound deg 6 88 _ sub' cert_16
  · exact good_sound (a := 3874) (b := 12317) sub' (by decide)
  · exact good_sound (a := 4034) (b := 12317) sub' (by decide)
  · exact good_sound (a := 3970) (b := 12413) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact good_sound (a := 3840) (b := 12543) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 98 _ sub' cert_17
  · exact node_10 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 114 (extend g_s8 13 9) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 771) (b := 12292) sub' (by decide)
  · exact good_sound (a := 263) (b := 8440) sub' (by decide)
  · exact good_sound (a := 263) (b := 8432) sub' (by decide)
  · exact good_sound (a := 263) (b := 8416) sub' (by decide)
  · exact good_sound (a := 263) (b := 8384) sub' (by decide)
  · exact good_sound (a := 263) (b := 8320) sub' (by decide)
  · exact node_9 deg sub'
  · exact sound deg 2 114 _ sub' cert_21
  · exact good_sound (a := 771) (b := 15364) sub' (by decide)
  · exact good_sound (a := 771) (b := 14340) sub' (by decide)
  · exact good_sound (a := 263) (b := 12288) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact good_sound (a := 889) (b := 12294) sub' (by decide)
  · exact good_sound (a := 3961) (b := 12294) sub' (by decide)
  · exact good_sound (a := 2937) (b := 12294) sub' (by decide)
  · exact sound deg 5 75 _ sub' cert_14
  · exact node_8 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1017) (b := 12294) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1017) (b := 12294) sub' (by decide)
  · exact good_sound (a := 1017) (b := 12294) sub' (by decide)
  · exact good_sound (a := 1017) (b := 12294) sub' (by decide)
  · exact good_sound (a := 1017) (b := 12294) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1017) (b := 12294) sub' (by decide)
  · exact good_sound (a := 1017) (b := 12294) sub' (by decide)
  · exact good_sound (a := 4089) (b := 12294) sub' (by decide)
  · exact good_sound (a := 3065) (b := 12294) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_4 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29864

theorem PEqualNP.Outside.L_lib_29864 : let N : List (List ℕ) := [[1, 3], [2, 8], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29864.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

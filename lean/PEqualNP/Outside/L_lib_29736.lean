import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29736

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 15 ∧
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
  a.testBit 1 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 71, 1, 71, 43, 71, 0, 72, 73, 74, 75, 76, 71, 57, 0, 70]), (9, [77, 0, 0, 2, 78, 19, 79, 77, 77, 0, 80, 81, 24, 82, 35, 77]), (12, [83, 84, 3, 83, 0, 0, 85, 83, 83, 83, 86, 87, 0, 88, 16, 83]), (15, [0, 0, 89, 4, 90, 91, 92, 93, 94, 95, 96, 97, 15, 98, 99, 0]), (1, [100, 0, 0, 0, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 5]), (3, [112, 113, 6, 0, 0, 10, 114, 112, 112, 112, 115, 116, 0, 117, 14, 112]), (11, [118, 119, 119, 0, 0, 120, 7, 121, 122, 123, 124, 0, 125, 8, 126, 9]), (13, [127, 128, 128, 129, 128, 0, 0, 130, 131, 132, 128, 133, 129, 0, 134, 129]), (4, [135, 136, 136, 137, 0, 0, 138, 139, 140, 141, 136, 142, 137, 0, 143, 137]), (6, [0, 144, 144, 145, 144, 145, 0, 146, 147, 148, 144, 149, 150, 144, 151, 0]), (13, [127, 128, 128, 11, 128, 0, 0, 130, 131, 132, 128, 133, 152, 0, 134, 13]), (11, [118, 119, 119, 0, 0, 120, 129, 121, 122, 123, 124, 0, 125, 12, 126, 153]), (4, [135, 136, 136, 137, 0, 0, 138, 139, 140, 141, 136, 142, 154, 0, 143, 137]), (6, [0, 144, 144, 155, 144, 155, 0, 146, 147, 156, 144, 149, 157, 144, 158, 0]), (5, [159, 160, 160, 161, 160, 0, 0, 162, 163, 164, 160, 165, 166, 167, 0, 161]), (3, [168, 169, 170, 0, 0, 171, 114, 172, 173, 174, 170, 175, 0, 117, 176, 112]), (5, [17, 177, 177, 178, 177, 0, 0, 179, 180, 181, 177, 182, 178, 183, 0, 18]), (6, [0, 184, 184, 185, 184, 184, 0, 186, 187, 188, 184, 189, 185, 190, 191, 0]), (6, [0, 184, 184, 185, 184, 184, 0, 186, 187, 188, 184, 189, 185, 190, 191, 0]), (6, [0, 192, 192, 192, 192, 20, 0, 193, 194, 21, 192, 195, 196, 192, 23, 0]), (13, [197, 198, 198, 198, 198, 0, 0, 199, 200, 197, 198, 201, 202, 0, 203, 197]), (13, [204, 198, 198, 198, 198, 0, 0, 199, 200, 22, 198, 201, 202, 0, 203, 204]), (15, [0, 0, 205, 132, 206, 207, 208, 209, 210, 205, 211, 212, 213, 214, 215, 0]), (13, [216, 198, 198, 198, 198, 0, 0, 199, 200, 216, 198, 201, 202, 0, 203, 216]), (12, [217, 84, 25, 83, 0, 0, 218, 217, 217, 217, 86, 87, 0, 219, 32, 217]), (15, [0, 0, 89, 26, 90, 91, 92, 93, 94, 95, 96, 97, 31, 98, 99, 0]), (1, [100, 0, 0, 0, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 27]), (3, [28, 169, 220, 0, 0, 221, 222, 223, 224, 225, 220, 226, 0, 227, 228, 229]), (13, [127, 230, 230, 230, 230, 0, 0, 231, 232, 132, 230, 233, 29, 0, 234, 30]), (11, [118, 119, 119, 0, 0, 120, 129, 121, 122, 123, 124, 0, 235, 236, 126, 237]), (6, [0, 238, 238, 238, 238, 197, 0, 239, 240, 204, 238, 241, 197, 238, 216, 0]), (11, [242, 243, 243, 0, 0, 244, 245, 246, 247, 248, 249, 0, 250, 251, 252, 250])]
private def br_1 : List (Nat × List Nat) := [(5, [33, 253, 253, 253, 253, 0, 0, 254, 255, 181, 253, 256, 178, 257, 0, 34]), (6, [0, 258, 258, 258, 258, 258, 0, 259, 260, 188, 258, 261, 185, 262, 263, 0]), (6, [0, 258, 258, 258, 258, 258, 0, 259, 260, 188, 258, 261, 185, 262, 263, 0]), (5, [36, 264, 264, 264, 264, 0, 0, 265, 266, 181, 264, 267, 268, 269, 0, 41]), (6, [0, 270, 270, 270, 270, 270, 0, 271, 272, 37, 270, 273, 274, 275, 39, 0]), (13, [204, 276, 276, 276, 276, 0, 0, 277, 278, 38, 276, 279, 280, 0, 281, 204]), (15, [0, 0, 282, 132, 206, 207, 208, 283, 284, 285, 211, 212, 213, 214, 285, 0]), (13, [216, 276, 276, 276, 276, 0, 0, 277, 278, 216, 276, 279, 280, 0, 40, 216]), (15, [0, 0, 286, 287, 206, 288, 208, 283, 284, 285, 211, 212, 289, 214, 290, 0]), (15, [0, 0, 89, 161, 206, 291, 208, 93, 94, 95, 211, 212, 292, 214, 42, 0]), (13, [293, 276, 276, 276, 276, 0, 0, 277, 278, 215, 276, 279, 280, 0, 294, 294]), (11, [295, 44, 295, 0, 0, 45, 296, 295, 295, 295, 295, 0, 51, 297, 55, 295]), (15, [0, 0, 89, 298, 299, 299, 300, 93, 94, 95, 301, 302, 303, 299, 299, 0]), (15, [0, 0, 89, 304, 305, 46, 208, 93, 94, 95, 306, 302, 307, 214, 50, 0]), (12, [308, 90, 90, 90, 0, 0, 309, 310, 311, 312, 90, 313, 0, 314, 315, 47]), (13, [316, 317, 317, 317, 317, 0, 0, 318, 319, 207, 317, 320, 321, 0, 288, 48]), (6, [0, 322, 49, 322, 322, 197, 0, 323, 324, 325, 326, 327, 328, 322, 216, 0]), (9, [329, 0, 0, 330, 331, 192, 79, 329, 329, 0, 332, 333, 334, 335, 270, 329]), (13, [293, 336, 336, 336, 336, 0, 0, 337, 338, 215, 336, 339, 340, 0, 341, 341]), (12, [342, 84, 342, 84, 0, 0, 343, 342, 342, 342, 342, 342, 0, 344, 52, 342]), (15, [0, 0, 89, 345, 305, 315, 208, 93, 94, 95, 306, 302, 53, 214, 54, 0]), (5, [346, 347, 347, 347, 347, 0, 0, 348, 349, 350, 347, 351, 292, 352, 0, 292]), (13, [293, 336, 336, 336, 336, 0, 0, 337, 338, 215, 336, 339, 340, 0, 341, 341]), (15, [0, 0, 89, 353, 305, 354, 208, 93, 94, 95, 306, 302, 355, 214, 56, 0]), (13, [293, 336, 336, 336, 336, 0, 0, 337, 338, 215, 336, 339, 340, 0, 341, 341]), (4, [356, 58, 356, 59, 0, 0, 357, 356, 356, 356, 356, 356, 61, 0, 68, 356]), (15, [0, 0, 89, 358, 305, 359, 360, 93, 94, 95, 361, 362, 363, 359, 359, 0]), (11, [364, 60, 364, 0, 0, 365, 366, 364, 364, 364, 364, 0, 367, 365, 365, 364]), (15, [0, 0, 89, 298, 298, 368, 300, 93, 94, 95, 301, 302, 298, 368, 368, 0]), (11, [369, 62, 369, 0, 0, 370, 371, 369, 369, 369, 369, 0, 63, 370, 370, 369]), (15, [0, 0, 89, 298, 303, 368, 300, 93, 94, 95, 301, 302, 303, 368, 368, 0]), (15, [0, 0, 89, 345, 305, 372, 373, 93, 94, 95, 306, 302, 64, 372, 372, 0])]
private def br_2 : List (Nat × List Nat) := [(3, [168, 169, 170, 0, 0, 374, 375, 172, 173, 174, 170, 175, 0, 376, 377, 65]), (1, [378, 0, 0, 0, 379, 380, 381, 104, 105, 106, 382, 383, 379, 384, 385, 66]), (12, [386, 84, 250, 387, 0, 0, 388, 389, 390, 391, 392, 393, 0, 394, 67, 395]), (5, [396, 397, 397, 397, 397, 0, 0, 398, 399, 400, 397, 401, 292, 352, 0, 292]), (15, [0, 0, 89, 402, 305, 403, 404, 93, 94, 95, 306, 302, 405, 406, 69, 0]), (13, [293, 336, 336, 336, 336, 0, 0, 337, 338, 215, 336, 339, 340, 0, 407, 407]), (15, [0, 0, 89, 408, 305, 409, 410, 93, 94, 95, 306, 302, 411, 406, 412, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(20522, 45013), (20650, 44885), (20778, 44757), (21034, 44501), (21546, 43989), (22570, 42965), (17470, 33665), (21550, 41937), (17470, 33729), (22574, 42961), (21550, 43985), (17470, 41921), (17462, 37769), (4106, 61429), (17462, 37833), (18486, 38793), (17462, 39817), (17462, 46025), (20651, 44116), (5134, 57456), (5134, 49248), (5134, 32832), (20779, 44756), (20651, 44884), (20651, 44628), (6158, 58480), (5134, 59504), (5134, 57440), (5134, 49216), (131, 64636), (243, 39948), (227, 39948)]
private def lf_1 : List (Nat × Nat) := [(195, 64572), (130, 65405), (258, 65277), (514, 65021), (1267, 38924), (2291, 37900), (20643, 41048), (8419, 39948), (16515, 48252), (17462, 33673), (10, 61429), (17462, 33737), (18486, 34697), (17462, 35721), (17462, 41929), (3207, 61560), (2054, 62457), (19494, 46041), (3206, 62329), (3334, 62201), (3590, 61560), (3078, 62457), (7174, 58361), (19462, 46073), (9367, 53352), (9238, 54249), (3271, 45080), (9366, 54121), (9494, 53993), (9750, 53352), (11286, 54249), (25622, 37865)]
private def lf_2 : List (Nat × Nat) := [(1175, 53352), (1046, 54249), (27686, 37785), (27686, 37849), (1174, 54121), (1302, 53993), (1558, 53352), (3094, 54249), (17430, 37865), (9302, 54185), (122, 36741), (9430, 54057), (9558, 53929), (634, 36229), (11350, 54185), (4218, 36741), (16506, 36741), (13334, 50153), (8218, 36741), (5142, 50153), (106, 44949), (618, 44437), (13398, 50089), (16490, 44949), (1207, 49224), (1078, 50121), (9431, 36904), (1206, 49993), (1334, 49865), (1590, 49224), (3126, 50121), (5174, 50121)]
private def lf_3 : List (Nat × Nat) := [(9270, 50121), (1167, 61552), (10, 65525), (1038, 61552), (17454, 45136), (1166, 61552), (1294, 61552), (1550, 61552), (3086, 61552), (17422, 45168), (1078, 54217), (4138, 45013), (1206, 54089), (1334, 53961), (4650, 44501), (3126, 54217), (9270, 54217), (1142, 54153), (20554, 44981), (1270, 54025), (1398, 53897), (21066, 44469), (3190, 54153), (9334, 54153), (25686, 37801), (9310, 50081), (9438, 49953), (9566, 49825), (11358, 50081), (13406, 50081), (4202, 44949), (9246, 50145)]
private def lf_4 : List (Nat × Nat) := [(9374, 50017), (9502, 49889), (11294, 50145), (13342, 50145), (25630, 33761), (4714, 44437), (4331, 44564), (21550, 41040), (9758, 49248), (17470, 32832), (4459, 44692), (4331, 44820), (22574, 42064), (21550, 43088), (9758, 53344), (17470, 41024), (9758, 49216), (20586, 44949), (17470, 37761), (17470, 37825), (17470, 46017), (1038, 62449), (17454, 46033), (17462, 32840), (1166, 62321), (1294, 62193), (522, 60917), (3086, 62449), (17462, 41032), (17422, 46065), (17462, 32776), (9246, 54241)]
private def lf_5 : List (Nat × Nat) := [(9374, 54113), (9502, 53985), (11294, 54241), (25630, 37857), (7174, 57464), (15366, 49272), (12314, 36741), (9310, 54177), (9438, 54049), (9566, 53921), (11358, 54177), (3207, 61552), (2054, 62449), (19494, 46033), (16571, 40004), (3206, 62321), (3334, 62193), (3590, 61552), (3078, 62449), (251, 39940), (16571, 48196), (19462, 46065), (1086, 54209), (1214, 54081), (1342, 53953), (3134, 54209), (9278, 54209), (1150, 54145), (1278, 54017), (1406, 53889), (3198, 54145), (9342, 54145)]
private def lf_6 : List (Nat × Nat) := [(25694, 37793), (1086, 50113), (1214, 49985), (1342, 49857), (3134, 50113), (5182, 50113), (9278, 50113), (1150, 50049), (1278, 49921), (1406, 49793), (3198, 50049), (5246, 50049), (9342, 50049), (9246, 50113), (9374, 49985), (9502, 49857), (11294, 50113), (13342, 50113), (4714, 60821), (4267, 61012), (1343, 49856), (1215, 49984), (1215, 49728), (4267, 60500), (25622, 36968), (25630, 32864), (25630, 36960), (1215, 49216), (9439, 32800), (9439, 36896), (9375, 49216), (4331, 60436)]
private def lf_7 : List (Nat × Nat) := [(16442, 36741), (16442, 36805), (16442, 44997), (2054, 61560), (2054, 57456), (2054, 32832), (2054, 62584), (21679, 43088), (2054, 61552), (19623, 45144), (21679, 41040), (22703, 42064), (19623, 45136), (5263, 57456), (5327, 57392), (5262, 57456), (5390, 57456), (5646, 57456), (7182, 57456), (13519, 49200), (21647, 32864), (9375, 49248), (9246, 49248), (9374, 49248), (9502, 49248), (11294, 49248), (13342, 49248), (8282, 53157), (8410, 53029), (8538, 52901), (8794, 52645), (9306, 52133)]
private def lf_8 : List (Nat × Nat) := [(6250, 42901), (12378, 53157), (1150, 33665), (1142, 37769), (5230, 41873), (6254, 42897), (9310, 52129), (1150, 37761), (1150, 41857), (9246, 49216), (9374, 49216), (9502, 49216), (11294, 49216), (13342, 49216), (5359, 57360), (16442, 40837), (16442, 40901), (16442, 49093), (23719, 41048), (1215, 53312), (1086, 53312), (1214, 53312), (1342, 53312), (1598, 53312), (3134, 53312), (9278, 53312), (19591, 45176), (19591, 32864), (19591, 45168), (28714, 36757), (28714, 36821), (1046, 61544)]
private def lf_9 : List (Nat × Nat) := [(1046, 57440), (1046, 32832), (2070, 62568), (1046, 63592), (1046, 61536), (26, 36741), (26, 61413), (26, 36805), (26, 65509), (2054, 57440), (4122, 36741), (4122, 61413), (4122, 36805), (5150, 57440), (5150, 32832), (1263, 36880), (1231, 61488), (25646, 36880), (17551, 45168), (131, 61552), (4114, 36749), (227, 36880), (195, 61488), (5138, 35725), (6162, 34701), (24610, 40861), (16515, 45168), (24634, 40837), (1271, 36872), (25662, 36928), (379, 40580), (251, 40708)]
private def lf_10 : List (Nat × Nat) := [(251, 40452), (2295, 37896), (1279, 38912), (17599, 45120), (1279, 36864), (1215, 61504), (1086, 61504), (1214, 61504), (1342, 61504), (1598, 61504), (3134, 61504), (17559, 36968), (17567, 32864), (25662, 32832), (17567, 36960), (17599, 41024), (1279, 57344), (9431, 53288), (9439, 49184), (17599, 32832), (9439, 53280), (1279, 49152)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 71 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 71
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

private def g_s1 : Graph := extend g_0 14 2

private def g_s2 : Graph := extend g_s1 9 3

private def g_s3 : Graph := extend g_s2 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 15 (extend g_s3 15 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20651) (b := 44116) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 5134) (b := 57456) sub' (by decide)
  · exact good_sound (a := 5134) (b := 49248) sub' (by decide)
  · exact good_sound (a := 5134) (b := 32832) sub' (by decide)
  · exact good_sound (a := 20779) (b := 44756) sub' (by decide)
  · exact good_sound (a := 20651) (b := 44884) sub' (by decide)
  · exact good_sound (a := 20651) (b := 44628) sub' (by decide)
  · exact good_sound (a := 6158) (b := 58480) sub' (by decide)
  · exact good_sound (a := 5134) (b := 59504) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_1
  · exact good_sound (a := 5134) (b := 57440) sub' (by decide)
  · exact good_sound (a := 5134) (b := 49216) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 16 (extend g_s2 12 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17462) (b := 37769) sub' (by decide)
  · exact good_sound (a := 4106) (b := 61429) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 17462) (b := 37769) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17462) (b := 37833) sub' (by decide)
  · exact good_sound (a := 17462) (b := 37769) sub' (by decide)
  · exact good_sound (a := 17462) (b := 37769) sub' (by decide)
  · exact good_sound (a := 17462) (b := 37769) sub' (by decide)
  · exact good_sound (a := 18486) (b := 38793) sub' (by decide)
  · exact good_sound (a := 17462) (b := 39817) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17462) (b := 46025) sub' (by decide)
  · exact sound deg 3 16 _ sub' cert_2
  · exact good_sound (a := 17462) (b := 37769) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 19 (extend g_s1 9 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 25 (extend g_s4 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 32 (extend g_s4 12 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17470) (b := 37761) sub' (by decide)
  · exact good_sound (a := 4106) (b := 61429) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_4
  · exact good_sound (a := 17462) (b := 37769) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17470) (b := 37825) sub' (by decide)
  · exact good_sound (a := 17470) (b := 37761) sub' (by decide)
  · exact good_sound (a := 17470) (b := 37761) sub' (by decide)
  · exact good_sound (a := 17470) (b := 37761) sub' (by decide)
  · exact good_sound (a := 18486) (b := 38793) sub' (by decide)
  · exact good_sound (a := 17462) (b := 39817) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17470) (b := 46017) sub' (by decide)
  · exact sound deg 3 32 _ sub' cert_5
  · exact good_sound (a := 17470) (b := 37761) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 35 (extend g_s1 9 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17470) (b := 33665) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 21550) (b := 41937) sub' (by decide)
  · exact sound deg 4 19 _ sub' cert_3
  · exact good_sound (a := 17470) (b := 33729) sub' (by decide)
  · exact good_sound (a := 17470) (b := 33665) sub' (by decide)
  · exact good_sound (a := 17470) (b := 33665) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 22574) (b := 42961) sub' (by decide)
  · exact good_sound (a := 21550) (b := 43985) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 17470) (b := 41921) sub' (by decide)
  · exact sound deg 5 35 _ sub' cert_6
  · exact good_sound (a := 17470) (b := 33665) sub' (by decide)

private def g_s5 : Graph := extend g_0 14 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 44 (extend g_s5 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 45 (extend g_s5 11 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 51 (extend g_s5 11 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 55 (extend g_s5 11 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16442) (b := 36741) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_7
  · exact good_sound (a := 16442) (b := 36741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 45 _ sub' cert_8
  · exact good_sound (a := 16442) (b := 36805) sub' (by decide)
  · exact good_sound (a := 16442) (b := 36741) sub' (by decide)
  · exact good_sound (a := 16442) (b := 36741) sub' (by decide)
  · exact good_sound (a := 16442) (b := 36741) sub' (by decide)
  · exact good_sound (a := 16442) (b := 36741) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 51 _ sub' cert_9
  · exact good_sound (a := 16442) (b := 44997) sub' (by decide)
  · exact sound deg 3 55 _ sub' cert_10
  · exact good_sound (a := 16442) (b := 36741) sub' (by decide)

private def g_s6 : Graph := extend g_0 14 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 58 (extend g_s6 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 59 (extend g_s6 4 3) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 4 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 62 (extend g_s7 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 63 (extend g_s7 11 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4122) (b := 36741) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_13
  · exact good_sound (a := 4122) (b := 36741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4122) (b := 61413) sub' (by decide)
  · exact good_sound (a := 4122) (b := 36805) sub' (by decide)
  · exact good_sound (a := 4122) (b := 36741) sub' (by decide)
  · exact good_sound (a := 4122) (b := 36741) sub' (by decide)
  · exact good_sound (a := 4122) (b := 36741) sub' (by decide)
  · exact good_sound (a := 4122) (b := 36741) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 63 _ sub' cert_14
  · exact good_sound (a := 4122) (b := 61413) sub' (by decide)
  · exact good_sound (a := 4122) (b := 61413) sub' (by decide)
  · exact good_sound (a := 4122) (b := 36741) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 68 (extend g_s6 4 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 28714) (b := 36757) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_11
  · exact good_sound (a := 28714) (b := 36757) sub' (by decide)
  · exact sound deg 3 59 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 28714) (b := 36821) sub' (by decide)
  · exact good_sound (a := 28714) (b := 36757) sub' (by decide)
  · exact good_sound (a := 28714) (b := 36757) sub' (by decide)
  · exact good_sound (a := 28714) (b := 36757) sub' (by decide)
  · exact good_sound (a := 28714) (b := 36757) sub' (by decide)
  · exact good_sound (a := 28714) (b := 36757) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd (by decide) hn
  · exact sound deg 3 68 _ sub' cert_15
  · exact good_sound (a := 28714) (b := 36757) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 70 (extend g_0 14 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 20522) (b := 45013) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 20522) (b := 45013) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 20522) (b := 45013) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20650) (b := 44885) sub' (by decide)
  · exact good_sound (a := 20778) (b := 44757) sub' (by decide)
  · exact good_sound (a := 21034) (b := 44501) sub' (by decide)
  · exact good_sound (a := 21546) (b := 43989) sub' (by decide)
  · exact good_sound (a := 22570) (b := 42965) sub' (by decide)
  · exact good_sound (a := 20522) (b := 45013) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 70 _ sub' cert_16

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29736

theorem PEqualNP.Outside.L_lib_29736 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29736.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

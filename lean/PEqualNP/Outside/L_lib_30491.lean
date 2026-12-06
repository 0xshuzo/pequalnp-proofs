import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30491

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 16], [7, 17], [18, 19], [9, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9, 19], [8, 9], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 12 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 48, 7, 48, 0, 0, 49, 9, 50, 10, 51, 34, 48, 48, 0, 52, 47, 53, 54, 55, 56]), (9, [0, 57, 58, 59, 60, 61, 62, 63, 64, 0, 0, 65, 2, 66, 67, 68, 69, 70, 63, 71, 72]), (19, [73, 73, 74, 73, 75, 76, 77, 78, 0, 0, 79, 73, 3, 73, 73, 80, 81, 82, 83, 0, 84]), (13, [4, 85, 0, 0, 86, 87, 88, 89, 89, 89, 90, 91, 85, 0, 6, 92, 93, 94, 89, 95, 96]), (10, [0, 0, 97, 98, 99, 100, 101, 102, 102, 102, 0, 103, 104, 5, 105, 106, 107, 108, 102, 109, 110]), (1, [111, 0, 0, 112, 113, 114, 115, 116, 116, 116, 117, 118, 119, 0, 120, 121, 122, 123, 116, 124, 125]), (3, [126, 127, 128, 0, 0, 129, 130, 131, 132, 133, 134, 135, 128, 127, 0, 136, 137, 138, 131, 139, 140]), (13, [141, 141, 0, 0, 142, 143, 144, 141, 141, 141, 145, 141, 85, 0, 8, 146, 147, 148, 141, 149, 150]), (3, [126, 127, 151, 0, 0, 129, 130, 131, 132, 152, 134, 135, 151, 127, 0, 136, 137, 138, 131, 153, 140]), (16, [154, 155, 156, 155, 156, 156, 0, 0, 157, 158, 159, 160, 156, 155, 155, 156, 0, 161, 162, 163, 164]), (16, [154, 155, 156, 155, 156, 156, 0, 0, 157, 11, 159, 160, 156, 155, 155, 156, 0, 161, 165, 166, 164]), (5, [167, 168, 169, 168, 169, 0, 0, 12, 170, 23, 171, 172, 169, 168, 168, 169, 0, 173, 174, 175, 176]), (19, [177, 178, 179, 180, 181, 182, 183, 78, 0, 0, 184, 185, 13, 186, 187, 188, 81, 189, 83, 0, 190]), (13, [14, 85, 0, 0, 191, 192, 193, 194, 194, 15, 90, 195, 85, 0, 22, 196, 197, 198, 194, 95, 96]), (9, [0, 199, 200, 201, 202, 203, 204, 63, 205, 0, 0, 206, 207, 199, 208, 209, 210, 211, 63, 212, 213]), (3, [214, 215, 216, 0, 0, 16, 217, 218, 218, 19, 219, 220, 216, 215, 0, 221, 222, 223, 218, 224, 225]), (10, [0, 0, 226, 227, 228, 229, 230, 231, 231, 17, 0, 232, 104, 18, 233, 234, 235, 236, 231, 237, 231]), (20, [238, 239, 240, 241, 242, 243, 244, 245, 245, 0, 0, 246, 239, 239, 247, 248, 249, 250, 245, 251, 0]), (1, [252, 0, 0, 253, 254, 255, 256, 257, 257, 258, 259, 260, 261, 0, 262, 263, 264, 265, 257, 266, 267]), (10, [0, 0, 268, 269, 228, 229, 230, 231, 231, 20, 0, 270, 104, 21, 271, 234, 235, 236, 231, 237, 231]), (20, [272, 239, 273, 274, 242, 243, 244, 245, 245, 0, 0, 275, 239, 239, 276, 248, 249, 250, 245, 251, 0]), (1, [252, 0, 0, 253, 254, 255, 256, 257, 257, 277, 278, 260, 279, 0, 280, 263, 264, 265, 257, 281, 282]), (3, [283, 215, 128, 0, 0, 284, 217, 218, 218, 285, 219, 286, 128, 215, 0, 221, 287, 223, 218, 139, 225]), (19, [288, 289, 290, 291, 292, 293, 183, 78, 0, 0, 294, 295, 24, 296, 297, 298, 81, 189, 83, 0, 299]), (13, [25, 85, 0, 0, 300, 301, 193, 194, 194, 26, 90, 195, 85, 0, 33, 302, 303, 198, 194, 95, 96]), (9, [0, 304, 200, 201, 202, 203, 204, 63, 205, 0, 0, 206, 207, 304, 208, 209, 210, 211, 63, 212, 213]), (3, [214, 215, 216, 0, 0, 27, 217, 218, 218, 30, 219, 220, 216, 215, 0, 221, 305, 223, 218, 224, 225]), (10, [0, 0, 306, 307, 308, 309, 230, 231, 231, 28, 0, 310, 104, 29, 311, 312, 313, 236, 231, 237, 231]), (20, [314, 239, 315, 316, 317, 318, 244, 245, 245, 0, 0, 319, 239, 239, 320, 321, 322, 250, 245, 251, 0]), (1, [252, 0, 0, 323, 324, 325, 256, 257, 257, 326, 259, 260, 261, 0, 262, 327, 328, 265, 257, 266, 267]), (10, [0, 0, 306, 307, 308, 309, 230, 231, 231, 31, 0, 310, 104, 32, 329, 312, 313, 236, 231, 237, 231]), (20, [314, 239, 315, 316, 317, 318, 244, 245, 245, 0, 0, 319, 239, 239, 330, 321, 322, 250, 245, 251, 0])]
private def br_1 : List (Nat × List Nat) := [(1, [252, 0, 0, 323, 324, 325, 256, 257, 257, 326, 278, 260, 279, 0, 331, 327, 328, 265, 257, 281, 282]), (3, [283, 215, 128, 0, 0, 284, 217, 218, 218, 152, 219, 286, 128, 215, 0, 221, 305, 223, 218, 139, 225]), (0, [0, 35, 332, 333, 334, 335, 336, 337, 337, 337, 338, 0, 0, 339, 340, 341, 342, 343, 337, 344, 345]), (9, [0, 346, 347, 59, 348, 349, 350, 63, 351, 0, 0, 346, 36, 66, 67, 352, 353, 354, 63, 355, 356]), (16, [357, 155, 156, 155, 156, 156, 0, 0, 157, 358, 159, 37, 156, 155, 155, 156, 0, 161, 359, 360, 164]), (19, [73, 361, 362, 291, 363, 364, 365, 78, 0, 0, 79, 361, 38, 296, 297, 366, 81, 367, 83, 0, 84]), (5, [368, 168, 169, 168, 169, 0, 0, 39, 170, 369, 171, 43, 169, 168, 168, 169, 0, 173, 370, 371, 176]), (13, [372, 372, 0, 0, 373, 374, 375, 372, 372, 372, 376, 40, 85, 0, 42, 377, 378, 379, 372, 380, 381]), (10, [0, 0, 382, 383, 384, 385, 386, 387, 387, 387, 0, 388, 104, 41, 389, 390, 391, 392, 387, 393, 394]), (1, [395, 0, 0, 396, 397, 398, 399, 395, 395, 395, 400, 401, 119, 0, 402, 403, 404, 405, 395, 406, 407]), (3, [408, 408, 409, 0, 0, 410, 411, 408, 408, 408, 412, 413, 409, 408, 0, 414, 415, 416, 408, 417, 418]), (13, [372, 372, 0, 0, 419, 420, 375, 372, 372, 372, 376, 44, 85, 0, 46, 421, 422, 379, 372, 380, 381]), (10, [0, 0, 423, 424, 425, 426, 386, 387, 387, 387, 0, 427, 104, 45, 428, 429, 430, 392, 387, 393, 394]), (1, [395, 0, 0, 431, 432, 433, 399, 395, 395, 395, 400, 434, 119, 0, 435, 436, 437, 405, 395, 406, 407]), (3, [408, 408, 128, 0, 0, 410, 411, 408, 408, 408, 412, 438, 128, 408, 0, 414, 439, 416, 408, 417, 418]), (5, [440, 168, 441, 168, 441, 0, 0, 442, 170, 443, 171, 444, 441, 168, 168, 441, 0, 173, 442, 445, 176])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(265205, 28682), (330421, 1209674), (264949, 1078538), (265205, 29706), (330421, 1242442), (264949, 1209610), (527093, 1340682), (264949, 1602826), (265205, 1078282), (352938, 1219925), (263156, 30731), (344744, 1228119), (263152, 30735), (263136, 30735), (263104, 30735), (262784, 1310079), (263040, 30735), (265204, 28683), (352936, 1219927), (344736, 1228127), (295872, 30735), (328576, 30735), (394112, 30735), (787328, 30735), (1311616, 30735), (813195, 1282932), (786676, 30731), (786672, 30735), (786656, 30735), (786624, 30735), (524416, 1310591), (814219, 1282932)]
private def lf_1 : List (Nat × Nat) := [(819392, 30735), (852096, 1245055), (917632, 30735), (786560, 1310591), (1862795, 234356), (281485, 12290), (272370, 22541), (272354, 22541), (272322, 22541), (272258, 22541), (281485, 13314), (274306, 20493), (305090, 22541), (337794, 22541), (403330, 22541), (281485, 536578), (281485, 1061890), (264188, 14339), (264184, 14339), (264176, 30735), (264160, 30735), (264128, 30735), (264064, 30735), (266236, 12291), (273027, 1299836), (280560, 14339), (296896, 30735), (329600, 30735), (395136, 30735), (788352, 30735), (1312640, 30735), (272380, 6147)]
private def lf_2 : List (Nat × Nat) := [(272372, 22539), (264178, 22541), (264162, 22541), (264130, 22541), (264066, 22541), (281485, 5122), (266114, 20493), (281485, 4098), (272380, 22531), (296898, 22541), (329602, 22541), (395138, 22541), (281485, 528386), (281485, 1053698), (288754, 6157), (265205, 12298), (289667, 4108), (330413, 1242450), (330421, 1193290), (264845, 1308018), (264949, 1062154), (1338755, 4620), (265205, 13322), (288754, 6156), (330421, 1226058), (330381, 1242482), (264949, 1193226), (289667, 528396), (265205, 1061898), (273283, 20492), (273395, 20492), (273379, 20492)]
private def lf_3 : List (Nat × Nat) := [(273347, 20492), (274307, 20492), (306115, 20492), (338819, 20492), (404355, 20492), (797571, 20492), (1321859, 20492), (289779, 4108), (1336818, 6669), (1336818, 530957), (288650, 104501), (297941, 94250), (289675, 102452), (297685, 1144106), (1336714, 105013), (297941, 95274), (288650, 104500), (297685, 1275178), (1598858, 367157), (1336714, 629301), (297941, 1143850), (559829, 1406250), (297685, 1668394), (288650, 38965), (297941, 28714), (289675, 36916), (297685, 1078570), (297941, 29738), (288650, 38964), (297685, 1209642), (559829, 1340714), (297685, 1602858)]
private def lf_4 : List (Nat × Nat) := [(297941, 1078314), (788661, 30218), (811178, 1220437), (786612, 32267), (802984, 1228631), (786608, 32271), (786592, 1245023), (786624, 130623), (812202, 1219413), (813226, 1218389), (811176, 1220439), (802976, 1228639), (819360, 32271), (917632, 130623), (1860778, 170837), (1320370, 23053), (1320354, 23053), (1320386, 121405), (1320322, 121405), (1322370, 119357), (1353122, 23053), (1385858, 23053), (1451394, 121405), (1314229, 29194), (279436, 14339), (279432, 14339), (263088, 14339), (263072, 14339), (263104, 14339), (263040, 14339), (281484, 12291), (1322371, 119356)]
private def lf_5 : List (Nat × Nat) := [(279424, 14339), (295840, 14339), (328576, 14339), (394112, 14339), (787328, 14339), (1311616, 14339), (272258, 6157), (265141, 12298), (273283, 4108), (1320394, 105013), (1320330, 105013), (265141, 13322), (272258, 6156), (1353162, 72245), (264885, 1258826), (1451402, 105013), (273283, 528396), (265141, 1061898), (1312172, 14851), (1312168, 14851), (1312176, 31247), (1312160, 31247), (1312192, 129599), (1312128, 129599), (1314220, 12803), (1328544, 14851), (1344928, 31247), (1377664, 31247), (1443200, 129599), (1836416, 129599), (1313197, 13826), (263808, 1307006)]
private def lf_6 : List (Nat × Nat) := [(1311148, 15875), (1311144, 15875), (1311152, 32271), (1311136, 32271), (1311168, 130623), (1311104, 130623), (1313196, 13827), (1327520, 15875), (1343904, 32271), (1376640, 32271), (1442176, 130623), (1835392, 130623), (272256, 6147), (1320372, 23051), (1312178, 23053), (1312162, 23053), (1312194, 121405), (1312130, 121405), (1320364, 6659), (265133, 5122), (272256, 6146), (265133, 4098), (1361362, 72237), (1344930, 23053), (1377666, 23053), (1443202, 121405), (265133, 528386), (265133, 1053698), (1312188, 14851), (1312184, 14851), (1314236, 12803), (1328544, 14863)]
private def lf_7 : List (Nat × Nat) := [(1313213, 13826), (1311164, 15875), (1311160, 15875), (1313212, 13827), (1327520, 15887), (1320380, 6659), (265101, 5122), (265101, 4098), (1328546, 6669), (265101, 528386), (265101, 1053698), (288642, 6157), (1369554, 72237), (1336738, 6669), (288642, 6156), (1336738, 72205), (788725, 30218), (876714, 1220437), (786676, 32267), (868520, 1228631), (786672, 32271), (786656, 32271), (877738, 1219413), (878762, 1218389), (876712, 1220439), (868512, 1228639), (819392, 97855), (1926314, 170837), (1320434, 23053), (1320418, 23053), (1353154, 88637), (1385858, 55869)]
private def lf_8 : List (Nat × Nat) := [(1314293, 29194), (1385866, 39477), (1312252, 14851), (1312248, 14851), (1312240, 31247), (1312224, 31247), (1314300, 12803), (1328624, 14851), (1344960, 96831), (1377664, 64063), (1313277, 13826), (1311228, 15875), (1311224, 15875), (1311216, 32271), (1311200, 32271), (1313276, 13827), (1327600, 15875), (1343936, 97855), (1376640, 65087), (1320436, 23051), (1312242, 23053), (1312226, 23053), (1320444, 6659), (1344962, 88637), (1377666, 55869), (1328624, 14863), (1327600, 15887), (1328626, 6669), (263157, 30730), (344745, 1226070), (263153, 30734), (263137, 30734)]
private def lf_9 : List (Nat × Nat) := [(263105, 30734), (263041, 30734), (264065, 30734), (352937, 1217878), (344737, 1226078), (295873, 30734), (328577, 30734), (394113, 30734), (787329, 30734), (1311617, 30734), (289418, 1283445), (263156, 30730), (263152, 30734), (263136, 30734), (263104, 30734), (263040, 30734), (295872, 30734), (328576, 30734), (394112, 30734), (787328, 30734), (1311616, 30734), (290698, 102453), (1338763, 102964), (1600907, 365108), (1338763, 627252), (813194, 1283957), (786676, 30730), (786672, 30734), (786656, 30734), (786624, 129086), (819392, 96318), (917632, 129086)]
private def lf_10 : List (Nat × Nat) := [(290698, 36917), (1338763, 37428), (1600907, 299572), (289675, 561204), (271235, 120892), (271283, 22540), (271267, 22540), (271299, 120892), (272259, 120892), (304035, 22540), (336771, 22540), (402307, 120892), (795523, 120892), (1319811, 120892), (264124, 14338), (264120, 14338), (264112, 30734), (264096, 30734), (264128, 129086), (264064, 129086), (287403, 1219924), (280480, 14338), (296864, 30734), (329600, 30734), (395136, 129086), (788352, 129086), (1312640, 129086), (263043, 120892), (272308, 22538), (263091, 22540), (263075, 22540), (263107, 120892)]
private def lf_11 : List (Nat × Nat) := [(264067, 120892), (272316, 6146), (272316, 22530), (295843, 22540), (328579, 22540), (394115, 120892), (787331, 120892), (1311619, 120892), (271243, 104500), (287651, 4108), (320467, 71724), (271307, 104500), (272267, 104500), (287651, 6156), (304075, 71732), (287651, 71692), (402315, 104500), (795531, 104500), (1319819, 104500), (271347, 22540), (271331, 22540), (304067, 88124), (336771, 55356), (264188, 14338), (264184, 14338), (264176, 30734), (264160, 30734), (352939, 1219924), (280560, 14338), (296896, 96318), (329600, 63550), (272372, 22538)]
private def lf_12 : List (Nat × Nat) := [(263155, 22540), (263139, 22540), (272380, 6146), (272380, 22530), (295875, 88124), (328579, 55356), (287731, 6156), (336779, 38964), (354186, 38965), (355211, 36916), (264885, 1275210), (1402250, 39477), (354186, 38964), (1402250, 563765)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 48 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 48
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
private theorem cert_0 : check 6 1 (extend g_0 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 7 (extend g_0 14 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_0 14 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 14 9

private def g_s2 : Graph := extend g_s1 16 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 12 (extend g_s2 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 23 (extend g_s2 5 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 288650) (b := 38965) sub' (by decide)
  · exact good_sound (a := 297941) (b := 28714) sub' (by decide)
  · exact good_sound (a := 289675) (b := 36916) sub' (by decide)
  · exact good_sound (a := 297941) (b := 28714) sub' (by decide)
  · exact good_sound (a := 289675) (b := 36916) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 12 _ sub' cert_3
  · exact good_sound (a := 297685) (b := 1078570) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_4
  · exact good_sound (a := 297941) (b := 29738) sub' (by decide)
  · exact good_sound (a := 288650) (b := 38964) sub' (by decide)
  · exact good_sound (a := 289675) (b := 36916) sub' (by decide)
  · exact good_sound (a := 297941) (b := 28714) sub' (by decide)
  · exact good_sound (a := 297941) (b := 28714) sub' (by decide)
  · exact good_sound (a := 289675) (b := 36916) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297685) (b := 1209642) sub' (by decide)
  · exact good_sound (a := 559829) (b := 1340714) sub' (by decide)
  · exact good_sound (a := 297685) (b := 1602858) sub' (by decide)
  · exact good_sound (a := 297941) (b := 1078314) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 288650) (b := 104501) sub' (by decide)
  · exact good_sound (a := 297941) (b := 94250) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact good_sound (a := 297941) (b := 94250) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297685) (b := 1144106) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 297941) (b := 95274) sub' (by decide)
  · exact good_sound (a := 288650) (b := 104500) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact good_sound (a := 297941) (b := 94250) sub' (by decide)
  · exact good_sound (a := 297941) (b := 94250) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 297685) (b := 1275178) sub' (by decide)
  · exact good_sound (a := 559829) (b := 1406250) sub' (by decide)
  · exact good_sound (a := 297685) (b := 1668394) sub' (by decide)
  · exact good_sound (a := 297941) (b := 1143850) sub' (by decide)

private def g_s3 : Graph := extend g_0 14 11

private def g_s4 : Graph := extend g_s3 0 1

private def g_s5 : Graph := extend g_s4 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 37 (extend g_s5 16 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 290698) (b := 102453) sub' (by decide)
  · exact good_sound (a := 297941) (b := 94250) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact good_sound (a := 297941) (b := 94250) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297685) (b := 1144106) sub' (by decide)
  · exact good_sound (a := 1338763) (b := 102964) sub' (by decide)
  · exact good_sound (a := 297941) (b := 95274) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_5
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact good_sound (a := 297941) (b := 94250) sub' (by decide)
  · exact good_sound (a := 297941) (b := 94250) sub' (by decide)
  · exact good_sound (a := 289675) (b := 102452) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 297685) (b := 1275178) sub' (by decide)
  · exact good_sound (a := 1600907) (b := 365108) sub' (by decide)
  · exact good_sound (a := 1338763) (b := 627252) sub' (by decide)
  · exact good_sound (a := 297941) (b := 1143850) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 289418) (b := 1283445) sub' (by decide)
  · exact good_sound (a := 263156) (b := 30730) sub' (by decide)
  · exact good_sound (a := 344744) (b := 1228119) sub' (by decide)
  · exact good_sound (a := 263152) (b := 30734) sub' (by decide)
  · exact good_sound (a := 263136) (b := 30734) sub' (by decide)
  · exact good_sound (a := 263104) (b := 30734) sub' (by decide)
  · exact good_sound (a := 262784) (b := 1310079) sub' (by decide)
  · exact good_sound (a := 263040) (b := 30734) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 289418) (b := 1283445) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 352936) (b := 1219927) sub' (by decide)
  · exact good_sound (a := 344736) (b := 1228127) sub' (by decide)
  · exact good_sound (a := 295872) (b := 30734) sub' (by decide)
  · exact good_sound (a := 328576) (b := 30734) sub' (by decide)
  · exact good_sound (a := 394112) (b := 30734) sub' (by decide)
  · exact good_sound (a := 262784) (b := 1310079) sub' (by decide)
  · exact good_sound (a := 787328) (b := 30734) sub' (by decide)
  · exact good_sound (a := 1311616) (b := 30734) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 263157) (b := 30730) sub' (by decide)
  · exact good_sound (a := 344745) (b := 1226070) sub' (by decide)
  · exact good_sound (a := 263153) (b := 30734) sub' (by decide)
  · exact good_sound (a := 263137) (b := 30734) sub' (by decide)
  · exact good_sound (a := 263105) (b := 30734) sub' (by decide)
  · exact good_sound (a := 263041) (b := 30734) sub' (by decide)
  · exact good_sound (a := 263041) (b := 30734) sub' (by decide)
  · exact good_sound (a := 263041) (b := 30734) sub' (by decide)
  · exact good_sound (a := 264065) (b := 30734) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 352937) (b := 1217878) sub' (by decide)
  · exact good_sound (a := 344737) (b := 1226078) sub' (by decide)
  · exact good_sound (a := 295873) (b := 30734) sub' (by decide)
  · exact good_sound (a := 328577) (b := 30734) sub' (by decide)
  · exact good_sound (a := 394113) (b := 30734) sub' (by decide)
  · exact good_sound (a := 263041) (b := 30734) sub' (by decide)
  · exact good_sound (a := 787329) (b := 30734) sub' (by decide)
  · exact good_sound (a := 1311617) (b := 30734) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 47 (extend g_0 14 16) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 265205) (b := 28682) sub' (by decide)
  · exact sound deg 3 7 _ sub' cert_1
  · exact good_sound (a := 265205) (b := 28682) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 330421) (b := 1209674) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 264949) (b := 1078538) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 265205) (b := 29706) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 265205) (b := 28682) sub' (by decide)
  · exact good_sound (a := 265205) (b := 28682) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 330421) (b := 1242442) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_6
  · exact good_sound (a := 264949) (b := 1209610) sub' (by decide)
  · exact good_sound (a := 527093) (b := 1340682) sub' (by decide)
  · exact good_sound (a := 264949) (b := 1602826) sub' (by decide)
  · exact good_sound (a := 265205) (b := 1078282) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30491

theorem PEqualNP.Outside.L_lib_30491 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [6, 16], [7, 17], [18, 19], [9, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9, 19], [8, 9], [9, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30491.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

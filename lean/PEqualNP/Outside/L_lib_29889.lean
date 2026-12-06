import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29889

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9], [3, 10], [3, 11], [4, 5], [6, 7], [4, 6], [7, 12], [8, 14], [0, 15], [1, 2], [2, 3], [3, 4], [7, 13], [7, 8], [0, 8], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 5 ∧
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
  a.testBit 1 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 14, 95, 0, 0, 95, 95, 33, 95, 71, 96, 0, 95, 95, 74, 95]), (14, [0, 97, 2, 97, 97, 98, 98, 97, 0, 99, 100, 10, 98, 98, 0, 12]), (10, [101, 102, 0, 0, 103, 3, 104, 105, 106, 107, 0, 108, 109, 110, 111, 112]), (1, [113, 0, 4, 0, 114, 7, 115, 116, 117, 118, 0, 119, 120, 121, 122, 123]), (3, [124, 125, 5, 0, 0, 0, 126, 127, 128, 129, 130, 6, 131, 132, 133, 134]), (9, [135, 0, 0, 136, 135, 135, 135, 135, 135, 0, 137, 138, 135, 135, 135, 135]), (9, [139, 0, 0, 136, 139, 139, 139, 139, 139, 0, 140, 141, 139, 139, 139, 139]), (3, [124, 125, 8, 0, 0, 0, 126, 127, 128, 129, 130, 9, 131, 132, 133, 134]), (9, [135, 0, 0, 142, 135, 135, 135, 135, 135, 0, 137, 138, 135, 135, 135, 135]), (9, [143, 0, 0, 142, 143, 143, 143, 143, 143, 0, 144, 141, 143, 143, 143, 143]), (3, [145, 125, 146, 0, 0, 0, 147, 127, 148, 129, 130, 11, 149, 150, 133, 151]), (2, [152, 153, 0, 0, 152, 152, 152, 152, 152, 152, 154, 0, 152, 152, 152, 152]), (15, [0, 155, 0, 155, 155, 156, 156, 155, 156, 157, 158, 13, 156, 156, 155, 0]), (2, [159, 160, 0, 0, 161, 162, 162, 163, 162, 159, 164, 0, 162, 162, 165, 162]), (9, [166, 0, 0, 167, 166, 166, 166, 166, 166, 0, 15, 31, 166, 166, 166, 166]), (1, [113, 0, 168, 0, 114, 16, 169, 116, 170, 118, 0, 171, 172, 173, 122, 174]), (0, [0, 17, 0, 175, 176, 176, 176, 176, 176, 0, 23, 29, 176, 176, 176, 176]), (15, [0, 18, 0, 177, 178, 179, 179, 178, 179, 20, 21, 22, 179, 179, 178, 0]), (10, [180, 102, 0, 0, 181, 19, 182, 183, 184, 107, 0, 185, 186, 187, 188, 189]), (3, [190, 191, 137, 0, 0, 0, 192, 193, 194, 129, 130, 144, 195, 196, 197, 198]), (10, [199, 102, 0, 0, 200, 201, 201, 202, 201, 201, 0, 185, 201, 201, 203, 201]), (10, [180, 102, 0, 0, 181, 204, 204, 183, 204, 201, 0, 185, 204, 204, 188, 204]), (2, [205, 160, 0, 0, 161, 206, 206, 163, 206, 207, 208, 0, 206, 206, 165, 206]), (15, [0, 24, 0, 177, 178, 156, 156, 178, 156, 26, 27, 28, 156, 156, 178, 0]), (10, [180, 102, 0, 0, 181, 25, 182, 183, 184, 107, 0, 185, 186, 187, 188, 189]), (3, [124, 191, 137, 0, 0, 0, 192, 127, 194, 209, 130, 144, 195, 196, 133, 198]), (10, [199, 102, 0, 0, 200, 210, 210, 202, 210, 210, 0, 185, 210, 210, 203, 210]), (10, [180, 102, 0, 0, 181, 211, 211, 183, 211, 210, 0, 185, 211, 211, 188, 211]), (2, [205, 160, 0, 0, 161, 162, 162, 163, 162, 212, 164, 0, 162, 162, 165, 162]), (3, [124, 191, 213, 0, 0, 0, 214, 127, 215, 129, 130, 30, 216, 217, 133, 218]), (2, [154, 219, 0, 0, 154, 154, 154, 154, 154, 154, 154, 0, 154, 154, 154, 154]), (3, [124, 125, 138, 0, 0, 0, 220, 127, 221, 129, 130, 32, 222, 223, 133, 224])]
private def br_1 : List (Nat × List Nat) := [(2, [152, 225, 0, 0, 152, 152, 152, 152, 152, 152, 154, 0, 152, 152, 152, 152]), (4, [226, 227, 34, 227, 0, 228, 0, 0, 37, 229, 230, 49, 51, 55, 231, 59]), (10, [101, 102, 0, 0, 103, 35, 232, 233, 234, 107, 0, 235, 236, 237, 111, 238]), (9, [239, 0, 0, 240, 36, 239, 239, 239, 239, 0, 241, 242, 239, 239, 239, 239]), (3, [124, 125, 135, 0, 0, 0, 243, 244, 245, 129, 130, 143, 246, 247, 133, 248]), (10, [101, 102, 0, 0, 103, 38, 249, 105, 45, 107, 0, 235, 250, 251, 111, 48]), (9, [252, 0, 0, 253, 39, 252, 252, 252, 40, 0, 254, 255, 252, 252, 252, 43]), (3, [124, 125, 135, 0, 0, 0, 256, 127, 257, 129, 130, 143, 258, 259, 133, 248]), (3, [124, 125, 135, 0, 0, 0, 256, 127, 41, 129, 130, 143, 258, 259, 133, 248]), (14, [0, 260, 261, 260, 260, 262, 262, 260, 0, 42, 263, 264, 262, 262, 0, 265]), (0, [0, 266, 0, 266, 266, 267, 267, 268, 267, 0, 269, 270, 267, 267, 268, 267]), (14, [0, 260, 261, 260, 260, 262, 262, 260, 0, 44, 263, 264, 262, 262, 0, 271]), (0, [0, 272, 0, 272, 272, 267, 267, 268, 267, 0, 269, 270, 267, 267, 268, 267]), (14, [0, 46, 273, 274, 275, 262, 262, 262, 0, 47, 276, 277, 262, 262, 0, 271]), (9, [260, 0, 0, 142, 278, 260, 260, 252, 260, 0, 279, 255, 260, 260, 252, 260]), (0, [0, 266, 0, 266, 266, 267, 267, 268, 267, 0, 269, 270, 267, 267, 268, 267]), (8, [0, 280, 281, 280, 280, 282, 282, 283, 0, 284, 285, 286, 282, 282, 283, 0]), (2, [287, 288, 0, 0, 50, 287, 287, 287, 287, 287, 289, 0, 287, 287, 287, 287]), (3, [290, 125, 291, 0, 0, 0, 292, 293, 294, 129, 130, 152, 295, 296, 297, 298]), (13, [299, 300, 52, 300, 300, 301, 301, 0, 0, 302, 303, 53, 301, 0, 304, 54]), (15, [0, 305, 0, 305, 305, 156, 156, 306, 156, 307, 308, 309, 156, 156, 306, 0]), (2, [310, 311, 0, 0, 312, 162, 162, 310, 162, 310, 164, 0, 162, 162, 310, 162]), (8, [0, 313, 314, 313, 313, 282, 282, 315, 0, 316, 317, 318, 282, 282, 315, 0]), (13, [319, 320, 56, 320, 320, 301, 301, 0, 0, 321, 322, 57, 301, 0, 323, 58]), (15, [0, 324, 0, 324, 324, 156, 156, 325, 156, 326, 327, 328, 156, 156, 325, 0]), (2, [329, 311, 0, 0, 312, 162, 162, 329, 162, 329, 164, 0, 162, 162, 329, 162]), (8, [0, 330, 331, 330, 330, 282, 282, 332, 0, 333, 334, 335, 282, 282, 332, 0]), (8, [0, 60, 336, 337, 338, 282, 282, 339, 0, 70, 340, 341, 282, 282, 339, 0]), (9, [342, 0, 0, 343, 344, 342, 342, 342, 342, 0, 61, 345, 342, 342, 342, 344]), (1, [113, 0, 346, 0, 114, 62, 347, 348, 349, 118, 0, 350, 351, 352, 353, 346]), (10, [354, 102, 0, 0, 103, 354, 354, 354, 354, 354, 0, 355, 354, 354, 354, 63]), (3, [124, 191, 137, 0, 0, 0, 356, 357, 358, 129, 130, 144, 359, 360, 361, 64])]
private def br_2 : List (Nat × List Nat) := [(13, [362, 65, 363, 364, 365, 366, 366, 0, 0, 362, 362, 367, 366, 0, 368, 362]), (0, [0, 66, 0, 369, 370, 371, 371, 371, 371, 0, 68, 372, 371, 371, 371, 373]), (14, [0, 279, 374, 279, 279, 375, 375, 279, 0, 376, 377, 378, 375, 375, 0, 67]), (15, [0, 198, 0, 198, 379, 179, 179, 380, 179, 201, 204, 381, 179, 179, 382, 0]), (14, [0, 279, 374, 279, 279, 383, 383, 279, 0, 269, 384, 378, 383, 383, 0, 69]), (15, [0, 198, 0, 198, 379, 156, 156, 380, 156, 210, 211, 381, 156, 156, 382, 0]), (0, [0, 385, 0, 385, 385, 371, 371, 371, 371, 0, 386, 372, 371, 371, 371, 385]), (0, [0, 387, 0, 387, 387, 388, 388, 387, 388, 0, 389, 72, 388, 388, 387, 388]), (3, [124, 125, 213, 0, 0, 0, 214, 127, 215, 129, 130, 73, 216, 217, 133, 218]), (2, [152, 219, 0, 0, 152, 152, 152, 152, 152, 152, 154, 0, 152, 152, 152, 152]), (7, [390, 391, 75, 391, 391, 392, 392, 0, 0, 393, 394, 83, 392, 392, 0, 85]), (10, [101, 102, 0, 0, 103, 76, 395, 105, 396, 107, 0, 235, 397, 398, 111, 399]), (1, [113, 0, 77, 0, 114, 80, 400, 116, 401, 118, 0, 350, 402, 403, 122, 404]), (3, [124, 125, 78, 0, 0, 0, 405, 127, 406, 129, 130, 79, 407, 408, 133, 409]), (9, [135, 0, 0, 410, 135, 135, 135, 135, 135, 0, 137, 138, 135, 135, 135, 135]), (9, [139, 0, 0, 410, 139, 139, 139, 139, 139, 0, 140, 411, 139, 139, 139, 139]), (3, [124, 125, 81, 0, 0, 0, 405, 127, 406, 129, 130, 82, 407, 408, 133, 409]), (9, [135, 0, 0, 412, 135, 135, 135, 135, 135, 0, 137, 138, 135, 135, 135, 135]), (9, [143, 0, 0, 412, 143, 143, 143, 143, 143, 0, 144, 411, 143, 143, 143, 143]), (3, [413, 125, 414, 0, 0, 0, 415, 127, 416, 129, 130, 84, 417, 418, 419, 420]), (2, [152, 421, 0, 0, 152, 152, 152, 152, 152, 152, 154, 0, 152, 152, 152, 152]), (8, [0, 86, 422, 423, 424, 282, 282, 424, 0, 94, 425, 426, 282, 282, 427, 0]), (9, [428, 0, 0, 429, 430, 428, 428, 430, 428, 0, 87, 431, 428, 428, 432, 430]), (1, [113, 0, 433, 0, 114, 88, 434, 116, 349, 118, 0, 350, 435, 352, 436, 433]), (10, [437, 102, 0, 0, 103, 437, 437, 105, 437, 437, 0, 438, 437, 437, 439, 89]), (3, [124, 191, 137, 0, 0, 0, 440, 127, 358, 129, 130, 144, 441, 360, 442, 90]), (4, [226, 443, 241, 443, 0, 444, 0, 0, 445, 229, 230, 446, 447, 448, 449, 91]), (13, [450, 92, 450, 364, 365, 366, 366, 0, 0, 450, 450, 450, 366, 0, 450, 450]), (15, [0, 198, 0, 198, 379, 156, 156, 451, 156, 210, 211, 381, 156, 156, 93, 0]), (14, [0, 279, 374, 279, 279, 383, 383, 279, 0, 452, 384, 378, 383, 383, 0, 453]), (0, [0, 454, 0, 454, 454, 455, 455, 454, 455, 0, 456, 457, 455, 455, 458, 454])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(17051, 47460), (17051, 48484), (16538, 47973), (3079, 28912), (17050, 47461), (17562, 47973), (1539, 63996), (1026, 64509), (18067, 47468), (14147, 18620), (18051, 47484), (1795, 30972), (1538, 63997), (3587, 61948), (14083, 18684), (9987, 22780), (17923, 47612), (34307, 30972), (515, 63996), (17043, 47468), (13123, 18620), (17027, 47484), (771, 30972), (514, 63997), (2563, 61948), (13059, 18684), (8963, 22780), (16899, 47612), (33283, 30972), (523, 63988), (10, 64501), (13131, 18612)]
private def lf_1 : List (Nat × Nat) := [(17035, 47476), (779, 30964), (522, 63989), (1034, 64501), (13067, 18676), (8971, 22772), (16907, 47604), (33291, 30964), (14, 62449), (18582, 45929), (14, 63473), (14, 64497), (2062, 62449), (2062, 63473), (16542, 47969), (19606, 45929), (2058, 62449), (2058, 63473), (15, 30960), (14, 30960), (12623, 18608), (271, 30960), (12559, 18672), (8463, 22768), (32782, 30960), (2058, 62453), (1030, 30968), (2058, 63477), (49306, 15205), (16543, 45408), (49818, 14693), (50330, 15205)]
private def lf_2 : List (Nat × Nat) := [(51354, 13157), (1030, 63992), (17559, 47464), (17051, 45412), (17543, 47480), (17051, 46436), (17415, 47608), (3078, 62449), (3078, 62457), (2054, 63481), (47430, 18105), (35078, 30457), (2050, 63485), (47366, 18169), (43270, 22265), (34822, 30713), (3078, 61945), (3078, 61937), (3078, 61944), (3078, 61936), (16539, 45408), (1027, 63996), (17555, 47468), (46402, 19133), (17539, 47484), (34050, 31485), (3074, 62461), (46338, 19197), (42242, 23293), (17411, 47612), (33794, 31741), (11, 63988)]
private def lf_3 : List (Nat × Nat) := [(10, 65525), (45386, 20149), (16523, 47476), (33034, 32501), (45322, 20213), (41226, 24309), (16395, 47604), (32778, 32757), (1027, 64508), (17555, 47980), (16539, 46944), (17539, 47996), (17411, 48124), (16539, 46432), (1031, 63992), (16539, 45412), (16539, 46948), (16539, 46436), (522, 65013), (16543, 46944), (16543, 46432), (17563, 45924), (14, 63985), (45390, 18609), (33038, 30961), (45326, 18673), (41230, 22769), (32782, 31217), (1030, 63993), (45390, 19121), (33038, 31473), (45326, 19185)]
private def lf_4 : List (Nat × Nat) := [(41230, 23281), (32782, 31729), (1030, 64505), (539, 63972), (26, 64485), (3463, 48), (538, 63973), (1050, 64485), (16923, 47588), (1987, 2108), (1923, 2108), (1795, 2108), (20115, 45420), (6019, 2108), (10115, 2108), (34307, 2108), (30, 62433), (3094, 62441), (30, 63457), (30, 64481), (971, 2100), (907, 2100), (779, 2100), (5003, 2100), (9099, 2100), (32782, 29681), (18115, 35132), (22147, 35132), (26243, 35132), (33054, 29409), (36118, 29417), (33054, 30433)]
private def lf_5 : List (Nat × Nat) := [(33054, 31457), (17099, 35124), (33038, 29425), (21131, 35124), (25227, 35124), (16538, 45921), (16542, 45921), (287, 28896), (17562, 45921), (18586, 45921), (49310, 13153), (283, 31460), (17050, 45409), (33054, 28897), (17050, 46433), (33054, 30945), (795, 63716), (283, 64228), (795, 30948), (3351, 28904), (1795, 28912), (795, 31972), (287, 30944), (19590, 45937), (16538, 46945), (282, 31461), (34307, 31228), (16543, 12640), (34307, 29168), (794, 30949), (1306, 31461), (34307, 31224)]
private def lf_6 : List (Nat × Nat) := [(2074, 62437), (1030, 2104), (2074, 63461), (15, 2096), (14, 2096), (463, 2096), (399, 2096), (271, 2096), (4495, 2096), (8591, 2096), (16399, 2096), (32782, 2096), (12827, 51684), (12314, 52197), (415, 12384), (12826, 51685), (13338, 52197), (29211, 35300), (45338, 19173), (12318, 49632), (45850, 18661), (46362, 19173), (12318, 51680), (14362, 50149), (1030, 14456), (1431, 14440), (12570, 19173), (45595, 18916), (45086, 16864), (13082, 18661), (13594, 19173), (45086, 18912)]
private def lf_7 : List (Nat × Nat) := [(8731, 55780), (8218, 56293), (8730, 55781), (9242, 56293), (25115, 39396), (41242, 23269), (8222, 53728), (41754, 22757), (42266, 23269), (8222, 55776), (10266, 54245), (8474, 23269), (41499, 23012), (40990, 20960), (8986, 22757), (9498, 23269), (40990, 23008), (33307, 31204), (35862, 29160), (19591, 12656), (32798, 29152), (33307, 32228), (32798, 31200), (32798, 29665), (35862, 29673), (3462, 33329), (32798, 31713), (34838, 30697), (450, 36413), (386, 36413), (258, 65277), (19091, 45420)]
private def lf_8 : List (Nat × Nat) := [(4482, 36413), (8450, 57085), (16642, 36413), (32798, 30689), (32798, 32737), (458, 36405), (394, 36405), (266, 65269), (4490, 36405), (8458, 57077), (16650, 36405), (410, 46689), (33291, 14452), (35862, 12392), (32782, 12400), (410, 12384), (32782, 14448), (410, 63073), (35862, 29161), (32782, 29169), (32798, 29153), (32798, 31201), (3462, 32817), (16542, 46945), (32795, 28896), (32795, 32484), (32795, 31972), (18586, 46945), (32794, 32741), (49290, 16245), (35858, 29677), (49178, 16357)]
private def lf_9 : List (Nat × Nat) := [(32798, 28896), (33307, 31972), (32795, 31716), (33819, 31716), (16539, 47972), (3590, 61937), (17563, 47972), (667, 63844), (154, 64357), (19463, 12528), (666, 63845), (1178, 64357), (14147, 2236), (1795, 14588), (14083, 2300), (9987, 6396), (34307, 14588), (13123, 2236), (771, 14588), (13059, 2300), (8963, 6396), (33283, 14588), (13131, 2228), (779, 14580), (13067, 2292), (8971, 6388), (33291, 14580), (2198, 45929), (158, 64353), (3222, 45929), (15, 14576), (14, 14576)]
private def lf_10 : List (Nat × Nat) := [(12623, 2224), (271, 14576), (12559, 2288), (8463, 6384), (16399, 14576), (32782, 14576), (1030, 14584), (33435, 31076), (35990, 12648), (19463, 12784), (33435, 32100), (32926, 31072), (32926, 29024), (32926, 13153), (35990, 13161), (19718, 45809), (32926, 31585), (32926, 29537), (34966, 14185), (12610, 52925), (12546, 52989), (16642, 48893), (32926, 14177), (32926, 32609), (32926, 30561), (12618, 52917), (12554, 52981), (16650, 48885), (26, 65509), (32782, 48), (282, 65253), (2074, 63457)]
private def lf_11 : List (Nat × Nat) := [(12570, 52965), (8474, 57061), (16666, 46817), (410, 65125), (32922, 32613), (49674, 14837), (49162, 16373), (32923, 31588), (32926, 12641), (33947, 31588), (32926, 31073), (32926, 29025)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 95 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 95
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
private theorem cert_0 : check 6 1 (extend g_0 11 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 15 (extend g_s1 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 31 (extend g_s1 9 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3078) (b := 62457) sub' (by decide)
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 15 _ sub' cert_1
  · exact sound deg 3 31 _ sub' cert_2
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)
  · exact good_sound (a := 3078) (b := 62449) sub' (by decide)

private def g_s2 : Graph := extend g_0 11 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 34 (extend g_s2 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 37 (extend g_s2 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 49 (extend g_s2 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 51 (extend g_s2 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 55 (extend g_s2 4 13) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 15

private def g_s4 : Graph := extend g_s3 8 1

private def g_s5 : Graph := extend g_s4 9 10

private def g_s6 : Graph := extend g_s5 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 63 (extend g_s6 10 15) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact good_sound (a := 1026) (b := 64509) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18067) (b := 47468) sub' (by decide)
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32798) (b := 32737) sub' (by decide)
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact good_sound (a := 32798) (b := 30689) sub' (by decide)
  · exact sound deg 6 63 _ sub' cert_8

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 515) (b := 63996) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34838) (b := 30697) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17043) (b := 47468) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 450) (b := 36413) sub' (by decide)
  · exact good_sound (a := 386) (b := 36413) sub' (by decide)
  · exact good_sound (a := 258) (b := 65277) sub' (by decide)
  · exact good_sound (a := 514) (b := 63997) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 19091) (b := 45420) sub' (by decide)
  · exact good_sound (a := 4482) (b := 36413) sub' (by decide)
  · exact good_sound (a := 8450) (b := 57085) sub' (by decide)
  · exact good_sound (a := 16642) (b := 36413) sub' (by decide)
  · exact good_sound (a := 34838) (b := 30697) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32798) (b := 29665) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35862) (b := 29673) sub' (by decide)
  · exact good_sound (a := 3462) (b := 33329) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29665) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29665) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29665) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29665) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 32798) (b := 31713) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29665) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29665) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29665) sub' (by decide)
  · exact good_sound (a := 3462) (b := 33329) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 70 (extend g_s3 8 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 33307) (b := 31204) sub' (by decide)
  · exact good_sound (a := 35862) (b := 29160) sub' (by decide)
  · exact good_sound (a := 19591) (b := 12656) sub' (by decide)
  · exact good_sound (a := 16543) (b := 12640) sub' (by decide)
  · exact good_sound (a := 16543) (b := 12640) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29152) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 70 _ sub' cert_9
  · exact good_sound (a := 33307) (b := 32228) sub' (by decide)
  · exact good_sound (a := 32798) (b := 31200) sub' (by decide)
  · exact good_sound (a := 16543) (b := 12640) sub' (by decide)
  · exact good_sound (a := 16543) (b := 12640) sub' (by decide)
  · exact good_sound (a := 32798) (b := 29152) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 539) (b := 63972) sub' (by decide)
  · exact good_sound (a := 26) (b := 64485) sub' (by decide)
  · exact sound deg 4 34 _ sub' cert_3
  · exact good_sound (a := 26) (b := 64485) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3463) (b := 48) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 37 _ sub' cert_4
  · exact good_sound (a := 538) (b := 63973) sub' (by decide)
  · exact good_sound (a := 1050) (b := 64485) sub' (by decide)
  · exact sound deg 3 49 _ sub' cert_5
  · exact sound deg 3 51 _ sub' cert_6
  · exact sound deg 3 55 _ sub' cert_7
  · exact good_sound (a := 16923) (b := 47588) sub' (by decide)
  · exact node_3 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 71 (extend g_0 11 9) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_0 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 75 (extend g_s7 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 83 (extend g_s7 7 11) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 7 15

private def g_s9 : Graph := extend g_s8 8 1

private def g_s10 : Graph := extend g_s9 9 10

private def g_s11 : Graph := extend g_s10 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 89 (extend g_s11 10 15) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32926) (b := 14177) sub' (by decide)
  · exact good_sound (a := 1026) (b := 64509) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18067) (b := 47468) sub' (by decide)
  · exact good_sound (a := 32926) (b := 14177) sub' (by decide)
  · exact good_sound (a := 32926) (b := 14177) sub' (by decide)
  · exact good_sound (a := 18051) (b := 47484) sub' (by decide)
  · exact good_sound (a := 32926) (b := 14177) sub' (by decide)
  · exact good_sound (a := 32926) (b := 14177) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32926) (b := 32609) sub' (by decide)
  · exact good_sound (a := 32926) (b := 14177) sub' (by decide)
  · exact good_sound (a := 32926) (b := 14177) sub' (by decide)
  · exact good_sound (a := 32926) (b := 30561) sub' (by decide)
  · exact sound deg 6 89 _ sub' cert_13

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 515) (b := 63996) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34966) (b := 14185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17043) (b := 47468) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 12610) (b := 52925) sub' (by decide)
  · exact good_sound (a := 17027) (b := 47484) sub' (by decide)
  · exact good_sound (a := 258) (b := 65277) sub' (by decide)
  · exact good_sound (a := 514) (b := 63997) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 19091) (b := 45420) sub' (by decide)
  · exact good_sound (a := 12546) (b := 52989) sub' (by decide)
  · exact good_sound (a := 8450) (b := 57085) sub' (by decide)
  · exact good_sound (a := 16642) (b := 48893) sub' (by decide)
  · exact good_sound (a := 34966) (b := 14185) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32926) (b := 13153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35990) (b := 13161) sub' (by decide)
  · exact good_sound (a := 19718) (b := 45809) sub' (by decide)
  · exact good_sound (a := 32926) (b := 13153) sub' (by decide)
  · exact good_sound (a := 32926) (b := 13153) sub' (by decide)
  · exact good_sound (a := 19718) (b := 45809) sub' (by decide)
  · exact good_sound (a := 32926) (b := 13153) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 32926) (b := 31585) sub' (by decide)
  · exact good_sound (a := 32926) (b := 13153) sub' (by decide)
  · exact good_sound (a := 32926) (b := 13153) sub' (by decide)
  · exact good_sound (a := 32926) (b := 29537) sub' (by decide)
  · exact good_sound (a := 19718) (b := 45809) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 94 (extend g_s8 8 9) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 33435) (b := 31076) sub' (by decide)
  · exact good_sound (a := 35990) (b := 12648) sub' (by decide)
  · exact good_sound (a := 19463) (b := 12784) sub' (by decide)
  · exact good_sound (a := 16543) (b := 12640) sub' (by decide)
  · exact good_sound (a := 16543) (b := 12640) sub' (by decide)
  · exact good_sound (a := 19463) (b := 12784) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 94 _ sub' cert_14
  · exact good_sound (a := 33435) (b := 32100) sub' (by decide)
  · exact good_sound (a := 32926) (b := 31072) sub' (by decide)
  · exact good_sound (a := 16543) (b := 12640) sub' (by decide)
  · exact good_sound (a := 16543) (b := 12640) sub' (by decide)
  · exact good_sound (a := 32926) (b := 29024) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 667) (b := 63844) sub' (by decide)
  · exact good_sound (a := 154) (b := 64357) sub' (by decide)
  · exact sound deg 5 75 _ sub' cert_11
  · exact good_sound (a := 154) (b := 64357) sub' (by decide)
  · exact good_sound (a := 154) (b := 64357) sub' (by decide)
  · exact good_sound (a := 19463) (b := 12528) sub' (by decide)
  · exact good_sound (a := 19463) (b := 12528) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 666) (b := 63845) sub' (by decide)
  · exact good_sound (a := 1178) (b := 64357) sub' (by decide)
  · exact sound deg 3 83 _ sub' cert_12
  · exact good_sound (a := 19463) (b := 12528) sub' (by decide)
  · exact good_sound (a := 19463) (b := 12528) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 17051) (b := 47460) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17051) (b := 47460) sub' (by decide)
  · exact good_sound (a := 17051) (b := 47460) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 17051) (b := 47460) sub' (by decide)
  · exact sound deg 4 71 _ sub' cert_10
  · exact good_sound (a := 17051) (b := 48484) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17051) (b := 47460) sub' (by decide)
  · exact good_sound (a := 17051) (b := 47460) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 17051) (b := 47460) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29889

theorem PEqualNP.Outside.L_lib_29889 : let N : List (List ℕ) := [[2, 9], [3, 10], [3, 11], [4, 5], [6, 7], [4, 6], [7, 12], [8, 14], [0, 15], [1, 2], [2, 3], [3, 4], [7, 13], [7, 8], [0, 8], [0, 2]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29889.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

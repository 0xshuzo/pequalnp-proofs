import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29720

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 11], [4, 5], [12, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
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
  a.testBit 4 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [82, 1, 83, 28, 84, 0, 0, 85, 86, 87, 88, 89, 90, 0, 91, 50]), (11, [92, 2, 92, 0, 0, 93, 92, 92, 92, 94, 95, 0, 96, 4, 97, 92]), (8, [98, 0, 0, 99, 98, 98, 100, 101, 0, 102, 103, 3, 98, 104, 98, 100]), (2, [105, 106, 0, 0, 107, 108, 106, 109, 105, 106, 106, 0, 107, 110, 111, 106]), (15, [0, 0, 112, 113, 5, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 0]), (4, [124, 125, 126, 127, 0, 6, 17, 128, 129, 130, 131, 132, 0, 0, 133, 134]), (6, [0, 7, 135, 136, 12, 137, 0, 138, 139, 140, 141, 142, 143, 144, 145, 0]), (8, [146, 0, 0, 147, 146, 146, 100, 148, 0, 149, 150, 8, 151, 9, 146, 152]), (2, [105, 153, 0, 0, 107, 108, 153, 154, 105, 153, 153, 0, 155, 156, 111, 153]), (14, [0, 157, 158, 159, 160, 160, 0, 161, 162, 163, 164, 165, 166, 10, 0, 167]), (3, [168, 168, 168, 0, 0, 0, 168, 168, 168, 168, 168, 168, 169, 170, 11, 168]), (5, [171, 172, 173, 174, 175, 0, 0, 176, 177, 178, 179, 180, 181, 182, 0, 183]), (8, [146, 0, 0, 147, 146, 146, 100, 148, 0, 149, 150, 13, 151, 14, 146, 100]), (2, [105, 153, 0, 0, 107, 108, 153, 154, 105, 153, 153, 0, 155, 156, 111, 153]), (14, [0, 157, 158, 159, 160, 160, 0, 161, 162, 163, 164, 165, 166, 15, 0, 167]), (3, [168, 168, 168, 0, 0, 0, 168, 168, 168, 168, 168, 168, 169, 170, 16, 168]), (5, [171, 172, 173, 174, 175, 0, 0, 176, 177, 178, 179, 180, 181, 182, 0, 183]), (6, [0, 18, 184, 136, 23, 137, 0, 185, 186, 187, 188, 189, 190, 191, 145, 0]), (8, [192, 0, 0, 193, 192, 192, 100, 151, 0, 194, 195, 19, 192, 20, 192, 196]), (2, [105, 106, 0, 0, 107, 108, 106, 109, 105, 106, 106, 0, 107, 110, 111, 106]), (14, [0, 197, 198, 199, 166, 166, 0, 200, 201, 202, 203, 204, 166, 21, 0, 205]), (3, [206, 206, 206, 0, 0, 0, 206, 206, 206, 206, 206, 206, 169, 207, 22, 206]), (5, [208, 209, 210, 211, 181, 0, 0, 212, 213, 214, 215, 216, 181, 217, 0, 218]), (8, [192, 0, 0, 193, 192, 192, 100, 151, 0, 194, 195, 24, 192, 25, 192, 100]), (2, [105, 106, 0, 0, 107, 108, 106, 109, 105, 106, 106, 0, 107, 110, 111, 106]), (14, [0, 197, 198, 199, 166, 166, 0, 200, 201, 202, 203, 204, 166, 26, 0, 205]), (3, [206, 206, 206, 0, 0, 0, 206, 206, 206, 206, 206, 206, 169, 207, 27, 206]), (5, [208, 209, 210, 211, 181, 0, 0, 212, 213, 214, 215, 216, 181, 217, 0, 218]), (11, [219, 219, 219, 0, 0, 220, 219, 219, 219, 219, 219, 0, 221, 29, 222, 219]), (10, [223, 224, 0, 0, 30, 225, 224, 226, 227, 224, 0, 228, 229, 230, 231, 224]), (2, [232, 232, 0, 0, 31, 233, 232, 232, 232, 232, 232, 0, 234, 46, 235, 232]), (4, [236, 237, 238, 127, 0, 32, 39, 239, 240, 241, 242, 132, 0, 0, 243, 244])]
private def br_1 : List (Nat × List Nat) := [(8, [146, 0, 0, 147, 146, 146, 245, 148, 0, 149, 246, 33, 151, 36, 146, 245]), (3, [34, 247, 248, 0, 0, 0, 247, 249, 250, 247, 247, 251, 252, 253, 35, 247]), (14, [0, 254, 255, 159, 256, 256, 0, 257, 258, 259, 260, 261, 262, 168, 0, 263]), (5, [264, 265, 266, 174, 175, 0, 0, 267, 268, 269, 270, 271, 181, 182, 0, 272]), (14, [0, 273, 274, 159, 160, 160, 0, 275, 276, 277, 278, 165, 166, 37, 0, 279]), (3, [168, 168, 168, 0, 0, 0, 168, 168, 168, 168, 168, 168, 169, 253, 38, 168]), (5, [280, 265, 281, 174, 175, 0, 0, 282, 283, 284, 270, 180, 181, 182, 0, 272]), (8, [192, 0, 0, 193, 192, 192, 245, 151, 0, 194, 285, 40, 192, 43, 192, 245]), (3, [41, 286, 287, 0, 0, 0, 286, 288, 289, 286, 286, 290, 291, 292, 42, 286]), (14, [0, 293, 294, 199, 262, 262, 0, 295, 296, 297, 298, 299, 262, 206, 0, 300]), (5, [301, 302, 303, 211, 181, 0, 0, 304, 305, 306, 307, 308, 181, 217, 0, 309]), (14, [0, 310, 311, 199, 166, 166, 0, 312, 313, 314, 315, 204, 166, 44, 0, 316]), (3, [206, 206, 206, 0, 0, 0, 206, 206, 206, 206, 206, 206, 169, 292, 45, 206]), (5, [317, 302, 318, 211, 181, 0, 0, 319, 320, 321, 307, 216, 181, 217, 0, 309]), (8, [192, 0, 0, 193, 192, 192, 245, 151, 0, 194, 285, 110, 192, 47, 192, 245]), (14, [0, 310, 198, 199, 166, 166, 0, 322, 313, 202, 315, 323, 166, 48, 0, 316]), (3, [206, 206, 206, 0, 0, 0, 206, 206, 206, 206, 206, 206, 169, 207, 49, 206]), (5, [208, 302, 210, 211, 181, 0, 0, 324, 213, 214, 307, 216, 181, 217, 0, 309]), (6, [0, 325, 51, 326, 52, 327, 0, 328, 329, 330, 331, 81, 332, 191, 333, 0]), (8, [334, 0, 0, 335, 334, 336, 337, 338, 0, 339, 340, 341, 334, 334, 342, 334]), (11, [343, 53, 343, 0, 0, 344, 343, 343, 343, 345, 346, 0, 347, 58, 348, 71]), (8, [98, 0, 0, 99, 98, 98, 337, 101, 0, 102, 103, 54, 98, 104, 98, 55]), (2, [349, 106, 0, 0, 350, 351, 106, 109, 349, 106, 106, 0, 350, 110, 352, 106]), (14, [0, 353, 354, 355, 356, 356, 0, 357, 56, 358, 359, 360, 356, 361, 0, 57]), (15, [0, 0, 362, 363, 364, 364, 115, 365, 366, 367, 368, 369, 364, 122, 364, 0]), (15, [0, 0, 362, 370, 371, 371, 115, 365, 366, 372, 373, 369, 371, 122, 371, 0]), (4, [124, 125, 126, 127, 0, 59, 65, 128, 129, 130, 131, 132, 0, 0, 133, 374]), (8, [146, 0, 0, 147, 146, 146, 337, 148, 0, 149, 150, 60, 151, 61, 146, 64]), (2, [349, 153, 0, 0, 350, 351, 153, 154, 349, 153, 153, 0, 155, 156, 352, 153]), (14, [0, 157, 158, 159, 160, 160, 0, 161, 162, 163, 164, 165, 166, 62, 0, 375]), (3, [168, 168, 168, 0, 0, 0, 168, 168, 168, 168, 168, 168, 169, 170, 63, 168]), (5, [171, 172, 173, 174, 175, 0, 0, 176, 177, 178, 179, 180, 181, 182, 0, 376])]
private def br_2 : List (Nat × List Nat) := [(14, [0, 157, 377, 159, 160, 160, 0, 161, 162, 163, 164, 378, 166, 379, 0, 375]), (8, [192, 0, 0, 193, 192, 192, 337, 151, 0, 194, 195, 66, 192, 67, 192, 70]), (2, [349, 106, 0, 0, 350, 351, 106, 109, 349, 106, 106, 0, 350, 110, 352, 106]), (14, [0, 197, 198, 199, 166, 166, 0, 200, 201, 202, 203, 204, 166, 68, 0, 380]), (3, [206, 206, 206, 0, 0, 0, 206, 206, 206, 206, 206, 206, 169, 207, 69, 206]), (5, [208, 209, 210, 211, 181, 0, 0, 212, 213, 214, 215, 216, 181, 217, 0, 381]), (14, [0, 197, 354, 199, 166, 166, 0, 200, 201, 202, 203, 360, 166, 382, 0, 380]), (8, [98, 0, 0, 99, 98, 98, 337, 101, 0, 102, 103, 72, 98, 104, 98, 73]), (2, [349, 106, 0, 0, 350, 351, 106, 109, 349, 106, 106, 0, 350, 110, 352, 106]), (14, [0, 383, 354, 355, 356, 356, 0, 384, 385, 358, 359, 360, 356, 361, 0, 74]), (5, [75, 386, 387, 388, 389, 0, 0, 390, 391, 392, 393, 394, 389, 395, 0, 78]), (10, [76, 396, 0, 0, 397, 77, 396, 398, 399, 396, 0, 400, 397, 401, 402, 396]), (15, [0, 0, 403, 404, 405, 405, 406, 407, 408, 409, 410, 411, 405, 412, 413, 0]), (3, [414, 415, 414, 0, 0, 0, 415, 416, 417, 415, 415, 414, 418, 419, 420, 415]), (10, [79, 224, 0, 0, 397, 80, 224, 226, 227, 224, 0, 421, 397, 230, 422, 224]), (15, [0, 0, 423, 404, 424, 424, 425, 426, 427, 428, 429, 430, 424, 431, 405, 0]), (3, [414, 432, 414, 0, 0, 0, 432, 433, 434, 432, 432, 414, 435, 207, 436, 432]), (2, [437, 438, 0, 0, 437, 351, 349, 437, 439, 438, 440, 0, 437, 437, 441, 437])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(14485, 50794), (14356, 51179), (8208, 53231), (14484, 51051), (14612, 50923), (14868, 50667), (15380, 50155), (14352, 51183), (12304, 53231), (30869, 34410), (12826, 35269), (12826, 51685), (13338, 35781), (12826, 36293), (8730, 55781), (12826, 51653), (20785, 36422), (20921, 36422), (12826, 33217), (20913, 36422), (21433, 35910), (21945, 35398), (29105, 36422), (12826, 33221), (22961, 34374), (12822, 51689), (12826, 49637), (22833, 34502), (22961, 42566), (12826, 49605), (21179, 43076), (14870, 49256)]
private def lf_1 : List (Nat × Nat) := [(12826, 49248), (21179, 32832), (21307, 43204), (21179, 43332), (21691, 43588), (21179, 44100), (21179, 43072), (8730, 53344), (21179, 41024), (12826, 49216), (2197, 50794), (538, 59877), (2068, 51179), (24, 61415), (666, 59749), (794, 59621), (536, 60903), (1048, 60391), (2064, 51183), (18581, 34410), (32784, 28655), (17083, 10308), (14870, 16488), (12826, 16480), (17211, 10436), (17083, 10564), (17595, 10820), (17083, 11332), (17083, 10304), (17083, 12352), (17083, 8256), (12826, 16448)]
private def lf_2 : List (Nat × Nat) := [(16689, 44614), (16825, 44614), (16817, 44614), (17337, 44102), (17849, 43590), (20913, 44614), (49585, 11846), (18865, 34374), (18737, 34502), (18865, 46662), (18865, 42566), (16954, 43461), (16444, 41409), (16440, 44999), (16432, 44999), (17082, 43333), (17210, 43205), (16952, 44487), (17464, 43975), (18480, 41409), (20528, 44999), (49200, 12231), (24624, 36815), (24624, 40911), (18613, 42570), (2229, 58954), (570, 43461), (60, 41409), (56, 44999), (48, 61391), (698, 43333), (8496, 52943)]
private def lf_3 : List (Nat × Nat) := [(568, 44487), (1080, 43975), (2096, 59343), (4144, 61391), (8240, 53199), (32816, 28623), (21179, 10308), (21307, 10436), (21179, 10564), (21691, 10820), (21179, 11332), (21179, 10304), (8730, 20576), (21179, 8256), (20785, 44614), (20921, 44614), (21433, 44102), (21945, 43590), (53681, 11846), (21050, 43461), (20540, 41409), (20536, 44999), (21178, 43333), (21306, 43205), (21048, 44487), (21560, 43975), (22576, 41409), (53296, 12231), (28720, 36815), (22709, 42570), (6325, 58954), (4666, 43461)]
private def lf_4 : List (Nat × Nat) := [(4156, 41409), (4152, 44999), (4794, 43333), (12592, 52943), (4664, 44487), (5176, 43975), (6192, 59343), (12336, 53199), (36912, 28623), (12312, 36807), (12312, 53223), (8216, 57319), (12312, 53191), (12312, 34755), (20669, 34370), (12312, 51171), (20797, 34498), (20669, 34626), (20669, 44610), (8216, 55267), (20669, 42562), (12312, 51139), (12312, 34759), (12312, 51175), (8216, 55271), (12312, 51143), (149, 50794), (1042, 59885), (20, 51179), (148, 51051), (276, 50923), (532, 50667)]
private def lf_5 : List (Nat × Nat) := [(1040, 60399), (16533, 34410), (33810, 27117), (12312, 33217), (17841, 43590), (16565, 34378), (18865, 34382), (16693, 34506), (16565, 44874), (16565, 44618), (16565, 46666), (16565, 42570), (17458, 43469), (16436, 45003), (16432, 45007), (16564, 44875), (16692, 34507), (16948, 44491), (17456, 43983), (18480, 34767), (20528, 45007), (50226, 10701), (181, 50762), (1074, 59853), (52, 61387), (180, 61259), (308, 50891), (564, 60875), (1072, 60367), (2096, 51151), (33842, 27085), (17458, 43461)]
private def lf_6 : List (Nat × Nat) := [(16436, 41409), (16564, 41281), (17714, 43205), (16948, 41409), (17456, 43975), (50226, 10693), (181, 58954), (52, 59339), (180, 59211), (308, 59083), (564, 58827), (21937, 43590), (20661, 34378), (22961, 34382), (20789, 34506), (20661, 44874), (20661, 44618), (24757, 38474), (20661, 42570), (21554, 43469), (20532, 45003), (20660, 44875), (20788, 34507), (21044, 44491), (21552, 43983), (22576, 34767), (54322, 10701), (4277, 50762), (5170, 59853), (4148, 61387), (4276, 61259), (4404, 50891)]
private def lf_7 : List (Nat × Nat) := [(4660, 60875), (5168, 60367), (6192, 51151), (37938, 27085), (21554, 43461), (20532, 41409), (20660, 41281), (21810, 43205), (21044, 41409), (21552, 43975), (54322, 10693), (4277, 58954), (4148, 59339), (4276, 59211), (4404, 59083), (4660, 58827), (21682, 43333), (22576, 42951), (5298, 59725), (47253, 18026), (47767, 16488), (45723, 16480), (47381, 18154), (47253, 18282), (48279, 17000), (47767, 17512), (25275, 4160), (45723, 16448), (45329, 18540), (47638, 16873), (45594, 16865), (45594, 449)]
private def lf_8 : List (Nat × Nat) := [(45457, 18540), (48150, 17385), (47638, 17897), (47505, 16492), (61841, 2156), (45594, 2501), (45594, 18917), (46106, 3013), (45594, 3525), (41498, 23013), (45594, 18885), (45594, 453), (45590, 18921), (45594, 16869), (45594, 16837), (21050, 33217), (20540, 33217), (20536, 36807), (20528, 36807), (21178, 33089), (21048, 36295), (21560, 35783), (22576, 33217), (28720, 36807), (47124, 18411), (53560, 3783), (53552, 3783), (47252, 18283), (21179, 33088), (54072, 3271), (54584, 2759), (47120, 18415)]
private def lf_9 : List (Nat × Nat) := [(53304, 4039), (53296, 4039), (53816, 3527), (54328, 3015), (33306, 27109), (49722, 10693), (33338, 10693), (16444, 33217), (18480, 33217), (24624, 33217), (53818, 10693), (37434, 10693), (28720, 33217), (21050, 35269), (21178, 35141), (21306, 35013), (4666, 35269), (4156, 33217), (4152, 36807), (4144, 36807), (4794, 35141), (4922, 35013), (4664, 36295), (5176, 35783), (6192, 33217), (12336, 36807), (4285, 34370), (46098, 18925), (4413, 34498), (4285, 34626), (4285, 36418), (4285, 42562)]
private def lf_10 : List (Nat × Nat) := [(4285, 50754), (5299, 34884), (53304, 1987), (53296, 1987), (5299, 32832), (5427, 35012), (5299, 35140), (5299, 35396), (4795, 35908), (5299, 34880), (5299, 41024), (5299, 49216), (54322, 2509), (6325, 34378), (6453, 34506), (6325, 34634), (10421, 38474), (6325, 42570), (6325, 50762), (20669, 36418), (62994, 2541), (21683, 34884), (36912, 1987), (21683, 32832), (21811, 35012), (21683, 35140), (21683, 35396), (21179, 35908), (21683, 34880), (21683, 41024), (22709, 34378), (22837, 34506)]
private def lf_11 : List (Nat × Nat) := [(22709, 34634), (26805, 38474), (37938, 18893), (45205, 18536), (45719, 18536), (45975, 18536), (46743, 18536), (62103, 2152)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 82 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 82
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

private def g_s1 : Graph := extend g_0 13 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 11 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 13

private def g_s3 : Graph := extend g_s2 15 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s3 4 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 17 (extend g_s3 4 6) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2197) (b := 50794) sub' (by decide)
  · exact good_sound (a := 538) (b := 59877) sub' (by decide)
  · exact good_sound (a := 2068) (b := 51179) sub' (by decide)
  · exact good_sound (a := 24) (b := 61415) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 6 _ sub' cert_1
  · exact sound deg 6 17 _ sub' cert_2
  · exact good_sound (a := 666) (b := 59749) sub' (by decide)
  · exact good_sound (a := 794) (b := 59621) sub' (by decide)
  · exact good_sound (a := 536) (b := 60903) sub' (by decide)
  · exact good_sound (a := 1048) (b := 60391) sub' (by decide)
  · exact good_sound (a := 2064) (b := 51183) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18581) (b := 34410) sub' (by decide)
  · exact good_sound (a := 32784) (b := 28655) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 21179) (b := 43076) sub' (by decide)
  · exact good_sound (a := 14870) (b := 49256) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 12826) (b := 49248) sub' (by decide)
  · exact good_sound (a := 21179) (b := 32832) sub' (by decide)
  · exact good_sound (a := 21307) (b := 43204) sub' (by decide)
  · exact good_sound (a := 21179) (b := 43332) sub' (by decide)
  · exact good_sound (a := 21691) (b := 43588) sub' (by decide)
  · exact good_sound (a := 21179) (b := 44100) sub' (by decide)
  · exact good_sound (a := 21179) (b := 43072) sub' (by decide)
  · exact good_sound (a := 8730) (b := 53344) sub' (by decide)
  · exact good_sound (a := 21179) (b := 41024) sub' (by decide)
  · exact good_sound (a := 12826) (b := 49216) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12826) (b := 35269) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 12826) (b := 35269) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12826) (b := 51685) sub' (by decide)
  · exact good_sound (a := 12826) (b := 35269) sub' (by decide)
  · exact good_sound (a := 12826) (b := 35269) sub' (by decide)
  · exact good_sound (a := 12826) (b := 35269) sub' (by decide)
  · exact good_sound (a := 13338) (b := 35781) sub' (by decide)
  · exact good_sound (a := 12826) (b := 36293) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8730) (b := 55781) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 12826) (b := 51653) sub' (by decide)
  · exact good_sound (a := 12826) (b := 35269) sub' (by decide)

private def g_s4 : Graph := extend g_0 13 3

private def g_s5 : Graph := extend g_s4 11 13

private def g_s6 : Graph := extend g_s5 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 31 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 46 (extend g_s6 2 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12312) (b := 34759) sub' (by decide)
  · exact good_sound (a := 12312) (b := 34759) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 31 _ sub' cert_3
  · exact good_sound (a := 12312) (b := 51175) sub' (by decide)
  · exact good_sound (a := 12312) (b := 34759) sub' (by decide)
  · exact good_sound (a := 12312) (b := 34759) sub' (by decide)
  · exact good_sound (a := 12312) (b := 34759) sub' (by decide)
  · exact good_sound (a := 12312) (b := 34759) sub' (by decide)
  · exact good_sound (a := 12312) (b := 34759) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8216) (b := 55271) sub' (by decide)
  · exact sound deg 5 46 _ sub' cert_4
  · exact good_sound (a := 12312) (b := 51143) sub' (by decide)
  · exact good_sound (a := 12312) (b := 34759) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12312) (b := 34755) sub' (by decide)
  · exact good_sound (a := 20669) (b := 34370) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 12312) (b := 51171) sub' (by decide)
  · exact good_sound (a := 20669) (b := 34370) sub' (by decide)
  · exact good_sound (a := 20797) (b := 34498) sub' (by decide)
  · exact good_sound (a := 20669) (b := 34626) sub' (by decide)
  · exact good_sound (a := 20669) (b := 34370) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 20669) (b := 44610) sub' (by decide)
  · exact good_sound (a := 8216) (b := 55267) sub' (by decide)
  · exact good_sound (a := 20669) (b := 42562) sub' (by decide)
  · exact good_sound (a := 12312) (b := 51139) sub' (by decide)
  · exact good_sound (a := 20669) (b := 34370) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12312) (b := 53223) sub' (by decide)
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8216) (b := 57319) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 12312) (b := 53191) sub' (by decide)
  · exact good_sound (a := 12312) (b := 36807) sub' (by decide)

private def g_s7 : Graph := extend g_0 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 51 (extend g_s7 6 2) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 6 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 53 (extend g_s8 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 58 (extend g_s8 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 71 (extend g_s8 11 15) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 45594) (b := 2501) sub' (by decide)
  · exact sound deg 4 53 _ sub' cert_6
  · exact good_sound (a := 45594) (b := 2501) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 45594) (b := 18917) sub' (by decide)
  · exact good_sound (a := 45594) (b := 2501) sub' (by decide)
  · exact good_sound (a := 45594) (b := 2501) sub' (by decide)
  · exact good_sound (a := 45594) (b := 2501) sub' (by decide)
  · exact good_sound (a := 46106) (b := 3013) sub' (by decide)
  · exact good_sound (a := 45594) (b := 3525) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 41498) (b := 23013) sub' (by decide)
  · exact sound deg 6 58 _ sub' cert_7
  · exact good_sound (a := 45594) (b := 18885) sub' (by decide)
  · exact sound deg 6 71 _ sub' cert_8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 81 (extend g_s7 6 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 47253) (b := 18026) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_5
  · exact good_sound (a := 47767) (b := 16488) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 45723) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 47381) (b := 18154) sub' (by decide)
  · exact good_sound (a := 47253) (b := 18282) sub' (by decide)
  · exact good_sound (a := 48279) (b := 17000) sub' (by decide)
  · exact good_sound (a := 47767) (b := 17512) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_9
  · exact good_sound (a := 25275) (b := 4160) sub' (by decide)
  · exact good_sound (a := 21179) (b := 8256) sub' (by decide)
  · exact good_sound (a := 45723) (b := 16448) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14485) (b := 50794) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 14356) (b := 51179) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 8208) (b := 53231) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 14484) (b := 51051) sub' (by decide)
  · exact good_sound (a := 14612) (b := 50923) sub' (by decide)
  · exact good_sound (a := 14868) (b := 50667) sub' (by decide)
  · exact good_sound (a := 15380) (b := 50155) sub' (by decide)
  · exact good_sound (a := 14352) (b := 51183) sub' (by decide)
  · exact good_sound (a := 12304) (b := 53231) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30869) (b := 34410) sub' (by decide)
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29720

theorem PEqualNP.Outside.L_lib_29720 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 5], [12, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29720.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

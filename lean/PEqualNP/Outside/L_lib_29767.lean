import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29767

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 12 ∧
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
  a.testBit 3 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 98, 5, 99, 100, 101, 102, 103, 63, 99, 96, 99]), (13, [0, 104, 105, 106, 106, 106, 0, 107, 108, 109, 110, 111, 2, 0, 112]), (4, [113, 114, 115, 116, 0, 0, 117, 118, 119, 120, 121, 122, 0, 3, 123]), (5, [4, 124, 125, 126, 126, 0, 0, 127, 128, 129, 130, 131, 132, 0, 133]), (14, [0, 0, 134, 135, 135, 136, 137, 138, 139, 140, 141, 142, 137, 143, 0]), (11, [144, 145, 146, 147, 0, 0, 148, 149, 150, 151, 152, 0, 6, 153, 154]), (4, [155, 7, 115, 116, 0, 0, 10, 156, 157, 158, 121, 122, 0, 159, 48]), (10, [160, 8, 160, 0, 0, 160, 160, 160, 160, 160, 0, 161, 160, 160, 160]), (9, [162, 0, 0, 163, 163, 162, 162, 162, 162, 0, 9, 164, 162, 162, 162]), (2, [165, 166, 0, 0, 167, 165, 165, 165, 165, 165, 0, 168, 165, 165, 165]), (3, [169, 170, 171, 0, 0, 11, 172, 173, 174, 175, 176, 0, 30, 177, 178]), (14, [0, 0, 179, 180, 180, 12, 181, 182, 183, 184, 185, 186, 181, 29, 0]), (12, [187, 188, 189, 13, 190, 0, 0, 191, 192, 193, 194, 195, 0, 196, 28]), (6, [0, 14, 197, 198, 198, 20, 0, 199, 200, 201, 202, 203, 204, 27, 0]), (10, [205, 15, 205, 0, 0, 205, 17, 205, 205, 205, 0, 206, 205, 205, 207]), (13, [0, 208, 16, 209, 209, 209, 0, 210, 211, 212, 213, 214, 215, 0, 216]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 218, 219, 217, 163, 217]), (9, [163, 0, 0, 163, 163, 163, 18, 163, 220, 0, 19, 221, 222, 163, 223]), (13, [0, 224, 217, 209, 209, 209, 0, 225, 226, 227, 228, 214, 215, 0, 216]), (2, [229, 166, 0, 0, 230, 229, 166, 231, 232, 229, 0, 233, 166, 229, 166]), (10, [234, 21, 234, 0, 0, 234, 23, 234, 234, 234, 0, 235, 234, 234, 26]), (13, [0, 208, 22, 209, 209, 209, 0, 210, 211, 212, 213, 214, 117, 0, 216]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 218, 219, 217, 163, 217]), (13, [0, 224, 24, 209, 209, 209, 0, 225, 226, 227, 25, 214, 117, 0, 216]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 236, 219, 217, 163, 217]), (2, [237, 237, 0, 0, 238, 239, 237, 237, 237, 237, 0, 240, 237, 239, 237]), (13, [0, 224, 241, 209, 209, 209, 0, 225, 226, 227, 242, 214, 117, 0, 243]), (5, [244, 245, 246, 247, 248, 0, 0, 249, 250, 251, 252, 253, 254, 0, 255]), (6, [0, 256, 257, 258, 258, 259, 0, 260, 261, 262, 263, 203, 204, 264, 0]), (5, [143, 265, 266, 247, 267, 0, 0, 268, 269, 270, 271, 272, 273, 0, 274]), (6, [0, 31, 197, 198, 198, 37, 0, 199, 200, 201, 202, 203, 204, 47, 0]), (10, [205, 32, 205, 0, 0, 205, 34, 205, 205, 205, 0, 206, 205, 205, 207])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 208, 33, 209, 209, 209, 0, 210, 211, 212, 213, 214, 215, 0, 275]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 276, 219, 217, 163, 217]), (9, [163, 0, 0, 163, 163, 163, 35, 163, 220, 0, 36, 221, 222, 163, 223]), (13, [0, 224, 217, 209, 209, 209, 0, 225, 226, 227, 228, 214, 215, 0, 277]), (2, [229, 166, 0, 0, 167, 229, 166, 231, 232, 229, 0, 233, 166, 229, 166]), (12, [278, 279, 280, 38, 281, 0, 0, 282, 283, 284, 285, 286, 0, 287, 288]), (14, [0, 0, 179, 180, 180, 39, 181, 182, 183, 184, 185, 186, 181, 46, 0]), (10, [234, 40, 234, 0, 0, 234, 42, 234, 234, 234, 0, 235, 234, 234, 45]), (13, [0, 208, 41, 209, 209, 209, 0, 210, 211, 212, 213, 214, 117, 0, 216]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 276, 219, 217, 163, 217]), (13, [0, 224, 43, 209, 209, 209, 0, 225, 226, 227, 44, 214, 117, 0, 216]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 236, 219, 217, 163, 217]), (2, [237, 237, 0, 0, 289, 239, 237, 237, 237, 237, 0, 240, 237, 239, 237]), (13, [0, 224, 241, 209, 209, 209, 0, 225, 226, 227, 242, 214, 117, 0, 243]), (5, [143, 265, 266, 267, 267, 0, 0, 268, 269, 270, 271, 272, 273, 0, 274]), (5, [244, 245, 246, 248, 248, 0, 0, 249, 250, 251, 252, 253, 254, 0, 290]), (6, [0, 291, 292, 49, 293, 294, 0, 295, 296, 297, 298, 203, 204, 294, 0]), (12, [288, 288, 288, 50, 288, 0, 0, 288, 288, 288, 288, 286, 0, 299, 288]), (3, [169, 170, 171, 0, 0, 51, 300, 173, 174, 175, 176, 0, 57, 177, 178]), (10, [301, 52, 301, 0, 0, 301, 301, 301, 301, 301, 0, 302, 301, 301, 54]), (13, [0, 303, 53, 209, 209, 209, 0, 304, 305, 306, 307, 214, 123, 0, 308]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 218, 219, 217, 163, 217]), (9, [163, 0, 0, 163, 163, 163, 309, 163, 220, 0, 55, 221, 309, 163, 56]), (2, [310, 166, 0, 0, 230, 310, 166, 231, 232, 310, 0, 233, 166, 310, 166]), (13, [0, 224, 217, 209, 209, 209, 0, 225, 226, 227, 228, 214, 123, 0, 308]), (10, [301, 58, 301, 0, 0, 301, 301, 301, 301, 301, 0, 302, 301, 301, 60]), (13, [0, 303, 59, 209, 209, 209, 0, 304, 305, 306, 307, 214, 123, 0, 112]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 276, 219, 217, 163, 217]), (9, [163, 0, 0, 163, 163, 163, 309, 163, 220, 0, 61, 221, 309, 163, 62]), (2, [310, 166, 0, 0, 167, 310, 166, 231, 232, 310, 0, 233, 166, 310, 166]), (13, [0, 224, 217, 209, 209, 209, 0, 225, 226, 227, 228, 214, 123, 0, 112]), (3, [311, 170, 312, 0, 0, 313, 172, 173, 174, 175, 314, 0, 64, 315, 178])]
private def br_2 : List (Nat × List Nat) := [(4, [316, 65, 317, 318, 0, 0, 68, 319, 320, 321, 322, 76, 0, 323, 89]), (10, [160, 66, 160, 0, 0, 160, 160, 160, 160, 160, 0, 161, 160, 160, 160]), (9, [162, 0, 0, 163, 163, 162, 162, 162, 162, 0, 67, 164, 162, 162, 162]), (2, [165, 166, 0, 0, 167, 165, 165, 165, 165, 165, 0, 168, 165, 165, 165]), (10, [234, 69, 234, 0, 0, 234, 71, 234, 234, 234, 0, 235, 234, 234, 74]), (13, [0, 324, 70, 209, 209, 209, 0, 325, 326, 327, 328, 214, 117, 0, 329]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 276, 221, 217, 163, 217]), (13, [0, 224, 72, 209, 209, 209, 0, 225, 226, 227, 73, 214, 117, 0, 277]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 236, 221, 217, 163, 217]), (2, [237, 237, 0, 0, 289, 239, 237, 237, 237, 237, 0, 330, 237, 239, 237]), (13, [0, 224, 75, 209, 209, 209, 0, 225, 226, 227, 331, 214, 117, 0, 329]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 236, 221, 217, 163, 217]), (10, [332, 332, 332, 0, 0, 332, 332, 332, 332, 332, 0, 77, 332, 332, 332]), (2, [333, 333, 0, 0, 78, 333, 333, 333, 333, 333, 0, 82, 333, 333, 333]), (9, [334, 0, 0, 335, 79, 334, 334, 334, 334, 0, 167, 335, 334, 334, 334]), (13, [0, 104, 336, 337, 80, 338, 0, 339, 340, 341, 289, 337, 338, 0, 112]), (11, [342, 342, 342, 147, 0, 0, 342, 342, 342, 342, 342, 0, 342, 81, 342]), (5, [343, 344, 345, 346, 346, 0, 0, 347, 348, 349, 350, 351, 352, 0, 353]), (9, [334, 0, 0, 335, 83, 334, 334, 334, 334, 0, 86, 335, 334, 334, 334]), (13, [0, 104, 336, 337, 84, 338, 0, 339, 340, 341, 354, 337, 338, 0, 112]), (11, [342, 342, 342, 147, 0, 0, 342, 342, 342, 342, 342, 0, 342, 85, 342]), (5, [343, 344, 345, 346, 346, 0, 0, 347, 348, 349, 355, 351, 352, 0, 353]), (11, [87, 356, 233, 147, 0, 0, 356, 357, 358, 359, 360, 0, 356, 88, 356]), (13, [0, 361, 362, 342, 342, 338, 0, 363, 364, 365, 240, 337, 338, 0, 366]), (5, [367, 344, 368, 346, 346, 0, 0, 347, 348, 369, 355, 351, 352, 0, 353]), (6, [0, 370, 292, 90, 293, 294, 0, 371, 372, 373, 298, 374, 204, 294, 0]), (10, [301, 91, 301, 0, 0, 301, 301, 301, 301, 301, 0, 302, 301, 301, 93]), (13, [0, 375, 92, 209, 209, 209, 0, 376, 377, 378, 379, 214, 123, 0, 112]), (9, [217, 0, 0, 163, 163, 163, 217, 217, 217, 0, 276, 221, 217, 163, 217]), (9, [163, 0, 0, 163, 163, 163, 309, 163, 220, 0, 94, 221, 309, 163, 95]), (2, [310, 166, 0, 0, 167, 310, 166, 231, 232, 310, 0, 380, 166, 310, 166]), (13, [0, 224, 217, 209, 209, 209, 0, 225, 226, 227, 228, 214, 123, 0, 112])]
private def br_3 : List (Nat × List Nat) := [(5, [381, 382, 383, 384, 384, 0, 0, 385, 386, 387, 388, 389, 97, 0, 390]), (4, [391, 392, 115, 116, 0, 0, 273, 393, 394, 395, 121, 122, 0, 132, 396])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(10669, 20562), (8637, 20546), (8509, 21186), (8893, 20802), (8637, 21058), (10669, 21586), (10282, 22485), (8252, 21443), (8248, 21443), (8892, 20803), (8508, 21187), (8764, 20931), (9272, 21443), (10296, 21443), (26666, 6101), (155, 12320), (26, 12320), (28, 29667), (24, 29667), (219, 12320), (154, 12320), (282, 12320), (538, 12320), (1048, 29667), (2072, 29667), (16410, 12320), (2090, 30677), (60, 21443), (56, 21443), (700, 20803), (316, 21187), (572, 20931)]
private def lf_1 : List (Nat × Nat) := [(1080, 21443), (2104, 21443), (8347, 4128), (18474, 14293), (24668, 5027), (24664, 5027), (8347, 20576), (187, 20544), (25308, 4387), (24924, 4771), (25180, 4515), (25688, 5027), (8347, 22624), (187, 28736), (2445, 28770), (2058, 30709), (2060, 29667), (2056, 30711), (18506, 14261), (2186, 30581), (2314, 30453), (2570, 30197), (3080, 29667), (10637, 20578), (18442, 14325), (413, 28770), (412, 28770), (284, 29411), (540, 29155), (8605, 20578), (26, 30693), (26, 32741)]
private def lf_2 : List (Nat × Nat) := [(26, 29665), (8889, 21574), (26, 31713), (26, 29669), (10169, 20550), (12201, 20566), (26, 31717), (397, 28770), (10, 30709), (12, 29667), (16458, 14261), (138, 30581), (266, 30453), (522, 30197), (1032, 29667), (8589, 20578), (16394, 14325), (16476, 13219), (16472, 13219), (8379, 20544), (17116, 12579), (16732, 12963), (16988, 12707), (17496, 13219), (8379, 22592), (16488, 6039), (16488, 5142), (16488, 5140), (16488, 4112), (16488, 6038), (16488, 5910), (16488, 5654)]
private def lf_3 : List (Nat × Nat) := [(16488, 5136), (16504, 6144), (16488, 14231), (92, 13219), (88, 13219), (732, 12579), (348, 12963), (604, 12707), (1112, 13219), (8379, 6208), (8379, 4160), (90, 14245), (90, 16293), (90, 30629), (477, 12322), (8248, 22471), (349, 12962), (733, 12578), (477, 12834), (477, 13346), (10296, 22471), (90, 12320), (24632, 6087), (8252, 21441), (8236, 22481), (8252, 23489), (9145, 21574), (11193, 21574), (90, 13217), (25529, 5190), (8250, 22469), (8378, 22341)]
private def lf_4 : List (Nat × Nat) := [(8506, 22213), (8762, 21957), (9272, 21441), (90, 13221), (10153, 20566), (10041, 20678), (9913, 20806), (10169, 22598), (16474, 14245), (16474, 16293), (8252, 22465), (9272, 21447), (9256, 21463), (16474, 13221), (9272, 23495), (219, 29732), (219, 29728), (219, 28704), (187, 12352), (58, 12352), (60, 12352), (40, 30679), (56, 12352), (186, 12352), (314, 12352), (570, 12352), (1080, 12352), (2104, 12352), (8280, 4128), (16440, 12352), (106, 22421), (92, 29603)]
private def lf_5 : List (Nat × Nat) := [(88, 29603), (104, 22423), (732, 28963), (348, 29347), (604, 29091), (1112, 29603), (8296, 22423), (58, 28736), (60, 28736), (56, 28736), (186, 28736), (314, 28736), (570, 28736), (1080, 28736), (2104, 28736), (219, 4128), (477, 20514), (477, 28706), (10284, 22481), (24634, 6085), (2152, 6039), (2152, 5142), (2152, 5140), (2152, 4112), (2152, 6038), (2152, 5910), (2152, 5654), (2152, 5136), (120, 6144), (2152, 14231), (2152, 22423), (11304, 21463)]
private def lf_6 : List (Nat × Nat) := [(16442, 12352), (16797, 12386), (10411, 5204), (10411, 4176), (16410, 12384), (16669, 13026), (17053, 12642), (16797, 12898), (10411, 5200), (2152, 30615), (72, 30647), (16410, 14309), (16410, 16357), (16797, 12322), (16669, 12962), (17053, 12578), (16797, 12834), (16797, 13346), (24618, 6101), (16410, 13281), (16410, 13285), (397, 30834), (12, 31731), (8621, 22610), (1032, 31731), (8589, 22642), (413, 30818), (28, 31715), (24, 31715), (412, 30818), (284, 31459), (540, 31203)]
private def lf_7 : List (Nat × Nat) := [(1048, 31715), (8605, 22626), (477, 14370), (349, 15010), (733, 14626), (477, 14882), (477, 15394), (477, 30754), (16474, 15269), (477, 31778), (2072, 30695), (2072, 29671), (2072, 29665), (10921, 21590), (10284, 21457), (10280, 22487), (2072, 12320), (10410, 22357), (10538, 22229), (10794, 21973), (8248, 24519), (697, 31814), (58, 32709), (60, 31683), (56, 32711), (186, 32581), (314, 32453), (568, 32199), (1080, 31683), (2088, 22487), (2072, 4128), (16442, 16325)]
private def lf_8 : List (Nat × Nat) := [(11304, 21457), (1080, 31687), (8637, 22594), (8509, 24258), (8893, 22850), (8637, 24130), (8637, 23618), (8250, 24517), (8252, 24515), (8378, 24389), (8506, 24261), (8762, 24005), (24634, 8133), (445, 30786), (60, 32707), (570, 32197), (16797, 14434), (16669, 15074), (17053, 14690), (16797, 14946), (16410, 14432), (16797, 14370), (16669, 15010), (17053, 14626), (16797, 14882), (16797, 15394), (16410, 15333), (445, 28738), (2090, 22485), (60, 29635), (56, 29635), (444, 28738)]
private def lf_9 : List (Nat × Nat) := [(316, 29379), (572, 29123), (1080, 29635), (2104, 29635), (18474, 6101), (155, 4128), (26, 4128), (154, 4128), (282, 4128), (538, 4128), (16410, 4128)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 98 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 98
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 1 (extend g_0 1 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 5

private def g_s2 : Graph := extend g_s1 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 7 (extend g_s2 4 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 6

private def g_s4 : Graph := extend g_s3 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 12 (extend g_s4 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 29 (extend g_s4 14 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16476) (b := 13219) sub' (by decide)
  · exact good_sound (a := 16472) (b := 13219) sub' (by decide)
  · exact good_sound (a := 16472) (b := 13219) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_2
  · exact good_sound (a := 8379) (b := 20544) sub' (by decide)
  · exact good_sound (a := 17116) (b := 12579) sub' (by decide)
  · exact good_sound (a := 16732) (b := 12963) sub' (by decide)
  · exact good_sound (a := 16988) (b := 12707) sub' (by decide)
  · exact good_sound (a := 17496) (b := 13219) sub' (by decide)
  · exact good_sound (a := 8379) (b := 22592) sub' (by decide)
  · exact good_sound (a := 8379) (b := 20544) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_3
  · exact absurd rfl hne

private def g_s5 : Graph := extend g_s3 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 31 (extend g_s5 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 37 (extend g_s5 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 47 (extend g_s5 6 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 4 31 _ sub' cert_4
  · exact good_sound (a := 92) (b := 13219) sub' (by decide)
  · exact good_sound (a := 88) (b := 13219) sub' (by decide)
  · exact good_sound (a := 88) (b := 13219) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_5
  · exact absurd rfl hne
  · exact good_sound (a := 732) (b := 12579) sub' (by decide)
  · exact good_sound (a := 348) (b := 12963) sub' (by decide)
  · exact good_sound (a := 604) (b := 12707) sub' (by decide)
  · exact good_sound (a := 1112) (b := 13219) sub' (by decide)
  · exact good_sound (a := 8379) (b := 6208) sub' (by decide)
  · exact good_sound (a := 8379) (b := 4160) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_6
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397) (b := 28770) sub' (by decide)
  · exact good_sound (a := 10) (b := 30709) sub' (by decide)
  · exact good_sound (a := 12) (b := 29667) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 16458) (b := 14261) sub' (by decide)
  · exact good_sound (a := 138) (b := 30581) sub' (by decide)
  · exact good_sound (a := 266) (b := 30453) sub' (by decide)
  · exact good_sound (a := 522) (b := 30197) sub' (by decide)
  · exact good_sound (a := 1032) (b := 29667) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 8589) (b := 20578) sub' (by decide)
  · exact good_sound (a := 16394) (b := 14325) sub' (by decide)

private def g_s6 : Graph := extend g_s2 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 49 (extend g_s6 6 3) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16797) (b := 12386) sub' (by decide)
  · exact good_sound (a := 10411) (b := 5204) sub' (by decide)
  · exact sound deg 6 49 _ sub' cert_7
  · exact good_sound (a := 10411) (b := 4176) sub' (by decide)
  · exact good_sound (a := 16410) (b := 12384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16669) (b := 13026) sub' (by decide)
  · exact good_sound (a := 17053) (b := 12642) sub' (by decide)
  · exact good_sound (a := 16797) (b := 12898) sub' (by decide)
  · exact good_sound (a := 10411) (b := 5200) sub' (by decide)
  · exact good_sound (a := 8379) (b := 6208) sub' (by decide)
  · exact good_sound (a := 8379) (b := 4160) sub' (by decide)
  · exact good_sound (a := 16410) (b := 12384) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 413) (b := 28770) sub' (by decide)
  · exact sound deg 4 7 _ sub' cert_1
  · exact good_sound (a := 28) (b := 29667) sub' (by decide)
  · exact good_sound (a := 24) (b := 29667) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 412) (b := 28770) sub' (by decide)
  · exact good_sound (a := 284) (b := 29411) sub' (by decide)
  · exact good_sound (a := 540) (b := 29155) sub' (by decide)
  · exact good_sound (a := 1048) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2072) (b := 29667) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8605) (b := 20578) sub' (by decide)
  · exact node_6 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2445) (b := 28770) sub' (by decide)
  · exact good_sound (a := 2058) (b := 30709) sub' (by decide)
  · exact good_sound (a := 2060) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2056) (b := 30711) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18506) (b := 14261) sub' (by decide)
  · exact good_sound (a := 2186) (b := 30581) sub' (by decide)
  · exact good_sound (a := 2314) (b := 30453) sub' (by decide)
  · exact good_sound (a := 2570) (b := 30197) sub' (by decide)
  · exact good_sound (a := 3080) (b := 29667) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 10637) (b := 20578) sub' (by decide)
  · exact good_sound (a := 18442) (b := 14325) sub' (by decide)

private def g_s7 : Graph := extend g_0 1 11

private def g_s8 : Graph := extend g_s7 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 65 (extend g_s8 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 68 (extend g_s8 4 6) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 4 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 77 (extend g_s9 10 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 77 _ sub' cert_10
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 89 (extend g_s8 4 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 413) (b := 30818) sub' (by decide)
  · exact sound deg 4 65 _ sub' cert_8
  · exact good_sound (a := 28) (b := 31715) sub' (by decide)
  · exact good_sound (a := 24) (b := 31715) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 68 _ sub' cert_9
  · exact good_sound (a := 412) (b := 30818) sub' (by decide)
  · exact good_sound (a := 284) (b := 31459) sub' (by decide)
  · exact good_sound (a := 540) (b := 31203) sub' (by decide)
  · exact good_sound (a := 1048) (b := 31715) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 8605) (b := 22626) sub' (by decide)
  · exact sound deg 5 89 _ sub' cert_11

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 397) (b := 30834) sub' (by decide)
  · exact good_sound (a := 10) (b := 30709) sub' (by decide)
  · exact good_sound (a := 12) (b := 31731) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8621) (b := 22610) sub' (by decide)
  · exact good_sound (a := 16458) (b := 14261) sub' (by decide)
  · exact good_sound (a := 138) (b := 30581) sub' (by decide)
  · exact good_sound (a := 266) (b := 30453) sub' (by decide)
  · exact good_sound (a := 522) (b := 30197) sub' (by decide)
  · exact good_sound (a := 1032) (b := 31731) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 8589) (b := 22642) sub' (by decide)
  · exact good_sound (a := 16394) (b := 14325) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 96 (extend g_0 1 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10669) (b := 20562) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 8637) (b := 20546) sub' (by decide)
  · exact good_sound (a := 8509) (b := 21186) sub' (by decide)
  · exact good_sound (a := 8893) (b := 20802) sub' (by decide)
  · exact good_sound (a := 8637) (b := 21058) sub' (by decide)
  · exact good_sound (a := 10669) (b := 21586) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 8637) (b := 20546) sub' (by decide)
  · exact sound deg 3 96 _ sub' cert_12
  · exact good_sound (a := 8637) (b := 20546) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29767

theorem PEqualNP.Outside.L_lib_29767 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29767.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib

namespace PEqualNP.Outside.L_lib_29346

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 17], [7, 8], [8, 9], [9, 18], [19, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7], [9, 10], [0, 10, 20], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 16 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 10 && b.testBit 16 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(5, [249, 249, 249, 249, 249, 0, 0, 373, 374, 252, 249, 249, 440, 249, 441, 442, 443, 0, 377, 270, 271, 444]), (6, [417, 417, 417, 417, 417, 418, 0, 0, 0, 419, 417, 417, 420, 417, 421, 422, 423, 424, 2, 437, 438, 439]), (8, [425, 426, 427, 426, 426, 426, 428, 426, 0, 0, 426, 429, 430, 426, 431, 432, 428, 433, 0, 434, 435, 436]), (7, [405, 406, 407, 406, 408, 406, 409, 0, 0, 0, 406, 410, 411, 406, 412, 413, 409, 413, 414, 415, 416, 413]), (5, [284, 378, 379, 378, 403, 0, 0, 380, 374, 289, 378, 381, 382, 378, 383, 384, 404, 0, 377, 385, 296, 384]), (2, [386, 386, 0, 0, 0, 6, 390, 391, 392, 393, 386, 386, 394, 386, 395, 396, 397, 398, 399, 400, 401, 402]), (4, [350, 350, 350, 350, 0, 0, 387, 352, 388, 231, 350, 350, 354, 350, 355, 356, 0, 245, 389, 358, 238, 359]), (5, [284, 378, 379, 378, 287, 0, 0, 380, 374, 289, 378, 381, 382, 378, 383, 384, 294, 0, 377, 385, 296, 384]), (5, [249, 249, 249, 249, 249, 0, 0, 373, 374, 252, 249, 249, 253, 249, 254, 255, 9, 0, 377, 270, 271, 272]), (4, [256, 256, 256, 256, 0, 0, 375, 376, 259, 260, 256, 256, 261, 256, 262, 263, 0, 264, 265, 266, 267, 268]), (12, [347, 0, 0, 348, 349, 11, 360, 361, 362, 363, 347, 347, 0, 364, 365, 366, 367, 368, 369, 370, 371, 372]), (4, [350, 350, 350, 350, 0, 0, 351, 352, 353, 231, 350, 350, 354, 350, 355, 356, 0, 245, 357, 358, 238, 359]), (12, [297, 0, 0, 340, 341, 342, 301, 302, 303, 304, 297, 297, 0, 343, 344, 345, 308, 346, 310, 311, 312, 313]), (2, [114, 114, 0, 0, 0, 115, 336, 337, 336, 118, 114, 114, 338, 114, 339, 336, 336, 120, 336, 121, 122, 123]), (2, [98, 98, 0, 0, 0, 99, 333, 315, 334, 178, 98, 98, 104, 98, 317, 106, 16, 109, 335, 331, 186, 332]), (2, [98, 98, 0, 0, 0, 99, 314, 315, 316, 178, 98, 98, 104, 98, 317, 106, 16, 109, 330, 331, 186, 332]), (4, [107, 107, 107, 318, 0, 0, 319, 320, 321, 322, 107, 107, 323, 107, 324, 325, 0, 108, 326, 327, 328, 329]), (12, [297, 0, 0, 298, 299, 300, 301, 302, 303, 304, 297, 297, 0, 305, 306, 307, 308, 309, 310, 311, 312, 313]), (5, [284, 285, 286, 285, 287, 0, 0, 288, 251, 289, 285, 290, 291, 285, 292, 293, 294, 0, 269, 295, 296, 293]), (8, [273, 274, 275, 274, 276, 274, 274, 274, 0, 0, 274, 277, 278, 274, 279, 274, 280, 281, 0, 282, 283, 274]), (5, [249, 249, 249, 249, 249, 0, 0, 250, 251, 252, 249, 249, 253, 249, 254, 255, 21, 0, 269, 270, 271, 272]), (4, [256, 256, 256, 256, 0, 0, 257, 258, 259, 260, 256, 256, 261, 256, 262, 263, 0, 264, 265, 266, 267, 268]), (4, [240, 240, 240, 240, 0, 0, 228, 241, 230, 231, 240, 240, 242, 240, 243, 244, 0, 245, 246, 247, 238, 248]), (4, [227, 227, 227, 227, 0, 0, 228, 229, 230, 231, 227, 227, 232, 227, 233, 234, 0, 235, 236, 237, 238, 239]), (6, [214, 215, 216, 215, 217, 215, 0, 0, 0, 218, 215, 219, 220, 215, 221, 215, 222, 223, 224, 225, 226, 215]), (3, [209, 144, 209, 0, 0, 210, 146, 147, 148, 149, 209, 209, 150, 211, 152, 0, 212, 213, 155, 156, 157, 158]), (21, [0, 0, 201, 201, 202, 203, 128, 129, 130, 131, 132, 204, 205, 206, 207, 201, 71, 208, 140, 141, 142, 0]), (2, [114, 114, 0, 0, 0, 115, 198, 117, 198, 118, 114, 114, 199, 114, 200, 198, 198, 120, 198, 121, 122, 123]), (2, [188, 188, 0, 0, 0, 189, 190, 191, 190, 178, 188, 188, 192, 188, 193, 190, 190, 194, 195, 196, 190, 197]), (2, [175, 175, 0, 0, 0, 176, 59, 177, 73, 178, 175, 175, 179, 175, 180, 181, 30, 184, 92, 185, 186, 187]), (4, [182, 182, 182, 76, 0, 0, 77, 78, 79, 80, 182, 182, 81, 182, 83, 84, 0, 183, 86, 87, 88, 89]), (12, [159, 0, 0, 160, 161, 159, 162, 163, 164, 165, 166, 167, 0, 168, 169, 170, 159, 159, 171, 172, 173, 174])],
    [(3, [143, 144, 143, 0, 0, 145, 146, 147, 148, 149, 143, 143, 150, 151, 152, 0, 153, 154, 155, 156, 157, 158]), (21, [0, 0, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 0]), (2, [114, 114, 0, 0, 0, 115, 116, 117, 116, 118, 114, 114, 116, 114, 119, 116, 116, 120, 116, 121, 122, 123]), (2, [98, 98, 0, 0, 0, 99, 100, 101, 102, 103, 98, 98, 104, 98, 105, 106, 36, 109, 110, 111, 112, 113]), (4, [107, 107, 107, 76, 0, 0, 77, 78, 79, 80, 107, 107, 81, 107, 83, 84, 0, 108, 86, 87, 88, 89]), (20, [0, 90, 91, 92, 60, 61, 62, 63, 62, 62, 0, 93, 94, 95, 96, 97, 62, 69, 70, 62, 0, 71]), (4, [75, 76, 75, 76, 0, 0, 77, 78, 79, 80, 75, 75, 81, 82, 83, 84, 0, 85, 86, 87, 88, 89]), (20, [0, 72, 58, 73, 60, 61, 62, 63, 62, 62, 0, 64, 65, 66, 67, 74, 62, 69, 70, 62, 0, 71]), (20, [0, 57, 58, 59, 60, 61, 62, 63, 62, 62, 0, 64, 65, 66, 67, 68, 62, 69, 70, 62, 0, 71]), (12, [42, 0, 0, 43, 44, 42, 42, 42, 45, 46, 47, 48, 0, 49, 50, 51, 42, 52, 53, 54, 55, 56])]]

def leaves : List (List (Nat × Nat)) := [
  [(2106374, 69857), (2106374, 69881), (2106374, 69873), (2106374, 594913), (2106374, 594657), (7169, 344410), (2106374, 71905), (2114566, 78073), (2106374, 86265), (2106374, 102625), (2106374, 200929), (2106374, 856801), (2106374, 594145), (2106374, 1118433), (2104321, 344410), (265541, 1262266), (142395, 1639236), (273735, 1245880), (44047, 1639248), (44047, 1639264), (142399, 1639232), (44047, 1770400), (144443, 1641284), (142395, 1643332), (150587, 1647428), (142395, 1655620), (273735, 1278624), (44047, 1770304), (142399, 1901376), (142399, 3736384), (265477, 1262266), (273671, 1245880)],
  [(273671, 1278624), (3093, 377322), (2106394, 69861), (2631642, 200741), (2631578, 200741), (2631450, 200741), (2631194, 200741), (2110490, 198693), (11285, 377194), (2122778, 200741), (2139162, 200741), (134165, 377194), (2368538, 200741), (2630682, 200741), (3154970, 200741), (2106394, 200741), (265221, 1655642), (142395, 1901380), (273415, 1639256), (144443, 1903428), (142395, 1905476), (150587, 1909572), (142395, 1917764), (273415, 1672016), (11271, 328184), (142375, 328024), (2631622, 200753), (2631558, 200753), (2631430, 200753), (2631174, 200753), (15367, 328024), (2122758, 200753)],
  [(44039, 328024), (11287, 360936), (142359, 360808), (142343, 328024), (2368518, 200753), (2630662, 200753), (3154950, 200753), (2106374, 200753), (11271, 360928), (142375, 360784), (2762426, 364869), (11399, 360784), (536071, 360784), (2762426, 381253), (142343, 360784), (535559, 360784), (2762426, 1413445), (2108423, 360784), (44043, 2425172), (27651, 2425176), (44047, 2425168), (44047, 2425184), (2623424, 217123), (2623360, 217123), (2623232, 217123), (2622976, 217123), (2098176, 217123), (46091, 2427220), (44043, 2429268), (19459, 2433364), (44043, 2441556), (27651, 2457936)],
  [(142399, 2425152), (44047, 2556224), (2360320, 217123), (2622464, 217123), (3146752, 217123), (3085, 2474466), (2106378, 69877), (134189, 2474322), (2631626, 200757), (2631562, 200757), (2631434, 200757), (2631178, 200757), (2110474, 198709), (11277, 2474322), (2122762, 200757), (134197, 2441546), (134157, 2474322), (2368522, 200757), (2630666, 200757), (3154954, 200757), (2106378, 200757), (2139150, 200737), (171049, 344406), (2139150, 200753), (2139150, 1119041), (7297, 368974), (2139150, 725793), (2139150, 725537), (7169, 368974), (2139150, 202785), (179241, 344406), (187433, 336214)],
  [(171041, 344406), (2139150, 987681), (2139150, 725025), (2139150, 1249313), (2104321, 368974), (11271, 1639416), (142375, 1639256), (11399, 1639256), (536071, 328024), (15367, 1639256), (27655, 1639256), (44039, 1639256), (11287, 1672168), (142359, 1672040), (142343, 1639256), (535559, 1114968), (1059847, 328024), (2108423, 1639256), (11271, 1672160), (142375, 1672016), (142395, 1672004), (11399, 1672016), (142395, 1676100), (142395, 1688388), (142343, 1672016), (142395, 1934148), (535559, 1147728), (2108423, 1672016), (142395, 360772), (142395, 364868), (142395, 377156), (2130956, 217123)],
  [(44047, 3736400), (44047, 3736416), (2133004, 217123), (2102272, 215075), (2139148, 217123), (175147, 3752788), (44047, 3867456), (3085, 3785698), (134189, 3785554), (11277, 3785554), (134197, 3752778), (134157, 3785554), (2795434, 69717), (2139242, 594709), (175147, 65620), (175151, 65616), (2532778, 1118805), (2141290, 1118997), (2143338, 1116949), (2155626, 1118997), (142399, 65600), (2270314, 1118997), (2401386, 1118997), (2663530, 1118997), (3187818, 594709), (11295, 1639392), (273759, 1245856), (11423, 1639264), (273695, 1245856), (536095, 328032), (15391, 1639264), (27679, 1639264)],
  [(44063, 1639264), (142367, 1639264), (273439, 1639264), (535583, 1114976), (1059871, 328032), (2108447, 1639264), (11295, 1770464), (11423, 1770304), (15391, 1770304), (27679, 1770304), (44063, 1770304), (142367, 328032), (273439, 1770304), (535583, 1246016), (2108447, 1770304), (11327, 459200), (11455, 459072), (2664234, 69845), (536127, 459072), (15423, 459072), (27711, 459072), (44095, 459072), (11295, 65568), (11487, 65568), (11423, 459072), (536351, 65568), (536095, 459072), (15391, 459072), (27679, 459072), (44063, 459072), (142367, 65568), (273439, 65568)],
  [(535583, 459072), (1059871, 459072), (2108447, 459072), (2401322, 1119061), (535615, 459072), (1059903, 459072), (2108479, 459072), (2795178, 69973), (2139626, 856597), (175147, 65876), (175151, 65872), (2141674, 1380885), (2143722, 1378837), (2156010, 1380885), (142399, 65856), (2270698, 1380885), (2663914, 1380885), (3188202, 856597), (2795466, 69685), (2139178, 69845), (175115, 65588), (175119, 65584), (2795338, 69813), (2532810, 1118773), (2141226, 1119061), (175115, 69684), (175115, 81972), (2139178, 594773), (175119, 65568), (3319754, 593973), (2795466, 1118261), (7169, 196660)],
  [(695977, 344406), (663217, 368974), (663201, 368974), (532417, 196660), (532353, 196660), (532225, 196660), (531969, 196660), (704169, 344406), (712361, 336214), (695969, 344406), (2139150, 1249953), (663169, 368974), (269313, 196660), (531457, 196660), (1055745, 196660), (2104321, 196660), (2368838, 1249977), (536199, 328024), (2368774, 1249977), (27655, 328024), (11291, 196644), (536539, 196644), (536475, 196644), (536347, 196644), (536091, 196644), (15387, 196644), (27675, 196644), (44059, 196644), (273435, 196644), (535579, 196644), (1059867, 196644), (2108443, 196644)],
  [(2368518, 1249977), (535559, 328024), (2108423, 328024), (2377030, 1258169), (2376966, 1258169), (2376710, 1258169), (667323, 360772), (536199, 360784), (667323, 364868), (667323, 377156), (695977, 2441558), (663217, 2466126), (663201, 2466126), (704169, 2441558), (712361, 2433366), (695969, 2441558), (663169, 2466126), (7169, 196668), (2237494, 1151689), (2270254, 1118929), (11295, 328160), (2368862, 1249953), (536223, 328032), (2368798, 1249953), (15391, 328032), (27679, 328032), (44063, 328032), (2368542, 1249953), (535583, 328032), (2108447, 328032), (532417, 196668), (532353, 196668)],
  [(532225, 196668), (531969, 196668), (2245686, 1159881), (2237494, 1168073), (2237502, 1151681), (2237502, 1118913), (663169, 328032), (269313, 196668), (531457, 196668), (1055745, 196668), (2104321, 196668), (536255, 459072), (2401578, 1118933), (536543, 65568), (536223, 459072), (2401322, 1118933), (2139178, 594901), (700363, 65588), (2532682, 1118901), (2141226, 1118933), (700363, 69684), (700363, 81972), (2139178, 1118933), (2663466, 1118933), (11271, 328160), (2368858, 1249957), (2368794, 1249957), (2368538, 1249957), (536519, 196656), (536455, 196656), (536327, 196656), (536071, 196656)],
  [(15367, 196656), (27655, 196656), (2237498, 1151685), (2237498, 1118917), (667271, 328032), (273415, 196656), (535559, 196656), (1059847, 196656), (2108423, 196656), (700367, 65584), (700367, 65568), (2795050, 69845), (2270378, 594773), (699947, 65748), (699951, 65744), (667199, 65728), (2272426, 1119061), (699947, 69844), (699947, 82132), (2270378, 1119061), (2532522, 1119061), (2794666, 1119061), (2795050, 1118421), (142431, 328096), (667551, 65632), (667231, 328096), (536507, 200772), (536507, 213060), (667527, 98384), (536511, 65600), (536511, 196672), (2631354, 201029)],
  [(2106810, 987717), (536251, 196932), (536255, 65856), (2108858, 1512005), (536251, 201028), (536251, 213316), (667271, 98640), (536255, 196928), (2631098, 1512005), (2631354, 1249605), (659077, 2179418), (666719, 328096), (2631610, 1249349), (659333, 2179162), (659413, 118826), (667607, 114728), (667615, 98336), (667615, 65568), (659413, 2211882)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 42 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 42
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 17 0

private def g_s2 : Graph := extend g_s1 7 0

private def g_s3 : Graph := extend g_s2 15 0

private def g_s4 : Graph := extend g_s3 18 1

private def g_s5 : Graph := extend g_s4 21 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 41 (extend g_s5 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 40 (extend g_s5 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 39 (extend g_s5 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 38 (extend g_s5 2 16) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 37 (extend g_s5 2 18) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3077) (b := 344570) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 134181) (b := 344410) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_1
  · exact good_sound (a := 3205) (b := 344410) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_2
  · exact good_sound (a := 527877) (b := 344410) sub' (by decide)
  · exact good_sound (a := 3077) (b := 344570) sub' (by decide)
  · exact good_sound (a := 3077) (b := 344570) sub' (by decide)
  · exact good_sound (a := 7173) (b := 344410) sub' (by decide)
  · exact good_sound (a := 11269) (b := 344410) sub' (by decide)
  · exact good_sound (a := 19461) (b := 336218) sub' (by decide)
  · exact good_sound (a := 35845) (b := 344410) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_3
  · exact good_sound (a := 134149) (b := 344410) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_4
  · exact good_sound (a := 527365) (b := 344410) sub' (by decide)
  · exact good_sound (a := 1051653) (b := 344410) sub' (by decide)
  · exact good_sound (a := 2100229) (b := 344410) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2754228) (b := 381259) sub' (by decide)
  · exact good_sound (a := 2786984) (b := 344406) sub' (by decide)
  · exact good_sound (a := 2754224) (b := 381259) sub' (by decide)
  · exact good_sound (a := 2754208) (b := 381259) sub' (by decide)
  · exact good_sound (a := 2623424) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2623360) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2623232) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2622976) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2098176) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2756276) (b := 381259) sub' (by decide)
  · exact good_sound (a := 2758324) (b := 379211) sub' (by decide)
  · exact good_sound (a := 2762420) (b := 381259) sub' (by decide)
  · exact good_sound (a := 2770612) (b := 373067) sub' (by decide)
  · exact good_sound (a := 2786976) (b := 344406) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2754176) (b := 381259) sub' (by decide)
  · exact good_sound (a := 2360320) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2622464) (b := 200757) sub' (by decide)
  · exact good_sound (a := 3146752) (b := 200757) sub' (by decide)
  · exact absurd rfl hne

private def g_s6 : Graph := extend g_s3 18 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 35 (extend g_s6 12 4) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2762422) (b := 364873) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2762422) (b := 364873) sub' (by decide)
  · exact sound deg 3 35 _ sub' cert_5
  · exact good_sound (a := 138273) (b := 328024) sub' (by decide)
  · exact good_sound (a := 2762422) (b := 364873) sub' (by decide)
  · exact good_sound (a := 7297) (b := 328024) sub' (by decide)
  · exact good_sound (a := 2762422) (b := 364873) sub' (by decide)
  · exact good_sound (a := 531969) (b := 328024) sub' (by decide)
  · exact good_sound (a := 7169) (b := 328024) sub' (by decide)
  · exact good_sound (a := 2762422) (b := 366921) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2770614) (b := 373065) sub' (by decide)
  · exact good_sound (a := 2762422) (b := 381257) sub' (by decide)
  · exact good_sound (a := 2762422) (b := 364873) sub' (by decide)
  · exact good_sound (a := 2762422) (b := 364873) sub' (by decide)
  · exact good_sound (a := 138241) (b := 328024) sub' (by decide)
  · exact good_sound (a := 2762422) (b := 364873) sub' (by decide)
  · exact good_sound (a := 3286710) (b := 889161) sub' (by decide)
  · exact good_sound (a := 2762422) (b := 1413449) sub' (by decide)
  · exact good_sound (a := 2104321) (b := 328024) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 34 (extend g_s3 18 15) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s3 18 21

private def g_s8 : Graph := extend g_s7 10 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 33 (extend g_s8 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 32 (extend g_s8 14 15) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 33 _ sub' cert_7
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35853) (b := 2441554) sub' (by decide)
  · exact good_sound (a := 35853) (b := 2441570) sub' (by decide)
  · exact good_sound (a := 2648002) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647938) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647810) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647554) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2124802) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2126850) (b := 198709) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 32 _ sub' cert_8
  · exact good_sound (a := 134205) (b := 2441538) sub' (by decide)
  · exact good_sound (a := 35853) (b := 2572610) sub' (by decide)
  · exact good_sound (a := 2384898) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647042) (b := 200757) sub' (by decide)
  · exact good_sound (a := 3171330) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 698026) (b := 2429269) sub' (by decide)
  · exact good_sound (a := 657076) (b := 2478411) sub' (by decide)
  · exact good_sound (a := 689832) (b := 2429269) sub' (by decide)
  · exact good_sound (a := 657072) (b := 2478411) sub' (by decide)
  · exact good_sound (a := 657056) (b := 2478411) sub' (by decide)
  · exact good_sound (a := 526272) (b := 200757) sub' (by decide)
  · exact good_sound (a := 526208) (b := 200757) sub' (by decide)
  · exact good_sound (a := 526080) (b := 200757) sub' (by decide)
  · exact good_sound (a := 525824) (b := 200757) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 659124) (b := 2478411) sub' (by decide)
  · exact good_sound (a := 661172) (b := 2476363) sub' (by decide)
  · exact good_sound (a := 665268) (b := 2478411) sub' (by decide)
  · exact good_sound (a := 673460) (b := 2470219) sub' (by decide)
  · exact good_sound (a := 689824) (b := 2429269) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 657024) (b := 2478411) sub' (by decide)
  · exact good_sound (a := 263168) (b := 200757) sub' (by decide)
  · exact good_sound (a := 525312) (b := 200757) sub' (by decide)
  · exact good_sound (a := 1049600) (b := 200757) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2795178) (b := 332117) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 44043) (b := 328020) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 44047) (b := 328016) sub' (by decide)
  · exact good_sound (a := 44047) (b := 328032) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 44047) (b := 459168) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 46091) (b := 330068) sub' (by decide)
  · exact good_sound (a := 44043) (b := 332116) sub' (by decide)
  · exact good_sound (a := 52235) (b := 336212) sub' (by decide)
  · exact good_sound (a := 44043) (b := 344404) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_6
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 44047) (b := 459072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3319466) (b := 856405) sub' (by decide)
  · exact good_sound (a := 2795178) (b := 1380693) sub' (by decide)
  · exact node_7 deg sub'

private def g_s9 : Graph := extend g_s2 15 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 31 (extend g_s9 18 1) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 18 3

private def g_s11 : Graph := extend g_s10 14 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 29 (extend g_s11 20 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 28 (extend g_s11 20 15) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 134205) (b := 1655618) sub' (by decide)
  · exact good_sound (a := 175147) (b := 1639252) sub' (by decide)
  · exact sound deg 3 29 _ sub' cert_10
  · exact good_sound (a := 44047) (b := 1639248) sub' (by decide)
  · exact good_sound (a := 44047) (b := 1639264) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact good_sound (a := 44047) (b := 1770400) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 136253) (b := 1657666) sub' (by decide)
  · exact good_sound (a := 134205) (b := 1659714) sub' (by decide)
  · exact good_sound (a := 134205) (b := 1663808) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1655616) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_11
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact good_sound (a := 44047) (b := 1770304) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1901376) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 134205) (b := 3752770) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27651) (b := 360780) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 158771) (b := 360780) sub' (by decide)
  · exact good_sound (a := 158755) (b := 360780) sub' (by decide)
  · exact good_sound (a := 2648002) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647938) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647810) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647554) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2124802) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2126850) (b := 198709) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 191523) (b := 328024) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 158723) (b := 360780) sub' (by decide)
  · exact good_sound (a := 2384898) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647042) (b := 200757) sub' (by decide)
  · exact good_sound (a := 3171330) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 27 (extend g_s9 18 15) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s9 18 21

private def g_s13 : Graph := extend g_s12 12 21

private def g_s14 : Graph := extend g_s13 10 16

private def g_s15 : Graph := extend g_s14 20 21

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 26 (extend g_s15 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 25 (extend g_s15 14 15) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 26 _ sub' cert_13
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35853) (b := 3752786) sub' (by decide)
  · exact good_sound (a := 35853) (b := 3752802) sub' (by decide)
  · exact good_sound (a := 2648002) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647938) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647810) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647554) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2124802) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2126850) (b := 198709) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 25 _ sub' cert_14
  · exact good_sound (a := 134205) (b := 3752770) sub' (by decide)
  · exact good_sound (a := 35853) (b := 3883842) sub' (by decide)
  · exact good_sound (a := 2384898) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2647042) (b := 200757) sub' (by decide)
  · exact good_sound (a := 3171330) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2122754) (b := 200757) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2104321) (b := 1680206) sub' (by decide)
  · exact good_sound (a := 2104321) (b := 1672012) sub' (by decide)
  · exact good_sound (a := 2104321) (b := 1672012) sub' (by decide)
  · exact good_sound (a := 44047) (b := 1639248) sub' (by decide)
  · exact good_sound (a := 44047) (b := 1639264) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact good_sound (a := 44047) (b := 1770400) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2102273) (b := 1682254) sub' (by decide)
  · exact good_sound (a := 175147) (b := 1643348) sub' (by decide)
  · exact good_sound (a := 2104321) (b := 1680204) sub' (by decide)
  · exact good_sound (a := 2104321) (b := 1688396) sub' (by decide)
  · exact good_sound (a := 2104321) (b := 1672012) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact good_sound (a := 44047) (b := 1770304) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1901376) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact absurd rfl hne
  · exact node_15 deg sub'

private theorem node_13 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 41998) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 33804) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 33804) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 657072) (b := 2429249) sub' (by decide)
  · exact good_sound (a := 657056) (b := 2429249) sub' (by decide)
  · exact good_sound (a := 526272) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 526208) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 526080) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 525824) (b := 2297889) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 44046) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 702122) (b := 2427221) sub' (by decide)
  · exact good_sound (a := 41996) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 50188) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 33804) (b := 2297889) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 657024) (b := 2429249) sub' (by decide)
  · exact good_sound (a := 263168) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 525312) (b := 2297889) sub' (by decide)
  · exact good_sound (a := 1049600) (b := 2297889) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_12 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2139150) (b := 200737) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 171049) (b := 2441558) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 200753) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 200737) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 1119041) sub' (by decide)
  · exact good_sound (a := 7297) (b := 2466126) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 725793) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 725537) sub' (by decide)
  · exact good_sound (a := 7169) (b := 2466126) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 202785) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 179241) (b := 2441558) sub' (by decide)
  · exact good_sound (a := 187433) (b := 2433366) sub' (by decide)
  · exact good_sound (a := 171041) (b := 2441558) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 200737) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 200737) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 987681) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 725025) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 1249313) sub' (by decide)
  · exact node_13 deg sub'

private theorem node_9 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2795178) (b := 332117) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_9
  · exact good_sound (a := 175147) (b := 328020) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 44047) (b := 328016) sub' (by decide)
  · exact good_sound (a := 44047) (b := 328032) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 44047) (b := 459168) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 177195) (b := 330068) sub' (by decide)
  · exact good_sound (a := 175147) (b := 332116) sub' (by decide)
  · exact good_sound (a := 183339) (b := 336212) sub' (by decide)
  · exact good_sound (a := 175147) (b := 344404) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_12
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 44047) (b := 459072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3319466) (b := 856405) sub' (by decide)
  · exact good_sound (a := 2795178) (b := 1380693) sub' (by decide)
  · exact node_12 deg sub'

private def g_s16 : Graph := extend g_s2 15 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 24 (extend g_s16 16 8) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s16 16 10

private def g_s18 : Graph := extend g_s17 18 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 23 (extend g_s18 20 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 22 (extend g_s18 20 17) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 134197) (b := 1688394) sub' (by decide)
  · exact good_sound (a := 175147) (b := 1639252) sub' (by decide)
  · exact good_sound (a := 142391) (b := 1672008) sub' (by decide)
  · exact good_sound (a := 175151) (b := 1639248) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_16
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639360) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 136245) (b := 1690442) sub' (by decide)
  · exact good_sound (a := 134197) (b := 1692490) sub' (by decide)
  · exact good_sound (a := 150583) (b := 1680200) sub' (by decide)
  · exact good_sound (a := 142391) (b := 1688392) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1672000) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_17
  · exact good_sound (a := 142399) (b := 1901376) sub' (by decide)
  · exact good_sound (a := 142399) (b := 1639232) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 134197) (b := 3785546) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 20 (extend g_s17 18 17) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2795178) (b := 332117) sub' (by decide)
  · exact good_sound (a := 134197) (b := 377162) sub' (by decide)
  · exact good_sound (a := 175147) (b := 328020) sub' (by decide)
  · exact good_sound (a := 142391) (b := 360776) sub' (by decide)
  · exact good_sound (a := 175151) (b := 328016) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328128) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 136245) (b := 379210) sub' (by decide)
  · exact good_sound (a := 134197) (b := 381258) sub' (by decide)
  · exact good_sound (a := 150583) (b := 368968) sub' (by decide)
  · exact good_sound (a := 142391) (b := 377160) sub' (by decide)
  · exact good_sound (a := 142399) (b := 360768) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact sound deg 3 20 _ sub' cert_18
  · exact absurd rfl hne
  · exact good_sound (a := 3319466) (b := 856405) sub' (by decide)
  · exact good_sound (a := 2795178) (b := 1380693) sub' (by decide)
  · exact good_sound (a := 134197) (b := 2474314) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 19 (extend g_s16 16 18) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2664426) (b := 69653) sub' (by decide)
  · exact good_sound (a := 3317) (b := 114698) sub' (by decide)
  · exact good_sound (a := 44267) (b := 65556) sub' (by decide)
  · exact good_sound (a := 11511) (b := 98312) sub' (by decide)
  · exact good_sound (a := 44271) (b := 65552) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2664298) (b := 69781) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_15
  · exact good_sound (a := 2401770) (b := 1118741) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 5365) (b := 116746) sub' (by decide)
  · exact good_sound (a := 3317) (b := 118794) sub' (by decide)
  · exact good_sound (a := 19703) (b := 106504) sub' (by decide)
  · exact good_sound (a := 11511) (b := 114696) sub' (by decide)
  · exact good_sound (a := 11519) (b := 98304) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2664426) (b := 200725) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_19
  · exact good_sound (a := 3188714) (b := 593941) sub' (by decide)
  · exact good_sound (a := 2664426) (b := 1118229) sub' (by decide)
  · exact good_sound (a := 3317) (b := 2211850) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 18 (extend g_s2 15 17) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 2139146) (b := 200757) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2139146) (b := 200757) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2664394) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2664330) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2664202) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2663946) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2139146) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2141194) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2143242) (b := 198709) sub' (by decide)
  · exact good_sound (a := 2139146) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2155530) (b := 200757) sub' (by decide)
  · exact absurd rfl hne
  · exact node_16 deg sub'
  · exact sound deg 2 18 _ sub' cert_20
  · exact good_sound (a := 2401290) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2663434) (b := 200757) sub' (by decide)
  · exact good_sound (a := 3187722) (b := 200757) sub' (by decide)
  · exact good_sound (a := 2139146) (b := 200757) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 2270378) (b := 594773) sub' (by decide)
  · exact good_sound (a := 175147) (b := 65748) sub' (by decide)
  · exact good_sound (a := 2270378) (b := 594773) sub' (by decide)
  · exact good_sound (a := 175151) (b := 65744) sub' (by decide)
  · exact good_sound (a := 2270378) (b := 594773) sub' (by decide)
  · exact good_sound (a := 142399) (b := 65728) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2270378) (b := 594773) sub' (by decide)
  · exact good_sound (a := 2272426) (b := 1119061) sub' (by decide)
  · exact good_sound (a := 175147) (b := 69844) sub' (by decide)
  · exact good_sound (a := 2270378) (b := 594773) sub' (by decide)
  · exact good_sound (a := 175147) (b := 82132) sub' (by decide)
  · exact good_sound (a := 2270378) (b := 1119061) sub' (by decide)
  · exact good_sound (a := 142399) (b := 65728) sub' (by decide)
  · exact good_sound (a := 2270378) (b := 1119061) sub' (by decide)
  · exact good_sound (a := 2532522) (b := 1119061) sub' (by decide)
  · exact good_sound (a := 2794666) (b := 1119061) sub' (by decide)
  · exact good_sound (a := 3318954) (b := 594773) sub' (by decide)
  · exact good_sound (a := 2270378) (b := 1119061) sub' (by decide)

private def g_s19 : Graph := extend g_0 17 2

private def g_s20 : Graph := extend g_s19 15 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 17 (extend g_s20 18 1) = true := by
  decide +kernel

private def g_s21 : Graph := extend g_s20 18 3

private def g_s22 : Graph := extend g_s21 14 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 15 (extend g_s22 12 3) = true := by
  decide +kernel

private def g_s23 : Graph := extend g_s22 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 14 (extend g_s23 1 16) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3075) (b := 328184) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2130958) (b := 1274529) sub' (by decide)
  · exact good_sound (a := 2130958) (b := 1274529) sub' (by decide)
  · exact good_sound (a := 659123) (b := 360780) sub' (by decide)
  · exact good_sound (a := 659107) (b := 360780) sub' (by decide)
  · exact good_sound (a := 528323) (b := 196668) sub' (by decide)
  · exact good_sound (a := 528259) (b := 196668) sub' (by decide)
  · exact good_sound (a := 528131) (b := 196668) sub' (by decide)
  · exact good_sound (a := 527875) (b := 328184) sub' (by decide)
  · exact good_sound (a := 3075) (b := 328184) sub' (by decide)
  · exact good_sound (a := 3075) (b := 328184) sub' (by decide)
  · exact good_sound (a := 7171) (b := 328184) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 691875) (b := 328024) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_23
  · exact good_sound (a := 659075) (b := 360780) sub' (by decide)
  · exact good_sound (a := 265219) (b := 196660) sub' (by decide)
  · exact good_sound (a := 527363) (b := 196660) sub' (by decide)
  · exact good_sound (a := 1051651) (b := 196660) sub' (by decide)
  · exact good_sound (a := 2100227) (b := 196660) sub' (by decide)

private theorem node_22 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7169) (b := 196660) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 15 _ sub' cert_22
  · exact good_sound (a := 663217) (b := 360780) sub' (by decide)
  · exact good_sound (a := 663201) (b := 360780) sub' (by decide)
  · exact good_sound (a := 532417) (b := 196660) sub' (by decide)
  · exact good_sound (a := 532353) (b := 196660) sub' (by decide)
  · exact good_sound (a := 532225) (b := 196660) sub' (by decide)
  · exact good_sound (a := 531969) (b := 196660) sub' (by decide)
  · exact good_sound (a := 7169) (b := 196660) sub' (by decide)
  · exact good_sound (a := 7169) (b := 196660) sub' (by decide)
  · exact absurd rfl hne
  · exact node_23 deg sub'
  · exact good_sound (a := 2139150) (b := 1266337) sub' (by decide)
  · exact good_sound (a := 695969) (b := 328024) sub' (by decide)
  · exact good_sound (a := 2139150) (b := 1249953) sub' (by decide)
  · exact good_sound (a := 663169) (b := 360780) sub' (by decide)
  · exact good_sound (a := 269313) (b := 196660) sub' (by decide)
  · exact good_sound (a := 531457) (b := 196660) sub' (by decide)
  · exact good_sound (a := 1055745) (b := 196660) sub' (by decide)
  · exact good_sound (a := 2104321) (b := 196660) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 27651) (b := 196660) sub' (by decide)
  · exact good_sound (a := 27651) (b := 196660) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 683699) (b := 360780) sub' (by decide)
  · exact good_sound (a := 683683) (b := 360780) sub' (by decide)
  · exact good_sound (a := 552899) (b := 196660) sub' (by decide)
  · exact good_sound (a := 552835) (b := 196660) sub' (by decide)
  · exact good_sound (a := 552707) (b := 196660) sub' (by decide)
  · exact good_sound (a := 552451) (b := 196660) sub' (by decide)
  · exact good_sound (a := 27651) (b := 196660) sub' (by decide)
  · exact good_sound (a := 27651) (b := 196660) sub' (by decide)
  · exact good_sound (a := 31747) (b := 196660) sub' (by decide)
  · exact good_sound (a := 27651) (b := 196660) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 716451) (b := 328024) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 683651) (b := 360780) sub' (by decide)
  · exact good_sound (a := 289795) (b := 196660) sub' (by decide)
  · exact good_sound (a := 551939) (b := 196660) sub' (by decide)
  · exact good_sound (a := 1076227) (b := 196660) sub' (by decide)
  · exact good_sound (a := 2124803) (b := 196660) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 13 (extend g_s20 18 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 12 (extend g_s20 18 21) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2795178) (b := 332117) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_21
  · exact good_sound (a := 700075) (b := 328020) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 44047) (b := 328016) sub' (by decide)
  · exact good_sound (a := 44047) (b := 328032) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328128) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 702123) (b := 330068) sub' (by decide)
  · exact good_sound (a := 700075) (b := 332116) sub' (by decide)
  · exact good_sound (a := 708267) (b := 336212) sub' (by decide)
  · exact good_sound (a := 700075) (b := 344404) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_24
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 44047) (b := 459104) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3319466) (b := 856405) sub' (by decide)
  · exact good_sound (a := 2795178) (b := 1380693) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_25

private def g_s24 : Graph := extend g_s19 15 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 10 (extend g_s24 18 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 3 8 (extend g_s24 18 17) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2795178) (b := 332117) sub' (by decide)
  · exact good_sound (a := 134197) (b := 377162) sub' (by decide)
  · exact good_sound (a := 700075) (b := 328020) sub' (by decide)
  · exact good_sound (a := 142391) (b := 360776) sub' (by decide)
  · exact good_sound (a := 175151) (b := 328016) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_26
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328128) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 136245) (b := 379210) sub' (by decide)
  · exact good_sound (a := 134197) (b := 381258) sub' (by decide)
  · exact good_sound (a := 150583) (b := 368968) sub' (by decide)
  · exact good_sound (a := 142391) (b := 377160) sub' (by decide)
  · exact good_sound (a := 142399) (b := 360768) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_27
  · exact absurd rfl hne
  · exact good_sound (a := 3319466) (b := 856405) sub' (by decide)
  · exact good_sound (a := 2795178) (b := 1380693) sub' (by decide)
  · exact good_sound (a := 134197) (b := 2474314) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 7 (extend g_s19 15 17) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 44043) (b := 196660) sub' (by decide)
  · exact good_sound (a := 44043) (b := 196660) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 44043) (b := 196660) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 569291) (b := 196660) sub' (by decide)
  · exact good_sound (a := 569227) (b := 196660) sub' (by decide)
  · exact good_sound (a := 569099) (b := 196660) sub' (by decide)
  · exact good_sound (a := 568843) (b := 196660) sub' (by decide)
  · exact good_sound (a := 44043) (b := 196660) sub' (by decide)
  · exact good_sound (a := 44043) (b := 196660) sub' (by decide)
  · exact good_sound (a := 48139) (b := 196660) sub' (by decide)
  · exact good_sound (a := 44043) (b := 196660) sub' (by decide)
  · exact good_sound (a := 60427) (b := 196660) sub' (by decide)
  · exact absurd rfl hne
  · exact node_24 deg sub'
  · exact sound deg 2 7 _ sub' cert_28
  · exact good_sound (a := 306187) (b := 196660) sub' (by decide)
  · exact good_sound (a := 568331) (b := 196660) sub' (by decide)
  · exact good_sound (a := 1092619) (b := 196660) sub' (by decide)
  · exact good_sound (a := 2141195) (b := 196660) sub' (by decide)

private def g_s25 : Graph := extend g_0 17 4

private def g_s26 : Graph := extend g_s25 15 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 3 5 (extend g_s26 18 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 3 8 (extend g_s26 18 17) = true := by
  decide +kernel

private theorem node_26 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2795178) (b := 332117) sub' (by decide)
  · exact good_sound (a := 134197) (b := 377162) sub' (by decide)
  · exact good_sound (a := 700075) (b := 328020) sub' (by decide)
  · exact good_sound (a := 142391) (b := 360776) sub' (by decide)
  · exact good_sound (a := 700079) (b := 328016) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_29
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328128) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 136245) (b := 379210) sub' (by decide)
  · exact good_sound (a := 134197) (b := 381258) sub' (by decide)
  · exact good_sound (a := 150583) (b := 368968) sub' (by decide)
  · exact good_sound (a := 142391) (b := 377160) sub' (by decide)
  · exact good_sound (a := 142399) (b := 360768) sub' (by decide)
  · exact good_sound (a := 142399) (b := 328000) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_30
  · exact absurd rfl hne
  · exact good_sound (a := 3319466) (b := 856405) sub' (by decide)
  · exact good_sound (a := 2795178) (b := 1380693) sub' (by decide)
  · exact good_sound (a := 134197) (b := 2474314) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 4 (extend g_s25 15 17) = true := by
  decide +kernel

private theorem node_25 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 44047) (b := 196656) sub' (by decide)
  · exact good_sound (a := 44047) (b := 196656) sub' (by decide)
  · exact good_sound (a := 44047) (b := 196656) sub' (by decide)
  · exact good_sound (a := 44047) (b := 196656) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 569295) (b := 196656) sub' (by decide)
  · exact good_sound (a := 569231) (b := 196656) sub' (by decide)
  · exact good_sound (a := 569103) (b := 196656) sub' (by decide)
  · exact good_sound (a := 568847) (b := 196656) sub' (by decide)
  · exact good_sound (a := 44047) (b := 196656) sub' (by decide)
  · exact good_sound (a := 44047) (b := 196656) sub' (by decide)
  · exact good_sound (a := 48143) (b := 196656) sub' (by decide)
  · exact good_sound (a := 44047) (b := 196656) sub' (by decide)
  · exact good_sound (a := 60431) (b := 196656) sub' (by decide)
  · exact absurd rfl hne
  · exact node_26 deg sub'
  · exact sound deg 2 4 _ sub' cert_31
  · exact good_sound (a := 306191) (b := 196656) sub' (by decide)
  · exact good_sound (a := 568335) (b := 196656) sub' (by decide)
  · exact good_sound (a := 1092623) (b := 196656) sub' (by decide)
  · exact good_sound (a := 2141199) (b := 196656) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 3 (extend g_0 17 9) = true := by
  decide +kernel

private def g_s27 : Graph := extend g_0 17 16

private def g_s28 : Graph := extend g_s27 4 17

private def g_s29 : Graph := extend g_s28 18 7

private def g_s30 : Graph := extend g_s29 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 3 1 (extend g_s30 2 17) = true := by
  decide +kernel

private theorem node_30 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11271) (b := 328160) sub' (by decide)
  · exact good_sound (a := 11271) (b := 328160) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2499930) (b := 1118885) sub' (by decide)
  · exact good_sound (a := 536519) (b := 196640) sub' (by decide)
  · exact good_sound (a := 536455) (b := 196640) sub' (by decide)
  · exact good_sound (a := 536327) (b := 196640) sub' (by decide)
  · exact good_sound (a := 536071) (b := 196640) sub' (by decide)
  · exact good_sound (a := 11271) (b := 328160) sub' (by decide)
  · exact good_sound (a := 11271) (b := 328160) sub' (by decide)
  · exact good_sound (a := 15367) (b := 196640) sub' (by decide)
  · exact good_sound (a := 11271) (b := 328160) sub' (by decide)
  · exact good_sound (a := 27655) (b := 196640) sub' (by decide)
  · exact good_sound (a := 2499930) (b := 1151653) sub' (by decide)
  · exact good_sound (a := 2499930) (b := 1118885) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_33
  · exact good_sound (a := 273415) (b := 196640) sub' (by decide)
  · exact good_sound (a := 535559) (b := 196640) sub' (by decide)
  · exact good_sound (a := 1059847) (b := 196640) sub' (by decide)
  · exact good_sound (a := 2108423) (b := 196640) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11327) (b := 328128) sub' (by decide)
  · exact good_sound (a := 11327) (b := 328128) sub' (by decide)
  · exact good_sound (a := 11327) (b := 328128) sub' (by decide)
  · exact good_sound (a := 11327) (b := 328128) sub' (by decide)
  · exact good_sound (a := 11327) (b := 328128) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_30 deg sub'
  · exact good_sound (a := 2401578) (b := 1118933) sub' (by decide)
  · exact good_sound (a := 536127) (b := 328128) sub' (by decide)
  · exact good_sound (a := 11327) (b := 328128) sub' (by decide)
  · exact good_sound (a := 11327) (b := 328128) sub' (by decide)
  · exact good_sound (a := 659413) (b := 118826) sub' (by decide)
  · exact good_sound (a := 11327) (b := 328128) sub' (by decide)
  · exact good_sound (a := 667607) (b := 114728) sub' (by decide)
  · exact good_sound (a := 667615) (b := 98336) sub' (by decide)
  · exact good_sound (a := 667615) (b := 65568) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2401322) (b := 1118933) sub' (by decide)
  · exact good_sound (a := 535615) (b := 328128) sub' (by decide)
  · exact good_sound (a := 1059903) (b := 328128) sub' (by decide)
  · exact good_sound (a := 659413) (b := 2211882) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 0 (extend g_s28 18 17) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2795178) (b := 332117) sub' (by decide)
  · exact good_sound (a := 659093) (b := 377194) sub' (by decide)
  · exact good_sound (a := 700075) (b := 328020) sub' (by decide)
  · exact good_sound (a := 667287) (b := 360808) sub' (by decide)
  · exact good_sound (a := 700079) (b := 328016) sub' (by decide)
  · exact good_sound (a := 667295) (b := 328032) sub' (by decide)
  · exact good_sound (a := 667327) (b := 328000) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 667327) (b := 328000) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 702123) (b := 330068) sub' (by decide)
  · exact good_sound (a := 700075) (b := 332116) sub' (by decide)
  · exact good_sound (a := 708267) (b := 336212) sub' (by decide)
  · exact good_sound (a := 700075) (b := 344404) sub' (by decide)
  · exact good_sound (a := 667295) (b := 360800) sub' (by decide)
  · exact good_sound (a := 667327) (b := 328000) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_34
  · exact absurd rfl hne
  · exact good_sound (a := 3319466) (b := 856405) sub' (by decide)
  · exact good_sound (a := 2795178) (b := 1380693) sub' (by decide)
  · exact good_sound (a := 659093) (b := 2474346) sub' (by decide)

private theorem node_27 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11295) (b := 196640) sub' (by decide)
  · exact good_sound (a := 11295) (b := 196640) sub' (by decide)
  · exact good_sound (a := 11295) (b := 196640) sub' (by decide)
  · exact good_sound (a := 11295) (b := 196640) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 536543) (b := 196640) sub' (by decide)
  · exact good_sound (a := 536479) (b := 196640) sub' (by decide)
  · exact good_sound (a := 536351) (b := 196640) sub' (by decide)
  · exact good_sound (a := 536095) (b := 196640) sub' (by decide)
  · exact good_sound (a := 11295) (b := 196640) sub' (by decide)
  · exact good_sound (a := 11295) (b := 196640) sub' (by decide)
  · exact good_sound (a := 15391) (b := 196640) sub' (by decide)
  · exact good_sound (a := 11295) (b := 196640) sub' (by decide)
  · exact good_sound (a := 27679) (b := 196640) sub' (by decide)
  · exact good_sound (a := 44063) (b := 196640) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_28 deg sub'
  · exact good_sound (a := 273439) (b := 196640) sub' (by decide)
  · exact good_sound (a := 535583) (b := 196640) sub' (by decide)
  · exact good_sound (a := 1059871) (b := 196640) sub' (by decide)
  · exact good_sound (a := 2108447) (b := 196640) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2270250) (b := 1118933) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 2270250) (b := 1118933) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 2270250) (b := 1118933) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2532650) (b := 1118933) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_32
  · exact good_sound (a := 2270250) (b := 1118933) sub' (by decide)
  · exact good_sound (a := 2272298) (b := 1118933) sub' (by decide)
  · exact good_sound (a := 2274346) (b := 1116885) sub' (by decide)
  · exact good_sound (a := 2270250) (b := 1118933) sub' (by decide)
  · exact good_sound (a := 2286634) (b := 1118933) sub' (by decide)
  · exact good_sound (a := 2270250) (b := 1118933) sub' (by decide)
  · exact node_27 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 2532394) (b := 1118933) sub' (by decide)
  · exact good_sound (a := 2794538) (b := 1118933) sub' (by decide)
  · exact good_sound (a := 3318826) (b := 594645) sub' (by decide)
  · exact good_sound (a := 2270250) (b := 1118933) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29346

theorem PEqualNP.Outside.L_lib_29346 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 17], [7, 8], [8, 9], [9, 18], [19, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7], [9, 10], [0, 10, 20], [0, 10], [0, 1]]
  ∀ M : List (List ℕ), M.length = 22 →
    (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 16 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29346.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30521

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [6, 7], [16, 17], [8, 18], [19, 20], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [7, 8, 17], [7, 8], [8, 9], [9, 10, 20], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 16 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(21, [0, 40, 1, 41, 2, 42, 23, 43, 31, 43, 0, 44, 45, 46, 47, 48, 43, 32, 43, 49, 50, 0, 51]), (12, [52, 0, 0, 53, 54, 55, 56, 57, 52, 57, 52, 52, 0, 58, 59, 60, 52, 61, 57, 52, 52, 57, 52]), (2, [62, 63, 0, 0, 0, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 3, 75, 76, 77, 78, 79, 80]), (12, [52, 0, 0, 53, 4, 55, 56, 57, 52, 57, 52, 52, 0, 58, 59, 60, 52, 61, 57, 52, 52, 57, 52]), (0, [0, 5, 11, 81, 17, 82, 83, 84, 85, 84, 85, 0, 0, 86, 87, 88, 85, 89, 84, 85, 85, 84, 85]), (18, [90, 91, 92, 92, 6, 93, 9, 94, 0, 0, 95, 96, 97, 98, 99, 100, 94, 101, 0, 102, 103, 10, 104]), (5, [105, 106, 107, 107, 7, 0, 0, 0, 108, 109, 110, 111, 112, 113, 114, 107, 115, 116, 8, 117, 118, 119, 120]), (15, [121, 122, 123, 123, 0, 0, 124, 125, 126, 127, 128, 129, 130, 131, 132, 0, 125, 133, 125, 134, 135, 136, 137]), (7, [138, 139, 140, 140, 141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 150, 151, 151, 0, 152, 153, 154, 155]), (4, [156, 157, 158, 159, 0, 0, 0, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 160, 171, 172, 173, 174]), (9, [175, 176, 177, 177, 178, 179, 180, 181, 182, 0, 0, 183, 184, 185, 186, 187, 182, 188, 181, 182, 182, 0, 189]), (18, [190, 91, 92, 92, 12, 93, 15, 94, 0, 0, 191, 96, 97, 98, 99, 100, 94, 101, 0, 192, 193, 16, 194]), (5, [195, 106, 107, 107, 13, 0, 0, 0, 196, 197, 198, 111, 112, 113, 114, 107, 115, 199, 14, 200, 201, 202, 203]), (15, [204, 122, 123, 123, 0, 0, 205, 125, 206, 207, 208, 129, 130, 131, 132, 0, 125, 209, 125, 210, 211, 212, 213]), (7, [214, 139, 140, 140, 215, 142, 143, 0, 0, 216, 217, 146, 147, 148, 149, 150, 151, 151, 0, 218, 219, 220, 221]), (4, [222, 157, 158, 159, 0, 0, 0, 223, 161, 162, 224, 164, 165, 166, 167, 168, 169, 170, 223, 171, 172, 173, 225]), (9, [175, 176, 177, 177, 226, 227, 180, 228, 182, 0, 0, 183, 229, 185, 186, 230, 182, 188, 228, 182, 182, 0, 189]), (18, [90, 91, 92, 92, 18, 93, 21, 94, 0, 0, 95, 96, 231, 98, 99, 100, 94, 101, 0, 102, 103, 22, 104]), (5, [105, 106, 107, 107, 19, 0, 0, 0, 108, 109, 110, 111, 232, 113, 114, 107, 115, 116, 20, 117, 118, 119, 120]), (15, [121, 122, 123, 123, 0, 0, 124, 125, 126, 127, 128, 129, 233, 131, 132, 0, 125, 133, 125, 134, 135, 136, 137]), (7, [138, 139, 140, 140, 141, 142, 143, 0, 0, 144, 145, 146, 234, 148, 149, 150, 151, 151, 0, 152, 153, 154, 155]), (4, [222, 157, 158, 159, 0, 0, 0, 160, 161, 162, 224, 164, 165, 166, 167, 168, 169, 170, 160, 171, 172, 173, 225]), (9, [175, 176, 177, 177, 178, 227, 180, 228, 182, 0, 0, 183, 235, 185, 186, 230, 182, 188, 228, 182, 182, 0, 189]), (4, [236, 237, 158, 238, 0, 0, 0, 239, 240, 241, 242, 243, 244, 245, 246, 247, 24, 248, 249, 250, 251, 252, 253]), (2, [62, 254, 0, 0, 0, 255, 256, 66, 257, 68, 258, 70, 71, 72, 73, 259, 25, 256, 76, 77, 78, 79, 260]), (12, [52, 0, 0, 53, 261, 55, 26, 57, 52, 57, 52, 52, 0, 58, 59, 60, 52, 30, 57, 52, 52, 57, 52]), (18, [262, 263, 264, 264, 264, 264, 27, 94, 0, 0, 265, 266, 267, 268, 269, 270, 94, 271, 0, 272, 273, 29, 274]), (5, [275, 276, 277, 277, 277, 0, 0, 0, 278, 279, 280, 281, 282, 283, 284, 285, 115, 286, 28, 287, 288, 289, 290]), (7, [291, 292, 293, 293, 293, 293, 294, 0, 0, 295, 296, 297, 298, 299, 300, 301, 302, 303, 0, 304, 305, 306, 307]), (9, [308, 309, 310, 310, 310, 310, 311, 181, 182, 0, 0, 312, 313, 314, 315, 316, 182, 317, 181, 182, 182, 0, 318]), (6, [319, 320, 321, 321, 321, 322, 0, 323, 324, 325, 326, 327, 328, 329, 330, 331, 0, 0, 332, 333, 334, 335, 336]), (17, [337, 338, 339, 339, 339, 339, 339, 0, 0, 340, 341, 342, 343, 344, 345, 346, 347, 0, 348, 349, 350, 351, 352])]
private def br_1 : List (Nat × List Nat) := [(4, [353, 354, 158, 355, 0, 0, 0, 356, 357, 241, 358, 359, 360, 361, 362, 363, 33, 356, 249, 364, 365, 252, 366]), (2, [62, 367, 0, 0, 0, 255, 256, 368, 369, 68, 370, 70, 71, 72, 73, 259, 34, 368, 76, 77, 78, 79, 371]), (6, [372, 373, 374, 374, 374, 375, 0, 35, 376, 377, 378, 379, 380, 381, 382, 383, 0, 0, 384, 385, 386, 387, 388]), (12, [52, 0, 0, 53, 261, 55, 389, 57, 52, 57, 52, 52, 0, 58, 59, 60, 52, 36, 57, 52, 52, 57, 52]), (18, [390, 391, 392, 392, 392, 392, 392, 392, 0, 0, 393, 394, 395, 396, 397, 398, 94, 37, 0, 399, 400, 39, 401]), (5, [402, 403, 404, 404, 404, 0, 0, 0, 405, 406, 407, 408, 409, 410, 411, 412, 115, 413, 38, 414, 415, 416, 417]), (7, [418, 419, 420, 420, 420, 420, 421, 0, 0, 422, 423, 424, 425, 426, 427, 428, 302, 429, 0, 430, 431, 432, 433]), (9, [434, 435, 436, 436, 436, 436, 436, 436, 182, 0, 0, 437, 438, 439, 440, 441, 182, 442, 436, 443, 444, 0, 445])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(658773, 2482858), (658773, 2458280), (658781, 2425504), (658813, 2425472), (660821, 2484906), (658773, 2486954), (658773, 2482856), (658773, 2474664), (658781, 2458272), (1183101, 2949760), (658813, 3474048), (658773, 6677162), (2491132, 5840129), (4859222, 2464425), (2392748, 5971281), (4859230, 2431649), (2359996, 5971265), (4859262, 2431617), (4867414, 2472617), (4859222, 2480809), (4859230, 2464417), (2359996, 5971201), (2053, 8382458), (8198, 4129776), (2362021, 6022490), (658757, 2425520), (2361989, 6022522), (527621, 2556656), (2099717, 6284794), (3077, 4129776), (2052, 8386555), (4100, 8384507)]
private def lf_1 : List (Nat × Nat) := [(8196, 8380411), (16388, 8372219), (2394789, 5989722), (2493061, 5891450), (2361861, 6022650), (2624005, 5760506), (3148293, 5236218), (2099205, 6285306), (4196357, 4129776), (4859222, 2458281), (4859230, 2425505), (2359996, 5965121), (4859262, 2425473), (2491132, 5833985), (4867414, 2466473), (4859222, 2474665), (4859230, 2458273), (2359996, 5965057), (297133, 3867472), (303278, 8068945), (295084, 8068945), (2753372, 327840), (2753404, 327808), (298157, 3867472), (297132, 8066897), (299180, 3867472), (303276, 8068945), (311468, 8068945), (2753372, 360608), (426156, 7937873), (822445, 3343184), (1346733, 2818896)]
private def lf_2 : List (Nat × Nat) := [(4491437, 3867472), (34861, 4129744), (41006, 8331217), (32812, 8331217), (560941, 458960), (36397, 458960), (35885, 4129744), (34860, 8329169), (36908, 4129744), (41004, 8331217), (49196, 8331217), (393428, 7995179), (692013, 327888), (560685, 458960), (1084973, 458960), (2132013, 458960), (4229165, 4129744), (34829, 4129776), (40974, 8331249), (32780, 8331249), (692045, 327856), (52, 8388491), (560909, 458992), (36365, 458992), (35853, 4129776), (34828, 8329201), (36876, 4129776), (40972, 8331249), (49164, 8331249), (691981, 327920), (560653, 458992), (1084941, 458992)]
private def lf_3 : List (Nat × Nat) := [(2131981, 458992), (4229133, 4129776), (34989, 3867472), (41134, 8068945), (32940, 8068945), (823085, 196816), (2753372, 65696), (262204, 196800), (822573, 2294480), (36013, 3867472), (34988, 8066897), (37036, 3867472), (41132, 8068945), (49324, 8068945), (2753372, 98464), (262204, 196736), (560301, 3343184), (1084589, 2818896), (823085, 2293968), (4229293, 3867472), (2077, 458944), (8222, 458944), (20, 8388587), (28, 458944), (691565, 2425488), (2622236, 458944), (2097692, 458944), (3101, 458944), (2076, 458944), (4124, 458944), (8220, 458944), (16412, 458944)]
private def lf_4 : List (Nat × Nat) := [(32796, 458944), (426220, 7937809), (2753308, 327872), (2621980, 458944), (3146268, 458944), (2097180, 458944), (4196381, 458944), (6595758, 1776465), (303790, 5971281), (295596, 5971281), (2394285, 1770320), (658781, 328352), (2359484, 1770304), (658813, 328320), (2490620, 1639168), (297644, 5969233), (2394285, 1774416), (303788, 5971281), (311980, 5971281), (658781, 361120), (2359484, 1770240), (4498094, 1776977), (295085, 3867472), (296109, 3867472), (820397, 3343184), (1344685, 2818896), (4489389, 3867472), (32813, 4129744), (558893, 458960), (34349, 458960), (33837, 4129744), (689965, 327888)]
private def lf_5 : List (Nat × Nat) := [(558637, 458960), (1082925, 458960), (2129965, 458960), (4227117, 4129744), (32781, 4129776), (689997, 327856), (558861, 458992), (34317, 458992), (33805, 4129776), (689933, 327920), (558605, 458992), (1082893, 458992), (2129933, 458992), (4227085, 4129776), (32941, 3867472), (821037, 196816), (820525, 2294480), (33965, 3867472), (558253, 3343184), (1082541, 2818896), (821037, 2293968), (4227245, 3867472), (29, 458944), (689517, 2425488), (1053, 458944), (4194333, 458944), (2392237, 1770320), (656733, 328352), (656765, 328320), (2392237, 1774416), (656733, 361120), (299180, 8062801)]
private def lf_6 : List (Nat × Nat) := [(36908, 8325073), (36876, 8325105), (37036, 8062801), (299692, 5965137), (2077, 4129728), (8222, 4129728), (28, 4129728), (2362005, 6022506), (527645, 2556608), (2099733, 6284778), (3101, 4129728), (2076, 4129728), (4124, 4129728), (8220, 4129728), (16412, 4129728), (32796, 4129728), (658717, 2425536), (2361877, 6022634), (527389, 3605440), (1051677, 3081152), (2099221, 6285290), (4196381, 4129728), (8198, 4129728), (2491108, 5897499), (2491076, 5897499), (527621, 2556608), (3077, 4129728), (2523876, 5864731), (4196357, 4129728), (2523884, 5840145), (264381, 3867456), (270526, 8068929)]
private def lf_7 : List (Nat × Nat) := [(262332, 8068929), (265405, 3867456), (264380, 8066881), (266428, 3867456), (270524, 8068929), (278716, 8068929), (295100, 8068929), (393404, 7937857), (789693, 3343168), (1313981, 2818880), (4458685, 3867456), (2109, 4129728), (8254, 8331201), (60, 8331201), (528189, 458944), (3645, 458944), (3133, 4129728), (2108, 8329153), (4156, 4129728), (8252, 8331201), (16444, 8331201), (32828, 8331201), (659261, 327872), (527933, 458944), (1052221, 458944), (2099261, 458944), (4196413, 4129728), (2237, 3867456), (8382, 8068929), (188, 8068929), (790333, 196800), (789821, 2294464)]
private def lf_8 : List (Nat × Nat) := [(3261, 3867456), (2236, 8066881), (4284, 3867456), (8380, 8068929), (16572, 8068929), (32956, 8068929), (2753404, 65664), (131260, 7937857), (527549, 3343168), (1051837, 2818880), (790333, 2293952), (4196541, 3867456), (6563006, 1776449), (271038, 5971265), (262844, 5971265), (2361533, 1770304), (264892, 5969217), (2361533, 1774400), (271036, 5971265), (279228, 5971265), (295612, 5971265), (393916, 5840193), (4465342, 1776961), (2133, 8382378), (8318, 8331137), (92, 8331137), (124, 8331137), (2360060, 5971201), (4728190, 2562689), (2097788, 6233473), (4203646, 4135809), (2172, 8329089)]
private def lf_9 : List (Nat × Nat) := [(4180, 8384427), (8316, 8331137), (16508, 8331137), (32892, 8331137), (2359932, 5971329), (2622076, 5709185), (3146364, 5184897), (2097276, 6233985), (4202622, 4136833), (133245, 3998592), (139390, 3998592), (131196, 3998592), (2230869, 6153642), (134269, 3998592), (133244, 3998592), (135292, 3998592), (139388, 3998592), (147580, 3998592), (163964, 3998592), (2622396, 196608), (2493013, 5891498), (658557, 3474304), (1182845, 2950016), (2230357, 6154154), (4327549, 3998592), (2077, 4129664), (8222, 4129664), (28, 4129664), (2491028, 5897579), (527645, 2556544), (3101, 4129664), (2076, 4129664)]
private def lf_10 : List (Nat × Nat) := [(4124, 4129664), (8220, 4129664), (16412, 4129664), (32796, 4129664), (527389, 3605376), (1051677, 3081088), (4196381, 4129664), (8198, 4129664), (2491012, 5897595), (527621, 2556544), (3077, 4129664), (4196357, 4129664), (2173, 4129664), (8318, 4129664), (92, 4129664), (124, 4129664), (527741, 2556544), (2099797, 6284714), (3197, 4129664), (2172, 4129664), (4220, 4129664), (8316, 4129664), (16508, 4129664), (32892, 4129664), (2361941, 6022570), (527485, 3605376), (1051773, 3081088), (2099285, 6285226), (4196477, 4129664), (2491068, 5840193), (264445, 3867392), (270590, 8068865)]
private def lf_11 : List (Nat × Nat) := [(262396, 8068865), (265469, 3867392), (264444, 8066817), (266492, 3867392), (270588, 8068865), (278780, 8068865), (295164, 8068865), (789757, 3343104), (1314045, 2818816), (4458749, 3867392), (2109, 4129664), (8254, 8331137), (60, 8331137), (528189, 458880), (3645, 458880), (3133, 4129664), (2108, 8329089), (4156, 4129664), (8252, 8331137), (16444, 8331137), (32828, 8331137), (2362069, 6022442), (527933, 458880), (1052221, 458880), (2099261, 458880), (4196413, 4129664), (2301, 3867392), (8446, 8068865), (188, 8068865), (252, 8068865), (789821, 2294400), (3325, 3867392)]
private def lf_12 : List (Nat × Nat) := [(2300, 8066817), (4348, 3867392), (8444, 8068865), (16636, 8068865), (33020, 8068865), (790333, 196736), (527613, 3343104), (1051901, 2818816), (790333, 2293888), (4196605, 3867392), (6563070, 1776385), (271102, 5971201), (262908, 5971201), (264956, 5969153), (2361597, 1774336), (271100, 5971201), (279292, 5971201), (295676, 5971201), (2361597, 1770240), (787196, 5446913), (1311484, 4922625), (4465406, 1776897)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 40 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 40
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 21 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 21 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 2 16) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2053) (b := 8382458) sub' (by decide)
  · exact good_sound (a := 8198) (b := 4129776) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2362021) (b := 6022490) sub' (by decide)
  · exact good_sound (a := 658757) (b := 2425520) sub' (by decide)
  · exact good_sound (a := 2361989) (b := 6022522) sub' (by decide)
  · exact good_sound (a := 527621) (b := 2556656) sub' (by decide)
  · exact good_sound (a := 2099717) (b := 6284794) sub' (by decide)
  · exact good_sound (a := 3077) (b := 4129776) sub' (by decide)
  · exact good_sound (a := 2052) (b := 8386555) sub' (by decide)
  · exact good_sound (a := 4100) (b := 8384507) sub' (by decide)
  · exact good_sound (a := 8196) (b := 8380411) sub' (by decide)
  · exact good_sound (a := 16388) (b := 8372219) sub' (by decide)
  · exact good_sound (a := 2394789) (b := 5989722) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 2493061) (b := 5891450) sub' (by decide)
  · exact good_sound (a := 2361861) (b := 6022650) sub' (by decide)
  · exact good_sound (a := 2624005) (b := 5760506) sub' (by decide)
  · exact good_sound (a := 3148293) (b := 5236218) sub' (by decide)
  · exact good_sound (a := 2099205) (b := 6285306) sub' (by decide)
  · exact good_sound (a := 4196357) (b := 4129776) sub' (by decide)

private def g_s2 : Graph := extend g_0 21 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 24 (extend g_s2 4 16) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2077) (b := 4129728) sub' (by decide)
  · exact good_sound (a := 8222) (b := 4129728) sub' (by decide)
  · exact good_sound (a := 20) (b := 8388587) sub' (by decide)
  · exact good_sound (a := 28) (b := 4129728) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2362005) (b := 6022506) sub' (by decide)
  · exact good_sound (a := 527645) (b := 2556608) sub' (by decide)
  · exact good_sound (a := 2099733) (b := 6284778) sub' (by decide)
  · exact good_sound (a := 3101) (b := 4129728) sub' (by decide)
  · exact good_sound (a := 2076) (b := 4129728) sub' (by decide)
  · exact good_sound (a := 4124) (b := 4129728) sub' (by decide)
  · exact good_sound (a := 8220) (b := 4129728) sub' (by decide)
  · exact good_sound (a := 16412) (b := 4129728) sub' (by decide)
  · exact good_sound (a := 32796) (b := 4129728) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_2
  · exact good_sound (a := 658717) (b := 2425536) sub' (by decide)
  · exact good_sound (a := 2361877) (b := 6022634) sub' (by decide)
  · exact good_sound (a := 527389) (b := 3605440) sub' (by decide)
  · exact good_sound (a := 1051677) (b := 3081152) sub' (by decide)
  · exact good_sound (a := 2099221) (b := 6285290) sub' (by decide)
  · exact good_sound (a := 4196381) (b := 4129728) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 31 (extend g_0 21 8) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 21 17

private def g_s4 : Graph := extend g_s3 4 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 34 (extend g_s4 2 16) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2053) (b := 8382458) sub' (by decide)
  · exact good_sound (a := 8198) (b := 4129664) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2491108) (b := 5897499) sub' (by decide)
  · exact good_sound (a := 2491076) (b := 5897499) sub' (by decide)
  · exact good_sound (a := 2491012) (b := 5897595) sub' (by decide)
  · exact good_sound (a := 527621) (b := 2556544) sub' (by decide)
  · exact good_sound (a := 2099717) (b := 6284794) sub' (by decide)
  · exact good_sound (a := 3077) (b := 4129664) sub' (by decide)
  · exact good_sound (a := 2052) (b := 8386555) sub' (by decide)
  · exact good_sound (a := 4100) (b := 8384507) sub' (by decide)
  · exact good_sound (a := 8196) (b := 8380411) sub' (by decide)
  · exact good_sound (a := 16388) (b := 8372219) sub' (by decide)
  · exact good_sound (a := 2523876) (b := 5864731) sub' (by decide)
  · exact sound deg 6 34 _ sub' cert_4
  · exact good_sound (a := 2491012) (b := 5897595) sub' (by decide)
  · exact good_sound (a := 2361861) (b := 6022650) sub' (by decide)
  · exact good_sound (a := 2624005) (b := 5760506) sub' (by decide)
  · exact good_sound (a := 3148293) (b := 5236218) sub' (by decide)
  · exact good_sound (a := 2099205) (b := 6285306) sub' (by decide)
  · exact good_sound (a := 4196357) (b := 4129664) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2077) (b := 4129664) sub' (by decide)
  · exact good_sound (a := 8222) (b := 4129664) sub' (by decide)
  · exact good_sound (a := 20) (b := 8388587) sub' (by decide)
  · exact good_sound (a := 28) (b := 4129664) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2491028) (b := 5897579) sub' (by decide)
  · exact good_sound (a := 527645) (b := 2556544) sub' (by decide)
  · exact good_sound (a := 2099733) (b := 6284778) sub' (by decide)
  · exact good_sound (a := 3101) (b := 4129664) sub' (by decide)
  · exact good_sound (a := 2076) (b := 4129664) sub' (by decide)
  · exact good_sound (a := 4124) (b := 4129664) sub' (by decide)
  · exact good_sound (a := 8220) (b := 4129664) sub' (by decide)
  · exact good_sound (a := 16412) (b := 4129664) sub' (by decide)
  · exact good_sound (a := 32796) (b := 4129664) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2491028) (b := 5897579) sub' (by decide)
  · exact good_sound (a := 2361877) (b := 6022634) sub' (by decide)
  · exact good_sound (a := 527389) (b := 3605376) sub' (by decide)
  · exact good_sound (a := 1051677) (b := 3081088) sub' (by decide)
  · exact good_sound (a := 2099221) (b := 6285290) sub' (by decide)
  · exact good_sound (a := 4196381) (b := 4129664) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 658773) (b := 2482858) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 658773) (b := 2458280) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 658781) (b := 2425504) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 658813) (b := 2425472) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_3
  · exact good_sound (a := 658813) (b := 2425472) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 660821) (b := 2484906) sub' (by decide)
  · exact good_sound (a := 658773) (b := 2486954) sub' (by decide)
  · exact good_sound (a := 658773) (b := 2482856) sub' (by decide)
  · exact good_sound (a := 658773) (b := 2474664) sub' (by decide)
  · exact good_sound (a := 658781) (b := 2458272) sub' (by decide)
  · exact good_sound (a := 658813) (b := 2425472) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 658813) (b := 2425472) sub' (by decide)
  · exact good_sound (a := 1183101) (b := 2949760) sub' (by decide)
  · exact good_sound (a := 658813) (b := 3474048) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 658773) (b := 6677162) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30521

theorem PEqualNP.Outside.L_lib_30521 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [6, 7], [16, 17], [8, 18], [19, 20], [10, 21], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [7, 8, 17], [7, 8], [8, 9], [9, 10, 20], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30521.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

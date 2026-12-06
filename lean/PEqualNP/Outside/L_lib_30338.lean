import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30338

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 15 ∧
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
  a.testBit 2 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [0, 70, 1, 70, 6, 70, 0, 11, 43, 71, 70, 70, 70, 0, 72, 70]), (12, [73, 73, 2, 73, 0, 0, 74, 73, 73, 73, 73, 73, 0, 5, 75, 73]), (10, [76, 76, 0, 0, 77, 78, 79, 76, 76, 76, 0, 3, 4, 80, 81, 76]), (3, [82, 83, 84, 0, 0, 85, 86, 87, 88, 89, 83, 0, 90, 91, 92, 83]), (11, [93, 94, 95, 95, 0, 96, 97, 98, 99, 100, 94, 0, 0, 101, 102, 94]), (5, [103, 104, 105, 104, 105, 0, 0, 106, 107, 108, 104, 104, 104, 0, 109, 104]), (12, [73, 73, 7, 73, 0, 0, 74, 73, 73, 73, 73, 73, 0, 10, 75, 73]), (10, [76, 76, 0, 0, 77, 77, 79, 76, 76, 76, 0, 8, 9, 77, 81, 76]), (3, [82, 83, 84, 0, 0, 110, 111, 87, 88, 89, 83, 0, 90, 112, 113, 83]), (11, [93, 94, 95, 95, 0, 114, 115, 98, 99, 100, 94, 0, 0, 116, 117, 94]), (5, [103, 104, 105, 104, 105, 0, 0, 106, 107, 108, 104, 104, 104, 0, 109, 104]), (12, [118, 119, 12, 119, 0, 0, 120, 15, 26, 121, 119, 119, 0, 42, 122, 119]), (10, [123, 124, 0, 0, 77, 78, 125, 126, 126, 127, 0, 13, 14, 80, 128, 124]), (3, [82, 129, 84, 0, 0, 110, 130, 87, 88, 89, 129, 0, 90, 112, 131, 129]), (11, [93, 132, 95, 95, 0, 114, 133, 98, 99, 100, 132, 0, 0, 116, 134, 132]), (5, [16, 104, 135, 104, 135, 0, 0, 21, 136, 137, 104, 104, 104, 0, 109, 104]), (0, [0, 0, 138, 17, 139, 140, 141, 0, 142, 143, 18, 19, 20, 144, 145, 146]), (10, [123, 147, 0, 0, 148, 149, 150, 151, 152, 153, 0, 154, 155, 156, 157, 147]), (1, [158, 0, 0, 159, 160, 161, 162, 163, 164, 165, 0, 166, 167, 168, 169, 170]), (3, [171, 172, 173, 0, 0, 174, 175, 176, 177, 178, 179, 0, 180, 181, 182, 183]), (11, [184, 185, 186, 186, 0, 187, 188, 189, 190, 191, 192, 0, 0, 193, 194, 195]), (0, [0, 0, 196, 22, 197, 140, 198, 0, 199, 200, 23, 24, 25, 201, 202, 203]), (10, [204, 205, 0, 0, 206, 149, 207, 208, 209, 210, 0, 211, 212, 213, 214, 205]), (1, [215, 0, 0, 216, 217, 161, 218, 219, 220, 221, 0, 222, 223, 224, 225, 226]), (3, [227, 172, 173, 0, 0, 228, 229, 176, 177, 178, 179, 0, 230, 181, 231, 232]), (11, [233, 185, 186, 186, 0, 234, 235, 189, 190, 191, 192, 0, 0, 193, 236, 237]), (5, [27, 104, 135, 104, 135, 0, 0, 32, 37, 238, 104, 104, 104, 0, 109, 104]), (10, [123, 239, 0, 0, 240, 241, 242, 243, 28, 244, 0, 30, 31, 245, 246, 239]), (0, [0, 0, 152, 152, 152, 152, 209, 0, 247, 248, 29, 249, 250, 251, 252, 146]), (1, [158, 0, 0, 253, 254, 161, 162, 163, 164, 165, 0, 255, 256, 168, 169, 170]), (3, [82, 257, 84, 0, 0, 258, 259, 87, 88, 89, 257, 0, 260, 112, 261, 257]), (11, [93, 262, 95, 95, 0, 263, 264, 98, 99, 100, 262, 0, 0, 116, 265, 262])]
private def br_1 : List (Nat × List Nat) := [(10, [204, 124, 0, 0, 240, 241, 207, 243, 33, 127, 0, 35, 36, 266, 128, 124]), (0, [0, 0, 209, 209, 209, 209, 209, 0, 247, 248, 34, 267, 268, 269, 270, 203]), (1, [215, 0, 0, 271, 254, 161, 218, 219, 220, 221, 0, 272, 273, 224, 225, 226]), (3, [82, 129, 84, 0, 0, 274, 229, 87, 88, 89, 129, 0, 260, 112, 131, 129]), (11, [93, 132, 95, 95, 0, 275, 235, 98, 99, 100, 132, 0, 0, 116, 134, 132]), (10, [276, 276, 0, 0, 240, 241, 277, 276, 38, 278, 0, 40, 41, 279, 280, 276]), (0, [0, 0, 209, 209, 209, 209, 281, 0, 247, 248, 39, 267, 268, 282, 283, 284]), (1, [285, 0, 0, 271, 254, 161, 286, 285, 220, 287, 0, 272, 273, 288, 289, 285]), (3, [82, 290, 84, 0, 0, 291, 292, 87, 88, 89, 290, 0, 260, 112, 293, 290]), (11, [93, 294, 95, 95, 0, 295, 296, 98, 99, 100, 294, 0, 0, 116, 297, 294]), (5, [103, 104, 105, 104, 105, 0, 0, 106, 107, 108, 104, 104, 104, 0, 109, 104]), (12, [298, 119, 44, 119, 0, 0, 299, 298, 47, 121, 119, 119, 0, 69, 122, 119]), (10, [300, 124, 0, 0, 77, 78, 301, 300, 126, 127, 0, 45, 46, 80, 128, 124]), (3, [82, 129, 84, 0, 0, 302, 303, 87, 88, 89, 129, 0, 90, 304, 131, 129]), (11, [93, 132, 95, 95, 0, 305, 306, 98, 99, 100, 132, 0, 0, 307, 134, 132]), (5, [48, 104, 135, 104, 135, 0, 0, 56, 61, 238, 104, 104, 104, 0, 109, 104]), (10, [300, 239, 0, 0, 240, 241, 242, 300, 49, 244, 0, 54, 55, 245, 246, 239]), (7, [308, 0, 308, 308, 308, 308, 309, 0, 0, 50, 53, 310, 311, 312, 313, 314]), (8, [51, 315, 0, 316, 317, 318, 319, 52, 0, 0, 315, 320, 321, 322, 323, 315]), (14, [0, 324, 325, 325, 325, 325, 325, 326, 327, 328, 329, 330, 331, 332, 0, 0]), (14, [0, 324, 325, 325, 325, 325, 325, 333, 327, 328, 329, 330, 331, 332, 0, 0]), (1, [334, 0, 0, 335, 254, 336, 337, 334, 338, 339, 0, 340, 341, 342, 343, 344]), (3, [82, 257, 84, 0, 0, 258, 259, 87, 88, 89, 257, 0, 260, 304, 261, 257]), (11, [93, 262, 95, 95, 0, 263, 264, 98, 99, 100, 262, 0, 0, 307, 265, 262]), (10, [204, 124, 0, 0, 240, 241, 207, 300, 57, 127, 0, 59, 60, 266, 128, 124]), (0, [0, 0, 209, 209, 209, 209, 209, 0, 345, 346, 58, 267, 268, 269, 270, 203]), (1, [215, 0, 0, 271, 254, 161, 218, 219, 220, 221, 0, 272, 273, 347, 225, 226]), (3, [82, 129, 84, 0, 0, 274, 229, 87, 88, 89, 129, 0, 260, 304, 131, 129]), (11, [93, 132, 95, 95, 0, 275, 235, 98, 99, 100, 132, 0, 0, 307, 134, 132]), (10, [276, 276, 0, 0, 240, 241, 277, 276, 62, 278, 0, 67, 68, 279, 280, 276]), (7, [348, 0, 309, 309, 309, 309, 349, 0, 0, 63, 66, 350, 351, 352, 353, 348]), (8, [64, 354, 0, 355, 356, 318, 357, 65, 0, 0, 354, 358, 359, 360, 361, 354])]
private def br_2 : List (Nat × List Nat) := [(14, [0, 324, 325, 325, 325, 325, 325, 326, 327, 328, 329, 330, 331, 332, 0, 0]), (14, [0, 324, 325, 325, 325, 325, 325, 333, 327, 328, 329, 330, 331, 332, 0, 0]), (1, [285, 0, 0, 362, 254, 336, 286, 285, 363, 287, 0, 364, 365, 288, 289, 285]), (3, [82, 290, 84, 0, 0, 291, 292, 87, 88, 89, 290, 0, 260, 304, 293, 290]), (11, [93, 294, 95, 95, 0, 295, 296, 98, 99, 100, 294, 0, 0, 307, 297, 294]), (5, [103, 104, 105, 104, 105, 0, 0, 106, 107, 108, 104, 104, 104, 0, 109, 104])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(469, 48170), (469, 48682), (469, 64554), (8244, 40843), (8244, 57291), (8244, 57227), (8252, 34691), (6156, 59379), (6156, 59363), (8252, 51139), (6156, 59331), (8252, 51075), (397, 64626), (8244, 34699), (12, 65523), (8236, 57299), (8244, 51147), (396, 64627), (268, 64755), (524, 64755), (4108, 61427), (8204, 57331), (8244, 51083), (2445, 62578), (8244, 36747), (2060, 63475), (10284, 55251), (8244, 53195), (2444, 62579), (2316, 62707), (2572, 62707), (10252, 55283)]
private def lf_1 : List (Nat × Nat) := [(8244, 53131), (437, 64586), (469, 39978), (52, 65483), (436, 64587), (308, 64715), (564, 64715), (469, 56362), (8621, 56402), (461, 48178), (8589, 56434), (16781, 48178), (10669, 54354), (2509, 46130), (10637, 54386), (18829, 46130), (8628, 39947), (501, 39946), (8629, 56394), (501, 40458), (501, 56330), (8636, 33795), (509, 33794), (8637, 50242), (6156, 34691), (509, 34306), (509, 50178), (501, 33802), (8629, 50250), (501, 50186), (501, 35850), (8629, 52298)]
private def lf_2 : List (Nat × Nat) := [(501, 52234), (52, 40843), (308, 40075), (564, 40075), (53, 40842), (14510, 49233), (6286, 57441), (8382, 49217), (309, 40074), (565, 40074), (6286, 57409), (8382, 49153), (8382, 32769), (61, 33794), (6189, 50258), (93, 42914), (61, 50242), (61, 34690), (61, 34562), (61, 34306), (61, 40834), (61, 38786), (61, 59330), (61, 50178), (8636, 32771), (1077, 39818), (7213, 49234), (1117, 41890), (1085, 49218), (1085, 33666), (1085, 33538), (1085, 33282)]
private def lf_3 : List (Nat × Nat) := [(1085, 39810), (1085, 37762), (1085, 58306), (1085, 49154), (1085, 32770), (8628, 33803), (14, 63601), (12, 63601), (8366, 55377), (2101, 50250), (142, 63601), (268, 63601), (524, 63601), (1036, 63601), (12462, 51281), (8334, 55409), (2101, 50186), (2101, 33802), (8628, 35851), (2062, 61553), (2060, 61553), (10414, 53329), (4149, 52298), (2190, 61553), (2316, 61553), (2572, 61553), (3084, 61553), (10382, 53361), (4149, 52234), (4149, 35850), (117, 40842), (6318, 49233)]
private def lf_4 : List (Nat × Nat) := [(190, 49217), (373, 40074), (629, 40074), (190, 57409), (190, 49153), (190, 32769), (444, 33795), (125, 33794), (6572, 50259), (444, 50243), (125, 34690), (125, 34562), (125, 34306), (125, 40834), (125, 38786), (125, 42882), (125, 50178), (444, 32771), (1141, 39818), (6572, 49235), (444, 49219), (1149, 33666), (1149, 33538), (1149, 33282), (1149, 39810), (1149, 37762), (1149, 41858), (1149, 49154), (1149, 32770), (436, 33803), (174, 55377), (436, 50251)]
private def lf_5 : List (Nat × Nat) := [(4270, 51281), (2165, 50186), (2165, 33802), (436, 35851), (2222, 53329), (436, 52299), (4213, 52234), (4213, 35850), (469, 40490), (445, 33794), (6412, 58611), (6412, 58595), (445, 50242), (6412, 33923), (445, 34306), (445, 58434), (445, 50178), (341, 48298), (597, 48298), (2109, 34562), (4157, 34562), (8253, 34562), (16445, 34562), (1077, 39690), (6412, 57587), (1085, 39682), (1085, 37634), (437, 33802), (429, 56402), (437, 50250), (4364, 60659), (437, 50186)]
private def lf_6 : List (Nat × Nat) := [(437, 35850), (2477, 54354), (437, 52298), (437, 52234), (444, 58435), (2173, 34562), (4221, 34562), (8317, 34562), (16509, 34562), (1141, 39690), (1149, 39682), (1149, 37634), (428, 56403), (2476, 54355), (316, 33923), (316, 50371), (316, 34435), (316, 58563), (316, 50307), (316, 49217), (316, 57409), (316, 49153), (316, 32769), (316, 32899), (316, 49347), (316, 33411), (316, 57539), (316, 49283), (308, 33931), (300, 56531), (308, 50379), (308, 50315)]
private def lf_7 : List (Nat × Nat) := [(308, 35979), (2348, 54483), (308, 52427), (308, 52363), (8500, 40075), (8500, 56523), (8508, 33923), (8508, 50371), (8492, 56531), (8500, 50379), (8460, 56563), (10540, 54483), (8500, 52427), (10508, 54515), (189, 34562), (253, 34562), (2237, 34562), (4285, 34562), (8381, 34562), (16573, 34562), (8508, 32897), (701, 34050), (693, 40202), (6829, 50514), (733, 42274), (701, 50498), (701, 40194), (701, 38146), (701, 58690), (701, 50434), (16510, 33153), (16508, 34691)]
private def lf_8 : List (Nat × Nat) := [(17148, 34051), (16724, 48811), (17020, 34179), (17532, 33153), (18556, 34691), (20604, 34691), (24700, 34691), (16852, 48171), (8508, 32899), (1205, 39690), (1245, 41762), (445, 49218), (1213, 33538), (445, 33282), (1213, 39682), (1213, 37634), (445, 57410), (445, 49154), (445, 32770), (341, 40106), (597, 40106), (1149, 41730), (316, 32897), (316, 49345), (2301, 34562), (4349, 34562), (316, 57537), (316, 49281), (765, 34050), (757, 40202), (15021, 50514), (8893, 50498)]
private def lf_9 : List (Nat × Nat) := [(765, 40194), (765, 38146), (765, 42242), (765, 50434), (1269, 39690), (1277, 33538), (1277, 39682), (1277, 37634)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 70 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 70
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
private theorem cert_0 : check 4 1 (extend g_0 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 6 (extend g_0 13 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 12 (extend g_s1 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 15 (extend g_s1 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 26 (extend g_s1 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 42 (extend g_s1 12 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8628) (b := 39947) sub' (by decide)
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)
  · exact sound deg 3 12 _ sub' cert_2
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8629) (b := 56394) sub' (by decide)
  · exact sound deg 4 15 _ sub' cert_3
  · exact sound deg 5 26 _ sub' cert_4
  · exact good_sound (a := 501) (b := 40458) sub' (by decide)
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 42 _ sub' cert_5
  · exact good_sound (a := 501) (b := 56330) sub' (by decide)
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)

private def g_s2 : Graph := extend g_0 13 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 44 (extend g_s2 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 47 (extend g_s2 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 69 (extend g_s2 12 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8500) (b := 40075) sub' (by decide)
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)
  · exact sound deg 3 44 _ sub' cert_6
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8500) (b := 56523) sub' (by decide)
  · exact good_sound (a := 8500) (b := 40075) sub' (by decide)
  · exact sound deg 6 47 _ sub' cert_7
  · exact good_sound (a := 501) (b := 40458) sub' (by decide)
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 69 _ sub' cert_8
  · exact good_sound (a := 501) (b := 56330) sub' (by decide)
  · exact good_sound (a := 501) (b := 39946) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 469) (b := 48170) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 469) (b := 48170) sub' (by decide)
  · exact sound deg 4 6 _ sub' cert_1
  · exact good_sound (a := 469) (b := 48170) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact node_2 deg sub'
  · exact good_sound (a := 469) (b := 48682) sub' (by decide)
  · exact good_sound (a := 469) (b := 48170) sub' (by decide)
  · exact good_sound (a := 469) (b := 48170) sub' (by decide)
  · exact good_sound (a := 469) (b := 48170) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 469) (b := 64554) sub' (by decide)
  · exact good_sound (a := 469) (b := 48170) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30338

theorem PEqualNP.Outside.L_lib_30338 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30338.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

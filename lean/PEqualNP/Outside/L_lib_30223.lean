import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30223

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 13 ∧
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
  a.testBit 5 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [113, 1, 113, 45, 113, 0, 0, 113, 113, 113, 113, 72, 0, 113]), (4, [114, 2, 114, 13, 0, 0, 20, 114, 114, 114, 114, 31, 0, 114]), (5, [3, 115, 4, 116, 7, 0, 0, 117, 118, 119, 8, 120, 121, 0]), (6, [0, 0, 122, 123, 124, 125, 0, 126, 127, 128, 129, 130, 131, 132]), (1, [133, 0, 0, 0, 134, 5, 133, 133, 133, 133, 135, 6, 136, 133]), (11, [137, 137, 138, 137, 0, 0, 137, 137, 137, 137, 138, 0, 139, 137]), (3, [140, 141, 142, 0, 0, 142, 141, 143, 144, 145, 146, 0, 147, 141]), (11, [148, 148, 148, 148, 0, 0, 148, 148, 148, 148, 148, 0, 149, 148]), (11, [150, 150, 150, 150, 0, 0, 150, 150, 150, 150, 9, 0, 151, 150]), (1, [152, 0, 0, 0, 153, 138, 138, 154, 155, 156, 10, 12, 157, 152]), (6, [0, 0, 158, 123, 159, 125, 0, 160, 161, 162, 11, 130, 163, 164]), (10, [165, 166, 165, 0, 0, 167, 168, 165, 165, 165, 0, 169, 170, 165]), (3, [171, 172, 171, 0, 0, 173, 172, 171, 171, 171, 171, 0, 174, 171]), (1, [14, 0, 0, 0, 16, 175, 175, 176, 177, 178, 18, 179, 180, 19]), (5, [15, 115, 133, 181, 182, 0, 0, 117, 118, 119, 152, 120, 121, 0]), (6, [0, 0, 183, 184, 184, 125, 0, 185, 186, 187, 188, 184, 189, 190]), (5, [191, 115, 134, 116, 17, 0, 0, 117, 118, 119, 192, 120, 121, 0]), (11, [148, 148, 148, 148, 0, 0, 148, 148, 148, 148, 148, 0, 149, 148]), (10, [165, 193, 165, 0, 0, 193, 193, 165, 165, 165, 0, 194, 195, 165]), (5, [196, 115, 133, 181, 182, 0, 0, 117, 118, 119, 152, 120, 121, 0]), (5, [21, 115, 22, 116, 25, 0, 0, 117, 118, 119, 26, 120, 121, 0]), (6, [0, 0, 122, 123, 124, 125, 0, 126, 127, 128, 129, 130, 131, 132]), (1, [133, 0, 0, 0, 134, 23, 133, 133, 133, 133, 135, 24, 136, 133]), (11, [137, 137, 138, 137, 0, 0, 137, 137, 137, 137, 138, 0, 139, 137]), (3, [140, 141, 142, 0, 0, 142, 141, 143, 144, 145, 146, 0, 147, 141]), (11, [148, 148, 148, 148, 0, 0, 148, 148, 148, 148, 148, 0, 149, 148]), (11, [150, 150, 150, 150, 0, 0, 150, 150, 150, 150, 27, 0, 151, 150]), (1, [152, 0, 0, 0, 153, 138, 138, 154, 155, 156, 28, 30, 157, 152]), (6, [0, 0, 158, 123, 159, 125, 0, 160, 161, 162, 29, 130, 197, 164]), (10, [165, 166, 165, 0, 0, 167, 168, 165, 165, 165, 0, 169, 198, 165]), (3, [171, 172, 171, 0, 0, 173, 172, 171, 171, 171, 171, 0, 174, 171]), (3, [32, 199, 34, 0, 0, 199, 199, 200, 201, 202, 38, 0, 203, 44])]
private def br_1 : List (Nat × List Nat) := [(5, [33, 115, 141, 116, 204, 0, 0, 117, 118, 119, 172, 120, 121, 0]), (6, [0, 0, 205, 123, 206, 125, 0, 207, 208, 209, 210, 206, 211, 212]), (1, [35, 0, 0, 0, 213, 175, 175, 176, 177, 178, 214, 171, 180, 37]), (5, [36, 115, 215, 215, 204, 0, 0, 117, 118, 119, 172, 120, 121, 0]), (6, [0, 0, 183, 183, 216, 125, 0, 185, 186, 187, 183, 216, 189, 190]), (5, [217, 115, 215, 215, 204, 0, 0, 117, 118, 119, 172, 120, 121, 0]), (1, [39, 0, 0, 0, 213, 175, 175, 176, 177, 178, 41, 171, 180, 43]), (5, [40, 115, 133, 181, 204, 0, 0, 117, 118, 119, 218, 120, 121, 0]), (6, [0, 0, 183, 188, 216, 125, 0, 185, 186, 187, 188, 216, 189, 190]), (5, [219, 115, 135, 116, 204, 0, 0, 117, 118, 119, 42, 120, 121, 0]), (10, [165, 193, 165, 0, 0, 167, 193, 165, 165, 165, 0, 220, 195, 165]), (5, [196, 115, 133, 181, 204, 0, 0, 117, 118, 119, 218, 120, 121, 0]), (5, [221, 115, 141, 116, 204, 0, 0, 117, 118, 119, 172, 120, 121, 0]), (4, [114, 46, 114, 52, 0, 0, 59, 114, 114, 114, 114, 66, 0, 114]), (5, [47, 115, 48, 116, 49, 0, 0, 117, 118, 119, 50, 120, 121, 0]), (6, [0, 0, 122, 222, 124, 125, 0, 126, 127, 128, 129, 130, 131, 132]), (1, [133, 0, 0, 0, 134, 223, 133, 133, 133, 133, 135, 224, 136, 133]), (11, [148, 148, 148, 148, 0, 0, 148, 148, 148, 148, 148, 0, 149, 148]), (1, [152, 0, 0, 0, 192, 223, 223, 225, 226, 227, 51, 224, 228, 152]), (10, [165, 229, 165, 0, 0, 167, 229, 165, 165, 165, 0, 230, 198, 165]), (1, [53, 0, 0, 0, 55, 223, 223, 225, 226, 227, 57, 224, 180, 58]), (5, [54, 115, 133, 181, 182, 0, 0, 117, 118, 119, 152, 120, 121, 0]), (6, [0, 0, 183, 184, 184, 125, 0, 185, 186, 187, 188, 184, 184, 190]), (5, [191, 115, 134, 116, 56, 0, 0, 117, 118, 119, 192, 120, 121, 0]), (11, [148, 148, 148, 148, 0, 0, 148, 148, 148, 148, 148, 0, 149, 148]), (10, [165, 229, 165, 0, 0, 229, 229, 165, 165, 165, 0, 230, 195, 165]), (5, [196, 115, 133, 181, 182, 0, 0, 117, 118, 119, 152, 120, 121, 0]), (5, [60, 115, 62, 116, 63, 0, 0, 117, 118, 119, 64, 120, 121, 0]), (1, [61, 0, 0, 0, 191, 223, 196, 231, 232, 233, 219, 224, 234, 196]), (6, [0, 0, 183, 184, 184, 125, 0, 185, 186, 187, 188, 184, 184, 190]), (1, [133, 0, 0, 0, 134, 223, 133, 133, 133, 133, 135, 224, 136, 133]), (11, [148, 148, 148, 148, 0, 0, 148, 148, 148, 148, 148, 0, 149, 148])]
private def br_2 : List (Nat × List Nat) := [(1, [152, 0, 0, 0, 192, 223, 223, 225, 226, 227, 65, 224, 228, 152]), (10, [165, 229, 165, 0, 0, 167, 229, 165, 165, 165, 0, 230, 198, 165]), (1, [67, 0, 0, 0, 69, 223, 223, 225, 226, 227, 70, 224, 180, 71]), (5, [68, 115, 133, 181, 182, 0, 0, 117, 118, 119, 152, 120, 121, 0]), (6, [0, 0, 183, 184, 184, 125, 0, 185, 186, 187, 188, 184, 184, 190]), (3, [213, 199, 213, 0, 0, 199, 199, 213, 213, 213, 213, 0, 235, 213]), (10, [165, 229, 165, 0, 0, 229, 229, 165, 165, 165, 0, 230, 195, 165]), (5, [196, 115, 133, 181, 182, 0, 0, 117, 118, 119, 152, 120, 121, 0]), (4, [114, 73, 114, 81, 0, 0, 88, 114, 114, 114, 114, 98, 0, 114]), (5, [74, 115, 75, 116, 77, 0, 0, 117, 118, 119, 78, 120, 121, 0]), (6, [0, 0, 122, 222, 124, 125, 0, 126, 127, 128, 129, 236, 131, 132]), (1, [133, 0, 0, 0, 134, 223, 133, 133, 133, 133, 135, 76, 136, 133]), (3, [140, 141, 142, 0, 0, 142, 141, 143, 144, 145, 146, 0, 147, 141]), (3, [204, 204, 204, 0, 0, 237, 204, 204, 204, 204, 204, 0, 238, 204]), (3, [172, 237, 172, 0, 0, 237, 237, 239, 240, 241, 79, 0, 174, 172]), (1, [218, 0, 0, 0, 213, 223, 223, 225, 226, 227, 80, 171, 242, 218]), (10, [165, 229, 165, 0, 0, 167, 229, 165, 165, 165, 0, 220, 198, 165]), (1, [82, 0, 0, 0, 84, 223, 223, 225, 226, 227, 86, 179, 180, 87]), (5, [83, 115, 133, 181, 182, 0, 0, 117, 118, 119, 152, 120, 121, 0]), (6, [0, 0, 183, 184, 184, 125, 0, 185, 186, 187, 188, 184, 184, 190]), (3, [213, 237, 213, 0, 0, 237, 237, 213, 213, 213, 213, 0, 85, 213]), (5, [191, 243, 134, 116, 238, 0, 0, 244, 245, 246, 174, 120, 121, 0]), (10, [165, 229, 165, 0, 0, 229, 229, 165, 165, 165, 0, 194, 195, 165]), (5, [196, 115, 133, 181, 182, 0, 0, 117, 118, 119, 152, 120, 121, 0]), (5, [89, 115, 92, 116, 94, 0, 0, 117, 118, 119, 95, 120, 121, 0]), (1, [90, 0, 0, 0, 191, 223, 196, 231, 232, 233, 219, 91, 234, 196]), (6, [0, 0, 183, 184, 216, 125, 0, 185, 186, 187, 188, 216, 216, 190]), (3, [140, 221, 140, 0, 0, 140, 221, 140, 247, 248, 249, 0, 250, 221]), (1, [133, 0, 0, 0, 134, 223, 133, 133, 133, 133, 135, 93, 136, 133]), (3, [140, 141, 142, 0, 0, 142, 141, 143, 144, 145, 146, 0, 147, 141]), (3, [204, 204, 204, 0, 0, 237, 204, 204, 204, 204, 204, 0, 238, 204]), (3, [172, 237, 172, 0, 0, 237, 237, 239, 240, 241, 96, 0, 174, 172])]
private def br_3 : List (Nat × List Nat) := [(1, [218, 0, 0, 0, 213, 223, 223, 225, 226, 227, 97, 171, 242, 218]), (10, [165, 229, 165, 0, 0, 167, 229, 165, 165, 165, 0, 220, 198, 165]), (3, [99, 237, 102, 0, 0, 237, 237, 239, 240, 241, 106, 0, 203, 112]), (5, [100, 115, 141, 116, 204, 0, 0, 117, 118, 119, 172, 120, 121, 0]), (1, [101, 0, 0, 0, 140, 223, 217, 251, 252, 253, 254, 140, 140, 217]), (6, [0, 0, 183, 184, 216, 125, 0, 185, 186, 187, 188, 216, 216, 190]), (1, [103, 0, 0, 0, 213, 223, 223, 225, 226, 227, 214, 171, 180, 105]), (5, [104, 115, 215, 215, 204, 0, 0, 117, 118, 119, 172, 120, 121, 0]), (6, [0, 0, 183, 183, 216, 125, 0, 185, 186, 187, 183, 216, 216, 190]), (5, [217, 115, 215, 215, 204, 0, 0, 117, 118, 119, 172, 120, 121, 0]), (1, [107, 0, 0, 0, 213, 223, 223, 225, 226, 227, 109, 171, 180, 111]), (5, [108, 115, 133, 181, 204, 0, 0, 117, 118, 119, 218, 120, 121, 0]), (6, [0, 0, 183, 188, 216, 125, 0, 185, 186, 187, 188, 216, 216, 190]), (5, [219, 115, 135, 116, 204, 0, 0, 117, 118, 119, 110, 120, 121, 0]), (10, [165, 229, 165, 0, 0, 167, 229, 165, 165, 165, 0, 220, 195, 165]), (5, [196, 115, 133, 181, 204, 0, 0, 117, 118, 119, 218, 120, 121, 0]), (5, [221, 115, 141, 116, 204, 0, 0, 117, 118, 119, 172, 120, 121, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2154, 14229), (2154, 10133), (2090, 14293), (2088, 14295), (2218, 14165), (2346, 14037), (2602, 13781), (2080, 14303), (4128, 12255), (2219, 13396), (2152, 14231), (2223, 12368), (96, 16287), (2347, 14036), (2219, 14164), (2219, 13908), (2223, 13392), (2144, 14239), (191, 12352), (191, 8256), (60, 9155), (2092, 13267), (2092, 14291), (60, 13251), (1076, 11211), (98, 12173), (1076, 15307), (173, 14418), (1076, 9163), (44, 15315), (172, 15187), (300, 15059)]
private def lf_1 : List (Nat × Nat) := [(556, 14803), (1068, 15315), (4140, 11219), (48, 12239), (48, 16335), (1072, 11215), (1072, 15311), (1072, 9155), (114, 12173), (226, 12045), (354, 11917), (610, 11661), (4194, 12173), (2156, 14227), (112, 12175), (2284, 14099), (2412, 13971), (2668, 13715), (4192, 12191), (1072, 8256), (122, 10117), (1058, 15325), (1056, 15327), (1120, 15263), (122, 12165), (5216, 11167), (2146, 10125), (1072, 9167), (1064, 15315), (1072, 13263), (98, 12189), (226, 12061)]
private def lf_2 : List (Nat × Nat) := [(354, 11933), (610, 11677), (2146, 10141), (4194, 12189), (56, 9155), (48, 9155), (163, 15452), (163, 14424), (291, 16092), (163, 16220), (163, 15964), (163, 15448), (163, 12352), (163, 8256), (2221, 12370), (3112, 13267), (1122, 11165), (3170, 9117), (5218, 11165), (189, 8258), (4192, 12175), (5152, 11231), (106, 12181), (234, 12053), (362, 11925), (618, 11669), (4202, 12181), (48, 10191), (171, 15444), (171, 14416), (299, 16084), (171, 16212)]
private def lf_3 : List (Nat × Nat) := [(171, 15956), (171, 15440), (171, 12352), (171, 8256), (114, 10125), (1138, 9101), (44, 9155), (163, 14416), (173, 8258), (1064, 9155), (2221, 13394), (3104, 13279), (1205, 8266), (2152, 10135), (98, 16285), (2146, 14237), (226, 16157), (354, 16029), (610, 15773), (1072, 13251), (1122, 15261), (3170, 13213), (317, 8898), (189, 9026), (189, 8770), (189, 12354), (114, 14221), (2144, 10143), (106, 16277), (48, 14287), (234, 16149), (362, 16021)]
private def lf_4 : List (Nat × Nat) := [(618, 15765), (4194, 10125), (50, 14285), (178, 14157), (306, 14029), (562, 13773), (429, 14418), (685, 14418), (1197, 14418), (4269, 10322), (301, 8898), (173, 9026), (173, 8770), (173, 15442)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 113 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 113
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

private def g_s1 : Graph := extend g_0 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 13 (extend g_s1 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 20 (extend g_s1 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 31 (extend g_s1 4 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 4 13 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 20 _ sub' cert_2
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 5 31 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)

private def g_s2 : Graph := extend g_0 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 46 (extend g_s2 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 52 (extend g_s2 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 59 (extend g_s2 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 66 (extend g_s2 4 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 4 46 _ sub' cert_4
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 4 52 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 59 _ sub' cert_6
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 4 66 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)

private def g_s3 : Graph := extend g_0 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 73 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 81 (extend g_s3 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 88 (extend g_s3 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 98 (extend g_s3 4 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 5 73 _ sub' cert_8
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 4 81 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 88 _ sub' cert_10
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)
  · exact sound deg 5 98 _ sub' cert_11
  · exact absurd (by decide) hn
  · exact good_sound (a := 2154) (b := 10133) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2154) (b := 14229) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2154) (b := 14229) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2154) (b := 14229) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2154) (b := 14229) sub' (by decide)
  · exact good_sound (a := 2154) (b := 14229) sub' (by decide)
  · exact good_sound (a := 2154) (b := 14229) sub' (by decide)
  · exact good_sound (a := 2154) (b := 14229) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 2154) (b := 14229) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30223

theorem PEqualNP.Outside.L_lib_30223 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30223.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

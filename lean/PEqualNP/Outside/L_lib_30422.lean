import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30422

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 7], [5, 9], [3, 10], [4, 11], [1, 5], [6, 12], [0, 2], [2, 8], [2, 3], [5, 6], [3, 4], [1, 4], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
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
  a.testBit 1 && b.testBit 9 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [120, 0, 1, 121, 4, 0, 5, 122, 123, 0, 11, 124, 125, 126]), (8, [127, 2, 0, 0, 128, 127, 127, 127, 0, 127, 129, 3, 127, 127]), (11, [130, 0, 131, 130, 0, 130, 130, 130, 130, 130, 131, 0, 130, 130]), (3, [132, 133, 133, 0, 0, 132, 134, 132, 132, 132, 135, 0, 132, 132]), (11, [136, 0, 136, 136, 0, 136, 136, 136, 136, 136, 136, 0, 136, 136]), (8, [137, 6, 0, 0, 138, 137, 7, 137, 0, 137, 139, 10, 137, 137]), (11, [140, 0, 131, 131, 0, 140, 131, 140, 140, 131, 131, 0, 140, 140]), (13, [0, 141, 142, 143, 144, 141, 0, 8, 9, 145, 146, 147, 141, 0]), (0, [0, 148, 0, 149, 150, 151, 152, 0, 153, 152, 154, 155, 151, 151]), (7, [156, 157, 0, 158, 159, 160, 156, 0, 0, 156, 161, 162, 160, 160]), (3, [163, 134, 164, 0, 0, 163, 164, 163, 163, 164, 164, 0, 163, 163]), (2, [165, 12, 0, 0, 166, 165, 167, 165, 165, 167, 0, 119, 165, 165]), (3, [168, 13, 168, 0, 0, 168, 168, 168, 168, 168, 66, 0, 168, 168]), (11, [169, 0, 169, 169, 0, 169, 169, 169, 169, 169, 14, 0, 169, 169]), (8, [131, 131, 0, 0, 170, 131, 171, 131, 0, 171, 15, 172, 131, 131]), (6, [0, 16, 0, 173, 174, 175, 0, 176, 177, 178, 173, 173, 175, 175]), (10, [179, 180, 181, 0, 0, 17, 181, 182, 183, 181, 0, 184, 185, 186]), (7, [187, 187, 0, 18, 188, 187, 189, 0, 0, 189, 42, 190, 187, 187]), (9, [191, 19, 192, 193, 41, 0, 0, 194, 195, 0, 193, 193, 196, 197]), (0, [0, 198, 0, 20, 199, 198, 200, 0, 27, 200, 34, 201, 198, 198]), (13, [0, 202, 203, 21, 204, 202, 0, 205, 206, 207, 24, 208, 202, 0]), (4, [209, 0, 209, 210, 0, 0, 209, 209, 209, 209, 209, 211, 22, 23]), (5, [212, 213, 214, 215, 216, 0, 0, 217, 218, 219, 220, 221, 0, 222]), (12, [223, 224, 225, 226, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 234, 233, 25, 26]), (5, [212, 213, 214, 215, 216, 0, 0, 217, 218, 219, 220, 221, 0, 235]), (12, [223, 224, 225, 226, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (13, [0, 202, 203, 28, 204, 202, 0, 236, 206, 207, 31, 208, 202, 0]), (4, [209, 0, 209, 210, 0, 0, 209, 209, 209, 209, 209, 211, 29, 30]), (5, [237, 213, 214, 215, 216, 0, 0, 238, 218, 219, 220, 221, 0, 222]), (12, [239, 224, 225, 226, 227, 224, 0, 240, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 241, 233, 32, 33])]
private def br_1 : List (Nat × List Nat) := [(5, [237, 213, 214, 215, 216, 0, 0, 238, 218, 219, 220, 221, 0, 235]), (12, [239, 224, 225, 226, 227, 224, 0, 240, 229, 230, 231, 232, 0, 0]), (13, [0, 202, 203, 35, 204, 202, 0, 205, 206, 207, 38, 208, 202, 0]), (4, [209, 0, 209, 242, 0, 0, 209, 209, 209, 209, 209, 211, 36, 37]), (5, [243, 213, 214, 215, 216, 0, 0, 217, 218, 219, 220, 221, 0, 222]), (12, [244, 224, 225, 226, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 241, 233, 39, 40]), (5, [243, 213, 214, 215, 216, 0, 0, 217, 218, 219, 220, 221, 0, 235]), (12, [244, 224, 225, 226, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [245, 0, 246, 247, 0, 0, 241, 248, 249, 250, 247, 247, 251, 252]), (9, [191, 43, 192, 193, 65, 0, 0, 194, 195, 0, 193, 193, 196, 197]), (0, [0, 198, 0, 44, 199, 198, 200, 0, 51, 200, 58, 201, 198, 198]), (13, [0, 202, 203, 45, 204, 202, 0, 205, 206, 207, 48, 208, 202, 0]), (4, [209, 0, 209, 253, 0, 0, 209, 209, 209, 209, 209, 211, 46, 47]), (5, [212, 213, 214, 215, 216, 0, 0, 217, 218, 219, 220, 221, 0, 222]), (12, [223, 224, 225, 226, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 234, 233, 49, 50]), (5, [212, 213, 214, 215, 216, 0, 0, 217, 218, 219, 220, 221, 0, 235]), (12, [223, 224, 225, 226, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (13, [0, 202, 203, 52, 204, 202, 0, 236, 206, 207, 55, 208, 202, 0]), (4, [209, 0, 209, 253, 0, 0, 209, 209, 209, 209, 209, 211, 53, 54]), (5, [254, 213, 214, 215, 216, 0, 0, 238, 218, 219, 220, 221, 0, 222]), (12, [255, 224, 225, 226, 227, 224, 0, 240, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 256, 233, 56, 57]), (5, [254, 213, 214, 215, 216, 0, 0, 238, 218, 219, 220, 221, 0, 235]), (12, [255, 224, 225, 226, 227, 224, 0, 240, 229, 230, 231, 232, 0, 0]), (13, [0, 202, 203, 59, 204, 202, 0, 205, 206, 207, 62, 208, 202, 0]), (4, [209, 0, 209, 242, 0, 0, 209, 209, 209, 209, 209, 211, 60, 61]), (5, [243, 213, 214, 215, 216, 0, 0, 217, 218, 219, 220, 221, 0, 222]), (12, [244, 224, 225, 226, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 256, 233, 63, 64]), (5, [243, 213, 214, 215, 216, 0, 0, 217, 218, 219, 220, 221, 0, 235])]
private def br_2 : List (Nat × List Nat) := [(12, [244, 224, 225, 226, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [245, 0, 246, 247, 0, 0, 253, 248, 249, 250, 247, 247, 251, 252]), (6, [0, 67, 0, 257, 174, 175, 0, 258, 259, 178, 257, 260, 175, 175]), (11, [169, 0, 169, 169, 0, 169, 169, 169, 169, 169, 68, 0, 169, 169]), (8, [131, 131, 0, 0, 170, 131, 171, 131, 0, 171, 69, 164, 131, 131]), (10, [179, 180, 261, 0, 0, 70, 261, 182, 183, 261, 0, 262, 185, 186]), (7, [187, 187, 0, 71, 188, 187, 189, 0, 0, 189, 95, 263, 187, 187]), (9, [191, 72, 192, 193, 94, 0, 0, 194, 195, 0, 193, 193, 196, 197]), (0, [0, 198, 0, 73, 199, 198, 200, 0, 80, 200, 87, 264, 198, 198]), (13, [0, 202, 203, 74, 204, 202, 0, 205, 206, 207, 77, 265, 202, 0]), (4, [266, 0, 267, 210, 0, 0, 267, 268, 269, 267, 267, 210, 75, 76]), (5, [270, 213, 214, 271, 216, 0, 0, 217, 218, 219, 220, 221, 0, 272]), (12, [273, 224, 225, 274, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 267, 233, 78, 79]), (5, [270, 213, 214, 271, 216, 0, 0, 217, 218, 219, 220, 221, 0, 235]), (12, [273, 224, 225, 274, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (13, [0, 202, 203, 81, 204, 202, 0, 236, 206, 207, 84, 265, 202, 0]), (4, [266, 0, 275, 210, 0, 0, 275, 276, 277, 275, 275, 210, 82, 83]), (5, [278, 213, 214, 271, 216, 0, 0, 238, 218, 219, 220, 221, 0, 279]), (12, [280, 224, 225, 274, 227, 224, 0, 240, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 275, 233, 85, 86]), (5, [278, 213, 214, 271, 216, 0, 0, 238, 218, 219, 220, 221, 0, 235]), (12, [280, 224, 225, 274, 227, 224, 0, 240, 229, 230, 231, 232, 0, 0]), (13, [0, 202, 203, 88, 204, 202, 0, 205, 206, 207, 91, 265, 202, 0]), (4, [266, 0, 242, 242, 0, 0, 242, 281, 282, 242, 275, 242, 89, 90]), (5, [243, 213, 214, 271, 216, 0, 0, 217, 218, 219, 220, 221, 0, 283]), (12, [244, 224, 225, 274, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 275, 233, 92, 93]), (5, [243, 213, 214, 271, 216, 0, 0, 217, 218, 219, 220, 221, 0, 235]), (12, [244, 224, 225, 274, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [245, 0, 246, 247, 0, 0, 275, 248, 249, 250, 247, 247, 251, 252]), (9, [191, 96, 192, 193, 118, 0, 0, 194, 195, 0, 193, 193, 196, 197])]
private def br_3 : List (Nat × List Nat) := [(0, [0, 198, 0, 97, 199, 198, 200, 0, 104, 200, 111, 264, 198, 198]), (13, [0, 202, 203, 98, 204, 202, 0, 205, 206, 207, 101, 265, 202, 0]), (4, [266, 0, 267, 253, 0, 0, 267, 268, 269, 267, 267, 253, 99, 100]), (5, [270, 213, 214, 271, 216, 0, 0, 217, 218, 219, 220, 221, 0, 272]), (12, [273, 224, 225, 274, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 267, 233, 102, 103]), (5, [270, 213, 214, 271, 216, 0, 0, 217, 218, 219, 220, 221, 0, 235]), (12, [273, 224, 225, 274, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (13, [0, 202, 203, 105, 204, 202, 0, 236, 206, 207, 108, 265, 202, 0]), (4, [266, 0, 253, 253, 0, 0, 253, 276, 284, 253, 285, 253, 106, 107]), (5, [254, 213, 214, 271, 216, 0, 0, 238, 218, 219, 220, 221, 0, 286]), (12, [255, 224, 225, 274, 227, 224, 0, 240, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 285, 233, 109, 110]), (5, [254, 213, 214, 271, 216, 0, 0, 238, 218, 219, 220, 221, 0, 235]), (12, [255, 224, 225, 274, 227, 224, 0, 240, 229, 230, 231, 232, 0, 0]), (13, [0, 202, 203, 112, 204, 202, 0, 205, 206, 207, 115, 265, 202, 0]), (4, [266, 0, 242, 242, 0, 0, 242, 281, 282, 242, 285, 242, 113, 114]), (5, [243, 213, 214, 271, 216, 0, 0, 217, 218, 219, 220, 221, 0, 283]), (12, [244, 224, 225, 274, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [233, 0, 233, 233, 0, 0, 233, 233, 233, 233, 285, 233, 116, 117]), (5, [243, 213, 214, 271, 216, 0, 0, 217, 218, 219, 220, 221, 0, 235]), (12, [244, 224, 225, 274, 227, 224, 0, 228, 229, 230, 231, 232, 0, 0]), (4, [245, 0, 246, 247, 0, 0, 253, 248, 249, 250, 247, 247, 251, 252]), (3, [168, 287, 168, 0, 0, 168, 168, 168, 168, 168, 287, 0, 168, 168])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2443, 13940), (2058, 14325), (2442, 13941), (2314, 14069), (2050, 14333), (14731, 1652), (10635, 5748), (30, 13281), (2062, 13297), (2062, 14321), (1046, 15337), (12707, 3660), (1046, 13289), (14, 15345), (78, 15281), (1038, 15345), (18, 16365), (94, 13217), (2126, 13233), (2126, 14257), (1110, 15273), (12322, 961), (12350, 961), (12346, 961), (12338, 961), (95, 12832), (13362, 961), (14370, 961), (67, 16316), (2123, 14260), (2126, 12849), (94, 12833)]
private def lf_1 : List (Nat × Nat) := [(12478, 577), (12478, 833), (2126, 13873), (2115, 14268), (12606, 705), (195, 16188), (2251, 14132), (2126, 12977), (94, 12961), (2126, 14001), (2243, 14140), (1110, 13225), (14755, 1612), (1042, 13285), (3082, 13301), (12731, 580), (1042, 13293), (1042, 15341), (12723, 3660), (1034, 13281), (1034, 15345), (12327, 3656), (1034, 12912), (1034, 12896), (12327, 4040), (12327, 3912), (12327, 576), (1411, 14972), (1026, 15357), (12715, 1604), (1410, 14973), (1282, 15101)]
private def lf_2 : List (Nat × Nat) := [(12715, 3652), (13699, 2684), (9603, 6780), (12451, 3660), (12467, 3660), (1034, 13025), (1034, 15089), (98, 3981), (98, 3596), (98, 3592), (98, 3980), (98, 3852), (98, 16269), (98, 12173), (12323, 3660), (12339, 3660), (1034, 12897), (1034, 14961), (12322, 4045), (12326, 4041), (12338, 4045), (12454, 3657), (12582, 3785), (1034, 12832), (1034, 14896), (12330, 2005), (13731, 2652), (12330, 4053), (43, 13908), (34, 16349), (38, 16345), (42, 14293)]
private def lf_3 : List (Nat × Nat) := [(50, 4045), (166, 15961), (294, 16089), (1034, 544), (1058, 15325), (2082, 14301), (8234, 6101), (4139, 9812), (4130, 12253), (4134, 12249), (4138, 10197), (4146, 4045), (4262, 11865), (4390, 11993), (1034, 4640), (5154, 11229), (6178, 10205), (13346, 3037), (12331, 1620), (9250, 7133), (12454, 3913), (171, 13908), (166, 16217), (4267, 9812), (4262, 12121), (12459, 1620), (13347, 2652), (1059, 14940), (5155, 10844), (98, 3997), (98, 3612), (98, 3608)]
private def lf_4 : List (Nat × Nat) := [(98, 3996), (98, 3868), (98, 528), (98, 16285), (98, 12189), (13475, 2652), (1187, 14940), (5283, 10844), (12715, 1620), (12327, 1608), (12327, 1992), (12327, 1864), (1034, 14960), (12731, 1604), (12731, 3652), (14499, 1612), (14371, 1612), (14370, 1997), (14378, 2005), (14379, 1620), (14379, 2004), (14379, 1876), (2091, 13908), (2090, 14293), (10283, 5716), (6187, 9812), (6186, 10197), (14507, 1620), (13603, 2780), (14507, 1876), (2219, 13908), (10411, 5716)]
private def lf_5 : List (Nat × Nat) := [(6315, 9812), (13347, 3036), (13347, 2908), (9251, 6748), (13475, 2908), (14763, 1620), (9379, 6748), (1034, 15349)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 120 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 120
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 1 (extend g_0 1 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 5 (extend g_0 1 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 10

private def g_s2 : Graph := extend g_s1 2 1

private def g_s3 : Graph := extend g_s2 3 1

private def g_s4 : Graph := extend g_s3 11 10

private def g_s5 : Graph := extend g_s4 8 10

private def g_s6 : Graph := extend g_s5 6 1

private def g_s7 : Graph := extend g_s6 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 18 (extend g_s7 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 42 (extend g_s7 7 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 18 _ sub' cert_3
  · exact good_sound (a := 12467) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)
  · exact good_sound (a := 1034) (b := 13025) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1034) (b := 13025) sub' (by decide)
  · exact sound deg 6 42 _ sub' cert_4
  · exact good_sound (a := 1034) (b := 15089) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1411) (b := 14972) sub' (by decide)
  · exact good_sound (a := 1026) (b := 15357) sub' (by decide)
  · exact good_sound (a := 12715) (b := 1604) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 12715) (b := 1604) sub' (by decide)
  · exact good_sound (a := 1410) (b := 14973) sub' (by decide)
  · exact good_sound (a := 1282) (b := 15101) sub' (by decide)
  · exact good_sound (a := 12715) (b := 1604) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12715) (b := 3652) sub' (by decide)
  · exact good_sound (a := 13699) (b := 2684) sub' (by decide)
  · exact good_sound (a := 9603) (b := 6780) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 12327) (b := 3656) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12912) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12896) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12327) (b := 4040) sub' (by decide)
  · exact good_sound (a := 12327) (b := 3912) sub' (by decide)
  · exact good_sound (a := 12327) (b := 576) sub' (by decide)
  · exact good_sound (a := 12327) (b := 3656) sub' (by decide)
  · exact good_sound (a := 12327) (b := 3656) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12896) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12896) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12723) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact good_sound (a := 1034) (b := 13281) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1034) (b := 13281) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1034) (b := 15345) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)

private def g_s8 : Graph := extend g_s2 3 10

private def g_s9 : Graph := extend g_s8 6 1

private def g_s10 : Graph := extend g_s9 11 10

private def g_s11 : Graph := extend g_s10 8 10

private def g_s12 : Graph := extend g_s11 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 71 (extend g_s12 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 95 (extend g_s12 7 10) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 71 _ sub' cert_5
  · exact good_sound (a := 12467) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)
  · exact good_sound (a := 1034) (b := 13025) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1034) (b := 13025) sub' (by decide)
  · exact sound deg 6 95 _ sub' cert_6
  · exact good_sound (a := 14499) (b := 1612) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3660) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1411) (b := 14972) sub' (by decide)
  · exact good_sound (a := 1026) (b := 15357) sub' (by decide)
  · exact good_sound (a := 12731) (b := 1604) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 12731) (b := 1604) sub' (by decide)
  · exact good_sound (a := 1410) (b := 14973) sub' (by decide)
  · exact good_sound (a := 1282) (b := 15101) sub' (by decide)
  · exact good_sound (a := 12731) (b := 1604) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12731) (b := 3652) sub' (by decide)
  · exact good_sound (a := 13699) (b := 2684) sub' (by decide)
  · exact good_sound (a := 9603) (b := 6780) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12723) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact good_sound (a := 1034) (b := 13281) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1034) (b := 13281) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 14755) (b := 1612) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)
  · exact good_sound (a := 12707) (b := 3660) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)
  · exact good_sound (a := 1042) (b := 15341) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 12327) (b := 1608) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12912) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12896) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12327) (b := 1992) sub' (by decide)
  · exact good_sound (a := 12327) (b := 1864) sub' (by decide)
  · exact good_sound (a := 12327) (b := 576) sub' (by decide)
  · exact good_sound (a := 12327) (b := 1608) sub' (by decide)
  · exact good_sound (a := 1034) (b := 14960) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12896) sub' (by decide)
  · exact good_sound (a := 1034) (b := 12896) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13293) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 119 (extend g_s1 2 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1042) (b := 13285) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3082) (b := 13301) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13285) sub' (by decide)
  · exact good_sound (a := 12731) (b := 580) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13285) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13285) sub' (by decide)
  · exact good_sound (a := 12731) (b := 580) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 119 _ sub' cert_7
  · exact good_sound (a := 1042) (b := 13285) sub' (by decide)
  · exact good_sound (a := 1042) (b := 13285) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2443) (b := 13940) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 2058) (b := 14325) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact sound deg 4 5 _ sub' cert_2
  · exact good_sound (a := 2442) (b := 13941) sub' (by decide)
  · exact good_sound (a := 2314) (b := 14069) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 2050) (b := 14333) sub' (by decide)
  · exact good_sound (a := 14731) (b := 1652) sub' (by decide)
  · exact good_sound (a := 10635) (b := 5748) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30422

theorem PEqualNP.Outside.L_lib_30422 : let N : List (List ℕ) := [[2, 7], [5, 9], [3, 10], [4, 11], [1, 5], [6, 12], [0, 2], [2, 8], [2, 3], [5, 6], [3, 4], [1, 4], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30422.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30001

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 4], [2, 3], [3, 8], [0, 12], [1, 5], [3, 6], [1, 7], [1, 3], [0, 9], [3, 11], [0, 14], [0, 3], [0, 13], [1, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 10 ∧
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
  a.testBit 2 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [83, 0, 84, 0, 83, 83, 83, 0, 85, 86, 83, 87, 1, 39, 83]), (14, [0, 0, 2, 88, 89, 90, 91, 92, 38, 93, 94, 95, 96, 97, 0]), (6, [98, 0, 99, 3, 98, 98, 0, 0, 100, 101, 98, 102, 24, 31, 98]), (11, [0, 103, 104, 0, 4, 5, 105, 106, 104, 104, 7, 0, 107, 108, 109]), (0, [0, 0, 110, 111, 0, 112, 113, 114, 115, 116, 117, 118, 119, 120, 117]), (4, [121, 0, 122, 123, 0, 0, 6, 124, 125, 126, 121, 127, 128, 129, 121]), (5, [130, 131, 132, 0, 130, 0, 0, 133, 134, 135, 130, 136, 137, 138, 130]), (10, [0, 8, 16, 139, 140, 141, 142, 143, 144, 145, 0, 146, 147, 148, 0]), (1, [9, 0, 0, 0, 10, 12, 149, 150, 151, 152, 153, 154, 155, 156, 153]), (3, [0, 157, 158, 0, 159, 160, 161, 162, 163, 164, 165, 166, 0, 167, 168]), (0, [0, 0, 169, 169, 0, 170, 171, 172, 173, 174, 117, 175, 176, 11, 177]), (3, [0, 157, 158, 0, 178, 179, 180, 181, 163, 164, 165, 166, 0, 167, 168]), (4, [182, 0, 182, 182, 0, 0, 13, 183, 184, 185, 121, 186, 187, 14, 188]), (5, [130, 189, 132, 0, 130, 0, 0, 190, 191, 192, 189, 193, 194, 195, 189]), (3, [0, 157, 158, 0, 15, 196, 197, 181, 163, 164, 165, 166, 0, 167, 168]), (0, [0, 0, 198, 198, 0, 199, 200, 201, 202, 203, 204, 205, 206, 178, 207]), (1, [17, 0, 0, 0, 18, 20, 149, 150, 151, 152, 153, 154, 155, 156, 153]), (3, [0, 157, 158, 0, 159, 160, 161, 162, 163, 164, 165, 166, 0, 167, 168]), (0, [0, 0, 169, 169, 0, 170, 171, 172, 173, 174, 117, 175, 176, 19, 117]), (3, [0, 157, 158, 0, 178, 179, 180, 181, 163, 164, 165, 166, 0, 167, 168]), (4, [182, 0, 182, 182, 0, 0, 21, 183, 184, 185, 121, 186, 187, 22, 121]), (5, [130, 189, 132, 0, 130, 0, 0, 190, 191, 192, 189, 193, 194, 195, 189]), (3, [0, 157, 158, 0, 23, 196, 197, 181, 163, 164, 165, 166, 0, 167, 168]), (0, [0, 0, 198, 198, 0, 199, 200, 201, 202, 203, 204, 205, 206, 178, 204]), (3, [0, 157, 208, 0, 25, 27, 29, 209, 210, 211, 212, 213, 0, 167, 214]), (0, [0, 0, 215, 26, 0, 199, 200, 216, 217, 218, 204, 219, 220, 178, 204]), (1, [159, 0, 0, 0, 169, 198, 221, 222, 223, 224, 225, 226, 227, 228, 225]), (1, [160, 0, 0, 0, 160, 28, 229, 230, 231, 232, 160, 233, 234, 179, 160]), (4, [235, 0, 182, 182, 0, 0, 236, 237, 238, 239, 235, 240, 241, 196, 235]), (1, [242, 0, 0, 0, 242, 30, 149, 150, 243, 244, 153, 245, 155, 156, 153]), (5, [246, 247, 248, 0, 246, 0, 0, 249, 250, 251, 246, 252, 253, 254, 246]), (3, [0, 157, 208, 0, 32, 34, 36, 255, 210, 211, 165, 213, 0, 167, 214])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 215, 33, 0, 199, 200, 216, 217, 218, 204, 219, 220, 178, 204]), (1, [159, 0, 0, 0, 169, 198, 221, 222, 223, 224, 225, 226, 227, 228, 225]), (1, [160, 0, 0, 0, 160, 35, 229, 230, 231, 232, 160, 233, 234, 179, 160]), (4, [235, 0, 182, 182, 0, 0, 236, 237, 238, 239, 235, 240, 241, 196, 235]), (1, [242, 0, 0, 0, 242, 37, 149, 150, 243, 244, 153, 245, 155, 156, 153]), (5, [246, 247, 248, 0, 246, 0, 0, 249, 250, 251, 246, 252, 253, 254, 246]), (11, [0, 103, 104, 0, 256, 257, 258, 259, 260, 260, 260, 0, 261, 262, 260]), (14, [0, 0, 40, 88, 263, 264, 265, 266, 82, 93, 94, 95, 96, 97, 0]), (10, [0, 41, 61, 139, 267, 268, 269, 270, 81, 271, 0, 272, 147, 148, 0]), (11, [0, 103, 104, 0, 42, 43, 105, 273, 104, 104, 46, 0, 107, 108, 109]), (0, [0, 0, 110, 111, 0, 112, 113, 114, 115, 116, 117, 118, 119, 120, 117]), (4, [121, 0, 122, 123, 0, 0, 44, 124, 125, 126, 121, 127, 128, 129, 121]), (5, [130, 131, 132, 0, 130, 0, 0, 45, 134, 135, 130, 136, 137, 138, 130]), (6, [98, 0, 274, 133, 98, 98, 0, 0, 100, 101, 98, 102, 275, 276, 98]), (1, [47, 0, 0, 0, 49, 52, 277, 278, 151, 152, 153, 154, 155, 156, 153]), (12, [0, 279, 280, 280, 281, 282, 283, 284, 285, 286, 48, 287, 0, 0, 288]), (13, [289, 0, 290, 290, 291, 292, 293, 294, 295, 296, 0, 297, 290, 0, 298]), (0, [0, 0, 299, 299, 0, 170, 300, 172, 301, 302, 117, 303, 304, 50, 305]), (12, [0, 279, 280, 280, 306, 307, 308, 309, 285, 286, 51, 287, 0, 0, 288]), (13, [310, 0, 310, 310, 289, 311, 312, 313, 314, 315, 0, 316, 317, 0, 318]), (4, [319, 0, 319, 319, 0, 0, 53, 183, 320, 321, 121, 322, 323, 58, 324]), (5, [130, 325, 132, 0, 130, 0, 0, 54, 326, 327, 325, 328, 329, 330, 325]), (6, [331, 0, 331, 331, 331, 98, 0, 0, 332, 333, 98, 334, 335, 55, 336]), (13, [337, 0, 337, 337, 337, 56, 337, 294, 338, 339, 0, 340, 341, 0, 342]), (12, [0, 279, 280, 280, 57, 343, 344, 309, 285, 286, 345, 287, 0, 0, 288]), (0, [0, 0, 346, 346, 0, 347, 347, 348, 349, 350, 351, 352, 353, 347, 354]), (12, [0, 279, 280, 280, 59, 355, 356, 309, 285, 286, 60, 287, 0, 0, 288]), (0, [0, 0, 346, 346, 0, 347, 357, 201, 349, 350, 351, 352, 353, 306, 354]), (13, [358, 0, 358, 358, 358, 289, 289, 359, 360, 361, 0, 362, 363, 0, 364]), (11, [0, 103, 104, 0, 62, 63, 105, 273, 104, 104, 66, 0, 107, 108, 109]), (0, [0, 0, 110, 111, 0, 112, 113, 114, 115, 116, 117, 118, 119, 120, 117]), (4, [121, 0, 122, 123, 0, 0, 64, 124, 125, 126, 121, 127, 128, 129, 121])]
private def br_2 : List (Nat × List Nat) := [(5, [130, 131, 132, 0, 130, 0, 0, 65, 134, 135, 130, 136, 137, 138, 130]), (6, [98, 0, 274, 133, 98, 98, 0, 0, 100, 101, 98, 102, 275, 276, 98]), (1, [67, 0, 0, 0, 69, 72, 277, 278, 151, 152, 153, 154, 155, 156, 153]), (12, [0, 279, 280, 280, 281, 282, 283, 284, 285, 286, 68, 287, 0, 0, 288]), (13, [289, 0, 290, 290, 291, 292, 293, 294, 295, 296, 0, 297, 290, 0, 298]), (0, [0, 0, 299, 299, 0, 170, 300, 172, 301, 302, 117, 303, 304, 70, 117]), (12, [0, 279, 280, 280, 306, 307, 308, 309, 285, 286, 71, 287, 0, 0, 288]), (13, [310, 0, 310, 310, 289, 311, 312, 313, 314, 315, 0, 316, 317, 0, 298]), (4, [319, 0, 319, 319, 0, 0, 73, 183, 320, 321, 121, 322, 323, 78, 121]), (5, [130, 325, 132, 0, 130, 0, 0, 74, 326, 327, 325, 328, 329, 330, 325]), (6, [331, 0, 331, 331, 331, 98, 0, 0, 332, 333, 98, 334, 335, 75, 98]), (13, [337, 0, 337, 337, 337, 76, 337, 294, 338, 339, 0, 340, 341, 0, 298]), (12, [0, 279, 280, 280, 77, 343, 344, 309, 285, 286, 345, 287, 0, 0, 288]), (0, [0, 0, 346, 346, 0, 347, 347, 348, 349, 350, 351, 352, 353, 347, 351]), (12, [0, 279, 280, 280, 79, 355, 356, 309, 285, 286, 80, 287, 0, 0, 288]), (0, [0, 0, 346, 346, 0, 347, 357, 201, 349, 350, 351, 352, 353, 306, 351]), (13, [358, 0, 358, 358, 358, 289, 289, 359, 360, 361, 0, 362, 363, 0, 298]), (11, [0, 103, 104, 0, 365, 366, 367, 368, 144, 144, 144, 0, 369, 370, 109]), (11, [0, 103, 104, 0, 371, 372, 373, 374, 260, 260, 260, 0, 261, 262, 260])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(12302, 17649), (501, 29706), (12302, 20465), (12302, 20209), (12302, 19697), (263, 29704), (15, 29936), (15, 29920), (15, 29888), (15, 29824), (263, 32264), (15, 17408), (263, 31752), (15, 29696), (15, 25600), (12302, 17521), (373, 29706), (12302, 20337), (12302, 20081), (12302, 19569), (2822, 29945), (2820, 29947), (2886, 29753), (2950, 29817), (15110, 17657), (11014, 21753), (19204, 13563), (261, 29706), (2838, 29705), (2838, 29929), (2838, 29897), (2838, 29833)]
private def lf_1 : List (Nat × Nat) := [(12302, 20225), (12302, 19969), (12302, 17409), (12302, 19457), (2838, 29697), (2838, 25601), (12302, 17425), (277, 29706), (2918, 29721), (2918, 29849), (12302, 20241), (12302, 19985), (12302, 19473), (2918, 29713), (2918, 25617), (12302, 17457), (2854, 29913), (309, 29706), (2982, 29785), (12302, 20273), (12302, 20017), (12302, 19505), (15142, 17625), (11046, 21721), (263, 13320), (15, 13552), (15, 13536), (15, 13504), (15, 13440), (15, 3840), (15, 3584), (15, 3072)]
private def lf_2 : List (Nat × Nat) := [(15, 13312), (15, 9216), (61, 29890), (61, 29826), (61, 20226), (61, 19970), (61, 17410), (61, 19458), (61, 29698), (61, 25602), (14, 29937), (12, 29939), (60, 17411), (44, 17427), (76, 17427), (140, 17523), (780, 29939), (524, 29939), (4597, 17418), (2060, 29939), (8206, 21745), (16396, 13555), (13, 29938), (45, 17426), (77, 17426), (141, 17522), (269, 29938), (525, 29938), (2061, 29938), (4109, 17650), (16397, 13554), (30, 25601)]
private def lf_3 : List (Nat × Nat) := [(44, 25619), (76, 25619), (140, 25715), (29, 29922), (157, 17506), (285, 29922), (541, 29922), (2077, 29922), (4125, 17634), (16413, 13538), (93, 17442), (93, 29858), (93, 20258), (93, 20002), (93, 19490), (93, 29730), (93, 25634), (44, 25617), (76, 25617), (13, 29922), (30, 29921), (30, 29889), (141, 17506), (269, 29922), (525, 29922), (30, 17409), (2061, 29922), (4109, 17634), (16397, 13538), (12, 29937), (140, 29809), (780, 29937)]
private def lf_4 : List (Nat × Nat) := [(524, 29937), (4469, 17418), (2060, 29937), (16396, 13553), (261, 29946), (30, 29825), (30, 20225), (30, 19969), (30, 19457), (30, 29697), (13, 29890), (13, 29826), (60, 20227), (60, 19971), (13, 17410), (60, 19459), (13, 29698), (13, 25602), (44, 29907), (44, 29843), (44, 20243), (44, 19987), (44, 19475), (44, 29715), (44, 17425), (44, 29905), (44, 29841), (44, 20241), (44, 19985), (44, 19473), (44, 29713), (204, 17427)]
private def lf_5 : List (Nat × Nat) := [(204, 20243), (204, 19987), (204, 19475), (78, 17457), (204, 17459), (309, 29898), (78, 29873), (78, 20273), (78, 20017), (78, 19505), (78, 29745), (78, 25649), (140, 25713), (15, 32752), (15, 32736), (15, 32704), (15, 32640), (15, 20224), (15, 32512), (15, 28416), (15, 25840), (15, 25824), (15, 25792), (15, 25728), (15, 9456), (15, 9440), (15, 9408), (15, 9344), (263, 15880), (263, 15368), (2950, 29753), (341, 29706)]
private def lf_6 : List (Nat × Nat) := [(2982, 29777), (2982, 25681), (61, 25794), (61, 25730), (4110, 25841), (4108, 25843), (4156, 17411), (4140, 17427), (4300, 17427), (4236, 17523), (4876, 25843), (4620, 25843), (6156, 25843), (20492, 9459), (8693, 21514), (12300, 17651), (12348, 17411), (12332, 17427), (12492, 17427), (12428, 17523), (13068, 17651), (12812, 17651), (14348, 17651), (28684, 1267), (13, 25842), (205, 17426), (269, 25842), (525, 25842), (2061, 25842), (4109, 25842), (16397, 9458), (4126, 25601)]
private def lf_7 : List (Nat × Nat) := [(4140, 25619), (4174, 25601), (4236, 25715), (8205, 17650), (8237, 17426), (8397, 17426), (8333, 17522), (8461, 17650), (8717, 17650), (10253, 17650), (12301, 17650), (24589, 1266), (29, 25826), (285, 25826), (541, 25826), (2077, 25826), (4125, 25826), (16413, 9442), (221, 17442), (221, 20258), (221, 20002), (221, 19490), (221, 29730), (221, 25634), (93, 25762), (349, 25762), (605, 25762), (2141, 25762), (4189, 25762), (16477, 9378), (8285, 17570), (8541, 17570)]
private def lf_8 : List (Nat × Nat) := [(8797, 17570), (10333, 17570), (12381, 17570), (24669, 1186), (4140, 25809), (4174, 25777), (8565, 21514), (13, 25826), (4126, 25825), (141, 25698), (269, 25826), (525, 25826), (4126, 17409), (2061, 25826), (4109, 25826), (16397, 9442), (4140, 25617), (4174, 25617), (4126, 25793), (8221, 17634), (8349, 17506), (8477, 17634), (8733, 17634), (10269, 17634), (12317, 17634), (24605, 1250), (15, 12272), (15, 12256), (15, 12224), (15, 12160), (15, 16128), (15, 12032)]
private def lf_9 : List (Nat × Nat) := [(15, 28656), (15, 28640), (15, 28608), (15, 28544)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 83 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 83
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

private def g_s1 : Graph := extend g_0 7 12

private def g_s2 : Graph := extend g_s1 14 2

private def g_s3 : Graph := extend g_s2 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 4 (extend g_s3 11 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s3 11 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 7 (extend g_s3 11 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2822) (b := 29945) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 4 _ sub' cert_0
  · exact sound deg 3 5 _ sub' cert_1
  · exact good_sound (a := 2886) (b := 29753) sub' (by decide)
  · exact good_sound (a := 2950) (b := 29817) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 15110) (b := 17657) sub' (by decide)
  · exact good_sound (a := 11014) (b := 21753) sub' (by decide)
  · exact good_sound (a := 19204) (b := 13563) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 24 (extend g_s2 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 31 (extend g_s2 6 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12302) (b := 17521) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 373) (b := 29706) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 12302) (b := 17521) sub' (by decide)
  · exact good_sound (a := 12302) (b := 17521) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12302) (b := 20337) sub' (by decide)
  · exact good_sound (a := 12302) (b := 20081) sub' (by decide)
  · exact good_sound (a := 12302) (b := 17521) sub' (by decide)
  · exact good_sound (a := 12302) (b := 19569) sub' (by decide)
  · exact sound deg 4 24 _ sub' cert_3
  · exact sound deg 4 31 _ sub' cert_4
  · exact good_sound (a := 12302) (b := 17521) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 38 (extend g_s1 14 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 263) (b := 29704) sub' (by decide)
  · exact good_sound (a := 15) (b := 29936) sub' (by decide)
  · exact good_sound (a := 15) (b := 29920) sub' (by decide)
  · exact good_sound (a := 15) (b := 29888) sub' (by decide)
  · exact good_sound (a := 15) (b := 29824) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_5
  · exact good_sound (a := 263) (b := 32264) sub' (by decide)
  · exact good_sound (a := 15) (b := 17408) sub' (by decide)
  · exact good_sound (a := 263) (b := 31752) sub' (by decide)
  · exact good_sound (a := 15) (b := 29696) sub' (by decide)
  · exact good_sound (a := 15) (b := 25600) sub' (by decide)
  · exact absurd rfl hne

private def g_s4 : Graph := extend g_0 7 13

private def g_s5 : Graph := extend g_s4 14 2

private def g_s6 : Graph := extend g_s5 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 42 (extend g_s6 11 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 43 (extend g_s6 11 5) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 47 (extend g_s7 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 49 (extend g_s7 1 4) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 53 (extend g_s8 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 58 (extend g_s8 4 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 29) (b := 25826) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 25826) sub' (by decide)
  · exact good_sound (a := 29) (b := 25826) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 53 _ sub' cert_10
  · exact good_sound (a := 157) (b := 17506) sub' (by decide)
  · exact good_sound (a := 285) (b := 25826) sub' (by decide)
  · exact good_sound (a := 541) (b := 25826) sub' (by decide)
  · exact good_sound (a := 12302) (b := 17425) sub' (by decide)
  · exact good_sound (a := 2077) (b := 25826) sub' (by decide)
  · exact good_sound (a := 4125) (b := 25826) sub' (by decide)
  · exact sound deg 3 58 _ sub' cert_11
  · exact good_sound (a := 16413) (b := 9442) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 47 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 49 _ sub' cert_9
  · exact node_8 deg sub'
  · exact good_sound (a := 61) (b := 25794) sub' (by decide)
  · exact good_sound (a := 61) (b := 25730) sub' (by decide)
  · exact good_sound (a := 61) (b := 20226) sub' (by decide)
  · exact good_sound (a := 61) (b := 19970) sub' (by decide)
  · exact good_sound (a := 61) (b := 17410) sub' (by decide)
  · exact good_sound (a := 61) (b := 19458) sub' (by decide)
  · exact good_sound (a := 61) (b := 29698) sub' (by decide)
  · exact good_sound (a := 61) (b := 25602) sub' (by decide)
  · exact good_sound (a := 61) (b := 17410) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2822) (b := 29945) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 42 _ sub' cert_6
  · exact sound deg 4 43 _ sub' cert_7
  · exact good_sound (a := 2886) (b := 29753) sub' (by decide)
  · exact good_sound (a := 2950) (b := 29753) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 15110) (b := 17657) sub' (by decide)
  · exact good_sound (a := 11014) (b := 21753) sub' (by decide)
  · exact good_sound (a := 19204) (b := 13563) sub' (by decide)

private def g_s9 : Graph := extend g_s5 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 62 (extend g_s9 11 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 63 (extend g_s9 11 5) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 67 (extend g_s10 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 69 (extend g_s10 1 4) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 73 (extend g_s11 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 78 (extend g_s11 4 13) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 29) (b := 25826) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 25826) sub' (by decide)
  · exact good_sound (a := 29) (b := 25826) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 73 _ sub' cert_16
  · exact good_sound (a := 157) (b := 17506) sub' (by decide)
  · exact good_sound (a := 285) (b := 25826) sub' (by decide)
  · exact good_sound (a := 541) (b := 25826) sub' (by decide)
  · exact good_sound (a := 12302) (b := 17425) sub' (by decide)
  · exact good_sound (a := 2077) (b := 25826) sub' (by decide)
  · exact good_sound (a := 4125) (b := 25826) sub' (by decide)
  · exact sound deg 3 78 _ sub' cert_17
  · exact good_sound (a := 12302) (b := 17425) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 67 _ sub' cert_14
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 69 _ sub' cert_15
  · exact node_11 deg sub'
  · exact good_sound (a := 61) (b := 25794) sub' (by decide)
  · exact good_sound (a := 61) (b := 25730) sub' (by decide)
  · exact good_sound (a := 61) (b := 20226) sub' (by decide)
  · exact good_sound (a := 61) (b := 19970) sub' (by decide)
  · exact good_sound (a := 61) (b := 17410) sub' (by decide)
  · exact good_sound (a := 61) (b := 19458) sub' (by decide)
  · exact good_sound (a := 61) (b := 29698) sub' (by decide)
  · exact good_sound (a := 61) (b := 25602) sub' (by decide)
  · exact good_sound (a := 61) (b := 17410) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2822) (b := 29945) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 62 _ sub' cert_12
  · exact sound deg 4 63 _ sub' cert_13
  · exact good_sound (a := 2886) (b := 29753) sub' (by decide)
  · exact good_sound (a := 2950) (b := 29753) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact good_sound (a := 2820) (b := 29947) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 15110) (b := 17657) sub' (by decide)
  · exact good_sound (a := 11014) (b := 21753) sub' (by decide)
  · exact good_sound (a := 19204) (b := 13563) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 81 (extend g_s5 10 8) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 263) (b := 13320) sub' (by decide)
  · exact good_sound (a := 15) (b := 9456) sub' (by decide)
  · exact good_sound (a := 15) (b := 9440) sub' (by decide)
  · exact good_sound (a := 15) (b := 9408) sub' (by decide)
  · exact good_sound (a := 15) (b := 9344) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_18
  · exact good_sound (a := 263) (b := 15880) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 263) (b := 15368) sub' (by decide)
  · exact good_sound (a := 15) (b := 13312) sub' (by decide)
  · exact good_sound (a := 15) (b := 9216) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 82 (extend g_s4 14 8) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 263) (b := 29704) sub' (by decide)
  · exact good_sound (a := 15) (b := 25840) sub' (by decide)
  · exact good_sound (a := 15) (b := 25824) sub' (by decide)
  · exact good_sound (a := 15) (b := 25792) sub' (by decide)
  · exact good_sound (a := 15) (b := 25728) sub' (by decide)
  · exact sound deg 2 82 _ sub' cert_19
  · exact good_sound (a := 263) (b := 32264) sub' (by decide)
  · exact good_sound (a := 15) (b := 17408) sub' (by decide)
  · exact good_sound (a := 263) (b := 31752) sub' (by decide)
  · exact good_sound (a := 15) (b := 29696) sub' (by decide)
  · exact good_sound (a := 15) (b := 25600) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12302) (b := 17649) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 501) (b := 29706) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12302) (b := 17649) sub' (by decide)
  · exact good_sound (a := 12302) (b := 17649) sub' (by decide)
  · exact good_sound (a := 12302) (b := 17649) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12302) (b := 20465) sub' (by decide)
  · exact good_sound (a := 12302) (b := 20209) sub' (by decide)
  · exact good_sound (a := 12302) (b := 17649) sub' (by decide)
  · exact good_sound (a := 12302) (b := 19697) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 12302) (b := 17649) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30001

theorem PEqualNP.Outside.L_lib_30001 : let N : List (List ℕ) := [[1, 4], [2, 3], [3, 8], [0, 12], [1, 5], [3, 6], [1, 7], [1, 3], [0, 9], [3, 11], [0, 14], [0, 3], [0, 13], [1, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30001.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29886

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[6, 13], [7, 8], [1, 15], [4, 10], [0, 5], [11, 12], [2, 14], [3, 4, 8, 9], [3, 4, 9], [3, 4], [4, 5], [0, 6, 12], [0, 6], [2, 6], [1, 2], [1, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [0, 1, 71, 71, 22, 71, 0, 72, 73, 74, 71, 71, 0, 75, 42, 71]), (13, [76, 77, 0, 2, 78, 5, 0, 79, 80, 81, 7, 82, 83, 0, 84, 13]), (9, [3, 85, 85, 0, 0, 86, 87, 85, 85, 0, 88, 89, 90, 4, 91, 85]), (4, [0, 92, 93, 93, 0, 0, 94, 95, 96, 92, 93, 97, 98, 99, 100, 93]), (14, [101, 0, 0, 102, 103, 104, 101, 105, 106, 107, 108, 109, 110, 111, 0, 112]), (4, [0, 113, 113, 113, 0, 0, 114, 113, 113, 113, 113, 115, 116, 6, 117, 113]), (14, [101, 0, 0, 118, 119, 120, 101, 121, 122, 107, 123, 109, 124, 111, 0, 125]), (3, [8, 126, 127, 0, 0, 128, 129, 130, 131, 132, 0, 133, 134, 135, 136, 127]), (4, [0, 137, 137, 137, 0, 0, 138, 137, 137, 137, 9, 139, 140, 12, 141, 137]), (9, [93, 93, 142, 0, 0, 143, 93, 93, 144, 0, 10, 145, 146, 147, 93, 142]), (10, [148, 149, 150, 150, 0, 0, 11, 151, 152, 153, 0, 154, 155, 156, 157, 150]), (14, [158, 0, 0, 159, 119, 160, 158, 161, 162, 163, 164, 165, 166, 111, 0, 167]), (14, [101, 0, 0, 168, 119, 120, 101, 169, 170, 171, 123, 109, 124, 111, 0, 172]), (2, [14, 0, 0, 173, 21, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 0]), (9, [15, 184, 184, 0, 0, 185, 186, 184, 184, 0, 187, 188, 189, 16, 190, 17]), (4, [0, 191, 93, 93, 0, 0, 192, 95, 96, 191, 93, 193, 194, 99, 195, 93]), (14, [101, 0, 0, 102, 103, 104, 101, 105, 106, 107, 108, 109, 110, 111, 0, 112]), (14, [158, 0, 0, 196, 119, 197, 158, 121, 122, 107, 198, 165, 199, 111, 0, 18]), (10, [200, 19, 150, 150, 0, 0, 200, 151, 152, 153, 0, 201, 202, 156, 200, 150]), (15, [203, 0, 204, 0, 205, 206, 203, 207, 208, 209, 20, 210, 211, 212, 203, 0]), (3, [213, 214, 127, 0, 0, 215, 213, 130, 131, 132, 0, 216, 217, 135, 213, 127]), (9, [218, 218, 184, 0, 0, 185, 186, 218, 219, 0, 187, 220, 221, 218, 222, 218]), (13, [76, 77, 0, 23, 78, 24, 0, 79, 80, 81, 26, 82, 83, 0, 84, 29]), (9, [223, 223, 85, 0, 0, 86, 223, 223, 224, 0, 88, 225, 90, 226, 223, 85]), (4, [0, 113, 113, 113, 0, 0, 114, 113, 113, 113, 113, 115, 116, 25, 117, 113]), (9, [227, 227, 228, 0, 0, 229, 227, 227, 230, 0, 231, 232, 233, 226, 227, 228]), (3, [27, 126, 127, 0, 0, 128, 129, 130, 131, 132, 0, 133, 134, 135, 136, 127]), (9, [223, 223, 142, 0, 0, 234, 223, 223, 224, 0, 28, 225, 235, 226, 223, 142]), (10, [236, 236, 150, 150, 0, 0, 236, 236, 152, 153, 0, 237, 155, 156, 236, 150]), (9, [223, 223, 184, 0, 0, 185, 223, 223, 224, 0, 187, 225, 189, 226, 223, 30]), (2, [31, 0, 0, 238, 239, 239, 175, 240, 241, 178, 242, 239, 239, 182, 183, 0]), (0, [0, 243, 32, 244, 245, 246, 0, 247, 248, 249, 250, 251, 252, 0, 253, 37])]
private def br_1 : List (Nat × List Nat) := [(14, [158, 0, 0, 196, 254, 197, 158, 255, 256, 33, 198, 165, 199, 111, 0, 34]), (10, [257, 258, 150, 150, 0, 0, 257, 151, 152, 153, 0, 259, 202, 156, 257, 150]), (10, [200, 35, 150, 150, 0, 0, 200, 151, 152, 153, 0, 201, 202, 156, 200, 150]), (15, [203, 0, 204, 0, 260, 260, 203, 207, 208, 209, 36, 260, 260, 212, 203, 0]), (3, [261, 261, 127, 0, 0, 262, 261, 261, 131, 132, 0, 263, 264, 135, 261, 127]), (14, [158, 0, 0, 196, 254, 197, 158, 255, 256, 38, 198, 165, 199, 111, 0, 39]), (10, [257, 258, 150, 150, 0, 0, 257, 151, 152, 153, 0, 259, 202, 156, 257, 150]), (10, [200, 40, 150, 150, 0, 0, 200, 151, 152, 153, 0, 201, 202, 156, 200, 150]), (15, [265, 0, 204, 0, 260, 260, 203, 207, 208, 209, 41, 260, 260, 212, 203, 0]), (3, [261, 261, 127, 0, 0, 262, 261, 261, 131, 132, 0, 263, 264, 135, 261, 127]), (13, [76, 77, 0, 43, 78, 46, 0, 79, 80, 81, 48, 82, 83, 0, 84, 54]), (9, [44, 85, 85, 0, 0, 86, 87, 85, 85, 0, 88, 89, 90, 45, 91, 85]), (4, [0, 92, 93, 93, 0, 0, 94, 95, 96, 92, 93, 97, 98, 99, 100, 93]), (6, [266, 267, 0, 268, 269, 270, 0, 271, 272, 273, 274, 275, 276, 277, 0, 278]), (4, [0, 113, 113, 113, 0, 0, 114, 113, 113, 113, 113, 115, 116, 47, 117, 113]), (6, [266, 267, 0, 279, 280, 281, 0, 282, 283, 273, 284, 275, 285, 277, 0, 286]), (3, [49, 126, 127, 0, 0, 128, 129, 130, 131, 132, 0, 133, 134, 135, 136, 127]), (4, [0, 137, 137, 137, 0, 0, 138, 137, 137, 137, 50, 139, 140, 53, 141, 137]), (6, [287, 267, 0, 288, 280, 289, 0, 290, 291, 292, 51, 293, 294, 277, 0, 295]), (9, [93, 296, 296, 0, 0, 297, 93, 296, 296, 0, 52, 298, 299, 274, 300, 296]), (10, [301, 302, 150, 303, 0, 0, 301, 304, 305, 306, 0, 307, 155, 308, 157, 309]), (6, [266, 267, 0, 310, 280, 281, 0, 311, 312, 313, 284, 275, 285, 277, 0, 314]), (2, [55, 0, 0, 173, 70, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 0]), (9, [56, 184, 184, 0, 0, 185, 186, 184, 184, 0, 187, 188, 189, 57, 190, 58]), (4, [0, 191, 93, 93, 0, 0, 192, 95, 96, 191, 93, 193, 194, 99, 195, 93]), (6, [266, 267, 0, 268, 269, 270, 0, 271, 272, 273, 274, 275, 276, 277, 0, 278]), (6, [287, 267, 0, 315, 280, 316, 0, 282, 283, 273, 296, 293, 317, 277, 0, 59]), (0, [0, 243, 60, 244, 245, 246, 0, 247, 248, 249, 250, 251, 252, 0, 253, 65]), (10, [309, 61, 150, 150, 0, 0, 309, 151, 152, 153, 0, 318, 202, 156, 64, 150]), (14, [319, 0, 0, 196, 320, 321, 319, 322, 323, 258, 198, 324, 325, 326, 0, 62]), (15, [327, 0, 204, 0, 328, 206, 327, 207, 208, 209, 63, 329, 211, 212, 330, 0]), (3, [331, 214, 127, 0, 0, 332, 331, 130, 131, 132, 0, 333, 334, 135, 335, 127])]
private def br_2 : List (Nat × List Nat) := [(14, [336, 0, 0, 196, 254, 197, 336, 255, 256, 337, 338, 339, 199, 340, 0, 341]), (10, [309, 66, 150, 150, 0, 0, 309, 151, 152, 153, 0, 318, 202, 156, 69, 150]), (14, [319, 0, 0, 196, 320, 321, 319, 322, 323, 258, 198, 324, 325, 326, 0, 67]), (15, [265, 0, 204, 0, 328, 206, 327, 207, 208, 209, 68, 329, 211, 212, 330, 0]), (3, [331, 214, 127, 0, 0, 332, 331, 130, 131, 132, 0, 333, 334, 135, 335, 127]), (14, [336, 0, 0, 196, 254, 197, 336, 255, 256, 337, 338, 339, 199, 340, 0, 341]), (9, [218, 218, 184, 0, 0, 185, 186, 218, 219, 0, 187, 220, 221, 218, 222, 218])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(16595, 39980), (16723, 40620), (16595, 40748), (16595, 40492), (16595, 48172), (8193, 57342), (8339, 56428), (8209, 57326), (8337, 57198), (8465, 57070), (8721, 56814), (10241, 55294), (12289, 53246), (24723, 40044), (8217, 33670), (8217, 56294), (8217, 50118), (8217, 57318), (8217, 56262), (8217, 54214), (8217, 50054), (11305, 33686), (17091, 33820), (11305, 50134), (17219, 33948), (17091, 34076), (13353, 52182), (11305, 54230), (17091, 42012), (11305, 50070), (16449, 49086), (16473, 41862)]
private def lf_1 : List (Nat × Nat) := [(16465, 49070), (18529, 41862), (16593, 48942), (16721, 48814), (16977, 40366), (17489, 41862), (18497, 47038), (20545, 41862), (24641, 40894), (49241, 9094), (10273, 34718), (10273, 51166), (12321, 53214), (10273, 55262), (10273, 51102), (19561, 41878), (16465, 40878), (18529, 42910), (16593, 40750), (16721, 40622), (19553, 41886), (20545, 42910), (52329, 9110), (9233, 33678), (16595, 32780), (9233, 56302), (9233, 50126), (16723, 33420), (16595, 33548), (16595, 33292), (9233, 56270), (9233, 54222)]
private def lf_2 : List (Nat × Nat) := [(16595, 40972), (9233, 50062), (11297, 33694), (11297, 50142), (13345, 52190), (11297, 54238), (11297, 50078), (9233, 33670), (19427, 33820), (17347, 33820), (19395, 33820), (21443, 33820), (25539, 33820), (9217, 56318), (9859, 55420), (16595, 33804), (16723, 34444), (16595, 34572), (16595, 34316), (11265, 54270), (13313, 52222), (16595, 41996), (26243, 39036), (16449, 40894), (16457, 40886), (18529, 34718), (16585, 40758), (16713, 40630), (16969, 40374), (17473, 39870), (18497, 38846), (20545, 34718)]
private def lf_3 : List (Nat × Nat) := [(49225, 8118), (16457, 49078), (16585, 48950), (16713, 48822), (16969, 48566), (49225, 16310), (41107, 23660), (41107, 22628), (41107, 16452), (41235, 24300), (41107, 24428), (41107, 24172), (41107, 23652), (41107, 22596), (41107, 20548), (16595, 8196), (41107, 16388), (40985, 902), (40985, 23526), (40985, 17350), (40985, 24550), (40985, 23494), (40985, 21446), (40985, 17286), (44073, 918), (44073, 17366), (46121, 19414), (44073, 21462), (44073, 17302), (16473, 33670), (18529, 33670), (17489, 33670)]
private def lf_4 : List (Nat × Nat) := [(20545, 33670), (50249, 7094), (52297, 5046), (46089, 19446), (49217, 8126), (16595, 32772), (49233, 8110), (51297, 1934), (16723, 33412), (16595, 33540), (16595, 33284), (51265, 6078), (53313, 1934), (16595, 40964), (49225, 7094), (50257, 910), (50257, 7086), (51273, 5046), (50257, 5006), (41603, 22644), (41859, 22644), (43907, 20596), (45955, 18548), (58243, 6260), (17091, 39996), (17347, 39996), (19395, 37948), (25539, 39996), (17091, 48188), (10273, 33670), (19427, 42012), (17347, 48188)]
private def lf_5 : List (Nat × Nat) := [(20451, 40988), (19395, 46140), (21443, 42012), (9233, 56294), (9233, 54214), (18371, 38972), (20419, 36924), (50115, 7228), (50115, 6196), (49987, 7356), (49859, 7484), (50115, 7220), (147, 56428), (25, 33670), (17, 57326), (2081, 33670), (145, 57198), (273, 57070), (529, 56814), (1041, 33670), (2049, 55294), (4097, 53246), (16531, 40044), (16465, 33670), (16593, 33542), (16721, 33414), (17993, 39350), (16977, 34190), (20041, 37302), (17611, 38964), (16587, 39988), (42001, 23534)]
private def lf_6 : List (Nat × Nat) := [(18635, 37940), (45065, 19446), (32769, 24574), (65, 65470), (211, 56364), (89, 41862), (81, 65454), (2145, 41862), (209, 65326), (337, 65198), (593, 56750), (1105, 41862), (2113, 63422), (4161, 41862), (8257, 57278), (32857, 9094), (3177, 41878), (81, 57262), (2145, 42910), (209, 57134), (337, 57006), (3169, 41886), (4161, 42910), (35945, 9110), (65, 57278), (73, 57270), (2145, 34718), (201, 57142), (329, 57014), (585, 56758), (2113, 55230), (4161, 34718)]
private def lf_7 : List (Nat × Nat) := [(32841, 24502), (1105, 33670), (1105, 56230), (1105, 56198), (1105, 54150), (1105, 50054), (1089, 56254), (1731, 55356), (1097, 56246), (1225, 56118), (1353, 55990), (1601, 55742), (3137, 54206), (9281, 56254), (33865, 23478), (73, 65462), (201, 65334), (329, 65206), (585, 64950), (32841, 32694), (89, 33670), (2145, 33670), (4161, 33670), (35913, 21430), (16449, 34702), (16465, 34702), (18529, 34702), (16593, 34574), (16721, 34446), (18497, 34702), (20545, 34702), (24641, 34702)]
private def lf_8 : List (Nat × Nat) := [(32833, 24510), (49233, 1934), (51265, 1934), (49217, 1934), (32841, 23478), (33873, 23470), (34889, 21430), (33873, 21390), (33873, 17294), (16449, 33670), (58889, 6646), (17473, 33670), (18497, 33670), (24641, 33670), (58377, 7158)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 71 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 71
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

private def g_s1 : Graph := extend g_0 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s1 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 7 (extend g_s1 13 10) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 14 (extend g_s2 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 21 (extend g_s2 2 4) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 14 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 41107) (b := 23660) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_4
  · exact good_sound (a := 41107) (b := 22628) sub' (by decide)
  · exact good_sound (a := 41107) (b := 16452) sub' (by decide)
  · exact good_sound (a := 41235) (b := 24300) sub' (by decide)
  · exact good_sound (a := 41107) (b := 24428) sub' (by decide)
  · exact good_sound (a := 41107) (b := 24172) sub' (by decide)
  · exact good_sound (a := 41107) (b := 23652) sub' (by decide)
  · exact good_sound (a := 41107) (b := 22596) sub' (by decide)
  · exact good_sound (a := 41107) (b := 20548) sub' (by decide)
  · exact good_sound (a := 16595) (b := 8196) sub' (by decide)
  · exact good_sound (a := 41107) (b := 16388) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8193) (b := 57342) sub' (by decide)
  · exact good_sound (a := 8339) (b := 56428) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 8209) (b := 57326) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact good_sound (a := 8337) (b := 57198) sub' (by decide)
  · exact good_sound (a := 8465) (b := 57070) sub' (by decide)
  · exact good_sound (a := 8721) (b := 56814) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_2
  · exact good_sound (a := 10241) (b := 55294) sub' (by decide)
  · exact good_sound (a := 12289) (b := 53246) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24723) (b := 40044) sub' (by decide)
  · exact node_2 deg sub'

private def g_s3 : Graph := extend g_0 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 23 (extend g_s3 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 24 (extend g_s3 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 26 (extend g_s3 13 10) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 13 15

private def g_s5 : Graph := extend g_s4 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 31 (extend g_s5 2 0) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 31 _ sub' cert_8
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 50115) (b := 7228) sub' (by decide)
  · exact good_sound (a := 50115) (b := 6196) sub' (by decide)
  · exact good_sound (a := 50115) (b := 6196) sub' (by decide)
  · exact good_sound (a := 41107) (b := 16452) sub' (by decide)
  · exact good_sound (a := 49987) (b := 7356) sub' (by decide)
  · exact good_sound (a := 49859) (b := 7484) sub' (by decide)
  · exact good_sound (a := 41107) (b := 24172) sub' (by decide)
  · exact good_sound (a := 50115) (b := 7220) sub' (by decide)
  · exact good_sound (a := 50115) (b := 6196) sub' (by decide)
  · exact good_sound (a := 50115) (b := 6196) sub' (by decide)
  · exact good_sound (a := 16595) (b := 8196) sub' (by decide)
  · exact good_sound (a := 41107) (b := 16388) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17091) (b := 39996) sub' (by decide)
  · exact good_sound (a := 17091) (b := 39996) sub' (by decide)
  · exact good_sound (a := 40985) (b := 902) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 40985) (b := 23526) sub' (by decide)
  · exact good_sound (a := 17091) (b := 39996) sub' (by decide)
  · exact good_sound (a := 17091) (b := 39996) sub' (by decide)
  · exact good_sound (a := 17347) (b := 39996) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 40985) (b := 24550) sub' (by decide)
  · exact good_sound (a := 19395) (b := 37948) sub' (by decide)
  · exact good_sound (a := 40985) (b := 21446) sub' (by decide)
  · exact good_sound (a := 25539) (b := 39996) sub' (by decide)
  · exact good_sound (a := 17091) (b := 39996) sub' (by decide)
  · exact node_5 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8193) (b := 57342) sub' (by decide)
  · exact good_sound (a := 8339) (b := 56428) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 23 _ sub' cert_5
  · exact good_sound (a := 8209) (b := 57326) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact good_sound (a := 8337) (b := 57198) sub' (by decide)
  · exact good_sound (a := 8465) (b := 57070) sub' (by decide)
  · exact good_sound (a := 8721) (b := 56814) sub' (by decide)
  · exact sound deg 4 26 _ sub' cert_7
  · exact good_sound (a := 10241) (b := 55294) sub' (by decide)
  · exact good_sound (a := 12289) (b := 53246) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24723) (b := 40044) sub' (by decide)
  · exact node_4 deg sub'

private def g_s6 : Graph := extend g_0 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 43 (extend g_s6 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 46 (extend g_s6 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 48 (extend g_s6 13 10) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 13 15

private def g_s8 : Graph := extend g_s7 2 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 56 (extend g_s8 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 57 (extend g_s8 9 13) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 59 (extend g_s9 6 15) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 65) (b := 57278) sub' (by decide)
  · exact good_sound (a := 211) (b := 56364) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 89) (b := 33670) sub' (by decide)
  · exact good_sound (a := 81) (b := 57262) sub' (by decide)
  · exact good_sound (a := 2145) (b := 33670) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 209) (b := 57134) sub' (by decide)
  · exact good_sound (a := 337) (b := 57006) sub' (by decide)
  · exact good_sound (a := 593) (b := 56750) sub' (by decide)
  · exact good_sound (a := 1105) (b := 33670) sub' (by decide)
  · exact good_sound (a := 2113) (b := 55230) sub' (by decide)
  · exact good_sound (a := 4161) (b := 33670) sub' (by decide)
  · exact good_sound (a := 8257) (b := 57278) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 59 _ sub' cert_14

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 56 _ sub' cert_12
  · exact good_sound (a := 40985) (b := 902) sub' (by decide)
  · exact good_sound (a := 40985) (b := 902) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 40985) (b := 23526) sub' (by decide)
  · exact good_sound (a := 40985) (b := 17350) sub' (by decide)
  · exact good_sound (a := 40985) (b := 902) sub' (by decide)
  · exact good_sound (a := 40985) (b := 902) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 40985) (b := 24550) sub' (by decide)
  · exact good_sound (a := 40985) (b := 23494) sub' (by decide)
  · exact good_sound (a := 40985) (b := 21446) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_13
  · exact good_sound (a := 40985) (b := 17286) sub' (by decide)
  · exact node_9 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 70 (extend g_s7 2 4) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 41107) (b := 23660) sub' (by decide)
  · exact sound deg 2 70 _ sub' cert_15
  · exact good_sound (a := 41107) (b := 22628) sub' (by decide)
  · exact good_sound (a := 41107) (b := 16452) sub' (by decide)
  · exact good_sound (a := 41235) (b := 24300) sub' (by decide)
  · exact good_sound (a := 41107) (b := 24428) sub' (by decide)
  · exact good_sound (a := 41107) (b := 24172) sub' (by decide)
  · exact good_sound (a := 41107) (b := 23652) sub' (by decide)
  · exact good_sound (a := 41107) (b := 22596) sub' (by decide)
  · exact good_sound (a := 41107) (b := 20548) sub' (by decide)
  · exact good_sound (a := 16595) (b := 8196) sub' (by decide)
  · exact good_sound (a := 41107) (b := 16388) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8193) (b := 57342) sub' (by decide)
  · exact good_sound (a := 8339) (b := 56428) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 43 _ sub' cert_9
  · exact good_sound (a := 8209) (b := 57326) sub' (by decide)
  · exact sound deg 3 46 _ sub' cert_10
  · exact absurd (by decide) hn
  · exact good_sound (a := 8337) (b := 57198) sub' (by decide)
  · exact good_sound (a := 8465) (b := 57070) sub' (by decide)
  · exact good_sound (a := 8721) (b := 56814) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_11
  · exact good_sound (a := 10241) (b := 55294) sub' (by decide)
  · exact good_sound (a := 12289) (b := 53246) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24723) (b := 40044) sub' (by decide)
  · exact node_7 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 16595) (b := 39980) sub' (by decide)
  · exact good_sound (a := 16595) (b := 39980) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 16595) (b := 39980) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16723) (b := 40620) sub' (by decide)
  · exact good_sound (a := 16595) (b := 40748) sub' (by decide)
  · exact good_sound (a := 16595) (b := 40492) sub' (by decide)
  · exact good_sound (a := 16595) (b := 39980) sub' (by decide)
  · exact good_sound (a := 16595) (b := 39980) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16595) (b := 48172) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 16595) (b := 39980) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29886

theorem PEqualNP.Outside.L_lib_29886 : let N : List (List ℕ) := [[6, 13], [7, 8], [1, 15], [4, 10], [0, 5], [11, 12], [2, 14], [3, 4, 8, 9], [3, 4, 9], [3, 4], [4, 5], [0, 6, 12], [0, 6], [2, 6], [1, 2], [1, 3]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29886.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

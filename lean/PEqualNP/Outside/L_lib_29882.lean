import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29882

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 5 ∧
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
  a.testBit 2 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 63, 1, 64, 48, 65, 0, 66, 67, 68, 69, 70, 71, 62, 0, 72]), (5, [2, 73, 30, 74, 46, 0, 0, 75, 76, 77, 78, 79, 80, 47, 0, 81]), (15, [0, 0, 82, 3, 82, 24, 82, 83, 84, 85, 82, 86, 26, 82, 87, 0]), (13, [88, 89, 90, 4, 90, 0, 0, 91, 92, 93, 90, 94, 19, 0, 95, 23]), (6, [0, 5, 96, 12, 96, 97, 0, 98, 99, 100, 96, 101, 102, 96, 97, 0]), (9, [103, 0, 0, 104, 6, 103, 103, 103, 103, 0, 105, 106, 107, 11, 103, 103]), (11, [108, 109, 110, 0, 0, 7, 111, 112, 113, 114, 115, 0, 10, 116, 117, 118]), (12, [8, 119, 120, 120, 0, 0, 121, 122, 123, 9, 120, 124, 0, 125, 126, 127]), (1, [128, 0, 0, 0, 129, 128, 128, 128, 128, 128, 130, 131, 132, 133, 128, 128]), (1, [128, 0, 0, 0, 134, 128, 128, 128, 128, 128, 135, 131, 132, 136, 128, 128]), (12, [137, 119, 120, 120, 0, 0, 121, 122, 123, 138, 120, 124, 0, 125, 126, 127]), (4, [139, 140, 141, 142, 0, 0, 143, 144, 145, 146, 141, 147, 148, 0, 149, 150]), (9, [103, 0, 0, 151, 13, 103, 103, 103, 103, 0, 152, 153, 107, 18, 103, 103]), (11, [108, 109, 110, 0, 0, 14, 154, 112, 113, 114, 115, 0, 17, 155, 117, 118]), (12, [15, 119, 120, 120, 0, 0, 156, 122, 123, 16, 120, 124, 0, 125, 126, 127]), (1, [128, 0, 0, 0, 129, 128, 128, 128, 128, 128, 130, 131, 132, 133, 128, 128]), (1, [128, 0, 0, 0, 134, 128, 128, 128, 128, 128, 135, 131, 132, 136, 128, 128]), (12, [137, 119, 120, 120, 0, 0, 156, 122, 123, 138, 120, 124, 0, 125, 126, 127]), (4, [139, 140, 141, 142, 0, 0, 157, 144, 145, 146, 141, 147, 148, 0, 149, 150]), (3, [158, 158, 20, 0, 0, 158, 158, 158, 158, 158, 159, 160, 0, 21, 158, 158]), (1, [161, 0, 0, 0, 162, 161, 161, 161, 161, 161, 163, 164, 162, 162, 161, 161]), (1, [165, 0, 0, 0, 166, 165, 165, 165, 165, 165, 167, 168, 169, 22, 165, 165]), (4, [170, 171, 141, 172, 0, 0, 173, 174, 175, 176, 141, 177, 178, 0, 179, 180]), (6, [0, 181, 96, 182, 96, 183, 0, 98, 99, 100, 96, 101, 184, 96, 183, 0]), (13, [185, 186, 187, 187, 187, 0, 0, 188, 189, 190, 187, 191, 192, 0, 193, 25]), (6, [0, 181, 96, 182, 96, 194, 0, 98, 99, 100, 96, 101, 195, 96, 194, 0]), (13, [196, 197, 198, 198, 198, 0, 0, 199, 200, 201, 198, 202, 27, 0, 203, 29]), (3, [204, 205, 206, 0, 0, 158, 158, 207, 208, 209, 206, 210, 0, 28, 211, 158]), (4, [212, 213, 141, 214, 0, 0, 215, 216, 217, 218, 141, 219, 220, 0, 221, 222]), (6, [0, 181, 96, 182, 96, 194, 0, 98, 99, 100, 96, 101, 195, 96, 194, 0]), (9, [223, 0, 0, 151, 31, 223, 42, 223, 223, 0, 152, 153, 224, 43, 223, 44]), (11, [108, 225, 110, 0, 0, 32, 226, 227, 113, 114, 115, 0, 41, 155, 117, 228])]
private def br_1 : List (Nat × List Nat) := [(12, [33, 119, 120, 120, 0, 0, 229, 122, 123, 37, 120, 124, 0, 230, 126, 231]), (1, [34, 0, 0, 0, 129, 232, 232, 233, 234, 235, 130, 236, 35, 133, 232, 232]), (15, [0, 0, 237, 237, 237, 238, 237, 239, 240, 241, 237, 242, 243, 237, 238, 0]), (3, [244, 245, 162, 0, 0, 36, 246, 247, 248, 249, 162, 250, 0, 251, 252, 253]), (15, [0, 0, 169, 169, 169, 238, 169, 254, 255, 256, 169, 257, 258, 169, 238, 0]), (1, [259, 0, 0, 0, 134, 259, 259, 259, 259, 38, 135, 260, 39, 136, 259, 259]), (15, [0, 0, 237, 237, 237, 261, 237, 83, 240, 85, 237, 242, 243, 237, 261, 0]), (3, [262, 245, 162, 0, 0, 40, 246, 247, 248, 249, 162, 250, 0, 251, 252, 253]), (15, [0, 0, 169, 169, 169, 261, 169, 254, 255, 256, 169, 257, 258, 169, 261, 0]), (12, [137, 119, 120, 120, 0, 0, 229, 122, 123, 138, 120, 124, 0, 230, 126, 231]), (13, [88, 263, 103, 103, 103, 0, 0, 264, 265, 93, 103, 266, 267, 0, 268, 269]), (4, [139, 140, 141, 142, 0, 0, 270, 144, 145, 146, 141, 147, 148, 0, 149, 271]), (13, [88, 263, 103, 103, 103, 0, 0, 264, 265, 93, 103, 266, 267, 0, 268, 45]), (6, [0, 272, 273, 273, 273, 194, 0, 274, 275, 100, 273, 276, 277, 273, 194, 0]), (12, [278, 279, 280, 280, 0, 0, 281, 282, 283, 284, 280, 285, 0, 286, 287, 288]), (4, [289, 290, 141, 291, 0, 0, 292, 293, 294, 295, 141, 296, 297, 0, 298, 299]), (12, [300, 301, 302, 302, 0, 0, 303, 304, 305, 306, 302, 307, 0, 308, 49, 309]), (11, [108, 310, 110, 0, 0, 50, 311, 312, 113, 114, 115, 0, 313, 314, 315, 316]), (3, [317, 318, 319, 0, 0, 51, 320, 321, 322, 323, 319, 324, 0, 325, 57, 326]), (5, [52, 73, 54, 74, 327, 0, 0, 75, 76, 77, 328, 329, 80, 330, 0, 81]), (15, [0, 0, 82, 53, 331, 332, 332, 83, 84, 85, 82, 333, 258, 334, 87, 0]), (1, [237, 0, 0, 0, 335, 237, 336, 237, 237, 237, 337, 338, 169, 339, 237, 336]), (15, [0, 0, 82, 55, 331, 332, 332, 83, 84, 85, 82, 333, 258, 334, 56, 0]), (1, [237, 0, 0, 0, 335, 237, 336, 237, 237, 237, 337, 338, 169, 339, 237, 336]), (13, [185, 186, 187, 187, 187, 0, 0, 188, 189, 190, 187, 191, 192, 0, 95, 340]), (1, [58, 0, 0, 0, 335, 336, 336, 341, 342, 343, 337, 344, 345, 339, 60, 336]), (15, [0, 0, 237, 237, 237, 332, 237, 239, 240, 241, 237, 242, 243, 237, 59, 0]), (13, [185, 186, 128, 128, 128, 0, 0, 188, 346, 347, 128, 348, 165, 0, 349, 350]), (15, [0, 0, 237, 237, 237, 332, 237, 239, 240, 241, 237, 242, 243, 237, 61, 0]), (13, [351, 186, 128, 128, 128, 0, 0, 188, 346, 347, 128, 348, 165, 0, 95, 340]), (4, [352, 353, 141, 354, 0, 0, 355, 356, 357, 358, 141, 359, 360, 0, 361, 362])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(9557, 20522), (9557, 20520), (9565, 16416), (9557, 21162), (9941, 20778), (9557, 21034), (10581, 21544), (9557, 22568), (9565, 20512), (9557, 53290), (9557, 4138), (9557, 4136), (9557, 4778), (9941, 4394), (9557, 4650), (10581, 5160), (9557, 6184), (9565, 4128), (9557, 36906), (42068, 21419), (42708, 20779), (42324, 21163), (42580, 20907), (44116, 21419), (58452, 5035), (9493, 53354), (9238, 53352), (9236, 54251), (9366, 53352), (9492, 53995), (9748, 53739), (11284, 54251)]
private def lf_1 : List (Nat × Nat) := [(25620, 37867), (9300, 21419), (9244, 16480), (9940, 20779), (9556, 21163), (9812, 20907), (11348, 21419), (9244, 20576), (9244, 50145), (9302, 21417), (10326, 22441), (9302, 23465), (9244, 54241), (3333, 61562), (3078, 62457), (2052, 62459), (3142, 29625), (3206, 62329), (3332, 62203), (3588, 61947), (3076, 62459), (11334, 17329), (19460, 46075), (35846, 29689), (5134, 58353), (5132, 58353), (5198, 25521), (5262, 58225), (5388, 58097), (7180, 58353), (13324, 50161), (21516, 41969)]
private def lf_2 : List (Nat × Nat) := [(37900, 25585), (9244, 50147), (5389, 57458), (6413, 58482), (9244, 52195), (9244, 54243), (5389, 57442), (5644, 57843), (6668, 58867), (5644, 57827), (7429, 57466), (7684, 57851), (1301, 53354), (1054, 58337), (1044, 62443), (1052, 58337), (1118, 25505), (1182, 58209), (1308, 58081), (1556, 53739), (3100, 58337), (5148, 58337), (17436, 41953), (33820, 25569), (42070, 21417), (43094, 22441), (42070, 23465), (35910, 29625), (44102, 17329), (5196, 25521), (1116, 25505), (13332, 50155)]
private def lf_3 : List (Nat × Nat) := [(14356, 51179), (13332, 52203), (1036, 50147), (1036, 62451), (2060, 63475), (1036, 64499), (13340, 50147), (42060, 17331), (43084, 18355), (42060, 19379), (42076, 21411), (1309, 61538), (1046, 61544), (1052, 62435), (33884, 29603), (1436, 61538), (1308, 62179), (1564, 61923), (3100, 62435), (5148, 58339), (17436, 46051), (33820, 29667), (42261, 20586), (42006, 20584), (42012, 16480), (42012, 20576), (9501, 49248), (9246, 49248), (9244, 49248), (9374, 49248), (9500, 49248), (9756, 49248)]
private def lf_4 : List (Nat × Nat) := [(11292, 49248), (13340, 49248), (25628, 32864), (42014, 16480), (42014, 20576), (9501, 53344), (9246, 53344), (9244, 53344), (9374, 53344), (9500, 53344), (9756, 53344), (11292, 53344), (25628, 36960), (1293, 61552), (1038, 61552), (1036, 61552), (1166, 61552), (1292, 61552), (1548, 61552), (3084, 61552), (17420, 45168), (1309, 53344), (1054, 53344), (1052, 53344), (37972, 25515), (1182, 53344), (1308, 53344), (1564, 53344), (3100, 53344), (5140, 58347), (17436, 36960), (37908, 25579)]
private def lf_5 : List (Nat × Nat) := [(42078, 17313), (42078, 21409), (3078, 58353), (35910, 25521), (3206, 58225), (35846, 25585), (37966, 25521), (46158, 17329), (37902, 25585), (5389, 49250), (5389, 58098), (5773, 49506), (5389, 57970), (5389, 59506), (42076, 17315), (5389, 49248), (42716, 16675), (42332, 17059), (42588, 16803), (44124, 17315), (46172, 17315), (1293, 61554), (1038, 58353), (33870, 25521), (1166, 58225), (1292, 62195), (1548, 61939), (3084, 62451), (42062, 17329), (17420, 46067), (33806, 25585), (42716, 20771)]
private def lf_6 : List (Nat × Nat) := [(42332, 21155), (42588, 20899), (44124, 21411), (46164, 17323), (5644, 49635), (5644, 59891), (5644, 49248), (1293, 62066), (9246, 50145), (9374, 50017), (9500, 49889), (11292, 50145), (13340, 50145), (25628, 33761), (42014, 17377), (33886, 25505), (33822, 25569), (9310, 50081), (9308, 50081), (9438, 49953), (9564, 49825), (11356, 50081), (13404, 50081), (5389, 8240), (5134, 8240), (5132, 8240), (5453, 8240), (5262, 8240), (5388, 8240), (5644, 8240), (7180, 8240), (13645, 48)]
private def lf_7 : List (Nat × Nat) := [(21516, 8240), (37902, 8240), (1309, 8224), (1054, 8224), (1052, 8224), (1373, 8224), (1182, 8224), (1308, 8224), (1564, 8224), (3100, 8224), (5148, 8224), (17436, 8224), (33822, 8224), (5389, 24624), (5134, 24624), (5132, 24624), (5453, 24624), (5262, 24624), (5388, 24624), (5644, 24624), (7180, 24624), (13645, 16432), (37902, 24624), (3078, 24624), (3397, 24624), (3206, 24624), (23813, 41082), (11589, 16432), (19717, 45178), (35846, 24624), (1293, 24624), (1038, 24624)]
private def lf_8 : List (Nat × Nat) := [(1036, 24624), (1357, 24624), (1166, 24624), (1292, 24624), (1548, 24624), (3084, 24624), (9549, 16432), (33806, 24624), (21773, 8240), (22797, 9264), (9565, 2080), (21773, 8224), (21773, 41072), (21773, 32864), (21773, 43120), (21773, 41056), (21773, 41074), (21773, 32866), (22797, 42098), (42076, 19363), (21773, 41058), (58388, 5099), (21773, 33506), (22157, 33122), (21773, 33378), (21773, 43122), (17677, 45170), (9500, 49891), (9756, 49635), (11292, 50147), (25628, 33763), (58396, 995)]
private def lf_9 : List (Nat × Nat) := [(9501, 49250), (1309, 24608), (1054, 24608), (1052, 24608), (1373, 24608), (1182, 24608), (1308, 24608), (1564, 24608), (3100, 24608), (5148, 24608), (17685, 36970), (33822, 24608)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 63 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 63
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

private def g_s1 : Graph := extend g_0 14 2

private def g_s2 : Graph := extend g_s1 5 0

private def g_s3 : Graph := extend g_s2 15 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 19 (extend g_s3 13 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 23 (extend g_s3 13 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9493) (b := 53354) sub' (by decide)
  · exact good_sound (a := 9238) (b := 53352) sub' (by decide)
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9366) (b := 53352) sub' (by decide)
  · exact good_sound (a := 9492) (b := 53995) sub' (by decide)
  · exact good_sound (a := 9748) (b := 53739) sub' (by decide)
  · exact good_sound (a := 9236) (b := 54251) sub' (by decide)
  · exact good_sound (a := 11284) (b := 54251) sub' (by decide)
  · exact sound deg 4 19 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 25620) (b := 37867) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 24 (extend g_s2 15 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 26 (extend g_s2 15 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 42068) (b := 21419) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 42068) (b := 21419) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_3
  · exact good_sound (a := 42068) (b := 21419) sub' (by decide)
  · exact good_sound (a := 42708) (b := 20779) sub' (by decide)
  · exact good_sound (a := 42324) (b := 21163) sub' (by decide)
  · exact good_sound (a := 42580) (b := 20907) sub' (by decide)
  · exact good_sound (a := 42068) (b := 21419) sub' (by decide)
  · exact good_sound (a := 44116) (b := 21419) sub' (by decide)
  · exact sound deg 4 26 _ sub' cert_4
  · exact good_sound (a := 42068) (b := 21419) sub' (by decide)
  · exact good_sound (a := 58452) (b := 5035) sub' (by decide)
  · exact absurd rfl hne

private def g_s4 : Graph := extend g_s1 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 31 (extend g_s4 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 42 (extend g_s4 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 43 (extend g_s4 9 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 44 (extend g_s4 9 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 42078) (b := 17313) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 42070) (b := 21417) sub' (by decide)
  · exact sound deg 6 31 _ sub' cert_5
  · exact good_sound (a := 42078) (b := 17313) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_6
  · exact good_sound (a := 42078) (b := 17313) sub' (by decide)
  · exact good_sound (a := 42078) (b := 17313) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 43094) (b := 22441) sub' (by decide)
  · exact good_sound (a := 42070) (b := 23465) sub' (by decide)
  · exact good_sound (a := 42078) (b := 21409) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_7
  · exact good_sound (a := 42078) (b := 17313) sub' (by decide)
  · exact sound deg 3 44 _ sub' cert_8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 46 (extend g_s1 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 47 (extend g_s1 5 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 9557) (b := 4138) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 9557) (b := 4136) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 9557) (b := 4778) sub' (by decide)
  · exact good_sound (a := 9941) (b := 4394) sub' (by decide)
  · exact good_sound (a := 9557) (b := 4650) sub' (by decide)
  · exact good_sound (a := 10581) (b := 5160) sub' (by decide)
  · exact good_sound (a := 9557) (b := 6184) sub' (by decide)
  · exact good_sound (a := 9565) (b := 4128) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_10
  · exact absurd (by decide) hn
  · exact good_sound (a := 9557) (b := 36906) sub' (by decide)

private def g_s5 : Graph := extend g_0 14 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 49 (extend g_s5 12 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5389) (b := 24624) sub' (by decide)
  · exact good_sound (a := 5134) (b := 24624) sub' (by decide)
  · exact good_sound (a := 5132) (b := 24624) sub' (by decide)
  · exact good_sound (a := 5132) (b := 24624) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5453) (b := 24624) sub' (by decide)
  · exact good_sound (a := 5262) (b := 24624) sub' (by decide)
  · exact good_sound (a := 5388) (b := 24624) sub' (by decide)
  · exact good_sound (a := 5644) (b := 24624) sub' (by decide)
  · exact good_sound (a := 5132) (b := 24624) sub' (by decide)
  · exact good_sound (a := 7180) (b := 24624) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 13645) (b := 16432) sub' (by decide)
  · exact sound deg 6 49 _ sub' cert_11
  · exact good_sound (a := 37902) (b := 24624) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 62 (extend g_0 14 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 9557) (b := 20522) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 9557) (b := 20520) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 9565) (b := 16416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9557) (b := 21162) sub' (by decide)
  · exact good_sound (a := 9941) (b := 20778) sub' (by decide)
  · exact good_sound (a := 9557) (b := 21034) sub' (by decide)
  · exact good_sound (a := 10581) (b := 21544) sub' (by decide)
  · exact good_sound (a := 9557) (b := 22568) sub' (by decide)
  · exact good_sound (a := 9565) (b := 20512) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_12
  · exact absurd rfl hne
  · exact good_sound (a := 9557) (b := 53290) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29882

theorem PEqualNP.Outside.L_lib_29882 : let N : List (List ℕ) := [[7, 8], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29882.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

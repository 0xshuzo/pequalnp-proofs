import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30352

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 9], [3, 11], [4, 5], [5, 12], [0, 8], [1, 7], [1, 2], [0, 14], [2, 10], [2, 3], [3, 4], [5, 13], [5, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 8 ∧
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
  a.testBit 2 && b.testBit 8 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 60, 0, 0, 61, 29, 30, 45, 60, 60, 0, 62, 63, 64, 60]), (3, [2, 65, 66, 0, 0, 0, 67, 68, 65, 65, 65, 69, 70, 71, 65]), (5, [0, 3, 72, 72, 73, 0, 74, 75, 0, 5, 6, 76, 77, 78, 7]), (7, [79, 0, 0, 80, 81, 4, 79, 0, 79, 82, 83, 84, 85, 86, 79]), (13, [87, 88, 89, 89, 89, 0, 90, 91, 0, 92, 93, 94, 89, 0, 95]), (1, [96, 0, 0, 97, 98, 99, 96, 96, 100, 0, 101, 102, 103, 104, 100]), (9, [105, 106, 0, 107, 108, 109, 105, 105, 106, 0, 0, 110, 111, 112, 106]), (7, [113, 0, 0, 114, 115, 8, 113, 0, 113, 116, 117, 118, 119, 120, 9]), (13, [87, 88, 89, 89, 89, 0, 90, 91, 0, 92, 93, 94, 89, 0, 95]), (13, [87, 121, 122, 122, 122, 0, 90, 91, 0, 123, 124, 125, 122, 0, 10]), (6, [126, 0, 11, 127, 128, 129, 0, 0, 126, 130, 131, 132, 133, 134, 20]), (8, [0, 135, 12, 136, 137, 138, 19, 139, 0, 140, 141, 142, 143, 144, 0]), (12, [145, 146, 147, 147, 147, 0, 148, 149, 13, 150, 151, 152, 0, 0, 16]), (14, [0, 0, 153, 153, 154, 155, 156, 157, 158, 14, 15, 159, 160, 161, 0]), (1, [162, 0, 0, 163, 164, 165, 162, 166, 167, 0, 168, 169, 170, 171, 167]), (9, [172, 173, 0, 174, 175, 176, 172, 177, 173, 0, 0, 178, 179, 180, 173]), (14, [0, 0, 153, 153, 154, 155, 156, 157, 158, 17, 18, 159, 160, 161, 0]), (1, [162, 0, 0, 163, 164, 165, 162, 166, 167, 0, 168, 169, 170, 171, 167]), (9, [172, 173, 0, 174, 175, 176, 172, 177, 173, 0, 0, 178, 179, 180, 173]), (0, [0, 0, 181, 182, 183, 184, 0, 185, 186, 187, 188, 189, 190, 191, 181]), (8, [0, 135, 21, 136, 137, 138, 28, 139, 0, 140, 141, 142, 143, 144, 0]), (12, [192, 146, 147, 147, 147, 0, 193, 149, 22, 150, 151, 152, 0, 0, 25]), (14, [0, 0, 153, 153, 154, 155, 156, 157, 158, 23, 24, 159, 160, 161, 0]), (1, [162, 0, 0, 163, 98, 99, 162, 162, 100, 0, 168, 102, 103, 104, 100]), (9, [172, 106, 0, 174, 108, 109, 172, 172, 106, 0, 0, 110, 111, 112, 106]), (14, [0, 0, 153, 153, 154, 155, 156, 157, 158, 26, 27, 159, 160, 161, 0]), (1, [162, 0, 0, 163, 98, 99, 162, 162, 100, 0, 168, 102, 103, 104, 100]), (9, [172, 106, 0, 174, 108, 109, 172, 172, 106, 0, 0, 110, 111, 112, 106]), (0, [0, 0, 181, 182, 183, 184, 0, 185, 186, 187, 188, 189, 190, 191, 181]), (3, [194, 65, 195, 0, 0, 0, 196, 197, 65, 65, 65, 198, 70, 71, 65]), (3, [31, 65, 66, 0, 0, 0, 42, 68, 65, 65, 65, 69, 70, 71, 65]), (0, [0, 0, 199, 199, 200, 201, 0, 202, 32, 33, 36, 203, 204, 205, 38])]
private def br_1 : List (Nat × List Nat) := [(5, [0, 206, 72, 72, 73, 0, 207, 75, 0, 208, 209, 76, 77, 78, 186]), (1, [34, 0, 0, 35, 210, 211, 212, 213, 214, 0, 215, 216, 217, 218, 214]), (5, [0, 219, 72, 72, 73, 0, 220, 75, 0, 96, 221, 76, 77, 78, 222]), (5, [0, 219, 72, 72, 73, 0, 223, 75, 0, 97, 224, 76, 77, 78, 222]), (5, [0, 225, 72, 72, 73, 0, 226, 75, 0, 227, 37, 76, 77, 78, 228]), (9, [105, 229, 0, 107, 230, 231, 232, 233, 229, 0, 0, 234, 235, 236, 229]), (5, [0, 206, 72, 72, 73, 0, 207, 75, 0, 208, 209, 76, 77, 78, 39]), (13, [87, 237, 122, 122, 122, 0, 238, 91, 0, 239, 240, 125, 122, 0, 40]), (7, [113, 0, 0, 114, 115, 95, 113, 0, 113, 116, 117, 118, 119, 120, 41]), (14, [0, 0, 153, 153, 154, 155, 156, 157, 158, 241, 242, 159, 160, 161, 0]), (0, [0, 0, 200, 200, 200, 200, 0, 243, 244, 43, 44, 245, 246, 247, 244]), (1, [248, 0, 0, 249, 250, 251, 252, 253, 254, 0, 255, 256, 257, 258, 254]), (9, [259, 260, 0, 261, 262, 263, 264, 265, 260, 0, 0, 266, 267, 268, 260]), (3, [46, 65, 66, 0, 0, 0, 54, 57, 65, 65, 65, 69, 70, 71, 65]), (5, [0, 47, 72, 72, 73, 0, 269, 270, 0, 48, 49, 76, 77, 78, 50]), (6, [271, 0, 271, 271, 272, 273, 0, 0, 274, 275, 276, 277, 278, 279, 274]), (1, [96, 0, 0, 97, 98, 99, 96, 96, 100, 0, 101, 102, 103, 104, 100]), (9, [105, 106, 0, 107, 108, 109, 105, 105, 106, 0, 0, 110, 111, 112, 106]), (6, [271, 0, 271, 271, 272, 273, 0, 0, 126, 280, 281, 277, 278, 279, 51]), (13, [87, 282, 122, 122, 122, 0, 283, 284, 0, 285, 286, 125, 122, 0, 52]), (7, [113, 0, 0, 114, 115, 95, 113, 0, 113, 116, 117, 118, 119, 120, 53]), (14, [0, 0, 153, 153, 154, 155, 156, 157, 158, 287, 288, 159, 160, 161, 0]), (0, [0, 0, 289, 289, 289, 289, 0, 290, 244, 55, 56, 291, 292, 293, 244]), (1, [248, 0, 0, 249, 250, 251, 252, 253, 254, 0, 294, 256, 257, 258, 254]), (9, [259, 260, 0, 261, 262, 263, 264, 265, 260, 0, 0, 266, 267, 268, 260]), (6, [295, 0, 272, 272, 296, 297, 0, 0, 295, 58, 59, 298, 299, 300, 295]), (1, [301, 0, 0, 302, 303, 304, 301, 305, 301, 0, 306, 307, 308, 309, 301]), (9, [310, 310, 0, 311, 312, 313, 310, 314, 310, 0, 0, 315, 316, 317, 310])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(253, 18178), (237, 30482), (237, 32530), (253, 30466), (253, 26370), (2293, 18186), (12, 18371), (204, 18179), (140, 18243), (2060, 18371), (2293, 30474), (2293, 26378), (44, 18371), (60, 18371), (252, 18179), (188, 18243), (2108, 18371), (4156, 18371), (8252, 18371), (62, 16833), (2102, 16841), (46, 29137), (62, 18369), (62, 17857), (46, 31185), (62, 29121), (62, 25025), (14549, 18218), (12318, 16865), (12316, 18403), (12508, 18179), (12444, 18243)]
private def lf_1 : List (Nat × Nat) := [(12828, 16865), (13340, 16865), (14364, 18403), (28702, 481), (572, 16835), (2612, 16843), (205, 28978), (205, 16674), (205, 16642), (572, 17859), (205, 31026), (205, 28962), (205, 24866), (1084, 17347), (205, 17154), (3124, 17355), (205, 29490), (205, 17186), (205, 31538), (205, 29474), (205, 25378), (16446, 449), (18486, 457), (16430, 12753), (16446, 1985), (16446, 1473), (16430, 14801), (16446, 12737), (16446, 8641), (12318, 16833), (12316, 18371), (12828, 16833)]
private def lf_2 : List (Nat × Nat) := [(13340, 16833), (14364, 18371), (16446, 321), (18486, 329), (16430, 12625), (28702, 353), (16446, 1857), (16446, 1345), (16430, 14673), (16446, 12609), (16446, 8513), (30805, 1834), (30742, 296), (15, 12592), (15, 288), (30805, 1962), (30742, 1832), (30742, 1320), (15, 14640), (15, 12576), (15, 8480), (6229, 18218), (4126, 16833), (4124, 18371), (4188, 18179), (4252, 18243), (4636, 16833), (5148, 16833), (6172, 18371), (16444, 1987), (15, 28976), (15, 16672)]
private def lf_3 : List (Nat × Nat) := [(15, 16832), (15, 16768), (15, 16640), (15, 31024), (15, 28960), (15, 24864), (16956, 451), (18996, 459), (77, 28978), (77, 16674), (77, 16770), (77, 16642), (16956, 1475), (77, 31026), (77, 28962), (77, 24866), (17468, 963), (77, 17154), (19508, 971), (77, 29490), (77, 17186), (77, 17282), (77, 31538), (77, 29474), (77, 25378), (30741, 2026), (18486, 265), (16430, 12561), (28702, 289), (30869, 1898), (16446, 257), (16446, 1793)]
private def lf_4 : List (Nat × Nat) := [(16446, 1281), (16430, 14609), (16446, 12545), (16446, 8449), (6357, 18218), (4316, 18179), (205, 18210), (12, 18403), (204, 18211), (140, 18275), (2060, 18403), (13, 18370), (61, 18370), (45, 18370), (141, 18242), (2061, 18370), (4141, 18370), (8237, 18370), (62, 16641), (126, 16641), (572, 16641), (1084, 16641), (525, 28978), (525, 16674), (525, 16834), (525, 16770), (525, 16642), (525, 17858), (525, 31026), (525, 28962), (525, 24866), (2102, 18185)]
private def lf_5 : List (Nat × Nat) := [(252, 16643), (1084, 16835), (18486, 1801), (2166, 18185), (3124, 16843), (2102, 17673), (2166, 17673), (2612, 17673), (18486, 1289), (1037, 17154), (1037, 29490), (1037, 17186), (1037, 17346), (1037, 17282), (1037, 31538), (1037, 29474), (1037, 25378), (12318, 16641), (12382, 16641), (12828, 16641), (13340, 16641), (15, 18368), (15, 17856), (189, 18242), (78, 16641), (2109, 18370), (4157, 18370), (8253, 18370), (204, 16643), (2613, 16842), (557, 28946), (204, 16675)]
private def lf_6 : List (Nat × Nat) := [(573, 16834), (573, 16770), (573, 16642), (573, 17858), (557, 30994), (573, 28930), (573, 24834), (204, 17155), (1085, 17154), (3125, 17354), (1069, 29458), (204, 17187), (1085, 17346), (1085, 17282), (1069, 31506), (1085, 29442), (1085, 25346), (2292, 18187), (2228, 18251), (77, 18306), (125, 18306), (109, 18306), (62, 16705), (2102, 18249), (2102, 17737), (2125, 18306), (4205, 18306), (8301, 18306), (18486, 1865), (18486, 1353), (12318, 16705), (14548, 18219)]
private def lf_7 : List (Nat × Nat) := [(12444, 16705), (12828, 16705), (13340, 16705), (15, 18304), (15, 17792), (61, 18306), (2229, 18250), (2109, 18306), (4157, 18306), (8253, 18306), (573, 17794), (140, 16705), (140, 29041), (140, 16737), (140, 31089), (140, 29025), (140, 24929), (140, 16707), (2677, 16778), (140, 29043), (140, 16739), (637, 16770), (637, 17794), (140, 31091), (140, 29027), (140, 24931), (140, 17219), (3189, 17290), (140, 29555), (140, 17251), (1149, 17282), (140, 31603)]
private def lf_8 : List (Nat × Nat) := [(140, 29539), (140, 25443)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 60 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 60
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

private def g_s1 : Graph := extend g_0 10 0

private def g_s2 : Graph := extend g_s1 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 3 (extend g_s2 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s2 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_s2 5 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 5 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_s3 7 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 7 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 10 (extend g_s4 13 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14549) (b := 18218) sub' (by decide)
  · exact good_sound (a := 12318) (b := 16833) sub' (by decide)
  · exact good_sound (a := 12316) (b := 18371) sub' (by decide)
  · exact good_sound (a := 12316) (b := 18371) sub' (by decide)
  · exact good_sound (a := 12316) (b := 18371) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12508) (b := 18179) sub' (by decide)
  · exact good_sound (a := 12444) (b := 18243) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12828) (b := 16833) sub' (by decide)
  · exact good_sound (a := 13340) (b := 16833) sub' (by decide)
  · exact good_sound (a := 14364) (b := 18371) sub' (by decide)
  · exact good_sound (a := 12316) (b := 18371) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 10 _ sub' cert_4

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16446) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18486) (b := 457) sub' (by decide)
  · exact good_sound (a := 16430) (b := 12753) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 16446) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16446) (b := 449) sub' (by decide)
  · exact good_sound (a := 16446) (b := 1985) sub' (by decide)
  · exact good_sound (a := 16446) (b := 1473) sub' (by decide)
  · exact good_sound (a := 16430) (b := 14801) sub' (by decide)
  · exact good_sound (a := 16446) (b := 12737) sub' (by decide)
  · exact good_sound (a := 16446) (b := 8641) sub' (by decide)
  · exact node_4 deg sub'

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 3 _ sub' cert_0
  · exact good_sound (a := 44) (b := 18371) sub' (by decide)
  · exact good_sound (a := 44) (b := 18371) sub' (by decide)
  · exact good_sound (a := 60) (b := 18371) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 252) (b := 18179) sub' (by decide)
  · exact good_sound (a := 188) (b := 18243) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 5 _ sub' cert_1
  · exact sound deg 2 6 _ sub' cert_2
  · exact good_sound (a := 2108) (b := 18371) sub' (by decide)
  · exact good_sound (a := 4156) (b := 18371) sub' (by decide)
  · exact good_sound (a := 8252) (b := 18371) sub' (by decide)
  · exact node_3 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 12) (b := 18371) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 204) (b := 18179) sub' (by decide)
  · exact good_sound (a := 140) (b := 18243) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2060) (b := 18371) sub' (by decide)
  · exact good_sound (a := 2293) (b := 30474) sub' (by decide)
  · exact good_sound (a := 2293) (b := 26378) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 29 (extend g_0 10 5) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 31 (extend g_s5 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 42 (extend g_s5 3 6) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 31 _ sub' cert_6
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 12) (b := 18371) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 42 _ sub' cert_7
  · exact good_sound (a := 140) (b := 18243) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2060) (b := 18371) sub' (by decide)
  · exact good_sound (a := 2293) (b := 30474) sub' (by decide)
  · exact good_sound (a := 2293) (b := 26378) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)

private def g_s6 : Graph := extend g_0 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 46 (extend g_s6 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 54 (extend g_s6 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 57 (extend g_s6 3 7) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 46 _ sub' cert_8
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 12) (b := 18371) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 54 _ sub' cert_9
  · exact sound deg 3 57 _ sub' cert_10
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)
  · exact good_sound (a := 2060) (b := 18371) sub' (by decide)
  · exact good_sound (a := 2293) (b := 30474) sub' (by decide)
  · exact good_sound (a := 2293) (b := 26378) sub' (by decide)
  · exact good_sound (a := 2293) (b := 18186) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 253) (b := 18178) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 237) (b := 30482) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_5
  · exact node_5 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 253) (b := 18178) sub' (by decide)
  · exact good_sound (a := 253) (b := 18178) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 237) (b := 32530) sub' (by decide)
  · exact good_sound (a := 253) (b := 30466) sub' (by decide)
  · exact good_sound (a := 253) (b := 26370) sub' (by decide)
  · exact good_sound (a := 253) (b := 18178) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30352

theorem PEqualNP.Outside.L_lib_30352 : let N : List (List ℕ) := [[1, 6], [2, 9], [3, 11], [4, 5], [5, 12], [0, 8], [1, 7], [1, 2], [0, 14], [2, 10], [2, 3], [3, 4], [5, 13], [5, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30352.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

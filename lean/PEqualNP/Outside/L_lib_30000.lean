import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30000

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9], [0, 3], [1, 13], [0, 4], [2, 5], [0, 6], [2, 7], [0, 8], [0, 2], [2, 11], [2, 12], [1, 10], [1, 2], [1, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 11 ∧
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
  a.testBit 1 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [101, 0, 0, 1, 70, 102, 103, 104, 105, 106, 107, 107, 0, 108, 109]), (8, [0, 110, 0, 111, 111, 111, 111, 111, 0, 112, 111, 111, 111, 2, 50]), (14, [0, 0, 3, 113, 113, 113, 113, 113, 113, 114, 113, 113, 113, 113, 0]), (1, [0, 0, 115, 0, 116, 117, 118, 119, 120, 4, 5, 6, 121, 122, 123]), (0, [0, 124, 0, 125, 126, 127, 128, 129, 130, 0, 131, 131, 132, 131, 131]), (11, [133, 0, 134, 135, 136, 137, 138, 139, 140, 141, 0, 0, 142, 143, 144]), (7, [0, 145, 7, 146, 146, 146, 146, 0, 0, 147, 146, 146, 146, 28, 49]), (13, [8, 0, 24, 148, 148, 148, 148, 148, 148, 149, 148, 148, 148, 0, 0]), (6, [9, 150, 0, 151, 151, 151, 0, 0, 14, 152, 151, 151, 151, 19, 153]), (9, [154, 154, 0, 155, 156, 157, 158, 159, 160, 0, 10, 0, 161, 12, 13]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 11, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 173, 174, 175, 176, 0, 177, 0, 178, 179]), (2, [180, 0, 0, 181, 181, 181, 181, 181, 181, 182, 181, 181, 181, 0, 183]), (2, [184, 0, 0, 185, 185, 185, 185, 185, 185, 184, 185, 185, 185, 0, 184]), (9, [154, 154, 0, 155, 156, 157, 186, 187, 160, 0, 15, 0, 161, 17, 18]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 16, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 188, 189, 175, 176, 0, 177, 0, 178, 179]), (2, [180, 0, 0, 181, 181, 181, 181, 181, 181, 182, 181, 181, 181, 0, 183]), (2, [184, 0, 0, 185, 185, 185, 185, 185, 185, 184, 185, 185, 185, 0, 184]), (9, [154, 154, 0, 155, 156, 157, 186, 159, 160, 0, 20, 0, 161, 22, 23]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 21, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 188, 174, 175, 176, 0, 177, 0, 178, 179]), (2, [190, 0, 0, 181, 181, 181, 181, 181, 181, 191, 181, 181, 181, 0, 183]), (2, [192, 0, 0, 185, 185, 185, 185, 185, 185, 192, 185, 185, 185, 0, 192]), (9, [154, 154, 0, 155, 156, 157, 186, 159, 160, 0, 25, 0, 161, 27, 193]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 26, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 188, 174, 175, 176, 0, 177, 0, 178, 194]), (2, [180, 0, 0, 181, 181, 181, 181, 181, 181, 182, 181, 181, 181, 0, 183]), (13, [29, 0, 45, 148, 148, 148, 148, 148, 148, 149, 148, 148, 148, 0, 0]), (6, [30, 150, 0, 151, 151, 151, 0, 0, 35, 152, 151, 151, 151, 40, 153]), (9, [154, 154, 0, 155, 156, 157, 158, 159, 160, 0, 31, 0, 161, 33, 34]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 32, 162, 162])]
private def br_1 : List (Nat × List Nat) := [(10, [169, 169, 0, 170, 171, 172, 173, 174, 175, 176, 0, 177, 0, 178, 179]), (2, [195, 0, 0, 181, 181, 181, 181, 181, 181, 196, 181, 181, 181, 0, 183]), (2, [197, 0, 0, 185, 185, 185, 185, 185, 185, 197, 185, 185, 185, 0, 197]), (9, [154, 154, 0, 155, 156, 157, 186, 187, 160, 0, 36, 0, 161, 38, 39]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 37, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 188, 189, 175, 176, 0, 177, 0, 178, 179]), (2, [195, 0, 0, 181, 181, 181, 181, 181, 181, 196, 181, 181, 181, 0, 183]), (2, [197, 0, 0, 185, 185, 185, 185, 185, 185, 197, 185, 185, 185, 0, 197]), (9, [154, 154, 0, 155, 156, 157, 186, 159, 160, 0, 41, 0, 161, 43, 44]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 42, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 188, 174, 175, 176, 0, 177, 0, 178, 179]), (2, [190, 0, 0, 181, 181, 181, 181, 181, 181, 191, 181, 181, 181, 0, 183]), (2, [192, 0, 0, 185, 185, 185, 185, 185, 185, 192, 185, 185, 185, 0, 192]), (9, [154, 154, 0, 155, 156, 157, 186, 159, 160, 0, 46, 0, 161, 48, 193]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 47, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 188, 174, 175, 176, 0, 177, 0, 178, 194]), (2, [195, 0, 0, 181, 181, 181, 181, 181, 181, 196, 181, 181, 181, 0, 183]), (13, [198, 0, 199, 148, 148, 148, 148, 148, 148, 149, 148, 148, 148, 0, 0]), (14, [0, 0, 51, 200, 200, 200, 200, 200, 200, 201, 200, 200, 200, 113, 0]), (1, [0, 0, 202, 0, 116, 117, 118, 119, 120, 52, 53, 54, 121, 203, 123]), (0, [0, 124, 0, 125, 126, 127, 128, 129, 130, 0, 204, 204, 132, 131, 204]), (11, [133, 0, 134, 205, 206, 207, 208, 209, 210, 141, 0, 0, 211, 143, 144]), (7, [0, 145, 55, 146, 146, 146, 146, 0, 0, 147, 146, 146, 146, 60, 65]), (9, [154, 154, 0, 155, 156, 157, 186, 159, 160, 0, 56, 0, 161, 58, 59]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 57, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 188, 174, 175, 176, 0, 177, 0, 178, 179]), (2, [212, 0, 0, 183, 183, 183, 183, 183, 183, 213, 183, 183, 183, 0, 183]), (13, [214, 0, 193, 193, 193, 193, 193, 193, 193, 215, 193, 193, 193, 0, 0]), (13, [214, 0, 216, 217, 217, 217, 217, 217, 61, 218, 217, 217, 217, 0, 0]), (9, [154, 154, 0, 219, 220, 221, 222, 187, 160, 0, 62, 0, 223, 64, 193]), (11, [133, 0, 168, 163, 164, 165, 166, 167, 168, 141, 0, 0, 63, 168, 168]), (10, [169, 169, 0, 224, 225, 226, 227, 189, 175, 176, 0, 177, 0, 228, 194])]
private def br_2 : List (Nat × List Nat) := [(2, [195, 0, 0, 183, 183, 183, 183, 183, 183, 196, 183, 183, 183, 0, 183]), (9, [154, 154, 0, 155, 156, 157, 186, 159, 160, 0, 66, 0, 161, 68, 69]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 67, 162, 162]), (10, [169, 169, 0, 170, 171, 172, 188, 174, 175, 176, 0, 177, 0, 178, 179]), (2, [229, 0, 0, 183, 183, 183, 183, 183, 183, 230, 183, 183, 183, 0, 183]), (13, [198, 0, 193, 193, 193, 193, 193, 193, 193, 231, 193, 193, 193, 0, 0]), (8, [0, 110, 0, 111, 232, 232, 232, 232, 0, 233, 232, 232, 232, 71, 84]), (14, [0, 0, 72, 113, 234, 234, 234, 234, 234, 235, 234, 234, 234, 234, 0]), (7, [0, 145, 73, 146, 236, 236, 236, 0, 0, 237, 236, 236, 236, 78, 83]), (9, [238, 238, 0, 239, 156, 240, 241, 242, 243, 0, 74, 0, 161, 76, 77]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 75, 162, 162]), (10, [244, 244, 0, 245, 171, 246, 247, 248, 249, 176, 0, 177, 0, 178, 179]), (2, [180, 0, 0, 181, 250, 250, 250, 250, 250, 182, 250, 250, 250, 0, 251]), (2, [184, 0, 0, 185, 252, 252, 252, 252, 252, 184, 252, 252, 252, 0, 184]), (9, [238, 238, 0, 239, 156, 240, 241, 242, 243, 0, 79, 0, 161, 81, 82]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 80, 162, 162]), (10, [244, 244, 0, 245, 171, 246, 247, 248, 249, 176, 0, 177, 0, 178, 179]), (2, [195, 0, 0, 181, 250, 250, 250, 250, 250, 196, 250, 250, 250, 0, 251]), (2, [197, 0, 0, 185, 252, 252, 252, 252, 252, 197, 252, 252, 252, 0, 197]), (13, [198, 0, 199, 148, 253, 253, 253, 253, 253, 254, 253, 253, 253, 0, 0]), (14, [0, 0, 85, 200, 255, 255, 255, 255, 255, 256, 255, 255, 255, 234, 0]), (7, [0, 145, 86, 146, 236, 236, 236, 0, 0, 237, 236, 236, 236, 91, 96]), (9, [238, 238, 0, 239, 156, 240, 241, 242, 243, 0, 87, 0, 161, 89, 90]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 88, 162, 162]), (10, [244, 244, 0, 245, 171, 246, 247, 248, 249, 176, 0, 177, 0, 178, 179]), (2, [212, 0, 0, 183, 251, 251, 251, 251, 251, 213, 251, 251, 251, 0, 251]), (13, [214, 0, 257, 193, 257, 257, 257, 257, 257, 215, 257, 257, 257, 0, 0]), (13, [214, 0, 216, 217, 258, 258, 258, 258, 92, 259, 258, 258, 258, 0, 0]), (9, [238, 238, 0, 239, 220, 260, 261, 262, 243, 0, 93, 0, 223, 95, 257]), (11, [133, 0, 168, 163, 164, 165, 166, 167, 168, 141, 0, 0, 94, 168, 168]), (10, [244, 244, 0, 245, 225, 263, 264, 265, 249, 176, 0, 177, 0, 228, 266]), (2, [195, 0, 0, 183, 251, 251, 251, 251, 251, 196, 251, 251, 251, 0, 251])]
private def br_3 : List (Nat × List Nat) := [(9, [238, 238, 0, 239, 156, 240, 241, 242, 243, 0, 97, 0, 161, 99, 100]), (11, [133, 0, 162, 163, 164, 165, 166, 167, 168, 141, 0, 0, 98, 162, 162]), (10, [244, 244, 0, 245, 171, 246, 247, 248, 249, 176, 0, 177, 0, 178, 179]), (2, [229, 0, 0, 183, 251, 251, 251, 251, 251, 230, 251, 251, 251, 0, 251]), (13, [198, 0, 257, 193, 257, 257, 257, 257, 257, 231, 257, 257, 257, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(30, 7681), (30, 8161), (30, 8129), (30, 8065), (30, 7937), (7, 7680), (7, 7168), (30, 32257), (30, 24065), (506, 32261), (7, 7672), (7, 8184), (7, 32248), (7, 32760), (6, 32761), (22, 7689), (102, 7689), (70, 7737), (390, 7737), (262, 7929), (4098, 28165), (8194, 8185), (16386, 8185), (3, 32252), (11, 31748), (51, 31748), (35, 31772), (195, 31772), (131, 31868), (259, 31868), (518, 32249), (4099, 27652)]
private def lf_1 : List (Nat × Nat) := [(30, 2561), (5122, 27141), (1030, 27641), (1030, 27633), (30, 27617), (30, 27585), (30, 27521), (30, 27393), (7, 2560), (1030, 31737), (30, 27137), (30, 18945), (250, 32261), (7, 7416), (7, 7928), (7, 15864), (7, 16376), (122, 32261), (7, 7288), (7, 7800), (16506, 15877), (515, 32252), (523, 31748), (563, 31748), (547, 31772), (579, 31772), (643, 31868), (771, 31996), (4611, 27652), (5635, 26628), (5635, 27132), (5635, 27124)]
private def lf_2 : List (Nat × Nat) := [(5635, 27108), (5635, 27076), (5635, 27012), (5635, 26884), (1539, 31228), (1547, 30724), (1587, 30724), (1571, 30748), (1603, 30748), (1667, 30844), (1795, 30972), (7, 3584), (7, 3072), (30, 28161), (30, 19969), (8698, 7685), (8707, 7676), (8698, 7684), (8707, 24060), (8698, 24069), (16899, 7676), (707, 31772), (643, 32124), (1731, 30748), (1667, 31100), (8314, 7685), (8314, 7684), (8314, 24069), (16899, 15868), (17923, 14844), (8442, 7685), (8442, 7684)]
private def lf_3 : List (Nat × Nat) := [(8442, 24069), (16634, 15877), (16634, 15364), (7, 24056), (7, 24568), (6, 24569), (8194, 24569), (518, 24057), (1030, 19449), (1030, 19441), (30, 19425), (30, 19393), (30, 19329), (30, 19201), (1030, 23545), (16890, 7685), (16890, 7684), (16890, 15877), (16890, 15876), (16890, 15364), (7, 15608), (7, 16120), (523, 32004), (563, 32004), (547, 32028), (707, 32028), (4611, 27908), (1547, 30980), (1587, 30980), (1571, 31004), (1731, 31004), (30, 28417)]
private def lf_4 : List (Nat × Nat) := [(16634, 7685), (16634, 7684), (16634, 15876), (7, 7664), (7, 8176), (7, 32240), (7, 32752), (7, 7408), (7, 7920), (515, 32244), (523, 32244), (547, 31764), (707, 31764), (643, 31860), (771, 31988), (1539, 31220), (1547, 31220), (1571, 30740), (1731, 30740), (1667, 30836), (1795, 30964), (8707, 7668), (8707, 24052), (16899, 7668), (7, 15856), (7, 16368), (7, 24048), (7, 24560), (16899, 15860), (7, 15600), (7, 16112), (547, 32020)]
private def lf_5 : List (Nat × Nat) := [(707, 32020), (643, 32116), (1571, 30996), (1731, 30996), (1667, 31092), (17923, 14836)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 101 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 101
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

private def g_s1 : Graph := extend g_0 12 3

private def g_s2 : Graph := extend g_s1 8 13

private def g_s3 : Graph := extend g_s2 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 4 (extend g_s3 1 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s3 1 10) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 7 (extend g_s4 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 28 (extend g_s4 7 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 49 (extend g_s4 7 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 250) (b := 32261) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_2
  · exact good_sound (a := 7) (b := 7416) sub' (by decide)
  · exact good_sound (a := 7) (b := 7416) sub' (by decide)
  · exact good_sound (a := 7) (b := 7416) sub' (by decide)
  · exact good_sound (a := 7) (b := 7416) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7) (b := 7928) sub' (by decide)
  · exact good_sound (a := 7) (b := 7416) sub' (by decide)
  · exact good_sound (a := 7) (b := 7416) sub' (by decide)
  · exact good_sound (a := 7) (b := 7416) sub' (by decide)
  · exact sound deg 6 28 _ sub' cert_3
  · exact sound deg 2 49 _ sub' cert_4

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 32761) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 7689) sub' (by decide)
  · exact good_sound (a := 102) (b := 7689) sub' (by decide)
  · exact good_sound (a := 70) (b := 7737) sub' (by decide)
  · exact good_sound (a := 390) (b := 7737) sub' (by decide)
  · exact good_sound (a := 262) (b := 7929) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_0
  · exact sound deg 2 5 _ sub' cert_1
  · exact node_4 deg sub'
  · exact good_sound (a := 4098) (b := 28165) sub' (by decide)
  · exact good_sound (a := 8194) (b := 8185) sub' (by decide)
  · exact good_sound (a := 16386) (b := 8185) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32760) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact absurd rfl hne

private def g_s5 : Graph := extend g_s1 8 14

private def g_s6 : Graph := extend g_s5 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 52 (extend g_s6 1 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 53 (extend g_s6 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 54 (extend g_s6 1 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 24569) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 22) (b := 7689) sub' (by decide)
  · exact good_sound (a := 102) (b := 7689) sub' (by decide)
  · exact good_sound (a := 70) (b := 7737) sub' (by decide)
  · exact good_sound (a := 390) (b := 7737) sub' (by decide)
  · exact good_sound (a := 262) (b := 7929) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_5
  · exact sound deg 2 53 _ sub' cert_6
  · exact sound deg 6 54 _ sub' cert_7
  · exact good_sound (a := 4098) (b := 28165) sub' (by decide)
  · exact good_sound (a := 8194) (b := 24569) sub' (by decide)
  · exact good_sound (a := 16386) (b := 8185) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24568) sub' (by decide)
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 32248) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 506) (b := 32261) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7) (b := 8184) sub' (by decide)
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_5 deg sub'

private def g_s7 : Graph := extend g_0 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 71 (extend g_s7 8 13) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 8 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 85 (extend g_s8 14 2) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 85 _ sub' cert_9
  · exact good_sound (a := 7) (b := 24056) sub' (by decide)
  · exact good_sound (a := 7) (b := 24048) sub' (by decide)
  · exact good_sound (a := 7) (b := 24048) sub' (by decide)
  · exact good_sound (a := 7) (b := 24048) sub' (by decide)
  · exact good_sound (a := 7) (b := 24048) sub' (by decide)
  · exact good_sound (a := 7) (b := 24048) sub' (by decide)
  · exact good_sound (a := 7) (b := 24560) sub' (by decide)
  · exact good_sound (a := 7) (b := 24048) sub' (by decide)
  · exact good_sound (a := 7) (b := 24048) sub' (by decide)
  · exact good_sound (a := 7) (b := 24048) sub' (by decide)
  · exact good_sound (a := 7) (b := 32240) sub' (by decide)
  · exact absurd rfl hne

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 506) (b := 32261) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7) (b := 7672) sub' (by decide)
  · exact good_sound (a := 7) (b := 7664) sub' (by decide)
  · exact good_sound (a := 7) (b := 7664) sub' (by decide)
  · exact good_sound (a := 7) (b := 7664) sub' (by decide)
  · exact good_sound (a := 7) (b := 7664) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7) (b := 8176) sub' (by decide)
  · exact good_sound (a := 7) (b := 7664) sub' (by decide)
  · exact good_sound (a := 7) (b := 7664) sub' (by decide)
  · exact good_sound (a := 7) (b := 7664) sub' (by decide)
  · exact sound deg 6 71 _ sub' cert_8
  · exact node_8 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 30) (b := 7681) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact node_7 deg sub'
  · exact good_sound (a := 30) (b := 8161) sub' (by decide)
  · exact good_sound (a := 30) (b := 8129) sub' (by decide)
  · exact good_sound (a := 30) (b := 8065) sub' (by decide)
  · exact good_sound (a := 30) (b := 7937) sub' (by decide)
  · exact good_sound (a := 7) (b := 7680) sub' (by decide)
  · exact good_sound (a := 7) (b := 7168) sub' (by decide)
  · exact good_sound (a := 7) (b := 7168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30) (b := 32257) sub' (by decide)
  · exact good_sound (a := 30) (b := 24065) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30000

theorem PEqualNP.Outside.L_lib_30000 : let N : List (List ℕ) := [[2, 9], [0, 3], [1, 13], [0, 4], [2, 5], [0, 6], [2, 7], [0, 8], [0, 2], [2, 11], [2, 12], [1, 10], [1, 2], [1, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30000.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

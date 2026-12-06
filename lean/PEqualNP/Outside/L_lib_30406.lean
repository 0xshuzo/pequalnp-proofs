import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30406

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 13], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [4, 5], [5, 14], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 11 ∧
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
  a.testBit 6 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [62, 1, 62, 0, 0, 62, 6, 62, 62, 62, 0, 62, 62, 11, 52, 62]), (9, [63, 0, 0, 64, 63, 63, 2, 63, 63, 0, 5, 63, 63, 63, 63, 63]), (15, [0, 65, 65, 66, 67, 67, 0, 3, 4, 68, 65, 67, 67, 67, 67, 0]), (0, [0, 0, 69, 70, 71, 72, 73, 0, 74, 75, 76, 72, 72, 77, 78, 72]), (7, [79, 0, 80, 81, 82, 83, 79, 0, 0, 84, 85, 83, 83, 86, 87, 83]), (2, [88, 89, 0, 0, 90, 88, 89, 88, 88, 88, 0, 88, 88, 91, 92, 88]), (9, [63, 0, 0, 64, 63, 63, 7, 63, 63, 0, 10, 63, 63, 63, 63, 63]), (15, [0, 65, 93, 66, 67, 67, 0, 8, 9, 94, 95, 67, 67, 67, 67, 0]), (0, [0, 0, 96, 97, 71, 72, 73, 0, 74, 75, 98, 72, 72, 77, 78, 72]), (7, [79, 0, 99, 100, 82, 83, 79, 0, 0, 101, 102, 83, 83, 86, 87, 83]), (2, [88, 89, 0, 0, 90, 88, 89, 88, 88, 88, 0, 88, 88, 91, 92, 88]), (9, [103, 0, 0, 104, 105, 103, 12, 103, 103, 0, 15, 103, 103, 16, 27, 103]), (15, [0, 65, 93, 106, 107, 108, 0, 13, 14, 68, 95, 108, 108, 109, 109, 0]), (0, [0, 0, 69, 110, 71, 111, 73, 0, 74, 75, 76, 111, 111, 77, 78, 111]), (7, [79, 0, 80, 112, 82, 113, 79, 0, 0, 101, 85, 113, 113, 86, 87, 113]), (2, [88, 89, 0, 0, 90, 88, 89, 88, 88, 88, 0, 88, 88, 91, 92, 88]), (2, [88, 114, 0, 0, 17, 88, 114, 88, 88, 88, 0, 88, 88, 22, 115, 88]), (4, [18, 116, 117, 118, 0, 0, 119, 19, 20, 120, 121, 122, 122, 0, 123, 21]), (15, [0, 124, 125, 126, 107, 127, 0, 128, 129, 130, 131, 127, 127, 132, 133, 0]), (0, [0, 0, 134, 135, 136, 137, 138, 0, 139, 140, 141, 142, 143, 144, 145, 146]), (7, [147, 0, 148, 149, 150, 151, 147, 0, 0, 152, 153, 154, 155, 156, 157, 158]), (5, [159, 160, 161, 162, 163, 0, 0, 164, 165, 166, 167, 168, 168, 169, 170, 0]), (4, [23, 116, 117, 118, 0, 0, 171, 24, 25, 120, 172, 122, 122, 0, 123, 26]), (15, [0, 173, 125, 174, 107, 175, 0, 176, 177, 178, 179, 175, 175, 180, 181, 0]), (0, [0, 0, 134, 182, 136, 137, 138, 0, 139, 140, 141, 142, 143, 144, 145, 146]), (7, [147, 0, 148, 183, 150, 151, 147, 0, 0, 152, 153, 154, 155, 156, 157, 158]), (5, [159, 184, 161, 185, 163, 0, 0, 164, 165, 166, 167, 168, 168, 169, 170, 0]), (2, [88, 114, 0, 0, 28, 88, 114, 88, 88, 88, 0, 88, 88, 33, 38, 88]), (15, [0, 186, 187, 188, 107, 108, 0, 29, 30, 189, 190, 108, 108, 191, 31, 0]), (0, [0, 0, 192, 193, 71, 111, 73, 0, 194, 195, 76, 111, 111, 77, 78, 111]), (7, [79, 0, 196, 197, 82, 113, 79, 0, 0, 198, 85, 113, 113, 86, 87, 113]), (4, [133, 133, 133, 181, 0, 0, 133, 199, 200, 201, 202, 122, 122, 0, 203, 32])]
private def br_1 : List (Nat × List Nat) := [(5, [204, 160, 161, 162, 163, 0, 0, 205, 206, 207, 167, 168, 168, 169, 170, 0]), (15, [0, 208, 187, 106, 107, 108, 0, 34, 35, 68, 209, 108, 108, 191, 36, 0]), (0, [0, 0, 69, 110, 71, 111, 73, 0, 210, 195, 76, 111, 111, 77, 78, 111]), (7, [79, 0, 80, 112, 82, 113, 79, 0, 0, 198, 85, 113, 113, 86, 87, 113]), (4, [181, 181, 181, 181, 0, 0, 181, 199, 200, 201, 202, 122, 122, 0, 203, 37]), (5, [204, 184, 161, 185, 163, 0, 0, 205, 206, 207, 167, 168, 168, 169, 170, 0]), (8, [211, 39, 0, 212, 211, 211, 44, 211, 0, 0, 213, 211, 211, 211, 47, 211]), (15, [0, 214, 187, 215, 216, 216, 0, 40, 41, 217, 218, 216, 216, 216, 42, 0]), (0, [0, 0, 219, 220, 71, 221, 73, 0, 222, 195, 76, 221, 221, 77, 78, 221]), (7, [79, 0, 223, 224, 82, 225, 79, 0, 0, 226, 85, 225, 225, 86, 87, 225]), (4, [181, 181, 181, 227, 0, 0, 181, 199, 200, 201, 228, 229, 229, 0, 203, 43]), (5, [204, 230, 161, 231, 232, 0, 0, 205, 206, 207, 233, 232, 232, 232, 170, 0]), (15, [0, 234, 235, 215, 216, 216, 0, 45, 46, 236, 218, 216, 216, 216, 237, 0]), (0, [0, 0, 219, 220, 71, 221, 73, 0, 238, 195, 76, 221, 221, 77, 78, 221]), (7, [79, 0, 223, 224, 82, 225, 79, 0, 0, 198, 85, 225, 225, 86, 87, 225]), (15, [0, 239, 240, 215, 216, 216, 0, 48, 49, 241, 218, 216, 216, 216, 50, 0]), (0, [0, 0, 219, 220, 71, 221, 73, 0, 242, 195, 76, 221, 221, 77, 78, 221]), (7, [79, 0, 223, 224, 82, 225, 79, 0, 0, 198, 85, 225, 225, 86, 87, 225]), (4, [181, 181, 181, 227, 0, 0, 181, 199, 200, 201, 228, 229, 229, 0, 203, 51]), (5, [204, 243, 161, 231, 232, 0, 0, 205, 206, 207, 233, 232, 232, 232, 170, 0]), (9, [103, 0, 0, 244, 245, 103, 53, 103, 103, 0, 56, 103, 103, 245, 57, 103]), (15, [0, 65, 93, 246, 247, 108, 0, 54, 55, 248, 95, 108, 108, 247, 109, 0]), (0, [0, 0, 249, 250, 71, 111, 73, 0, 74, 75, 251, 111, 111, 77, 78, 111]), (7, [79, 0, 252, 253, 82, 113, 79, 0, 0, 101, 254, 113, 113, 86, 87, 113]), (2, [88, 89, 0, 0, 90, 88, 89, 88, 88, 88, 0, 88, 88, 91, 92, 88]), (15, [0, 255, 187, 246, 247, 108, 0, 58, 59, 248, 256, 108, 108, 247, 60, 0]), (0, [0, 0, 249, 250, 71, 111, 73, 0, 257, 195, 251, 111, 111, 77, 78, 111]), (7, [79, 0, 252, 253, 82, 113, 79, 0, 0, 198, 254, 113, 113, 86, 87, 113]), (13, [258, 258, 258, 258, 258, 0, 258, 259, 260, 261, 262, 263, 263, 0, 0, 61]), (5, [264, 265, 266, 267, 268, 0, 0, 269, 270, 271, 272, 273, 273, 268, 274, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(24666, 40869), (1094, 64433), (1094, 64441), (961, 64574), (1095, 63544), (1095, 63536), (26069, 39466), (25685, 39850), (24665, 40870), (24657, 40878), (1094, 63537), (65, 65470), (833, 64702), (577, 64958), (25681, 39854), (24641, 40894), (16449, 49086), (193, 65342), (25813, 39722), (24793, 40742), (24785, 40750), (1094, 63665), (705, 64830), (25809, 39726), (24769, 40766), (16577, 48958), (24666, 39845), (70, 65465), (24662, 40873), (24646, 40889), (16454, 49081), (961, 64572)]
private def lf_1 : List (Nat × Nat) := [(1477, 64058), (961, 64568), (1093, 64442), (1094, 63545), (1089, 64446), (1221, 64314), (1094, 63673), (705, 64828), (1217, 64318), (24670, 39841), (25686, 39849), (25670, 39857), (25687, 38952), (25671, 38960), (24671, 38944), (961, 63536), (25686, 38953), (24670, 38945), (25686, 39081), (24670, 39073), (70, 64433), (16454, 48049), (9701, 6170), (9185, 7196), (9319, 6168), (86, 64417), (9701, 6682), (9185, 7192), (9319, 6160), (16478, 48033), (469, 38954), (91, 64548)]
private def lf_2 : List (Nat × Nat) := [(87, 38952), (87, 38944), (87, 64416), (87, 64288), (87, 64032), (87, 64552), (87, 63520), (87, 55328), (9317, 7066), (214, 38953), (25670, 38961), (97, 8094), (65, 8094), (9573, 6298), (9829, 6298), (9313, 7070), (222, 38945), (4193, 3998), (8289, 8094), (16449, 8094), (32833, 8094), (193, 7966), (9445, 6938), (342, 39081), (25670, 39089), (225, 7966), (8929, 7452), (9441, 6942), (350, 39073), (4321, 3870), (8417, 7966), (16577, 7966)]
private def lf_3 : List (Nat × Nat) := [(32961, 7966), (32862, 31649), (33237, 6186), (32859, 31780), (32855, 6184), (25671, 6192), (32863, 31648), (32863, 31520), (32863, 31264), (32863, 31776), (32863, 6176), (32863, 30752), (32863, 22560), (94, 64417), (8295, 7192), (1493, 38954), (1111, 38952), (95, 38944), (95, 64416), (95, 64288), (95, 64032), (95, 64544), (95, 63520), (95, 55328), (1238, 38953), (1366, 39081), (34261, 6186), (33879, 6184), (25045, 38954), (17345, 48188), (24663, 38952), (25045, 39466)]
private def lf_4 : List (Nat × Nat) := [(24663, 39976), (17345, 47152), (24661, 39850), (24662, 38953), (24917, 39082), (16961, 48574), (24789, 39722), (24662, 39081), (17089, 48444), (223, 55328), (351, 55328), (607, 55328), (1119, 55328), (16474, 49061), (32862, 23457), (32863, 23456), (32863, 23328), (32863, 23072), (26069, 38954), (24647, 39992), (25941, 39082), (16454, 47537), (16454, 47545), (16454, 48569), (16837, 47162), (16455, 47160), (16455, 47152), (16837, 47674), (16455, 48184), (16453, 48058), (16454, 47161), (16454, 47153)]
private def lf_5 : List (Nat × Nat) := [(16709, 47290), (16581, 47930), (16454, 47289), (16454, 47281), (17089, 48446), (16455, 6168), (16455, 7192), (16455, 6160), (16837, 14394), (16455, 14392), (16455, 14384), (16455, 15416), (449, 64574), (449, 64572), (449, 65086), (449, 63536), (321, 64702), (16833, 48190), (16833, 48188), (16833, 48702), (16705, 48318), (16833, 15422), (17478, 48057), (17478, 48049), (17479, 47160), (17479, 47152), (17861, 47674), (17477, 48058), (17478, 47161), (17473, 48062), (17605, 47930), (17478, 47289)]
private def lf_6 : List (Nat × Nat) := [(17601, 47934), (17861, 47162), (17345, 48184), (17733, 47290), (8287, 55328), (8415, 55328), (8543, 55328), (8799, 55328), (9311, 55328), (17479, 14352), (41054, 23457), (17861, 14394), (41051, 23588), (17479, 14392), (17479, 14384), (41055, 23456), (41055, 23328), (41055, 23072), (41055, 23584), (24671, 6176), (41055, 22560)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 62 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 62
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
private theorem cert_0 : check 4 1 (extend g_0 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 6 (extend g_0 10 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 12 (extend g_s1 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 15 (extend g_s1 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 16 (extend g_s1 9 13) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 9 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 28 (extend g_s2 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 33 (extend g_s2 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 38 (extend g_s2 2 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24666) (b := 39845) sub' (by decide)
  · exact good_sound (a := 70) (b := 64433) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 28 _ sub' cert_5
  · exact good_sound (a := 24666) (b := 39845) sub' (by decide)
  · exact good_sound (a := 70) (b := 64433) sub' (by decide)
  · exact good_sound (a := 24666) (b := 39845) sub' (by decide)
  · exact good_sound (a := 24666) (b := 39845) sub' (by decide)
  · exact good_sound (a := 24666) (b := 39845) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24666) (b := 39845) sub' (by decide)
  · exact good_sound (a := 24666) (b := 39845) sub' (by decide)
  · exact sound deg 4 33 _ sub' cert_6
  · exact sound deg 5 38 _ sub' cert_7
  · exact good_sound (a := 24666) (b := 39845) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24670) (b := 39841) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25686) (b := 39849) sub' (by decide)
  · exact good_sound (a := 25670) (b := 39857) sub' (by decide)
  · exact good_sound (a := 24670) (b := 39841) sub' (by decide)
  · exact sound deg 3 12 _ sub' cert_2
  · exact good_sound (a := 24670) (b := 39841) sub' (by decide)
  · exact good_sound (a := 24670) (b := 39841) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 15 _ sub' cert_3
  · exact good_sound (a := 24670) (b := 39841) sub' (by decide)
  · exact good_sound (a := 24670) (b := 39841) sub' (by decide)
  · exact sound deg 4 16 _ sub' cert_4
  · exact node_2 deg sub'
  · exact good_sound (a := 24670) (b := 39841) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 52 (extend g_0 10 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)
  · exact sound deg 4 6 _ sub' cert_1
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 5 52 _ sub' cert_8
  · exact good_sound (a := 24666) (b := 40869) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30406

theorem PEqualNP.Outside.L_lib_30406 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 13], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [4, 5], [5, 14], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30406.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

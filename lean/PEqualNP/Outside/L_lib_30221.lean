import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30221

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [0, 6], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 10 ∧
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
  a.testBit 2 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 51, 15, 51, 52, 53, 54, 51, 31, 51, 51]), (2, [55, 2, 0, 0, 3, 56, 5, 57, 58, 59, 0, 60, 6, 13]), (9, [61, 0, 0, 61, 61, 61, 61, 61, 61, 0, 61, 61, 61, 61]), (11, [4, 62, 63, 63, 0, 0, 64, 65, 66, 67, 68, 0, 69, 70]), (5, [0, 71, 72, 72, 73, 0, 0, 74, 75, 76, 73, 72, 73, 77]), (5, [0, 78, 72, 72, 79, 0, 0, 74, 75, 76, 79, 72, 79, 80]), (5, [0, 81, 72, 72, 82, 0, 0, 74, 75, 76, 82, 72, 7, 83]), (4, [84, 84, 8, 85, 0, 0, 86, 84, 84, 84, 87, 85, 0, 88]), (10, [89, 89, 9, 0, 0, 90, 91, 89, 89, 89, 0, 92, 90, 93]), (11, [73, 94, 63, 63, 0, 0, 95, 65, 66, 67, 96, 0, 10, 97]), (13, [0, 0, 98, 98, 99, 11, 99, 100, 101, 102, 99, 98, 99, 0]), (12, [103, 103, 104, 105, 106, 0, 0, 103, 103, 103, 106, 105, 0, 12]), (6, [0, 107, 108, 108, 109, 108, 0, 110, 111, 112, 109, 108, 109, 0]), (5, [0, 113, 72, 72, 114, 0, 0, 74, 75, 76, 114, 72, 114, 14]), (13, [0, 0, 115, 116, 99, 116, 99, 117, 118, 119, 99, 116, 99, 0]), (2, [55, 16, 0, 0, 17, 56, 18, 57, 58, 59, 0, 60, 20, 26]), (9, [61, 0, 0, 61, 61, 61, 61, 61, 61, 0, 61, 61, 61, 61]), (11, [120, 62, 63, 63, 0, 0, 64, 65, 66, 67, 68, 0, 69, 70]), (5, [0, 78, 19, 79, 79, 0, 0, 121, 122, 123, 79, 79, 79, 80]), (9, [124, 0, 0, 125, 124, 125, 124, 124, 124, 0, 124, 125, 124, 124]), (11, [120, 126, 63, 63, 0, 0, 127, 65, 66, 67, 128, 0, 21, 129]), (13, [0, 0, 98, 98, 99, 22, 99, 100, 101, 102, 99, 98, 99, 0]), (4, [130, 131, 23, 132, 0, 0, 133, 134, 135, 136, 137, 132, 0, 138]), (10, [139, 139, 24, 0, 0, 139, 139, 139, 139, 139, 0, 92, 90, 139]), (12, [140, 141, 104, 105, 106, 0, 0, 142, 143, 144, 106, 105, 0, 25]), (6, [0, 145, 146, 146, 109, 147, 0, 148, 149, 150, 109, 146, 109, 0]), (6, [0, 151, 27, 152, 109, 152, 0, 153, 154, 155, 109, 152, 109, 0]), (9, [156, 0, 0, 156, 156, 156, 156, 156, 156, 0, 156, 156, 156, 28]), (5, [0, 157, 124, 124, 114, 0, 0, 158, 159, 160, 114, 124, 114, 29]), (11, [120, 161, 63, 63, 0, 0, 162, 65, 66, 67, 163, 0, 164, 30]), (13, [0, 0, 115, 165, 99, 166, 99, 167, 168, 169, 99, 165, 99, 0]), (2, [55, 32, 0, 0, 33, 56, 34, 57, 58, 59, 0, 60, 36, 46])]
private def br_1 : List (Nat × List Nat) := [(9, [61, 0, 0, 61, 61, 61, 61, 61, 61, 0, 61, 61, 61, 61]), (3, [170, 171, 172, 0, 0, 173, 174, 175, 176, 177, 178, 0, 179, 180]), (5, [0, 78, 35, 79, 79, 0, 0, 121, 122, 123, 79, 79, 79, 80]), (9, [124, 0, 0, 125, 124, 125, 124, 124, 124, 0, 124, 125, 124, 124]), (3, [170, 181, 172, 0, 0, 173, 182, 175, 176, 177, 183, 0, 37, 184]), (4, [38, 185, 39, 132, 0, 0, 186, 187, 188, 189, 137, 190, 0, 191]), (5, [0, 192, 193, 193, 194, 0, 0, 195, 196, 197, 194, 198, 193, 199]), (10, [200, 200, 40, 0, 0, 200, 200, 200, 200, 200, 0, 200, 92, 200]), (5, [0, 192, 41, 82, 194, 0, 0, 201, 202, 203, 194, 198, 42, 199]), (9, [124, 0, 0, 204, 124, 205, 124, 124, 124, 0, 124, 206, 124, 124]), (11, [73, 94, 207, 207, 0, 0, 95, 208, 209, 210, 96, 0, 43, 97]), (13, [0, 0, 211, 211, 99, 44, 99, 212, 213, 214, 99, 215, 99, 0]), (12, [216, 141, 104, 217, 106, 0, 0, 218, 219, 220, 106, 221, 0, 45]), (6, [0, 222, 223, 223, 109, 147, 0, 224, 225, 226, 109, 227, 109, 0]), (6, [0, 151, 47, 152, 109, 152, 0, 153, 154, 155, 109, 152, 109, 0]), (3, [170, 228, 172, 0, 0, 173, 229, 175, 176, 177, 230, 0, 223, 48]), (9, [231, 0, 0, 156, 231, 231, 231, 231, 231, 0, 231, 232, 231, 49]), (5, [0, 157, 124, 124, 233, 0, 0, 158, 159, 234, 233, 124, 233, 50]), (13, [0, 0, 115, 235, 99, 236, 99, 167, 168, 169, 99, 237, 99, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(2221, 13394), (2349, 14034), (2221, 14162), (2221, 13906), (133, 15482), (165, 15450), (132, 16251), (260, 16123), (516, 15867), (2213, 13402), (6, 16377), (181, 3082), (2060, 14323), (181, 11338), (2188, 14195), (2316, 14067), (2572, 13811), (181, 3080), (181, 15434), (181, 11274), (4309, 3114), (2092, 14291), (2189, 5168), (2220, 14163), (2348, 14035), (2604, 13779), (4309, 11306), (197, 7226), (197, 7224), (197, 15418), (4293, 3130), (4293, 3128)]
private def lf_1 : List (Nat × Nat) := [(4293, 11322), (6188, 1939), (4132, 3096), (6188, 10195), (6188, 1040), (6188, 10131), (28, 1923), (28, 14307), (28, 10179), (28, 16355), (28, 10115), (2062, 5168), (2253, 5168), (4132, 3080), (10254, 5168), (14412, 1971), (2221, 13392), (14540, 1843), (14668, 1715), (14924, 1459), (10348, 6035), (4100, 12283), (6156, 10227), (2221, 5136), (12421, 3194), (2156, 14227), (2221, 5200), (2284, 14099), (2412, 13971), (2668, 13715), (8325, 7226), (8198, 7224)]
private def lf_2 : List (Nat × Nat) := [(8196, 8187), (10284, 6099), (10412, 5971), (10540, 5843), (10796, 5587), (2189, 13426), (325, 7866), (197, 7994), (197, 7738), (2092, 14289), (8262, 8121), (4261, 3082), (4261, 11338), (4261, 3080), (4261, 11274), (12388, 3995), (4261, 3098), (4261, 3096), (4261, 11354), (4389, 3738), (4261, 3866), (4261, 3610), (2221, 1040), (4261, 11290), (28, 10211), (6285, 9330), (6158, 9328), (6284, 10099), (6412, 9971), (6668, 9715), (14477, 1138), (6220, 1971)]
private def lf_3 : List (Nat × Nat) := [(14350, 1136), (6348, 1843), (6476, 1715), (6732, 1459), (8325, 7290), (8198, 7288), (8453, 7930), (8325, 8058), (8325, 7802), (8198, 8185), (2094, 14289), (2220, 14161), (2348, 14033), (8325, 7738), (2062, 14321), (2124, 14259), (8198, 3080), (6220, 10163), (10252, 6131), (8228, 8155), (2349, 14032), (2221, 14160), (2221, 13904), (141, 15474), (181, 1034), (12, 16371), (173, 15442), (181, 9290), (140, 16243), (268, 16115), (524, 15859), (181, 1032)]
private def lf_4 : List (Nat × Nat) := [(181, 13386), (181, 9226), (4261, 1034), (4261, 9290), (4261, 1032), (4261, 9226), (4269, 3090), (4269, 11346), (4397, 3730), (4269, 3858), (4269, 3602), (4269, 3088), (4269, 11282), (4301, 3122), (4140, 3987), (4301, 1072), (4268, 3859), (4396, 3731), (4652, 3475), (4301, 3120), (4301, 11314), (28, 12259), (4429, 3762), (4301, 3890), (4301, 3634), (12358, 4025), (12366, 1969), (12366, 4017), (2060, 5168), (2188, 5168), (2316, 5168), (2572, 5168)]
private def lf_5 : List (Nat × Nat) := [(12364, 4019), (12492, 3891), (12620, 3763), (12876, 3507), (14404, 1979), (6285, 9328), (4108, 12275), (6284, 9328), (6412, 9328), (6668, 9328), (6156, 9328), (12429, 3186), (4172, 4019), (4300, 3891), (4428, 3763), (4684, 3507), (12302, 3184), (8325, 1034), (76, 8115), (8198, 1032), (8206, 6129), (8206, 8177), (8206, 5168), (8333, 7730), (8204, 8179), (8236, 8147), (10276, 6107)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 51 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 51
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

private def g_s1 : Graph := extend g_0 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 3 (extend g_s1 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 5 (extend g_s1 2 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 12

private def g_s3 : Graph := extend g_s2 5 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 8 (extend g_s3 4 2) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6188) (b := 1939) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1939) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_3
  · exact good_sound (a := 4132) (b := 3096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6188) (b := 10195) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1939) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1939) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1939) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1040) sub' (by decide)
  · exact good_sound (a := 4132) (b := 3096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6188) (b := 10131) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4293) (b := 3130) sub' (by decide)
  · exact good_sound (a := 2092) (b := 14291) sub' (by decide)
  · exact good_sound (a := 2092) (b := 14291) sub' (by decide)
  · exact good_sound (a := 4293) (b := 3128) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2220) (b := 14163) sub' (by decide)
  · exact good_sound (a := 2348) (b := 14035) sub' (by decide)
  · exact good_sound (a := 2604) (b := 13779) sub' (by decide)
  · exact good_sound (a := 4293) (b := 3128) sub' (by decide)
  · exact good_sound (a := 2092) (b := 14291) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 4293) (b := 11322) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 13 (extend g_s1 2 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15482) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 3 _ sub' cert_1
  · exact good_sound (a := 165) (b := 15450) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_2
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 13402) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 3 13 _ sub' cert_4

private def g_s4 : Graph := extend g_0 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 16 (extend g_s4 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 17 (extend g_s4 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 18 (extend g_s4 2 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 21 (extend g_s5 11 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2189) (b := 13426) sub' (by decide)
  · exact good_sound (a := 4261) (b := 3082) sub' (by decide)
  · exact good_sound (a := 2060) (b := 14323) sub' (by decide)
  · exact good_sound (a := 2060) (b := 14323) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4261) (b := 11338) sub' (by decide)
  · exact good_sound (a := 2188) (b := 14195) sub' (by decide)
  · exact good_sound (a := 2316) (b := 14067) sub' (by decide)
  · exact good_sound (a := 2572) (b := 13811) sub' (by decide)
  · exact good_sound (a := 4261) (b := 3080) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 21 _ sub' cert_8
  · exact good_sound (a := 4261) (b := 11274) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 26 (extend g_s4 2 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15482) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 17 _ sub' cert_6
  · exact good_sound (a := 165) (b := 15450) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_7
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 13402) sub' (by decide)
  · exact node_5 deg sub'
  · exact sound deg 6 26 _ sub' cert_9

private def g_s6 : Graph := extend g_0 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 32 (extend g_s6 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 33 (extend g_s6 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 34 (extend g_s6 2 6) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 2 12

private def g_s8 : Graph := extend g_s7 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 38 (extend g_s8 4 0) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 40 (extend g_s9 10 2) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)
  · exact sound deg 6 40 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)
  · exact good_sound (a := 28) (b := 16355) sub' (by decide)
  · exact good_sound (a := 28) (b := 12259) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 38 _ sub' cert_13
  · exact good_sound (a := 4269) (b := 3090) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 4261) (b := 3096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4269) (b := 11346) sub' (by decide)
  · exact good_sound (a := 4397) (b := 3730) sub' (by decide)
  · exact good_sound (a := 4269) (b := 3858) sub' (by decide)
  · exact good_sound (a := 4269) (b := 3602) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1040) sub' (by decide)
  · exact good_sound (a := 4269) (b := 3088) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4269) (b := 11282) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 15474) sub' (by decide)
  · exact good_sound (a := 4261) (b := 1034) sub' (by decide)
  · exact good_sound (a := 12) (b := 16371) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 173) (b := 15442) sub' (by decide)
  · exact good_sound (a := 4261) (b := 9290) sub' (by decide)
  · exact good_sound (a := 140) (b := 16243) sub' (by decide)
  · exact good_sound (a := 268) (b := 16115) sub' (by decide)
  · exact good_sound (a := 524) (b := 15859) sub' (by decide)
  · exact good_sound (a := 4261) (b := 1032) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 4261) (b := 9226) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 46 (extend g_s6 2 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15482) sub' (by decide)
  · exact sound deg 2 32 _ sub' cert_10
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 33 _ sub' cert_11
  · exact good_sound (a := 165) (b := 15450) sub' (by decide)
  · exact sound deg 3 34 _ sub' cert_12
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 13402) sub' (by decide)
  · exact node_7 deg sub'
  · exact sound deg 6 46 _ sub' cert_15

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2221) (b := 13394) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2221) (b := 13394) sub' (by decide)
  · exact good_sound (a := 2349) (b := 14034) sub' (by decide)
  · exact good_sound (a := 2221) (b := 14162) sub' (by decide)
  · exact good_sound (a := 2221) (b := 13906) sub' (by decide)
  · exact good_sound (a := 2221) (b := 13394) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2221) (b := 13394) sub' (by decide)
  · exact good_sound (a := 2221) (b := 13394) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30221

theorem PEqualNP.Outside.L_lib_30221 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [0, 6], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30221.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

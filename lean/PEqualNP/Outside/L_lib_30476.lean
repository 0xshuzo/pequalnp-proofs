import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30476

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 12], [2, 3], [3, 14], [4, 5], [5, 16], [6, 7], [7, 18], [8, 12], [9, 20], [10, 11], [11, 22], [0, 13], [13, 14], [1, 14], [15, 16], [3, 16], [17, 18], [5, 18], [19, 20], [7, 20], [21, 22], [9, 22], [0, 23], [11, 12]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 8 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 13, 14, 15, 16, 17, 18, 19, 19, 19, 19, 0, 1, 20, 21, 22, 23, 24, 25, 19, 19, 19, 19]), (13, [26, 0, 2, 27, 28, 29, 30, 31, 26, 26, 26, 26, 32, 0, 0, 33, 34, 35, 36, 37, 26, 26, 26, 26]), (2, [38, 39, 0, 0, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 0, 3, 50, 51, 52, 53, 54, 55, 56, 57]), (15, [58, 59, 59, 0, 4, 60, 61, 62, 63, 63, 63, 63, 64, 63, 63, 0, 0, 65, 66, 67, 68, 69, 70, 71]), (4, [72, 73, 73, 73, 0, 0, 74, 75, 76, 77, 78, 79, 80, 81, 76, 82, 0, 5, 83, 84, 85, 86, 87, 88]), (16, [89, 90, 91, 92, 93, 94, 95, 96, 97, 97, 97, 97, 98, 97, 97, 97, 0, 0, 0, 99, 6, 100, 101, 102]), (14, [103, 104, 105, 106, 107, 108, 109, 110, 111, 111, 111, 111, 112, 111, 0, 0, 0, 113, 114, 115, 7, 116, 117, 118]), (17, [119, 120, 120, 120, 120, 0, 8, 121, 122, 122, 122, 122, 123, 122, 122, 122, 122, 0, 0, 124, 125, 126, 127, 128]), (5, [129, 130, 130, 130, 131, 0, 0, 0, 9, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146]), (3, [147, 148, 149, 0, 0, 0, 150, 151, 10, 152, 153, 154, 151, 155, 151, 156, 157, 158, 159, 160, 161, 162, 163, 164]), (1, [165, 0, 0, 0, 166, 166, 166, 167, 11, 168, 169, 170, 167, 171, 166, 166, 172, 172, 173, 174, 175, 176, 177, 178]), (6, [179, 180, 180, 180, 180, 180, 0, 0, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 0, 12, 191, 192, 193, 194]), (18, [195, 196, 196, 196, 196, 196, 196, 197, 198, 199, 200, 201, 202, 203, 198, 204, 205, 206, 0, 0, 0, 207, 208, 209])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(12538, 16764677), (16764934, 4089), (12526, 16715537), (16723998, 4065), (12478, 16518977), (16527486, 3969), (12542, 15732481), (12542, 16764673), (12542, 16748289), (12542, 16715521), (12542, 16649985), (12542, 16518913), (12542, 16256769), (53502, 15740673), (8372231, 16376), (53486, 16723729), (8323103, 16352), (53438, 16527169), (8126591, 16256), (8126591, 16128), (8339463, 49144), (53502, 16723713), (53502, 16658177), (53502, 16527105), (53502, 16264961), (7, 16777208), (6, 16777209), (8323095, 65512), (8323099, 16356), (8126535, 262072), (8126587, 16260), (53498, 15740677)]
private def lf_1 : List (Nat × Nat) := [(3591, 16773624), (3079, 16773624), (2055, 16775160), (8126587, 16132), (8198, 16769017), (8323079, 65528), (8257543, 65528), (8126471, 262136), (7864327, 262136), (7340039, 1048568), (2100743, 14676472), (4194311, 4194296), (8398854, 8378361), (32775, 16744416), (32774, 16744417), (8323103, 65504), (8323103, 65472), (8126591, 65408), (8126591, 61184), (8126591, 65280), (8192031, 196576), (8159239, 229344), (7602303, 589696), (7372807, 1015776), (6029439, 2158336), (4227079, 4161504), (8126591, 8453888), (31, 16777184), (30, 16777185), (8126559, 262048), (8126575, 65424), (8126575, 61200)]
private def lf_2 : List (Nat × Nat) := [(3615, 16773600), (3103, 16773600), (2079, 16775136), (8126575, 65296), (8222, 16768993), (32798, 16744417), (8126495, 262112), (7864351, 262112), (7340063, 1048544), (2100767, 14676448), (4194335, 4194272), (8398878, 8378337), (86251, 16690964), (86250, 16690965), (8126587, 126724), (8290327, 98280), (8126575, 126736), (8257567, 131040), (8257567, 131008), (8126591, 130944), (8126591, 126720), (8126591, 130816), (7602303, 655232), (6029439, 2223872), (4280555, 4108052), (8126591, 8519424), (20731, 16756484), (20730, 16756485), (8126587, 28420), (8355863, 32744), (8355847, 32752), (8323103, 32736)]
private def lf_3 : List (Nat × Nat) := [(8323103, 32704), (8126591, 32640), (8126591, 28416), (8126591, 32512), (8192031, 163808), (7405599, 819072), (7602303, 556928), (6029439, 2125568), (4215035, 4173572), (8126591, 8421120), (196639, 15761152), (131102, 16646017), (8126591, 262016), (8126591, 257792), (8126591, 261888), (7602303, 786304), (7471135, 917376), (6029439, 2354944), (4390943, 3174144), (8126591, 8650496), (63, 16777152), (46, 16777169), (62, 16777153), (3647, 16773568), (3135, 16773568), (2111, 16775104), (7360571, 1028036), (8254, 16768961), (7356475, 1032132), (32830, 16744385), (196670, 15761153), (131134, 16646017)]
private def lf_4 : List (Nat × Nat) := [(8126527, 262080), (7864383, 262080), (7340095, 1048512), (2100799, 14676416), (4194367, 4194240), (8398910, 8378305), (15, 16777200), (10, 16777205), (14, 16777201), (8126543, 262064), (217290, 15773493), (3599, 16773616), (3087, 16773616), (2063, 16775152), (8206, 16769009), (32782, 16744417), (8323151, 65456), (8257615, 65456), (8126479, 262128), (7864335, 262128), (7340047, 1048560), (2100751, 14676464), (4194319, 4194288), (8398862, 8378353), (3, 16777212), (53490, 15740685), (53426, 15740685), (3587, 16773628), (3075, 16773628), (2051, 16775164), (8194, 16769017), (217314, 15773453)]
private def lf_5 : List (Nat × Nat) := [(872578, 15904573), (577714, 15740685), (7340035, 1048572), (2100739, 14676476), (4194307, 4194300), (8398850, 8378361), (127, 16777088), (126, 16777089), (7360699, 241476), (3711, 16773504), (3199, 16773504), (2175, 16775040), (7360635, 1027972), (8318, 16768897), (7356539, 1032068), (32894, 16744321), (196734, 15761153), (131198, 16646017), (7340159, 1048448), (2100863, 14676352), (4194431, 4194176), (8398974, 8378241), (262271, 15859456), (262270, 15859457), (7864447, 524160), (7864447, 519936), (265855, 15855872), (265343, 15855872), (264319, 15857408), (7864447, 524032), (270462, 15851265), (295038, 15826689)]
private def lf_6 : List (Nat × Nat) := [(327806, 15761153), (393342, 15859457), (2363007, 13758720), (4456575, 3272448), (8661118, 7460609)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 0 13

private def g_s2 : Graph := extend g_s1 13 2

private def g_s3 : Graph := extend g_s2 2 15

private def g_s4 : Graph := extend g_s3 15 4

private def g_s5 : Graph := extend g_s4 4 17

private def g_s6 : Graph := extend g_s5 16 20

private def g_s7 : Graph := extend g_s6 14 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 8 (extend g_s7 17 6) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 196639) (b := 15761152) sub' (by decide)
  · exact good_sound (a := 131102) (b := 16646017) sub' (by decide)
  · exact good_sound (a := 131102) (b := 16646017) sub' (by decide)
  · exact good_sound (a := 131102) (b := 16646017) sub' (by decide)
  · exact good_sound (a := 131102) (b := 16646017) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 8 _ sub' cert_0
  · exact good_sound (a := 8126591) (b := 262016) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 257792) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 257792) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 257792) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 257792) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 261888) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 257792) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 257792) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 257792) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 257792) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7602303) (b := 786304) sub' (by decide)
  · exact good_sound (a := 7471135) (b := 917376) sub' (by decide)
  · exact good_sound (a := 6029439) (b := 2354944) sub' (by decide)
  · exact good_sound (a := 4390943) (b := 3174144) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 8650496) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20731) (b := 16756484) sub' (by decide)
  · exact good_sound (a := 20730) (b := 16756485) sub' (by decide)
  · exact good_sound (a := 8126587) (b := 28420) sub' (by decide)
  · exact good_sound (a := 8355863) (b := 32744) sub' (by decide)
  · exact good_sound (a := 8355847) (b := 32752) sub' (by decide)
  · exact good_sound (a := 8323103) (b := 32736) sub' (by decide)
  · exact good_sound (a := 8323103) (b := 32704) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 32640) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 28416) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 28416) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 28416) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 28416) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 32512) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 28416) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8192031) (b := 163808) sub' (by decide)
  · exact good_sound (a := 7405599) (b := 819072) sub' (by decide)
  · exact good_sound (a := 7602303) (b := 556928) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 6029439) (b := 2125568) sub' (by decide)
  · exact good_sound (a := 4215035) (b := 4173572) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 8421120) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 86251) (b := 16690964) sub' (by decide)
  · exact good_sound (a := 86250) (b := 16690965) sub' (by decide)
  · exact good_sound (a := 8126587) (b := 126724) sub' (by decide)
  · exact good_sound (a := 8290327) (b := 98280) sub' (by decide)
  · exact good_sound (a := 8126575) (b := 126736) sub' (by decide)
  · exact good_sound (a := 8257567) (b := 131040) sub' (by decide)
  · exact good_sound (a := 8257567) (b := 131008) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 130944) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 126720) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 126720) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 126720) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 126720) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 130816) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 126720) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 126720) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 126720) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7602303) (b := 655232) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 6029439) (b := 2223872) sub' (by decide)
  · exact good_sound (a := 4280555) (b := 4108052) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 8519424) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 16777184) sub' (by decide)
  · exact good_sound (a := 30) (b := 16777185) sub' (by decide)
  · exact good_sound (a := 30) (b := 16777185) sub' (by decide)
  · exact good_sound (a := 30) (b := 16777185) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8126559) (b := 262048) sub' (by decide)
  · exact good_sound (a := 8126575) (b := 65424) sub' (by decide)
  · exact good_sound (a := 8126575) (b := 61200) sub' (by decide)
  · exact good_sound (a := 3615) (b := 16773600) sub' (by decide)
  · exact good_sound (a := 3103) (b := 16773600) sub' (by decide)
  · exact good_sound (a := 2079) (b := 16775136) sub' (by decide)
  · exact good_sound (a := 8126575) (b := 65296) sub' (by decide)
  · exact good_sound (a := 8222) (b := 16768993) sub' (by decide)
  · exact good_sound (a := 8126575) (b := 61200) sub' (by decide)
  · exact good_sound (a := 32798) (b := 16744417) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 8126495) (b := 262112) sub' (by decide)
  · exact good_sound (a := 7864351) (b := 262112) sub' (by decide)
  · exact good_sound (a := 7340063) (b := 1048544) sub' (by decide)
  · exact good_sound (a := 2100767) (b := 14676448) sub' (by decide)
  · exact good_sound (a := 4194335) (b := 4194272) sub' (by decide)
  · exact good_sound (a := 8398878) (b := 8378337) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32775) (b := 16744416) sub' (by decide)
  · exact good_sound (a := 32774) (b := 16744417) sub' (by decide)
  · exact good_sound (a := 32774) (b := 16744417) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 8323103) (b := 65504) sub' (by decide)
  · exact good_sound (a := 8323103) (b := 65472) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 65408) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 61184) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 61184) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 61184) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 61184) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 65280) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 61184) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 61184) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8192031) (b := 196576) sub' (by decide)
  · exact good_sound (a := 8159239) (b := 229344) sub' (by decide)
  · exact good_sound (a := 7602303) (b := 589696) sub' (by decide)
  · exact good_sound (a := 7372807) (b := 1015776) sub' (by decide)
  · exact good_sound (a := 6029439) (b := 2158336) sub' (by decide)
  · exact good_sound (a := 4227079) (b := 4161504) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 8453888) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 16777208) sub' (by decide)
  · exact good_sound (a := 6) (b := 16777209) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8323095) (b := 65512) sub' (by decide)
  · exact good_sound (a := 8323099) (b := 16356) sub' (by decide)
  · exact good_sound (a := 8126535) (b := 262072) sub' (by decide)
  · exact good_sound (a := 8126587) (b := 16260) sub' (by decide)
  · exact good_sound (a := 53498) (b := 15740677) sub' (by decide)
  · exact good_sound (a := 3591) (b := 16773624) sub' (by decide)
  · exact good_sound (a := 3079) (b := 16773624) sub' (by decide)
  · exact good_sound (a := 2055) (b := 16775160) sub' (by decide)
  · exact good_sound (a := 8126587) (b := 16132) sub' (by decide)
  · exact good_sound (a := 8198) (b := 16769017) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 8323079) (b := 65528) sub' (by decide)
  · exact good_sound (a := 8257543) (b := 65528) sub' (by decide)
  · exact good_sound (a := 8126471) (b := 262136) sub' (by decide)
  · exact good_sound (a := 7864327) (b := 262136) sub' (by decide)
  · exact good_sound (a := 7340039) (b := 1048568) sub' (by decide)
  · exact good_sound (a := 2100743) (b := 14676472) sub' (by decide)
  · exact good_sound (a := 4194311) (b := 4194296) sub' (by decide)
  · exact good_sound (a := 8398854) (b := 8378361) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 8372231) (b := 16376) sub' (by decide)
  · exact good_sound (a := 53486) (b := 16723729) sub' (by decide)
  · exact good_sound (a := 8323103) (b := 16352) sub' (by decide)
  · exact good_sound (a := 53438) (b := 16527169) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 16256) sub' (by decide)
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)
  · exact good_sound (a := 8126591) (b := 16128) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8339463) (b := 49144) sub' (by decide)
  · exact good_sound (a := 53502) (b := 16723713) sub' (by decide)
  · exact good_sound (a := 53502) (b := 16658177) sub' (by decide)
  · exact good_sound (a := 53502) (b := 16527105) sub' (by decide)
  · exact good_sound (a := 53502) (b := 16264961) sub' (by decide)
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)
  · exact good_sound (a := 53502) (b := 15740673) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12538) (b := 16764677) sub' (by decide)
  · exact good_sound (a := 16764934) (b := 4089) sub' (by decide)
  · exact good_sound (a := 12526) (b := 16715537) sub' (by decide)
  · exact good_sound (a := 16723998) (b := 4065) sub' (by decide)
  · exact good_sound (a := 12478) (b := 16518977) sub' (by decide)
  · exact good_sound (a := 16527486) (b := 3969) sub' (by decide)
  · exact good_sound (a := 12542) (b := 15732481) sub' (by decide)
  · exact good_sound (a := 12542) (b := 15732481) sub' (by decide)
  · exact good_sound (a := 12542) (b := 15732481) sub' (by decide)
  · exact good_sound (a := 12542) (b := 15732481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 12542) (b := 16764673) sub' (by decide)
  · exact good_sound (a := 12542) (b := 16748289) sub' (by decide)
  · exact good_sound (a := 12542) (b := 16715521) sub' (by decide)
  · exact good_sound (a := 12542) (b := 16649985) sub' (by decide)
  · exact good_sound (a := 12542) (b := 16518913) sub' (by decide)
  · exact good_sound (a := 12542) (b := 16256769) sub' (by decide)
  · exact good_sound (a := 12542) (b := 15732481) sub' (by decide)
  · exact good_sound (a := 12542) (b := 15732481) sub' (by decide)
  · exact good_sound (a := 12542) (b := 15732481) sub' (by decide)
  · exact good_sound (a := 12542) (b := 15732481) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30476

theorem PEqualNP.Outside.L_lib_30476 : let N : List (List ℕ) := [[1, 12], [2, 3], [3, 14], [4, 5], [5, 16], [6, 7], [7, 18], [8, 12], [9, 20], [10, 11], [11, 22], [0, 13], [13, 14], [1, 14], [15, 16], [3, 16], [17, 18], [5, 18], [19, 20], [7, 20], [21, 22], [9, 22], [0, 23], [11, 12]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30476.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30036

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [5, 14], [4, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 12 ∧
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
  a.testBit 11 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [37, 1, 38, 2, 0, 0, 0, 39, 40, 41, 3, 42, 4, 5, 43, 44]), (6, [0, 0, 45, 46, 47, 48, 0, 49, 50, 51, 52, 47, 48, 48, 48, 48]), (10, [53, 53, 0, 0, 54, 53, 53, 53, 53, 53, 0, 54, 53, 53, 53, 53]), (1, [55, 0, 0, 56, 57, 55, 55, 55, 55, 55, 0, 57, 55, 55, 55, 55]), (3, [58, 59, 60, 0, 0, 61, 62, 63, 64, 65, 66, 67, 0, 68, 69, 70]), (11, [71, 72, 73, 0, 0, 74, 75, 76, 77, 78, 79, 0, 6, 80, 81, 82]), (3, [58, 59, 60, 0, 0, 61, 62, 63, 64, 65, 66, 67, 0, 7, 21, 70]), (12, [83, 84, 85, 86, 0, 87, 88, 89, 90, 91, 92, 8, 0, 0, 20, 93]), (9, [94, 0, 0, 95, 9, 94, 14, 94, 94, 0, 96, 19, 94, 94, 94, 94]), (15, [0, 97, 98, 99, 10, 100, 0, 12, 13, 101, 102, 99, 100, 100, 100, 0]), (14, [103, 104, 105, 106, 0, 0, 107, 108, 109, 110, 111, 106, 112, 112, 0, 11]), (5, [113, 114, 115, 116, 117, 0, 0, 118, 119, 120, 121, 116, 122, 122, 122, 0]), (0, [0, 0, 123, 124, 125, 126, 125, 0, 127, 128, 129, 130, 126, 126, 126, 126]), (7, [131, 0, 132, 133, 134, 131, 134, 0, 0, 135, 136, 137, 131, 131, 131, 131]), (15, [0, 97, 98, 99, 15, 100, 0, 17, 18, 101, 102, 99, 100, 100, 100, 0]), (14, [138, 104, 105, 106, 0, 0, 138, 138, 138, 138, 111, 106, 112, 112, 0, 16]), (5, [139, 140, 141, 142, 142, 0, 0, 143, 144, 145, 146, 142, 122, 122, 122, 0]), (0, [0, 0, 123, 124, 125, 126, 125, 0, 127, 128, 129, 130, 126, 126, 126, 126]), (7, [131, 0, 132, 133, 134, 131, 134, 0, 0, 135, 136, 137, 131, 131, 131, 131]), (2, [147, 148, 0, 0, 148, 147, 148, 147, 147, 147, 148, 0, 147, 147, 147, 147]), (13, [149, 150, 151, 152, 153, 0, 154, 155, 156, 157, 158, 153, 159, 0, 0, 160]), (12, [83, 84, 85, 86, 0, 87, 88, 89, 90, 91, 92, 22, 0, 0, 36, 93]), (9, [94, 0, 0, 95, 23, 94, 29, 94, 94, 0, 96, 35, 94, 94, 94, 94]), (13, [161, 150, 162, 152, 163, 0, 154, 164, 165, 166, 158, 24, 159, 0, 0, 167]), (15, [0, 168, 169, 170, 25, 100, 0, 27, 28, 101, 171, 170, 100, 100, 100, 0]), (14, [172, 173, 174, 175, 0, 0, 176, 177, 178, 179, 180, 175, 112, 112, 0, 26]), (5, [181, 182, 183, 184, 185, 0, 0, 186, 187, 188, 189, 184, 122, 122, 122, 0]), (0, [0, 0, 123, 124, 190, 126, 190, 0, 191, 192, 129, 130, 126, 126, 126, 126]), (7, [131, 0, 132, 133, 193, 131, 193, 0, 0, 194, 136, 137, 131, 131, 131, 131]), (15, [0, 168, 169, 170, 30, 100, 0, 33, 34, 101, 171, 170, 100, 100, 100, 0]), (13, [195, 196, 197, 198, 163, 0, 195, 195, 195, 195, 199, 31, 200, 0, 0, 201]), (14, [138, 173, 174, 175, 0, 0, 138, 138, 138, 138, 180, 175, 112, 112, 0, 32])]
private def br_1 : List (Nat × List Nat) := [(5, [139, 140, 141, 142, 142, 0, 0, 143, 144, 145, 146, 142, 122, 122, 122, 0]), (0, [0, 0, 123, 124, 190, 126, 190, 0, 191, 192, 129, 130, 126, 126, 126, 126]), (7, [131, 0, 132, 133, 193, 131, 193, 0, 0, 194, 136, 137, 131, 131, 131, 131]), (2, [147, 202, 0, 0, 202, 147, 202, 147, 147, 147, 202, 0, 147, 147, 147, 147]), (13, [149, 150, 151, 152, 163, 0, 154, 155, 156, 157, 158, 153, 159, 0, 0, 160])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(2453, 62570), (2068, 63467), (2452, 62571), (2324, 62699), (2580, 62699), (2064, 63471), (18448, 47087), (35221, 29802), (2132, 63403), (2070, 61544), (2128, 63407), (2078, 61536), (2516, 62507), (2388, 62635), (2644, 62635), (2070, 62568), (2072, 63459), (3154, 62381), (3096, 62435), (3092, 62443), (2130, 62381), (2063, 28688), (2062, 28688), (2060, 28688), (2159, 28688), (2127, 28688), (2190, 28688), (2316, 28688), (2572, 28688), (3080, 28688), (2056, 28688), (10351, 4112)]
private def lf_1 : List (Nat × Nat) := [(18543, 4112), (34831, 28688), (2055, 28688), (2054, 28688), (2052, 63483), (2151, 28688), (2119, 28688), (2182, 28688), (2308, 62715), (2564, 62715), (3076, 28688), (43429, 5210), (51621, 5210), (34823, 28688), (26640, 6031), (2549, 5130), (26640, 4108), (2167, 4104), (26640, 38895), (35253, 5194), (26640, 6030), (26640, 5902), (2549, 5642), (2167, 5128), (26640, 38863), (2142, 62369), (2134, 62377), (2134, 63401), (43054, 5073), (43052, 5073), (43048, 5073), (2143, 61472)]
private def lf_2 : List (Nat × Nat) := [(2517, 63018), (44072, 5073), (26639, 36912), (26638, 37873), (26636, 37873), (26632, 37873), (26703, 36912), (26766, 36912), (26892, 36912), (27148, 36912), (27656, 37873), (34872, 28672), (59470, 5041), (10286, 5073), (10284, 5073), (10280, 5073), (59407, 4144), (59407, 5040), (59407, 4912), (59407, 4656), (11304, 5073), (2143, 28704), (2133, 63402), (2134, 61481), (43182, 4177), (2142, 61473), (43182, 4945), (43182, 4689), (2134, 62505), (2129, 63406), (2142, 61601), (2261, 63274)]
private def lf_3 : List (Nat × Nat) := [(2134, 61609), (43308, 4305), (43308, 4817), (2134, 62633), (2257, 63278), (34872, 29633), (2485, 62538), (2110, 62401), (2108, 62401), (2104, 62401), (2484, 62539), (2356, 62667), (2612, 62667), (3128, 62401), (3162, 62373), (43945, 5206), (10645, 54378), (2549, 13322), (10260, 55275), (2167, 12296), (10256, 55279), (35253, 13386), (10644, 54379), (10516, 54507), (2549, 13834), (2167, 13320), (2175, 12288), (43413, 21610), (18542, 13201), (3057, 12300), (18543, 12304), (18543, 13200)]
private def lf_4 : List (Nat × Nat) := [(18543, 13072), (18543, 12816), (18542, 45969), (51246, 5073), (51244, 5073), (51240, 5073), (52264, 5073), (18447, 45104), (18446, 46065), (18444, 46065), (18440, 46065), (18511, 45104), (18574, 45104), (18700, 45104), (18956, 45104), (19464, 46065), (51278, 13233), (18478, 5073), (18476, 5073), (18472, 5073), (51215, 12336), (51215, 13232), (51215, 13104), (51215, 12848), (19496, 5073), (51374, 4177), (51374, 4945), (51374, 4689), (51500, 4305), (51500, 4817), (34872, 13249), (34864, 13326)]
private def lf_5 : List (Nat × Nat) := [(34864, 12300), (34864, 12296), (34864, 13324), (34872, 12288), (18543, 45072), (52137, 5206)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 37 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 37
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
private theorem cert_0 : check 2 1 (extend g_0 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 4 (extend g_0 4 12) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 13

private def g_s2 : Graph := extend g_s1 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 7 (extend g_s2 3 13) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 3 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 22 (extend g_s3 12 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 36 (extend g_s3 12 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26640) (b := 6031) sub' (by decide)
  · exact good_sound (a := 2549) (b := 5130) sub' (by decide)
  · exact good_sound (a := 26640) (b := 4108) sub' (by decide)
  · exact good_sound (a := 2167) (b := 4104) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 26640) (b := 38895) sub' (by decide)
  · exact good_sound (a := 35253) (b := 5194) sub' (by decide)
  · exact good_sound (a := 26640) (b := 6030) sub' (by decide)
  · exact good_sound (a := 26640) (b := 5902) sub' (by decide)
  · exact good_sound (a := 2549) (b := 5642) sub' (by decide)
  · exact good_sound (a := 2167) (b := 5128) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 36 _ sub' cert_6
  · exact good_sound (a := 26640) (b := 38863) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2063) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2062) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2060) (b := 28688) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2159) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2127) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2190) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2316) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2572) (b := 28688) sub' (by decide)
  · exact good_sound (a := 3080) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2056) (b := 28688) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 7 _ sub' cert_4
  · exact node_3 deg sub'
  · exact good_sound (a := 34831) (b := 28688) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2054) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2052) (b := 63483) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2151) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2119) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2182) (b := 28688) sub' (by decide)
  · exact good_sound (a := 2308) (b := 62715) sub' (by decide)
  · exact good_sound (a := 2564) (b := 62715) sub' (by decide)
  · exact good_sound (a := 3076) (b := 28688) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 43429) (b := 5210) sub' (by decide)
  · exact good_sound (a := 51621) (b := 5210) sub' (by decide)
  · exact good_sound (a := 34823) (b := 28688) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2453) (b := 62570) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 2068) (b := 63467) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2452) (b := 62571) sub' (by decide)
  · exact good_sound (a := 2324) (b := 62699) sub' (by decide)
  · exact good_sound (a := 2580) (b := 62699) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 2064) (b := 63471) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_3
  · exact node_1 deg sub'
  · exact good_sound (a := 18448) (b := 47087) sub' (by decide)
  · exact good_sound (a := 35221) (b := 29802) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30036

theorem PEqualNP.Outside.L_lib_30036 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [5, 14], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30036.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

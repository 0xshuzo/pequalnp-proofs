import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30557

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [18, 19], [8, 9], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [7, 8, 19], [7, 8], [9, 10, 21], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 20 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [15, 0, 0, 16, 1, 17, 2, 18, 3, 15, 7, 15, 0, 19, 20, 21, 22, 23, 24, 25, 15, 8, 15]), (15, [26, 27, 27, 0, 0, 28, 29, 30, 31, 26, 27, 32, 26, 27, 27, 0, 33, 34, 29, 35, 27, 36, 26]), (4, [37, 38, 38, 38, 0, 0, 0, 39, 40, 37, 38, 41, 37, 38, 38, 38, 38, 42, 43, 44, 38, 45, 37]), (19, [46, 47, 48, 49, 50, 51, 52, 0, 0, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 0, 4, 63, 64]), (22, [0, 65, 66, 67, 68, 69, 70, 70, 5, 71, 0, 72, 73, 74, 75, 76, 77, 78, 70, 79, 71, 80, 0]), (7, [81, 82, 83, 84, 85, 86, 87, 0, 0, 0, 88, 89, 90, 91, 92, 93, 94, 95, 87, 96, 97, 98, 6]), (9, [99, 100, 101, 102, 103, 104, 105, 105, 106, 0, 0, 107, 108, 109, 110, 111, 112, 113, 105, 114, 115, 116, 0]), (21, [117, 118, 119, 120, 121, 122, 123, 123, 123, 0, 0, 124, 125, 126, 127, 128, 129, 130, 123, 131, 132, 0, 133]), (4, [37, 38, 38, 38, 0, 0, 0, 39, 134, 37, 38, 41, 37, 38, 38, 38, 38, 42, 135, 136, 38, 9, 37]), (8, [137, 138, 139, 140, 141, 142, 143, 144, 0, 10, 145, 146, 147, 148, 149, 150, 151, 152, 143, 153, 0, 0, 154]), (15, [155, 156, 155, 0, 0, 157, 155, 155, 155, 155, 156, 155, 158, 156, 159, 0, 160, 161, 155, 162, 156, 11, 155]), (19, [46, 163, 48, 164, 50, 165, 52, 0, 0, 53, 166, 167, 168, 169, 58, 59, 170, 171, 62, 0, 12, 172, 64]), (22, [0, 173, 174, 175, 176, 177, 178, 178, 178, 178, 0, 179, 180, 181, 182, 183, 184, 185, 178, 186, 71, 13, 0]), (7, [187, 188, 189, 190, 191, 192, 193, 0, 0, 0, 194, 195, 196, 197, 198, 199, 200, 201, 193, 202, 97, 203, 14]), (9, [204, 205, 206, 207, 208, 209, 210, 210, 211, 0, 0, 212, 213, 214, 215, 216, 217, 218, 210, 219, 115, 220, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2377174, 5249537), (2377046, 5446313), (2377046, 5380769), (2377046, 5249665), (2377046, 5454505), (2393430, 5462697), (2377046, 5479081), (2377046, 5446305), (2377046, 5380737), (2639190, 5511809), (2377046, 5773953), (2368986, 5298693), (6560721, 1106950), (2368858, 5429925), (2393414, 5380785), (2368858, 5298821), (4463313, 3204358), (6558673, 1108998), (2368858, 5495461), (2368858, 5429893), (4463313, 3728646), (4463313, 3204102), (2434538, 5298709), (6558657, 1172510), (2434410, 5298837), (4461249, 3269918), (6558657, 1174558), (2434410, 5429909), (4723393, 3532062), (4461249, 3794206), (4461249, 3269662), (804949, 7546794)]
private def lf_1 : List (Nat × Nat) := [(802902, 7347969), (802900, 7552939), (786520, 7347969), (786512, 7602095), (786528, 7347969), (524352, 7602111), (4999765, 3351978), (803926, 7346945), (804950, 7345921), (806996, 7548843), (811092, 7347969), (802896, 7585711), (819280, 7569327), (852048, 7347969), (917568, 7347969), (786496, 7602111), (7096917, 1254826), (4999253, 3352490), (4473558, 3153153), (4473556, 3153153), (4457176, 3153153), (4457168, 3153153), (4457184, 3153153), (4457152, 3153153), (2364865, 5243392), (4475606, 3151105), (2379093, 5452458), (4481748, 3153153), (4473552, 3153153), (4489936, 3153153), (4522704, 3153153), (4588224, 3153153)]
private def lf_2 : List (Nat × Nat) := [(2364865, 5767680), (6554304, 1056001), (280791, 7340800), (278742, 7347969), (278740, 7347969), (262360, 7347969), (262352, 7347969), (262368, 7347969), (262336, 7347969), (281815, 7340800), (280790, 7345921), (282838, 7340800), (286932, 7347969), (278736, 7347969), (295120, 7347969), (327888, 7347969), (393408, 7347969), (786624, 7347969), (6554432, 1309887), (2378967, 5243648), (4474070, 3152641), (279254, 3153153), (279252, 3153153), (262872, 3153153), (262864, 3153153), (262880, 3153153), (262848, 3153153), (4475095, 3146496), (281302, 3151105), (4475095, 3150592), (287444, 3153153), (279248, 3153153)]
private def lf_3 : List (Nat × Nat) := [(295632, 3153153), (328400, 3153153), (393920, 3153153), (2364865, 1573376), (2364865, 1049088), (2360000, 1056001), (2378069, 5449386), (2376150, 5250561), (2376148, 5250561), (2359768, 5250561), (2359760, 5250561), (2359776, 5250561), (2359744, 5250561), (2378198, 5248513), (2380116, 5451435), (2384340, 5250561), (2376144, 5250561), (2392528, 5250561), (2425296, 5250561), (2490816, 5250561), (2884032, 5250561), (267969, 3145728), (6572373, 1255082), (6560449, 1172766), (6822593, 1434910), (6560449, 1697054), (280917, 7546538), (278998, 7347713), (278996, 7347713), (262616, 7347713), (262608, 7347713), (262624, 7470623)]
private def lf_4 : List (Nat × Nat) := [(262464, 7601855), (262592, 7470623), (280022, 7346689), (281046, 7345665), (340458, 7392789), (287188, 7347713), (278992, 7347713), (295376, 7347713), (328144, 7347713), (393664, 7470623), (786880, 7470623), (4475221, 3352234), (4492229, 3220506), (6560705, 1106950), (4508645, 3220506), (4512709, 3220506), (4508613, 3220506), (4574181, 3154970), (4639685, 3220506), (5032901, 3220506), (802902, 7347713), (786520, 7405063), (786528, 7470623), (803926, 7346689), (804950, 7345665), (798810, 7392773), (811092, 7347713), (852048, 7405063), (917568, 7470623), (7082561, 1303998), (4473814, 3152897), (4473812, 3152897)]
private def lf_5 : List (Nat × Nat) := [(4457432, 3210247), (4457424, 3210247), (4457440, 3275807), (4457408, 3275807), (4475862, 3150849), (4469722, 3197957), (4482004, 3152897), (4473808, 3193863), (4490192, 3152897), (4522960, 3210247), (4588480, 3275807), (4981696, 3275807), (280791, 7340544), (278742, 7347713), (278740, 7347713), (262360, 7405063), (262352, 7405063), (262368, 7470623), (262336, 7470623), (281815, 7340544), (280790, 7345665), (282838, 7340544), (286932, 7347713), (278736, 7388679), (295120, 7347713), (327888, 7405063), (393408, 7470623), (786624, 7470623), (4475733, 3351722), (4474070, 3152385), (279510, 3152897), (279508, 3152897)]
private def lf_6 : List (Nat × Nat) := [(263128, 3210247), (263120, 3210247), (263136, 3275807), (262848, 3275807), (263104, 3275807), (281558, 3150849), (275418, 3197957), (287700, 3152897), (279504, 3193863), (295888, 3152897), (328656, 3210247), (394176, 3275807), (787392, 3275807), (4475095, 3146240)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 3 (extend g_0 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 7 (extend g_0 12 10) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 21

private def g_s2 : Graph := extend g_s1 4 21

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 10 (extend g_s2 8 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 280917) (b := 7546538) sub' (by decide)
  · exact good_sound (a := 278998) (b := 7347713) sub' (by decide)
  · exact good_sound (a := 278996) (b := 7347713) sub' (by decide)
  · exact good_sound (a := 262616) (b := 7347713) sub' (by decide)
  · exact good_sound (a := 262608) (b := 7347713) sub' (by decide)
  · exact good_sound (a := 262624) (b := 7470623) sub' (by decide)
  · exact good_sound (a := 262464) (b := 7601855) sub' (by decide)
  · exact good_sound (a := 262592) (b := 7470623) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 10 _ sub' cert_4
  · exact good_sound (a := 280022) (b := 7346689) sub' (by decide)
  · exact good_sound (a := 281046) (b := 7345665) sub' (by decide)
  · exact good_sound (a := 340458) (b := 7392789) sub' (by decide)
  · exact good_sound (a := 287188) (b := 7347713) sub' (by decide)
  · exact good_sound (a := 278992) (b := 7347713) sub' (by decide)
  · exact good_sound (a := 295376) (b := 7347713) sub' (by decide)
  · exact good_sound (a := 328144) (b := 7347713) sub' (by decide)
  · exact good_sound (a := 393664) (b := 7470623) sub' (by decide)
  · exact good_sound (a := 262464) (b := 7601855) sub' (by decide)
  · exact good_sound (a := 786880) (b := 7470623) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4475221) (b := 3352234) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2434538) (b := 5298709) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2434410) (b := 5298837) sub' (by decide)
  · exact good_sound (a := 6560449) (b := 1172766) sub' (by decide)
  · exact good_sound (a := 2434538) (b := 5298709) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1174558) sub' (by decide)
  · exact good_sound (a := 2434538) (b := 5298709) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact good_sound (a := 2434410) (b := 5429909) sub' (by decide)
  · exact good_sound (a := 6822593) (b := 1434910) sub' (by decide)
  · exact good_sound (a := 6560449) (b := 1697054) sub' (by decide)
  · exact good_sound (a := 6558657) (b := 1172510) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2434538) (b := 5298709) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2377174) (b := 5249537) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2377046) (b := 5446313) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 2377046) (b := 5380769) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 2377046) (b := 5249665) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_2
  · exact good_sound (a := 2377174) (b := 5249537) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_3
  · exact good_sound (a := 2377174) (b := 5249537) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2377046) (b := 5454505) sub' (by decide)
  · exact good_sound (a := 2393430) (b := 5462697) sub' (by decide)
  · exact good_sound (a := 2377046) (b := 5479081) sub' (by decide)
  · exact good_sound (a := 2377046) (b := 5446305) sub' (by decide)
  · exact good_sound (a := 2377046) (b := 5380737) sub' (by decide)
  · exact good_sound (a := 2639190) (b := 5511809) sub' (by decide)
  · exact good_sound (a := 2377046) (b := 5773953) sub' (by decide)
  · exact good_sound (a := 2377174) (b := 5249537) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2377174) (b := 5249537) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30557

theorem PEqualNP.Outside.L_lib_30557 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 6], [6, 17], [18, 19], [8, 9], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [6, 7], [7, 8, 19], [7, 8], [9, 10, 21], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30557.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

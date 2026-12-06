import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29876

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [3, 9], [7, 14], [4, 10], [5, 12], [6, 7], [2, 7], [0, 8], [0, 15], [3, 4], [4, 11], [4, 5], [5, 13], [5, 6], [7, 8], [0, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 1, 42, 0, 43, 38, 44, 39, 42, 45, 40, 41, 46, 47, 42, 0]), (9, [48, 49, 2, 0, 0, 50, 35, 51, 52, 0, 53, 54, 36, 37, 55, 56]), (6, [57, 58, 0, 3, 58, 18, 0, 0, 59, 58, 25, 28, 58, 58, 60, 61]), (8, [0, 4, 62, 11, 63, 64, 65, 62, 0, 66, 67, 68, 69, 70, 62, 0]), (11, [5, 8, 71, 71, 0, 0, 72, 9, 71, 10, 71, 0, 73, 74, 71, 71]), (5, [6, 75, 76, 76, 75, 0, 0, 0, 77, 75, 76, 76, 78, 79, 80, 81]), (7, [0, 82, 83, 7, 84, 85, 86, 0, 0, 87, 88, 89, 90, 91, 83, 92]), (0, [0, 0, 93, 0, 94, 95, 96, 93, 93, 97, 98, 99, 100, 101, 93, 93]), (0, [0, 0, 93, 0, 102, 95, 103, 93, 93, 97, 104, 105, 106, 107, 93, 93]), (5, [108, 75, 76, 76, 75, 0, 0, 0, 77, 75, 76, 76, 78, 79, 80, 81]), (0, [0, 0, 93, 0, 109, 95, 110, 93, 93, 97, 111, 112, 113, 114, 93, 93]), (11, [12, 15, 71, 71, 0, 0, 72, 16, 71, 17, 71, 0, 73, 74, 71, 71]), (5, [13, 75, 76, 76, 75, 0, 0, 0, 115, 75, 76, 76, 78, 79, 116, 81]), (7, [0, 82, 83, 14, 84, 85, 86, 0, 0, 87, 88, 89, 90, 91, 83, 92]), (0, [0, 0, 93, 0, 94, 95, 96, 93, 93, 97, 98, 99, 100, 101, 93, 93]), (0, [0, 0, 93, 0, 102, 95, 103, 93, 93, 97, 104, 105, 106, 107, 93, 93]), (5, [108, 75, 76, 76, 75, 0, 0, 0, 115, 75, 76, 76, 78, 79, 116, 81]), (0, [0, 0, 93, 0, 109, 95, 110, 93, 93, 97, 111, 112, 113, 114, 93, 93]), (11, [117, 19, 117, 117, 0, 0, 72, 117, 117, 24, 117, 0, 73, 74, 117, 117]), (0, [0, 0, 93, 0, 102, 118, 118, 93, 93, 97, 20, 22, 106, 107, 93, 93]), (3, [119, 120, 119, 0, 0, 21, 121, 119, 122, 123, 0, 124, 125, 126, 127, 128]), (13, [129, 130, 129, 130, 130, 0, 0, 129, 131, 132, 129, 129, 130, 0, 133, 134]), (10, [135, 136, 135, 136, 0, 23, 137, 135, 138, 139, 0, 0, 140, 141, 142, 143]), (13, [144, 145, 144, 145, 145, 0, 0, 144, 146, 147, 148, 144, 145, 0, 149, 150]), (0, [0, 0, 93, 0, 109, 151, 151, 93, 93, 97, 111, 112, 113, 114, 93, 93]), (3, [152, 26, 152, 0, 0, 153, 121, 152, 152, 27, 0, 154, 125, 126, 152, 152]), (0, [0, 0, 155, 0, 120, 120, 120, 155, 155, 156, 120, 120, 120, 120, 155, 155]), (0, [0, 0, 157, 0, 123, 123, 123, 157, 157, 158, 123, 123, 123, 123, 157, 157]), (10, [159, 29, 159, 159, 0, 160, 137, 159, 159, 34, 0, 0, 140, 141, 159, 159]), (0, [0, 0, 161, 0, 136, 136, 136, 161, 161, 162, 30, 136, 136, 136, 161, 161]), (3, [163, 120, 163, 0, 0, 164, 121, 163, 122, 123, 0, 31, 125, 126, 127, 128]), (7, [0, 165, 166, 165, 167, 167, 167, 0, 0, 168, 32, 167, 167, 167, 166, 169])]
private def br_1 : List (Nat × List Nat) := [(11, [170, 124, 71, 124, 0, 0, 171, 33, 172, 173, 71, 0, 174, 175, 176, 177]), (5, [178, 179, 76, 179, 179, 0, 0, 0, 180, 181, 182, 183, 184, 185, 186, 187]), (0, [0, 0, 188, 0, 139, 189, 139, 188, 188, 190, 191, 139, 139, 139, 188, 188]), (13, [192, 193, 194, 194, 193, 0, 0, 195, 196, 193, 194, 194, 193, 0, 197, 198]), (4, [199, 200, 201, 201, 0, 0, 202, 203, 204, 200, 201, 201, 0, 205, 206, 207]), (12, [208, 209, 210, 210, 209, 0, 211, 212, 213, 209, 210, 210, 0, 0, 214, 215]), (11, [216, 217, 71, 217, 0, 0, 72, 218, 71, 219, 217, 0, 73, 74, 71, 71]), (5, [220, 221, 76, 221, 221, 0, 0, 0, 76, 222, 223, 224, 225, 226, 76, 76]), (3, [227, 228, 229, 0, 0, 230, 121, 231, 229, 232, 0, 233, 125, 126, 229, 229]), (10, [234, 235, 236, 235, 0, 237, 137, 238, 236, 239, 0, 0, 140, 141, 236, 236])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(251, 49412), (3243, 61780), (187, 49476), (3243, 62292), (187, 61764), (187, 57668), (515, 65020), (514, 65021), (675, 64860), (643, 64892), (33538, 31997), (3747, 61788), (2723, 62812), (49922, 15613), (33282, 32253), (12883, 52652), (12882, 52653), (45906, 19629), (62290, 3245), (45650, 19885), (122, 16772), (3243, 29012), (12378, 16804), (187, 16708), (122, 17284), (12378, 19876), (12378, 18852), (187, 28996), (187, 24900), (755, 52492), (691, 52556), (691, 64844)]
private def lf_1 : List (Nat × Nat) := [(691, 60748), (562, 52621), (13011, 52524), (818, 19597), (4658, 52621), (8754, 52621), (17202, 3213), (33330, 19853), (690, 52493), (59, 16516), (3083, 28916), (12378, 16548), (59, 16580), (59, 17028), (12378, 19620), (12378, 18596), (59, 28868), (59, 24772), (33522, 19725), (122, 49541), (3242, 61781), (12378, 49573), (186, 49477), (122, 50053), (122, 52613), (122, 51589), (186, 61765), (186, 57669), (3082, 61941), (3082, 49605), (12378, 52645), (12378, 51621)]
private def lf_2 : List (Nat × Nat) := [(3082, 61925), (3082, 57829), (563, 52620), (3594, 61941), (3594, 49605), (122, 53125), (122, 52101), (3594, 61925), (3594, 57829), (33586, 19597), (49970, 3213), (626, 52621), (3082, 49637), (626, 49549), (10, 65013), (691, 49484), (33034, 31989), (522, 65013), (2058, 62965), (691, 61772), (691, 57676), (49418, 15605), (32778, 32245), (106, 64917), (12314, 52709), (45338, 19685), (12826, 52709), (61722, 3301), (45082, 19941), (626, 50573), (1034, 63989), (691, 50508)]
private def lf_3 : List (Nat × Nat) := [(34058, 30965), (1546, 63989), (691, 62796), (691, 58700), (50442, 14581), (33802, 31221), (1130, 63893), (12314, 51685), (45338, 18661), (12826, 51685), (13338, 51685), (61722, 2277), (45082, 18917), (3594, 49637), (1650, 49549), (13906, 49581), (13906, 51629), (10, 49541), (10, 65525), (522, 49541), (1146, 50053), (2674, 50573), (14930, 50605), (1034, 49541), (1034, 64501), (2674, 49549), (14930, 49581), (2218, 62805), (1034, 16516), (1034, 30964), (1034, 31476), (34986, 30037)]
private def lf_4 : List (Nat × Nat) := [(2059, 29940), (2122, 62901), (2315, 29940), (2570, 62965), (14410, 50613), (10314, 54709), (18699, 13556), (34826, 30197), (59, 19588), (58, 52613), (315, 19588), (570, 52613), (1586, 51597), (2090, 62933), (4154, 52613), (8250, 52613), (16699, 3204), (32826, 19845), (2170, 49541), (14426, 49573), (2170, 50053), (2170, 51077), (12819, 52716), (12818, 52717), (707, 64796), (12947, 52588), (45842, 19693), (62226, 3309), (45586, 19949), (531, 52716), (530, 52717), (4835, 52508)]
private def lf_5 : List (Nat × Nat) := [(4771, 52572), (659, 52588), (33554, 19693), (4771, 60764), (49938, 3309), (33298, 19949), (4627, 52716), (4626, 52717), (8931, 56604), (8867, 56668), (4755, 52588), (37650, 19693), (54034, 3309), (37394, 19949), (3083, 49636), (3082, 49636), (3211, 49508), (3594, 49636), (59, 49540), (58, 49540), (570, 49540), (1082, 49540), (2106, 49540), (4154, 49540), (8250, 49540), (11, 65012), (10, 65012), (755, 49420), (171, 64852), (139, 64884), (522, 65012), (2219, 62804)]
private def lf_6 : List (Nat × Nat) := [(1035, 63988), (1034, 63988), (755, 50444), (1195, 63828), (1163, 63860), (1546, 63988)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 42 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 42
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

private def g_s1 : Graph := extend g_0 15 1

private def g_s2 : Graph := extend g_s1 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 18 (extend g_s2 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 25 (extend g_s2 6 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 29 (extend g_s3 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 34 (extend g_s3 10 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2674) (b := 50573) sub' (by decide)
  · exact sound deg 6 29 _ sub' cert_3
  · exact good_sound (a := 2674) (b := 50573) sub' (by decide)
  · exact good_sound (a := 2674) (b := 50573) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 14930) (b := 50605) sub' (by decide)
  · exact good_sound (a := 691) (b := 50508) sub' (by decide)
  · exact good_sound (a := 2674) (b := 50573) sub' (by decide)
  · exact good_sound (a := 2674) (b := 50573) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 691) (b := 62796) sub' (by decide)
  · exact good_sound (a := 691) (b := 58700) sub' (by decide)
  · exact good_sound (a := 2674) (b := 50573) sub' (by decide)
  · exact good_sound (a := 2674) (b := 50573) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12883) (b := 52652) sub' (by decide)
  · exact good_sound (a := 12882) (b := 52653) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 12882) (b := 52653) sub' (by decide)
  · exact sound deg 5 18 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 45906) (b := 19629) sub' (by decide)
  · exact good_sound (a := 12882) (b := 52653) sub' (by decide)
  · exact sound deg 3 25 _ sub' cert_2
  · exact node_3 deg sub'
  · exact good_sound (a := 12882) (b := 52653) sub' (by decide)
  · exact good_sound (a := 12882) (b := 52653) sub' (by decide)
  · exact good_sound (a := 62290) (b := 3245) sub' (by decide)
  · exact good_sound (a := 45650) (b := 19885) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 35 (extend g_s1 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 36 (extend g_s1 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 37 (extend g_s1 9 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 515) (b := 65020) sub' (by decide)
  · exact good_sound (a := 514) (b := 65021) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 675) (b := 64860) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_5
  · exact good_sound (a := 643) (b := 64892) sub' (by decide)
  · exact good_sound (a := 33538) (b := 31997) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3747) (b := 61788) sub' (by decide)
  · exact good_sound (a := 2723) (b := 62812) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_6
  · exact sound deg 2 37 _ sub' cert_7
  · exact good_sound (a := 49922) (b := 15613) sub' (by decide)
  · exact good_sound (a := 33282) (b := 32253) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 38 (extend g_0 15 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 39 (extend g_0 15 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 40 (extend g_0 15 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 41 (extend g_0 15 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 251) (b := 49412) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3243) (b := 61780) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_8
  · exact good_sound (a := 187) (b := 49476) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_9
  · exact good_sound (a := 251) (b := 49412) sub' (by decide)
  · exact good_sound (a := 3243) (b := 62292) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_10
  · exact sound deg 2 41 _ sub' cert_11
  · exact good_sound (a := 187) (b := 61764) sub' (by decide)
  · exact good_sound (a := 187) (b := 57668) sub' (by decide)
  · exact good_sound (a := 251) (b := 49412) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29876

theorem PEqualNP.Outside.L_lib_29876 : let N : List (List ℕ) := [[1, 3], [3, 9], [7, 14], [4, 10], [5, 12], [6, 7], [2, 7], [0, 8], [0, 15], [3, 4], [4, 11], [4, 5], [5, 13], [5, 6], [7, 8], [0, 3]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29876.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

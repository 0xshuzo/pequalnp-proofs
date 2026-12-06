import Mathlib

namespace PEqualNP.Outside.L_lib_29988

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 3], [3, 4], [4, 7], [7, 8], [1, 6], [2, 9], [8, 10], [0, 12], [1, 2], [8, 11], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 6 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 6 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(8, [0, 220, 221, 222, 221, 1, 221, 238, 0, 239, 240, 241, 0]), (11, [0, 223, 224, 223, 225, 3, 223, 223, 0, 223, 223, 0, 2]), (12, [0, 0, 226, 227, 228, 229, 236, 231, 232, 237, 234, 235, 0]), (12, [0, 0, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 0]), (0, [0, 0, 7, 213, 6, 0, 215, 216, 5, 215, 218, 219, 215]), (11, [0, 208, 209, 209, 210, 217, 209, 209, 0, 211, 209, 0, 212]), (11, [0, 208, 209, 209, 210, 214, 209, 209, 0, 211, 209, 0, 212]), (11, [0, 208, 209, 209, 210, 109, 209, 209, 0, 211, 209, 0, 212]), (10, [202, 203, 204, 204, 205, 206, 204, 204, 0, 184, 0, 0, 207]), (7, [196, 197, 197, 197, 197, 197, 198, 0, 0, 199, 0, 200, 201]), (4, [192, 193, 193, 193, 0, 193, 100, 0, 0, 115, 194, 195, 191]), (4, [186, 187, 187, 188, 0, 187, 100, 0, 0, 115, 189, 190, 191]), (10, [172, 173, 174, 174, 13, 183, 174, 174, 0, 184, 0, 0, 185]), (3, [175, 176, 176, 0, 0, 176, 155, 0, 177, 178, 14, 182, 160]), (7, [179, 180, 180, 180, 166, 166, 167, 0, 0, 168, 0, 181, 170]), (3, [161, 162, 162, 0, 0, 162, 155, 0, 156, 163, 16, 171, 160]), (7, [164, 165, 165, 165, 166, 166, 167, 0, 0, 168, 0, 169, 170]), (3, [153, 154, 154, 0, 0, 154, 155, 0, 156, 157, 158, 159, 160]), (2, [144, 145, 0, 0, 0, 145, 146, 147, 148, 149, 150, 151, 152]), (10, [138, 139, 140, 139, 141, 142, 139, 139, 0, 139, 0, 0, 143]), (7, [131, 132, 133, 132, 134, 132, 135, 0, 0, 135, 0, 136, 137]), (3, [119, 120, 121, 0, 0, 120, 122, 0, 22, 122, 128, 129, 130]), (0, [0, 0, 123, 23, 123, 0, 123, 123, 109, 127, 123, 123, 111]), (1, [102, 0, 0, 0, 74, 43, 105, 124, 107, 105, 125, 126, 114]), (4, [98, 99, 100, 101, 0, 25, 100, 0, 0, 115, 116, 117, 118]), (1, [102, 0, 0, 0, 103, 104, 105, 106, 26, 105, 112, 113, 114]), (0, [0, 0, 107, 107, 108, 0, 107, 107, 109, 110, 107, 107, 111]), (10, [92, 93, 94, 93, 95, 96, 93, 93, 0, 93, 0, 0, 97]), (7, [86, 87, 88, 87, 89, 89, 87, 0, 0, 87, 0, 90, 91]), (0, [0, 0, 71, 30, 71, 0, 71, 71, 71, 82, 83, 84, 85]), (11, [0, 66, 72, 66, 72, 31, 72, 72, 0, 81, 72, 0, 70]), (1, [73, 0, 0, 0, 74, 43, 75, 76, 77, 75, 78, 79, 80])],
    [(11, [0, 66, 67, 66, 67, 68, 67, 67, 0, 69, 67, 0, 70]), (10, [60, 61, 62, 61, 63, 64, 61, 61, 0, 61, 0, 0, 65]), (7, [55, 56, 57, 57, 57, 57, 56, 0, 0, 56, 0, 58, 59]), (3, [48, 49, 50, 0, 0, 50, 49, 0, 51, 49, 52, 53, 54]), (0, [0, 0, 43, 43, 43, 0, 43, 43, 43, 44, 45, 46, 47]), (11, [0, 38, 39, 39, 39, 40, 39, 39, 0, 41, 39, 0, 42])]]

def leaves : List (List (Nat × Nat)) := [
  [(309, 3786), (35, 3292), (3260, 579), (35, 3804), (309, 7882), (34, 477), (34, 989), (34, 1501), (34, 2525), (34, 4573), (45, 5058), (437, 586), (44, 963), (3253, 4938), (3117, 5058), (2093, 5058), (437, 4682), (189, 5954), (309, 714), (188, 1859), (2237, 5954), (309, 4810), (1213, 6978), (309, 1738), (2083, 1228), (2083, 1244), (1212, 6978), (309, 5834), (305, 3786), (43, 3284), (3248, 587), (43, 3796)],
  [(305, 7882), (42, 469), (42, 3284), (3248, 579), (4402, 3277), (433, 578), (3234, 349), (3248, 4930), (3106, 349), (2082, 349), (433, 4674), (42, 3796), (42, 981), (42, 1493), (42, 2517), (42, 4565), (177, 5962), (305, 714), (180, 1867), (176, 1867), (2225, 5962), (305, 4810), (1201, 6986), (305, 1738), (305, 1228), (2091, 1236), (1200, 6986), (305, 5834), (4520, 87), (289, 86), (427, 84), (289, 92)],
  [(35, 4572), (50, 4556), (34, 4572), (289, 578), (4408, 3779), (4386, 3277), (4386, 3293), (3242, 341), (4386, 3789), (3242, 4437), (4408, 3651), (4408, 2627), (289, 4674), (427, 596), (4520, 3159), (4520, 2135), (289, 4182), (43, 4564), (42, 4564), (289, 76), (289, 586), (4394, 3285), (3234, 333), (3106, 4572), (2082, 4572), (4394, 3797), (3114, 4564), (2090, 4564), (289, 4682), (171, 5460), (170, 5460), (289, 204)],
  [(289, 220), (289, 714), (2218, 5460), (289, 4810), (1195, 6484), (289, 1738), (289, 1228), (289, 1244), (1194, 6484), (289, 5834), (39, 5080), (38, 5080), (443, 68), (3239, 4952), (3761, 4422), (443, 580), (3111, 4952), (2087, 4952), (945, 4166), (47, 5072), (46, 5072), (945, 76), (3761, 4430), (554, 4564), (3119, 5072), (2095, 5072), (945, 4174), (47, 6096), (46, 6096), (554, 5460), (689, 5452), (174, 5968)],
  [(688, 1359), (817, 204), (1327, 720), (2737, 5452), (817, 4302), (2095, 5968), (1199, 6992), (817, 1230), (817, 1228), (47, 7120), (46, 7120), (303, 1744), (554, 1236), (689, 5454), (174, 6992), (2737, 5454), (2095, 1744), (1198, 6992), (1706, 6484), (817, 5326), (55, 5064), (54, 5064), (801, 92), (3127, 5064), (2103, 5064), (801, 4182), (63, 5056), (62, 5056), (3135, 5056), (2111, 5056), (191, 5952), (190, 5952)],
  [(801, 204), (682, 5460), (2239, 5952), (801, 4302), (1215, 6976), (801, 1230), (801, 1228), (801, 1244), (1214, 6976), (801, 5326), (4641, 3278), (4641, 3276), (4641, 3292), (3754, 341), (7338, 341), (310, 7881), (3246, 4945), (446, 4673), (318, 7873), (3262, 4929), (446, 7745), (446, 6721), (4129, 342), (3243, 340), (4129, 348), (4129, 3786), (4129, 3276), (4129, 3292), (4404, 3787), (7336, 343), (4400, 3787), (4128, 3787)],
  [(3242, 4436), (7328, 343), (4384, 3787), (3242, 4948), (7200, 343), (6176, 343), (3243, 4436), (3243, 4948), (4129, 476), (3243, 852), (4129, 1500), (4129, 2524)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 38 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 38
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 37 (extend g_s1 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 36 (extend g_s1 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 35 (extend g_s1 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 34 (extend g_s1 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 33 (extend g_s1 1 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 37 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3245) (b := 4946) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_1
  · exact good_sound (a := 445) (b := 578) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_2
  · exact good_sound (a := 3261) (b := 4930) sub' (by decide)
  · exact good_sound (a := 445) (b := 578) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_3
  · exact sound deg 2 33 _ sub' cert_4
  · exact good_sound (a := 445) (b := 4674) sub' (by decide)

private def g_s2 : Graph := extend g_0 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 32 (extend g_s2 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 29 (extend g_s2 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 28 (extend g_s2 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 27 (extend g_s2 3 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 32 _ sub' cert_5
  · exact good_sound (a := 433) (b := 586) sub' (by decide)
  · exact good_sound (a := 433) (b := 76) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 29 _ sub' cert_6
  · exact good_sound (a := 433) (b := 586) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3249) (b := 4938) sub' (by decide)
  · exact good_sound (a := 433) (b := 586) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_7
  · exact sound deg 2 27 _ sub' cert_8
  · exact good_sound (a := 433) (b := 4682) sub' (by decide)

private def g_s3 : Graph := extend g_0 5 8

private def g_s4 : Graph := extend g_s3 11 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 24 (extend g_s4 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 21 (extend g_s4 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 20 (extend g_s4 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 19 (extend g_s4 12 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3242) (b := 4436) sub' (by decide)
  · exact sound deg 4 24 _ sub' cert_9
  · exact good_sound (a := 3242) (b := 4436) sub' (by decide)
  · exact good_sound (a := 4384) (b := 3787) sub' (by decide)
  · exact good_sound (a := 3242) (b := 4436) sub' (by decide)
  · exact sound deg 4 21 _ sub' cert_10
  · exact good_sound (a := 3242) (b := 4436) sub' (by decide)
  · exact good_sound (a := 3242) (b := 4948) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_11
  · exact sound deg 2 19 _ sub' cert_12
  · exact absurd rfl hne

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 289) (b := 3786) sub' (by decide)
  · exact good_sound (a := 289) (b := 3276) sub' (by decide)
  · exact good_sound (a := 289) (b := 3786) sub' (by decide)
  · exact good_sound (a := 289) (b := 3292) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 289) (b := 3786) sub' (by decide)
  · exact good_sound (a := 289) (b := 3786) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 289) (b := 3786) sub' (by decide)
  · exact good_sound (a := 289) (b := 3786) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 289) (b := 7882) sub' (by decide)

private def g_s5 : Graph := extend g_0 5 9

private def g_s6 : Graph := extend g_s5 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 18 (extend g_s6 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 17 (extend g_s6 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 15 (extend g_s6 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 12 (extend g_s6 12 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3243) (b := 4436) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_13
  · exact good_sound (a := 3247) (b := 4944) sub' (by decide)
  · exact good_sound (a := 4912) (b := 3279) sub' (by decide)
  · exact good_sound (a := 3247) (b := 4944) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_14
  · exact good_sound (a := 3247) (b := 4944) sub' (by decide)
  · exact good_sound (a := 3247) (b := 4944) sub' (by decide)
  · exact sound deg 3 15 _ sub' cert_15
  · exact sound deg 4 12 _ sub' cert_16
  · exact absurd rfl hne

private def g_s7 : Graph := extend g_s5 9 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 11 (extend g_s7 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 10 (extend g_s7 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 9 (extend g_s7 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 8 (extend g_s7 12 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3243) (b := 4436) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_17
  · exact good_sound (a := 3247) (b := 4944) sub' (by decide)
  · exact good_sound (a := 4896) (b := 3279) sub' (by decide)
  · exact good_sound (a := 3263) (b := 4928) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_18
  · exact good_sound (a := 3263) (b := 4928) sub' (by decide)
  · exact good_sound (a := 3263) (b := 4928) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_19
  · exact sound deg 2 8 _ sub' cert_20
  · exact absurd rfl hne

private def g_s8 : Graph := extend g_s5 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 4 (extend g_s8 8 5) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4641) (b := 342) sub' (by decide)
  · exact good_sound (a := 3243) (b := 340) sub' (by decide)
  · exact good_sound (a := 4641) (b := 348) sub' (by decide)
  · exact good_sound (a := 3243) (b := 340) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_21
  · exact good_sound (a := 3243) (b := 340) sub' (by decide)
  · exact good_sound (a := 4641) (b := 476) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3243) (b := 852) sub' (by decide)
  · exact good_sound (a := 4641) (b := 1500) sub' (by decide)
  · exact good_sound (a := 4641) (b := 2524) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 545) (b := 4438) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3753) (b := 4438) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 544) (b := 4438) sub' (by decide)
  · exact good_sound (a := 447) (b := 576) sub' (by decide)
  · exact good_sound (a := 3745) (b := 4438) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 3617) (b := 4438) sub' (by decide)
  · exact good_sound (a := 2593) (b := 4438) sub' (by decide)
  · exact node_8 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 4 0 (extend g_0 5 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33) (b := 4574) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 3241) (b := 4438) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3233) (b := 4438) sub' (by decide)
  · exact node_3 deg sub'
  · exact node_5 deg sub'
  · exact good_sound (a := 3105) (b := 4438) sub' (by decide)
  · exact good_sound (a := 2081) (b := 4438) sub' (by decide)
  · exact sound deg 4 0 _ sub' cert_22

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29988

theorem PEqualNP.Outside.L_lib_29988 :
  let N : List (List ℕ) := [[1, 5], [2, 3], [3, 4], [4, 7], [7, 8], [1, 6], [2, 9], [8, 10], [0, 12], [1, 2], [8, 11], [0, 8], [0, 1]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29988.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

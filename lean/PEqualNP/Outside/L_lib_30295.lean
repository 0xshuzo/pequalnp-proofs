import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30295

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [13, 14], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6, 14], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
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
  a.testBit 1 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 5, 9, 35, 0, 0, 21, 25, 26, 27, 35, 28, 0, 31, 33]), (1, [2, 0, 0, 3, 36, 37, 38, 39, 40, 41, 0, 42, 4, 43, 44]), (6, [0, 0, 45, 45, 45, 45, 0, 46, 47, 48, 45, 45, 45, 45, 45]), (14, [0, 49, 50, 51, 50, 51, 0, 52, 53, 54, 51, 50, 51, 51, 0]), (14, [0, 55, 56, 51, 56, 51, 0, 57, 58, 59, 51, 56, 51, 51, 0]), (1, [6, 0, 0, 60, 36, 7, 38, 39, 40, 41, 0, 42, 61, 43, 44]), (6, [0, 0, 45, 45, 45, 45, 0, 46, 47, 48, 45, 45, 45, 45, 45]), (4, [62, 8, 63, 63, 0, 0, 0, 64, 65, 66, 63, 63, 63, 67, 68]), (6, [0, 0, 69, 70, 69, 70, 0, 71, 72, 73, 70, 69, 70, 70, 70]), (1, [74, 0, 0, 10, 36, 75, 38, 39, 40, 41, 0, 42, 13, 43, 44]), (11, [76, 11, 77, 0, 0, 78, 12, 79, 80, 81, 77, 0, 82, 83, 84]), (6, [0, 0, 85, 86, 86, 86, 0, 87, 88, 89, 86, 85, 86, 86, 86]), (4, [90, 91, 92, 93, 0, 0, 0, 94, 95, 96, 93, 92, 93, 97, 98]), (3, [99, 14, 100, 0, 0, 101, 20, 102, 103, 104, 105, 100, 0, 106, 107]), (4, [108, 15, 109, 109, 0, 0, 0, 110, 111, 112, 109, 109, 16, 113, 114]), (6, [0, 0, 115, 70, 115, 70, 0, 116, 117, 118, 70, 115, 70, 70, 70]), (11, [119, 120, 120, 0, 0, 121, 93, 122, 123, 124, 125, 0, 17, 126, 127]), (6, [0, 0, 115, 128, 128, 128, 0, 116, 117, 118, 128, 115, 18, 128, 128]), (9, [129, 0, 0, 129, 129, 129, 129, 129, 129, 0, 129, 19, 130, 129, 129]), (2, [131, 132, 0, 0, 133, 134, 135, 136, 137, 138, 139, 0, 140, 141, 142]), (4, [108, 143, 109, 109, 0, 0, 0, 144, 145, 146, 109, 147, 143, 113, 114]), (1, [22, 0, 0, 148, 36, 23, 38, 39, 40, 41, 0, 42, 149, 43, 44]), (6, [0, 0, 45, 45, 45, 45, 0, 46, 47, 48, 45, 45, 45, 45, 45]), (4, [62, 24, 63, 63, 0, 0, 0, 64, 65, 66, 63, 63, 63, 67, 68]), (6, [0, 0, 69, 70, 69, 70, 0, 71, 72, 73, 70, 69, 70, 70, 70]), (1, [150, 0, 0, 151, 36, 152, 38, 39, 40, 41, 0, 42, 153, 43, 44]), (1, [154, 0, 0, 155, 36, 156, 38, 39, 40, 41, 0, 42, 157, 43, 44]), (1, [158, 0, 0, 159, 36, 160, 38, 39, 40, 41, 0, 42, 161, 43, 44]), (1, [74, 0, 0, 29, 36, 75, 38, 39, 40, 41, 0, 42, 30, 43, 44]), (2, [162, 163, 0, 0, 164, 165, 166, 167, 168, 169, 170, 0, 171, 172, 173]), (11, [174, 175, 176, 0, 0, 177, 178, 179, 180, 181, 176, 0, 175, 182, 183]), (1, [32, 0, 0, 184, 36, 185, 38, 39, 40, 41, 0, 42, 186, 43, 44])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 0, 45, 45, 45, 45, 0, 46, 47, 48, 45, 45, 45, 45, 45]), (1, [34, 0, 0, 187, 36, 188, 38, 39, 40, 41, 0, 42, 189, 43, 44]), (6, [0, 0, 45, 45, 45, 45, 0, 46, 47, 48, 45, 45, 45, 45, 45])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(2134, 5128), (82, 32685), (8290, 8077), (66, 32701), (130, 32637), (258, 32509), (514, 32253), (2130, 30637), (8258, 24509), (16450, 16317), (131, 31868), (259, 32508), (131, 32636), (131, 32380), (20522, 4053), (4235, 27700), (2134, 29736), (4363, 28340), (4235, 28468), (4235, 28212), (20514, 4061), (4227, 27708), (4355, 28348), (4227, 28476), (4227, 28220), (4106, 28661), (4098, 28669), (8290, 8093), (8290, 7196), (8290, 8092), (8290, 7964), (8290, 7708)]
private def lf_1 : List (Nat × Nat) := [(16482, 16285), (8290, 24477), (8355, 7260), (2070, 29800), (8483, 7900), (8355, 8028), (8355, 7772), (131, 7180), (8290, 7180), (90, 3973), (90, 3076), (90, 28581), (90, 3972), (90, 3844), (90, 3588), (90, 32677), (90, 28549), (90, 20357), (12459, 3156), (2054, 29816), (12587, 3796), (12459, 3924), (12459, 3668), (12394, 3989), (26, 4037), (12394, 3092), (2118, 5144), (154, 3909), (282, 3781), (538, 3525), (20586, 12181), (12394, 20373)]
private def lf_2 : List (Nat × Nat) := [(4178, 3981), (4178, 3084), (4178, 28589), (4178, 3980), (4178, 3852), (4178, 3596), (2134, 1032), (4178, 28557), (4178, 20365), (12386, 3997), (12386, 3100), (12386, 3996), (12386, 3868), (12386, 3612), (20578, 12189), (12386, 20381), (12451, 3164), (12579, 3804), (12451, 3932), (12451, 3676), (2183, 5144), (2054, 5144), (10342, 5144), (2182, 5144), (2310, 5144), (2566, 5144), (4114, 3076), (10310, 5144), (18502, 5144), (6150, 25720), (6150, 26617), (2134, 30633)]
private def lf_3 : List (Nat × Nat) := [(135, 29816), (6, 32761), (86, 32681), (8294, 5144), (70, 32697), (134, 32633), (262, 32505), (518, 29816), (4114, 1028), (4102, 28665), (8262, 24505), (16454, 16313), (4114, 4045), (4242, 3917), (4370, 3789), (4626, 3533), (6162, 1997), (4170, 28597), (4162, 28605), (259, 7820), (4234, 28533), (8290, 8076), (4226, 28541), (131, 7948), (4362, 28405), (8290, 7948), (4354, 28413), (131, 7692), (4618, 28149), (8290, 7692), (4610, 28157), (135, 7176)]
private def lf_4 : List (Nat × Nat) := [(6, 7176), (86, 7176), (8294, 7176), (70, 7176), (134, 7176), (262, 7176), (518, 7176), (90, 1028), (90, 30629), (8262, 7176), (16454, 7176), (4178, 3973), (6146, 26621), (4178, 3076), (4178, 28581), (6210, 26557), (4178, 3972), (4178, 3844), (4178, 3588), (4178, 28549), (4178, 20357), (12362, 20405), (16482, 16269), (12354, 20413), (20554, 12213), (8290, 24461), (20546, 12221)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 35 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 35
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 1 (extend g_0 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 5 (extend g_0 12 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 10 (extend g_s1 1 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 1 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 14 (extend g_s2 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 20 (extend g_s2 3 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4178) (b := 3981) sub' (by decide)
  · exact sound deg 6 14 _ sub' cert_3
  · exact good_sound (a := 4178) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4178) (b := 28589) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_4
  · exact good_sound (a := 4178) (b := 3980) sub' (by decide)
  · exact good_sound (a := 4178) (b := 3852) sub' (by decide)
  · exact good_sound (a := 4178) (b := 3596) sub' (by decide)
  · exact good_sound (a := 2134) (b := 1032) sub' (by decide)
  · exact good_sound (a := 4178) (b := 3084) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4178) (b := 28557) sub' (by decide)
  · exact good_sound (a := 4178) (b := 20365) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 7180) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 10 _ sub' cert_2
  · exact good_sound (a := 82) (b := 32685) sub' (by decide)
  · exact good_sound (a := 8290) (b := 7180) sub' (by decide)
  · exact good_sound (a := 66) (b := 32701) sub' (by decide)
  · exact good_sound (a := 130) (b := 32637) sub' (by decide)
  · exact good_sound (a := 258) (b := 32509) sub' (by decide)
  · exact good_sound (a := 514) (b := 32253) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2130) (b := 30637) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 8258) (b := 24509) sub' (by decide)
  · exact good_sound (a := 16450) (b := 16317) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 21 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 25 (extend g_0 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 26 (extend g_0 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 27 (extend g_0 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 28 (extend g_0 12 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 31 (extend g_0 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 33 (extend g_0 12 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 1 _ sub' cert_0
  · exact sound deg 4 5 _ sub' cert_1
  · exact node_1 deg sub'
  · exact good_sound (a := 2134) (b := 5128) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 21 _ sub' cert_5
  · exact sound deg 2 25 _ sub' cert_6
  · exact sound deg 2 26 _ sub' cert_7
  · exact sound deg 2 27 _ sub' cert_8
  · exact good_sound (a := 2134) (b := 5128) sub' (by decide)
  · exact sound deg 3 28 _ sub' cert_9
  · exact absurd rfl hne
  · exact sound deg 3 31 _ sub' cert_10
  · exact sound deg 3 33 _ sub' cert_11

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30295

theorem PEqualNP.Outside.L_lib_30295 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [13, 14], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30295.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

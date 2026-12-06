import Mathlib

namespace PEqualNP.Outside.L_lib_29135

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(9, [105, 0, 0, 105, 2, 105, 129, 105, 105, 0, 106, 107, 105, 1, 105]), (4, [130, 131, 131, 132, 0, 0, 83, 133, 134, 135, 131, 136, 137, 0, 138]), (11, [120, 121, 121, 0, 0, 122, 123, 124, 125, 126, 121, 0, 127, 77, 128]), (5, [109, 110, 111, 112, 113, 0, 0, 114, 115, 116, 117, 118, 112, 119, 0]), (9, [105, 0, 0, 105, 76, 105, 79, 105, 105, 0, 106, 107, 105, 108, 105]), (14, [0, 95, 96, 97, 98, 97, 0, 99, 100, 101, 102, 103, 97, 104, 0]), (5, [84, 85, 86, 87, 88, 0, 0, 89, 90, 91, 92, 93, 87, 94, 0]), (9, [68, 0, 0, 68, 9, 68, 8, 68, 68, 0, 81, 82, 68, 83, 68]), (11, [69, 70, 70, 0, 0, 71, 72, 73, 74, 75, 70, 0, 79, 80, 78]), (11, [69, 70, 70, 0, 0, 71, 72, 73, 74, 75, 70, 0, 76, 77, 78]), (14, [0, 58, 59, 60, 61, 60, 0, 62, 63, 64, 65, 66, 60, 67, 0]), (6, [0, 0, 46, 53, 47, 53, 0, 48, 49, 50, 54, 55, 53, 56, 57]), (6, [0, 0, 46, 47, 47, 29, 0, 48, 49, 50, 51, 52, 29, 47, 36]), (13, [26, 14, 37, 38, 38, 0, 0, 39, 40, 41, 42, 43, 44, 0, 45]), (6, [0, 0, 27, 28, 28, 29, 0, 30, 31, 32, 33, 34, 35, 28, 36]), (6, [0, 0, 16, 17, 17, 17, 0, 18, 19, 20, 21, 22, 23, 24, 25])]]

def leaves : List (List (Nat × Nat)) := [
  [(131, 1148), (131, 120), (259, 1276), (131, 1404), (131, 1660), (131, 1144), (131, 2168), (131, 4216), (131, 8312), (131, 16504), (98, 9373), (16547, 9308), (16547, 8280), (9238, 4200), (16675, 9436), (16547, 9564), (16547, 9820), (16547, 9304), (16547, 10328), (16547, 12376), (9238, 20584), (98, 9244), (98, 8216), (98, 9372), (98, 9500), (98, 9756), (98, 9240), (98, 10264), (98, 12312), (98, 25757), (20643, 9308), (20643, 8280)],
  [(20771, 9436), (20643, 9564), (20643, 9820), (20643, 9304), (20643, 10328), (1046, 4200), (2070, 5224), (1046, 6248), (1046, 12392), (1046, 20584), (20514, 1373), (4227, 17468), (1110, 20520), (4227, 16440), (4355, 17596), (4227, 17724), (4227, 17980), (2134, 21544), (1110, 22568), (1110, 28712), (1110, 21417), (3207, 12312), (3078, 12312), (3174, 12312), (3142, 12312), (3206, 12312), (3334, 12312), (3590, 12312), (7174, 17337), (11334, 17337), (19591, 12312), (7174, 889)],
  [(15366, 889), (2134, 22441), (1110, 23465), (1110, 29609), (20546, 1341), (4130, 1245), (20611, 1084), (1110, 4136), (20611, 56), (20739, 1212), (20611, 1340), (20611, 1596), (2134, 5160), (1110, 6184), (1110, 12328), (20514, 10589), (4227, 18492), (9302, 20520), (7303, 16440), (4355, 18620), (4227, 18748), (4227, 19004), (10326, 21544), (9302, 22568), (7303, 24632), (9302, 21417), (10326, 22441), (9302, 23465), (7174, 25529), (20546, 2365), (4130, 10461), (20611, 2108)],
  [(9302, 4136), (23687, 56), (20739, 2236), (20611, 2364), (20611, 2620), (10326, 5160), (9302, 6184), (23687, 8248), (3207, 24664), (3078, 9177), (3110, 9177), (3142, 25497), (3206, 9049), (3334, 8921), (3590, 24664), (7174, 9177), (19462, 9177), (25622, 5097), (1175, 20584), (1046, 13289), (16515, 24), (16643, 1180), (16515, 1308), (16515, 1564), (16515, 2072), (16515, 4120), (17430, 13289)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 2 15 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 13 (extend g_0 1 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 12 (extend g_s1 13 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 11 (extend g_s2 4 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 6

private def g_s4 : Graph := extend g_s3 3 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 10 (extend g_s4 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 7 (extend g_s4 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 6 (extend g_s4 12 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 10 _ sub' cert_4
  · exact good_sound (a := 4098) (b := 17597) sub' (by decide)
  · exact sound deg 3 7 _ sub' cert_5
  · exact good_sound (a := 1142) (b := 4104) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4162) (b := 17597) sub' (by decide)
  · exact good_sound (a := 4226) (b := 17725) sub' (by decide)
  · exact good_sound (a := 4354) (b := 17597) sub' (by decide)
  · exact good_sound (a := 4610) (b := 17597) sub' (by decide)
  · exact good_sound (a := 2166) (b := 5128) sub' (by decide)
  · exact good_sound (a := 1142) (b := 6152) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1142) (b := 12296) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_6

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4210) (b := 2189) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 4210) (b := 2060) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4178) (b := 18605) sub' (by decide)
  · exact good_sound (a := 12306) (b := 2381) sub' (by decide)
  · exact good_sound (a := 4210) (b := 2188) sub' (by decide)
  · exact good_sound (a := 4210) (b := 2316) sub' (by decide)
  · exact good_sound (a := 4210) (b := 2572) sub' (by decide)
  · exact good_sound (a := 2166) (b := 1032) sub' (by decide)
  · exact good_sound (a := 1142) (b := 2056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4178) (b := 26797) sub' (by decide)
  · exact good_sound (a := 4210) (b := 18573) sub' (by decide)

private def g_s5 : Graph := extend g_s2 4 12

private def g_s6 : Graph := extend g_s5 3 1

private def g_s7 : Graph := extend g_s6 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 5 (extend g_s7 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 4 (extend g_s7 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 3 (extend g_s7 12 14) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 5 _ sub' cert_7
  · exact good_sound (a := 4098) (b := 18621) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_8
  · exact good_sound (a := 1142) (b := 4104) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4162) (b := 18621) sub' (by decide)
  · exact good_sound (a := 4226) (b := 18749) sub' (by decide)
  · exact good_sound (a := 4354) (b := 18621) sub' (by decide)
  · exact good_sound (a := 4610) (b := 18621) sub' (by decide)
  · exact good_sound (a := 2166) (b := 5128) sub' (by decide)
  · exact good_sound (a := 1142) (b := 6152) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1142) (b := 12296) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_9

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3207) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3078) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3078) (b := 4120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3174) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3142) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3206) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3334) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3590) (b := 4120) sub' (by decide)
  · exact good_sound (a := 3078) (b := 4120) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact good_sound (a := 11366) (b := 4120) sub' (by decide)
  · exact good_sound (a := 19591) (b := 4120) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4114) (b := 2189) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 4114) (b := 2060) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4114) (b := 18605) sub' (by decide)
  · exact good_sound (a := 4114) (b := 2381) sub' (by decide)
  · exact good_sound (a := 4114) (b := 2188) sub' (by decide)
  · exact good_sound (a := 4114) (b := 2316) sub' (by decide)
  · exact good_sound (a := 4114) (b := 2572) sub' (by decide)
  · exact good_sound (a := 2166) (b := 1032) sub' (by decide)
  · exact good_sound (a := 1142) (b := 2056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4114) (b := 26797) sub' (by decide)
  · exact good_sound (a := 4114) (b := 18573) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4194) (b := 1309) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_3
  · exact good_sound (a := 4194) (b := 1052) sub' (by decide)
  · exact good_sound (a := 4194) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 4194) (b := 1180) sub' (by decide)
  · exact good_sound (a := 4194) (b := 1308) sub' (by decide)
  · exact good_sound (a := 4194) (b := 1564) sub' (by decide)
  · exact good_sound (a := 4194) (b := 1048) sub' (by decide)
  · exact good_sound (a := 4194) (b := 2072) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 4194) (b := 17565) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4194) (b := 9373) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_2
  · exact good_sound (a := 4194) (b := 9244) sub' (by decide)
  · exact good_sound (a := 4194) (b := 8216) sub' (by decide)
  · exact good_sound (a := 4194) (b := 8216) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4194) (b := 9372) sub' (by decide)
  · exact good_sound (a := 4194) (b := 9500) sub' (by decide)
  · exact good_sound (a := 4194) (b := 9756) sub' (by decide)
  · exact good_sound (a := 4194) (b := 9240) sub' (by decide)
  · exact good_sound (a := 4194) (b := 10264) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 4194) (b := 25757) sub' (by decide)

private def g_s8 : Graph := extend g_0 1 14

private def g_s9 : Graph := extend g_s8 5 1

private def g_s10 : Graph := extend g_s9 6 14

private def g_s11 : Graph := extend g_s10 12 1

private def g_s12 : Graph := extend g_s11 13 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 0 (extend g_s12 14 2) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16386) (b := 9437) sub' (by decide)
  · exact sound deg 3 0 _ sub' cert_10
  · exact good_sound (a := 9302) (b := 20520) sub' (by decide)
  · exact good_sound (a := 24594) (b := 6509) sub' (by decide)
  · exact good_sound (a := 16418) (b := 9565) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16514) (b := 9565) sub' (by decide)
  · exact good_sound (a := 16642) (b := 9821) sub' (by decide)
  · exact good_sound (a := 16898) (b := 9565) sub' (by decide)
  · exact good_sound (a := 10326) (b := 21544) sub' (by decide)
  · exact good_sound (a := 9302) (b := 22568) sub' (by decide)
  · exact good_sound (a := 20482) (b := 9565) sub' (by decide)
  · exact good_sound (a := 24578) (b := 6509) sub' (by decide)
  · exact absurd rfl hne

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16450) (b := 9501) sub' (by decide)
  · exact good_sound (a := 9238) (b := 20584) sub' (by decide)
  · exact good_sound (a := 16515) (b := 9244) sub' (by decide)
  · exact good_sound (a := 16515) (b := 8216) sub' (by decide)
  · exact good_sound (a := 16515) (b := 8216) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16643) (b := 9372) sub' (by decide)
  · exact good_sound (a := 16515) (b := 9500) sub' (by decide)
  · exact good_sound (a := 16515) (b := 9756) sub' (by decide)
  · exact good_sound (a := 16515) (b := 9240) sub' (by decide)
  · exact good_sound (a := 16515) (b := 10264) sub' (by decide)
  · exact good_sound (a := 16515) (b := 12312) sub' (by decide)
  · exact absurd rfl hne
  · exact node_12 deg sub'

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16450) (b := 6413) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 16515) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1078) (b := 4104) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1078) (b := 20552) sub' (by decide)
  · exact good_sound (a := 16643) (b := 6284) sub' (by decide)
  · exact good_sound (a := 16515) (b := 6412) sub' (by decide)
  · exact good_sound (a := 16515) (b := 6668) sub' (by decide)
  · exact good_sound (a := 2102) (b := 5128) sub' (by decide)
  · exact good_sound (a := 1078) (b := 6152) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1078) (b := 28744) sub' (by decide)
  · exact good_sound (a := 1078) (b := 20552) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16515) (b := 9308) sub' (by decide)
  · exact good_sound (a := 16515) (b := 8280) sub' (by decide)
  · exact good_sound (a := 16515) (b := 8280) sub' (by decide)
  · exact good_sound (a := 16515) (b := 120) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16643) (b := 9436) sub' (by decide)
  · exact good_sound (a := 16515) (b := 9564) sub' (by decide)
  · exact good_sound (a := 16515) (b := 9820) sub' (by decide)
  · exact good_sound (a := 16515) (b := 9304) sub' (by decide)
  · exact good_sound (a := 16515) (b := 10328) sub' (by decide)
  · exact good_sound (a := 16515) (b := 12376) sub' (by decide)
  · exact good_sound (a := 16515) (b := 8280) sub' (by decide)
  · exact node_10 deg sub'

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16450) (b := 6445) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 16515) (b := 6188) sub' (by decide)
  · exact good_sound (a := 9302) (b := 4136) sub' (by decide)
  · exact good_sound (a := 16515) (b := 56) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 16643) (b := 6316) sub' (by decide)
  · exact good_sound (a := 16515) (b := 6444) sub' (by decide)
  · exact good_sound (a := 16515) (b := 6700) sub' (by decide)
  · exact good_sound (a := 10326) (b := 5160) sub' (by decide)
  · exact good_sound (a := 9302) (b := 6184) sub' (by decide)
  · exact good_sound (a := 9302) (b := 4136) sub' (by decide)
  · exact good_sound (a := 16515) (b := 8248) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 15 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8274) (b := 22701) sub' (by decide)
  · exact sound deg 3 13 _ sub' cert_1
  · exact good_sound (a := 66) (b := 22701) sub' (by decide)
  · exact good_sound (a := 130) (b := 22829) sub' (by decide)
  · exact good_sound (a := 258) (b := 22701) sub' (by decide)
  · exact good_sound (a := 514) (b := 22701) sub' (by decide)
  · exact good_sound (a := 9298) (b := 22701) sub' (by decide)
  · exact good_sound (a := 10322) (b := 21677) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 8258) (b := 22701) sub' (by decide)
  · exact node_8 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29135

theorem PEqualNP.Outside.L_lib_29135 :
  let N : List (List ℕ) := [[7, 8, 9], [2, 3], [10, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4, 11], [3, 4], [4, 5], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29135.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

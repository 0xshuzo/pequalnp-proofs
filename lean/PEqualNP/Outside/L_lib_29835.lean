import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29835

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9], [0, 6], [3, 4], [4, 10], [5, 8], [1, 12], [0, 7], [0, 2], [5, 11], [2, 3], [4, 8], [1, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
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
  a.testBit 0 && b.testBit 8 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [0, 53, 0, 54, 1, 2, 53, 0, 53, 55, 56, 53, 24]), (2, [57, 58, 0, 0, 0, 59, 58, 58, 58, 60, 61, 58, 62]), (2, [63, 58, 0, 0, 0, 3, 58, 58, 58, 64, 61, 58, 65]), (6, [0, 66, 4, 67, 68, 10, 0, 0, 66, 69, 70, 66, 16]), (4, [71, 5, 71, 72, 0, 0, 7, 73, 0, 74, 75, 8, 76]), (12, [0, 0, 77, 78, 6, 79, 80, 81, 79, 82, 83, 79, 0]), (10, [84, 85, 84, 84, 0, 86, 87, 88, 0, 89, 0, 90, 91]), (1, [0, 0, 92, 93, 94, 95, 0, 96, 95, 97, 98, 95, 95]), (11, [99, 0, 99, 99, 99, 0, 9, 100, 101, 102, 103, 0, 104]), (1, [0, 0, 105, 106, 94, 107, 0, 108, 109, 110, 111, 109, 107]), (4, [71, 11, 71, 72, 0, 0, 13, 112, 0, 74, 75, 14, 76]), (12, [0, 0, 77, 78, 12, 79, 80, 81, 79, 82, 83, 79, 0]), (10, [84, 85, 84, 84, 0, 86, 87, 113, 0, 89, 0, 90, 91]), (1, [0, 0, 92, 93, 94, 95, 0, 96, 95, 97, 98, 95, 95]), (11, [99, 0, 99, 99, 99, 0, 15, 114, 101, 102, 103, 0, 104]), (1, [0, 0, 105, 106, 94, 107, 0, 108, 109, 110, 111, 109, 107]), (4, [71, 17, 71, 72, 0, 0, 18, 112, 0, 74, 75, 19, 76]), (5, [115, 0, 115, 116, 116, 0, 117, 118, 119, 120, 121, 119, 0]), (1, [0, 0, 92, 93, 94, 95, 0, 96, 95, 97, 98, 95, 95]), (5, [115, 0, 115, 116, 116, 0, 122, 123, 124, 120, 125, 20, 0]), (10, [126, 127, 126, 126, 0, 86, 128, 129, 0, 130, 0, 21, 91]), (8, [22, 131, 132, 133, 134, 0, 131, 135, 0, 136, 137, 0, 131]), (11, [99, 0, 99, 99, 99, 0, 23, 114, 101, 102, 103, 0, 104]), (1, [0, 0, 105, 106, 138, 107, 0, 108, 109, 110, 111, 109, 107]), (2, [63, 58, 0, 0, 0, 25, 58, 58, 58, 64, 61, 58, 50]), (6, [0, 66, 26, 67, 68, 34, 0, 0, 66, 69, 70, 66, 42]), (4, [71, 27, 71, 72, 0, 0, 28, 73, 0, 74, 75, 29, 139]), (5, [140, 0, 140, 141, 141, 0, 142, 143, 119, 144, 121, 119, 0]), (1, [0, 0, 92, 93, 94, 95, 0, 96, 95, 97, 98, 95, 95]), (5, [140, 0, 140, 141, 141, 0, 145, 146, 124, 144, 147, 30, 0]), (10, [126, 127, 126, 126, 0, 86, 128, 148, 0, 130, 0, 31, 149]), (8, [32, 150, 132, 133, 134, 0, 150, 150, 0, 136, 137, 0, 150])]
private def br_1 : List (Nat × List Nat) := [(11, [99, 0, 99, 99, 99, 0, 33, 100, 101, 102, 103, 0, 151]), (1, [0, 0, 105, 106, 138, 107, 0, 108, 109, 110, 111, 109, 107]), (4, [71, 35, 71, 72, 0, 0, 36, 112, 0, 74, 75, 37, 152]), (5, [140, 0, 140, 141, 141, 0, 153, 143, 119, 144, 121, 119, 0]), (1, [0, 0, 92, 93, 94, 95, 0, 96, 95, 97, 98, 95, 95]), (5, [140, 0, 140, 141, 141, 0, 154, 146, 124, 144, 147, 38, 0]), (10, [126, 127, 126, 126, 0, 86, 128, 129, 0, 130, 0, 39, 155]), (8, [40, 150, 132, 133, 134, 0, 150, 150, 0, 136, 137, 0, 150]), (11, [99, 0, 99, 99, 99, 0, 41, 114, 101, 102, 103, 0, 156]), (1, [0, 0, 105, 106, 138, 107, 0, 108, 109, 110, 111, 109, 107]), (4, [71, 43, 71, 72, 0, 0, 44, 112, 0, 74, 75, 45, 139]), (5, [140, 0, 140, 141, 141, 0, 142, 123, 119, 144, 121, 119, 0]), (1, [0, 0, 92, 93, 94, 95, 0, 96, 95, 97, 98, 95, 95]), (5, [140, 0, 140, 141, 141, 0, 145, 123, 124, 144, 147, 46, 0]), (10, [126, 127, 126, 126, 0, 86, 128, 129, 0, 130, 0, 47, 149]), (8, [48, 150, 132, 133, 134, 0, 150, 150, 0, 136, 137, 0, 150]), (11, [99, 0, 99, 99, 99, 0, 49, 114, 101, 102, 103, 0, 151]), (1, [0, 0, 105, 106, 138, 107, 0, 108, 109, 110, 111, 109, 107]), (5, [141, 0, 141, 157, 158, 0, 51, 52, 159, 160, 161, 159, 0]), (1, [0, 0, 162, 163, 164, 165, 0, 166, 165, 167, 168, 165, 169]), (6, [0, 170, 171, 172, 173, 170, 0, 0, 170, 174, 175, 170, 123])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(4157, 2498), (4149, 3530), (4149, 4042), (4157, 3522), (5, 6642), (4665, 2502), (4133, 2514), (517, 6642), (4665, 3526), (4101, 2546), (5, 6626), (517, 6626), (4101, 2530), (4157, 2370), (4149, 3402), (4133, 2386), (4149, 3914), (4157, 3394), (21, 6626), (29, 6626), (665, 6502), (541, 6626), (1053, 6626), (4125, 2530), (539, 6436), (23, 7464), (31, 6432), (31, 6624), (31, 6560), (23, 7976), (31, 7456), (1037, 6642)]
private def lf_1 : List (Nat × Nat) := [(1039, 6448), (5673, 2518), (1101, 6448), (1165, 6448), (1549, 6642), (3087, 4400), (5133, 2530), (601, 6438), (85, 7466), (4133, 2322), (93, 6434), (93, 6562), (85, 7978), (93, 7458), (2077, 4578), (2713, 4454), (63, 2304), (2589, 4578), (63, 3328), (6173, 482), (2649, 4390), (4149, 3338), (2141, 4386), (2141, 4514), (4157, 2306), (4149, 3850), (4157, 3330), (157, 6498), (1165, 6514), (2205, 4450), (37, 6466), (61, 6466)]
private def lf_2 : List (Nat × Nat) := [(31, 2528), (31, 2464), (31, 2336), (573, 6466), (31, 3360), (2079, 480), (189, 6466), (2079, 288), (1085, 6466), (1037, 6626), (1039, 2336), (1101, 2336), (1165, 6498), (1549, 6626), (2109, 4418), (3595, 276), (55, 1288), (3087, 272), (3595, 404), (55, 1800), (63, 1280), (3149, 4402), (4633, 2534), (37, 6594), (61, 6594), (539, 2532), (539, 2468), (573, 6594), (2587, 484), (2587, 420), (1085, 6594), (1165, 2336)]
private def lf_3 : List (Nat × Nat) := [(5133, 2336), (2109, 4546), (6681, 486), (4125, 2402), (31, 2400), (2079, 352), (5133, 2402), (6173, 354), (4101, 3384), (4101, 2352), (4101, 2336), (4101, 3896), (4101, 3376), (633, 6406), (4101, 3386), (4101, 2354), (4101, 2338), (125, 6530), (4101, 3898), (4101, 3378), (125, 6402), (4101, 2402), (697, 6470), (4101, 3450), (4101, 2418), (4101, 3962), (4101, 3442)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 53 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 53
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 7 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 7 5

private def g_s2 : Graph := extend g_s1 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 4 (extend g_s2 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 10 (extend g_s2 6 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 6 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 17 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 18 (extend g_s3 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 19 (extend g_s3 4 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21) (b := 6626) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_3
  · exact good_sound (a := 21) (b := 6626) sub' (by decide)
  · exact good_sound (a := 29) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 18 _ sub' cert_4
  · exact good_sound (a := 157) (b := 6498) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 541) (b := 6626) sub' (by decide)
  · exact good_sound (a := 1053) (b := 6626) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_5
  · exact good_sound (a := 4125) (b := 2530) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4157) (b := 2370) sub' (by decide)
  · exact sound deg 4 4 _ sub' cert_1
  · exact good_sound (a := 4149) (b := 3402) sub' (by decide)
  · exact good_sound (a := 4133) (b := 2386) sub' (by decide)
  · exact sound deg 4 10 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4157) (b := 2370) sub' (by decide)
  · exact good_sound (a := 4149) (b := 3914) sub' (by decide)
  · exact good_sound (a := 4157) (b := 3394) sub' (by decide)
  · exact good_sound (a := 4157) (b := 2370) sub' (by decide)
  · exact node_3 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 6626) sub' (by decide)
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact good_sound (a := 517) (b := 6626) sub' (by decide)
  · exact good_sound (a := 4665) (b := 3526) sub' (by decide)
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact good_sound (a := 4101) (b := 2530) sub' (by decide)

private def g_s4 : Graph := extend g_0 7 12

private def g_s5 : Graph := extend g_s4 2 5

private def g_s6 : Graph := extend g_s5 6 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 27 (extend g_s6 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 28 (extend g_s6 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 29 (extend g_s6 4 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21) (b := 6626) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_6
  · exact good_sound (a := 21) (b := 6626) sub' (by decide)
  · exact good_sound (a := 29) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 28 _ sub' cert_7
  · exact good_sound (a := 665) (b := 6502) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 541) (b := 6626) sub' (by decide)
  · exact good_sound (a := 1053) (b := 6626) sub' (by decide)
  · exact sound deg 6 29 _ sub' cert_8
  · exact good_sound (a := 4633) (b := 2534) sub' (by decide)

private def g_s7 : Graph := extend g_s5 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 35 (extend g_s7 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 36 (extend g_s7 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 37 (extend g_s7 4 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21) (b := 6626) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_9
  · exact good_sound (a := 21) (b := 6626) sub' (by decide)
  · exact good_sound (a := 29) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 36 _ sub' cert_10
  · exact good_sound (a := 157) (b := 6498) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 541) (b := 6626) sub' (by decide)
  · exact good_sound (a := 1053) (b := 6626) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_11
  · exact good_sound (a := 4125) (b := 2402) sub' (by decide)

private def g_s8 : Graph := extend g_s5 6 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 43 (extend g_s8 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 44 (extend g_s8 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 45 (extend g_s8 4 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21) (b := 6626) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_12
  · exact good_sound (a := 21) (b := 6626) sub' (by decide)
  · exact good_sound (a := 29) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 44 _ sub' cert_13
  · exact good_sound (a := 157) (b := 6498) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 541) (b := 6626) sub' (by decide)
  · exact good_sound (a := 1053) (b := 6626) sub' (by decide)
  · exact sound deg 6 45 _ sub' cert_14
  · exact good_sound (a := 4633) (b := 2534) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4157) (b := 2370) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 4149) (b := 3402) sub' (by decide)
  · exact good_sound (a := 4133) (b := 2386) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4157) (b := 2370) sub' (by decide)
  · exact good_sound (a := 4149) (b := 3914) sub' (by decide)
  · exact good_sound (a := 4157) (b := 3394) sub' (by decide)
  · exact good_sound (a := 4157) (b := 2370) sub' (by decide)
  · exact node_8 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 50 (extend g_s4 2 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 6626) sub' (by decide)
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact good_sound (a := 517) (b := 6626) sub' (by decide)
  · exact good_sound (a := 4665) (b := 3526) sub' (by decide)
  · exact good_sound (a := 4665) (b := 2502) sub' (by decide)
  · exact sound deg 3 50 _ sub' cert_15

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4157) (b := 2498) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4149) (b := 3530) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 4157) (b := 2498) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4157) (b := 2498) sub' (by decide)
  · exact good_sound (a := 4149) (b := 4042) sub' (by decide)
  · exact good_sound (a := 4157) (b := 3522) sub' (by decide)
  · exact good_sound (a := 4157) (b := 2498) sub' (by decide)
  · exact node_4 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29835

theorem PEqualNP.Outside.L_lib_29835 : let N : List (List ℕ) := [[2, 9], [0, 6], [3, 4], [4, 10], [5, 8], [1, 12], [0, 7], [0, 2], [5, 11], [2, 3], [4, 8], [1, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29835.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

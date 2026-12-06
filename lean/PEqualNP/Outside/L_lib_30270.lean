import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30270

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [5, 14], [6, 15], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 14 ∧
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
  a.testBit 2 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 50, 0, 0, 51, 13, 50, 14, 20, 52, 0, 53, 49, 54, 50, 50]), (12, [2, 55, 56, 56, 0, 0, 55, 57, 58, 59, 55, 60, 0, 61, 55, 55]), (3, [3, 62, 63, 0, 0, 8, 62, 64, 65, 66, 62, 67, 0, 68, 62, 62]), (5, [0, 4, 69, 69, 70, 0, 0, 71, 72, 73, 7, 74, 75, 76, 77, 77]), (9, [78, 0, 0, 79, 80, 5, 78, 78, 78, 0, 81, 82, 83, 84, 78, 78]), (13, [85, 86, 87, 87, 87, 0, 88, 89, 90, 91, 92, 93, 94, 0, 0, 6]), (15, [95, 96, 97, 97, 98, 0, 0, 99, 100, 101, 102, 103, 104, 105, 106, 0]), (1, [107, 0, 0, 108, 109, 110, 110, 107, 107, 111, 0, 112, 113, 114, 110, 110]), (5, [0, 9, 115, 115, 69, 0, 0, 71, 72, 73, 12, 116, 117, 118, 119, 120]), (9, [78, 0, 0, 79, 121, 10, 78, 78, 78, 0, 81, 122, 83, 84, 78, 78]), (13, [85, 86, 87, 87, 87, 0, 88, 89, 90, 91, 92, 93, 94, 0, 0, 11]), (15, [95, 96, 97, 97, 97, 0, 0, 99, 100, 101, 102, 123, 124, 125, 126, 0]), (1, [107, 0, 0, 108, 127, 128, 107, 107, 107, 107, 0, 129, 130, 131, 107, 107]), (12, [132, 55, 56, 56, 0, 0, 55, 57, 58, 59, 55, 60, 0, 61, 55, 55]), (12, [15, 55, 56, 56, 0, 0, 55, 18, 58, 59, 55, 60, 0, 61, 55, 55]), (5, [0, 16, 69, 69, 69, 0, 0, 133, 72, 73, 17, 116, 117, 118, 119, 120]), (0, [0, 0, 134, 134, 134, 134, 135, 0, 136, 137, 138, 139, 140, 141, 135, 135]), (1, [107, 0, 0, 108, 142, 128, 107, 107, 107, 107, 0, 143, 130, 131, 107, 107]), (0, [0, 0, 134, 134, 134, 134, 144, 0, 136, 137, 19, 139, 145, 146, 144, 147]), (1, [148, 0, 0, 149, 150, 148, 151, 152, 153, 154, 0, 155, 156, 157, 151, 151]), (12, [21, 55, 56, 56, 0, 0, 55, 25, 27, 158, 55, 60, 0, 61, 55, 55]), (5, [0, 22, 69, 69, 69, 0, 0, 133, 159, 160, 24, 116, 117, 118, 119, 120]), (7, [161, 0, 162, 162, 162, 162, 161, 0, 0, 23, 163, 164, 165, 166, 161, 161]), (8, [167, 168, 0, 169, 170, 171, 167, 167, 0, 0, 172, 173, 174, 175, 167, 167]), (1, [107, 0, 0, 108, 142, 128, 107, 107, 107, 107, 0, 143, 130, 131, 107, 107]), (0, [0, 0, 176, 176, 176, 176, 144, 0, 177, 178, 26, 179, 180, 181, 144, 182]), (1, [148, 0, 0, 149, 150, 148, 151, 152, 153, 154, 0, 155, 156, 157, 151, 151]), (7, [162, 0, 162, 162, 162, 162, 183, 0, 0, 28, 48, 164, 184, 185, 183, 186]), (1, [187, 0, 0, 29, 188, 187, 189, 187, 38, 190, 0, 191, 47, 192, 189, 189]), (8, [30, 168, 0, 193, 194, 33, 168, 35, 0, 0, 168, 195, 196, 197, 168, 168]), (5, [0, 167, 69, 69, 69, 0, 0, 198, 31, 199, 200, 116, 117, 118, 201, 120]), (13, [85, 202, 87, 87, 87, 0, 203, 204, 205, 206, 207, 93, 94, 0, 0, 32])]
private def br_1 : List (Nat × List Nat) := [(15, [208, 209, 210, 210, 210, 0, 0, 208, 208, 211, 212, 213, 214, 215, 216, 0]), (13, [217, 202, 87, 87, 87, 0, 203, 204, 205, 206, 207, 93, 94, 0, 0, 34]), (15, [218, 219, 97, 97, 97, 0, 0, 220, 221, 222, 223, 123, 124, 224, 225, 0]), (0, [0, 0, 134, 134, 134, 134, 226, 0, 36, 227, 149, 139, 145, 146, 226, 147]), (13, [228, 202, 87, 87, 87, 0, 203, 229, 205, 206, 207, 93, 94, 0, 0, 37]), (15, [208, 209, 210, 210, 210, 0, 0, 230, 230, 211, 231, 213, 232, 224, 225, 0]), (8, [39, 168, 0, 193, 194, 42, 168, 44, 0, 0, 168, 195, 196, 197, 168, 168]), (5, [0, 167, 69, 69, 69, 0, 0, 198, 40, 199, 107, 116, 117, 118, 201, 120]), (13, [85, 202, 87, 87, 87, 0, 203, 204, 205, 206, 233, 93, 94, 0, 0, 41]), (15, [208, 209, 210, 210, 210, 0, 0, 208, 208, 211, 212, 213, 214, 215, 216, 0]), (13, [217, 202, 87, 87, 87, 0, 203, 204, 205, 206, 233, 93, 94, 0, 0, 43]), (15, [218, 219, 97, 97, 97, 0, 0, 220, 221, 222, 234, 123, 124, 224, 225, 0]), (0, [0, 0, 134, 134, 134, 134, 226, 0, 45, 227, 152, 139, 145, 146, 226, 147]), (13, [228, 202, 87, 87, 87, 0, 203, 229, 205, 206, 233, 93, 94, 0, 0, 46]), (15, [208, 209, 210, 210, 210, 0, 0, 230, 230, 211, 231, 213, 232, 224, 225, 0]), (3, [113, 62, 235, 0, 0, 236, 62, 237, 238, 239, 240, 241, 0, 68, 62, 242]), (1, [243, 0, 0, 244, 245, 243, 189, 243, 246, 190, 0, 247, 248, 192, 189, 189]), (3, [249, 62, 235, 0, 0, 250, 62, 251, 252, 253, 62, 241, 0, 68, 62, 254])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(445, 50242), (4525, 58450), (445, 50754), (4525, 60498), (445, 58434), (2485, 54346), (4108, 51171), (4492, 50275), (4364, 50403), (4620, 50403), (6156, 51171), (2485, 62538), (2485, 50250), (12, 51171), (396, 50275), (268, 50403), (524, 50403), (2060, 51171), (2485, 58442), (60, 51139), (15, 57392), (444, 50243), (316, 50371), (572, 50371), (15, 59440), (15, 61488), (15, 57376), (15, 49184), (62, 50113), (2102, 54217), (4142, 58321), (62, 51137)]
private def lf_1 : List (Nat × Nat) := [(4142, 60369), (62, 54209), (62, 58305), (10645, 54378), (8222, 50145), (8220, 51171), (8286, 50081), (8604, 50275), (8476, 50403), (8732, 50403), (9244, 50145), (10268, 51171), (12316, 51171), (43413, 21610), (40990, 17377), (40988, 18403), (15, 57360), (41372, 17475), (41244, 17603), (41500, 17603), (42012, 17377), (15, 59408), (15, 61456), (15, 57344), (15, 49152), (1084, 50115), (3124, 54219), (397, 57458), (397, 49250), (397, 49762), (397, 59506), (397, 61554)]
private def lf_2 : List (Nat × Nat) := [(397, 57442), (44, 51139), (2108, 51139), (4156, 51139), (8252, 51139), (4111, 49184), (32828, 18371), (46, 58321), (46, 60369), (43036, 18403), (45084, 18403), (62, 57344), (62, 49152), (1068, 58323), (4493, 49250), (1068, 60371), (1084, 54211), (1084, 58307), (4493, 50274), (2484, 54347), (61, 51138), (62, 49217), (317, 50370), (573, 50370), (2102, 54345), (2109, 51138), (62, 53313), (62, 57409), (4493, 57458), (4493, 59506), (4238, 49249), (4157, 51138)]
private def lf_3 : List (Nat × Nat) := [(8253, 51138), (32829, 18370), (4492, 49251), (3125, 54218), (5165, 57426), (1085, 49218), (1085, 50114), (1085, 49986), (1085, 49730), (5165, 59474), (1085, 54210), (1085, 57410), (2485, 54858), (2356, 54475), (2612, 54475), (62, 49345), (189, 51010), (2102, 54473), (2237, 51010), (62, 53441), (62, 57537), (62, 49601), (701, 50498), (2102, 53705), (4749, 58738), (4749, 50530), (62, 50625), (4749, 60786), (62, 53697), (62, 57793), (61, 51010), (2357, 54474)]
private def lf_4 : List (Nat × Nat) := [(2613, 54474), (2109, 51010), (4157, 51010), (8253, 51010), (32829, 18242), (4364, 49377), (4285, 51010), (8381, 51010), (32957, 18242), (4364, 49891), (4364, 58099), (445, 49218), (445, 49730), (4364, 60147), (445, 57410), (2741, 54602), (4781, 58706), (4781, 60754), (701, 54594), (701, 58690), (700, 50499), (572, 50627), (1084, 49601), (4364, 49184), (8222, 49633), (8286, 49569), (8860, 50531), (10516, 55019), (8732, 50659), (9244, 49633), (126, 49537), (40990, 16833)]
private def lf_5 : List (Nat × Nat) := [(40988, 18371), (41500, 17859), (126, 50561), (43036, 18371), (126, 53633), (316, 57344), (316, 49152), (8861, 50530), (41629, 17762), (40990, 16865), (41628, 17763), (43284, 22251), (41500, 17891), (42012, 16865), (63, 57344), (63, 49152), (4364, 49249), (573, 50626), (10517, 54378), (10644, 54379), (63, 49536), (63, 50560), (63, 53632), (9244, 50147), (42012, 17379), (12, 63475), (429, 61522), (396, 61555), (268, 62195), (524, 61683), (1036, 62451), (2060, 63475)]
private def lf_6 : List (Nat × Nat) := [(33197, 28754), (4364, 49379), (3253, 54090), (4364, 57587), (1213, 49986), (4364, 59635), (1213, 54082), (397, 62578), (429, 62546), (396, 62579), (268, 62707), (524, 62707), (33197, 29778)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 50 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 50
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

private def g_s1 : Graph := extend g_0 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 12 0) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)
  · exact good_sound (a := 4108) (b := 51171) sub' (by decide)
  · exact good_sound (a := 4108) (b := 51171) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)
  · exact good_sound (a := 4492) (b := 50275) sub' (by decide)
  · exact good_sound (a := 4364) (b := 50403) sub' (by decide)
  · exact good_sound (a := 4620) (b := 50403) sub' (by decide)
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)
  · exact good_sound (a := 6156) (b := 51171) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2485) (b := 62538) sub' (by decide)
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 13 (extend g_0 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 14 (extend g_0 10 7) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 21 (extend g_s2 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 25 (extend g_s2 12 7) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 12 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 28 (extend g_s3 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 48 (extend g_s3 7 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 189) (b := 51010) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 189) (b := 51010) sub' (by decide)
  · exact good_sound (a := 189) (b := 51010) sub' (by decide)
  · exact good_sound (a := 189) (b := 51010) sub' (by decide)
  · exact good_sound (a := 189) (b := 51010) sub' (by decide)
  · exact good_sound (a := 4364) (b := 49377) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 28 _ sub' cert_5
  · exact sound deg 2 48 _ sub' cert_6
  · exact good_sound (a := 2237) (b := 51010) sub' (by decide)
  · exact good_sound (a := 4285) (b := 51010) sub' (by decide)
  · exact good_sound (a := 8381) (b := 51010) sub' (by decide)
  · exact good_sound (a := 4364) (b := 49377) sub' (by decide)
  · exact good_sound (a := 32957) (b := 18242) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 21 _ sub' cert_3
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)
  · exact good_sound (a := 4108) (b := 51171) sub' (by decide)
  · exact good_sound (a := 4108) (b := 51171) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)
  · exact sound deg 3 25 _ sub' cert_4
  · exact node_3 deg sub'
  · exact good_sound (a := 2485) (b := 54858) sub' (by decide)
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)
  · exact good_sound (a := 6156) (b := 51171) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2485) (b := 62538) sub' (by decide)
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)
  · exact good_sound (a := 2485) (b := 54346) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 49 (extend g_0 10 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 445) (b := 50242) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4525) (b := 58450) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_1
  · exact good_sound (a := 445) (b := 50242) sub' (by decide)
  · exact sound deg 4 14 _ sub' cert_2
  · exact node_2 deg sub'
  · exact good_sound (a := 445) (b := 50754) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4525) (b := 60498) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_7
  · exact good_sound (a := 445) (b := 58434) sub' (by decide)
  · exact good_sound (a := 445) (b := 50242) sub' (by decide)
  · exact good_sound (a := 445) (b := 50242) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30270

theorem PEqualNP.Outside.L_lib_30270 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [5, 14], [6, 15], [5, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30270.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

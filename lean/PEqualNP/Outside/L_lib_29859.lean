import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29859

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 6], [2, 9], [4, 7], [1, 2], [7, 11], [0, 13], [8, 9], [5, 6], [3, 9], [10, 11], [2, 11], [12, 13], [7, 13], [3, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 7 ∧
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
  a.testBit 3 && b.testBit 7 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [46, 0, 0, 47, 48, 49, 1, 10, 50, 0, 28, 51, 52, 53]), (8, [54, 55, 56, 0, 57, 54, 54, 54, 0, 0, 58, 2, 59, 6]), (10, [60, 61, 0, 61, 3, 60, 60, 60, 60, 60, 0, 0, 62, 63]), (2, [64, 65, 0, 66, 0, 67, 4, 0, 68, 69, 70, 71, 72, 73]), (0, [0, 74, 75, 0, 76, 77, 0, 77, 78, 79, 80, 81, 82, 5]), (13, [83, 84, 85, 0, 86, 83, 0, 83, 87, 88, 89, 90, 91, 0]), (4, [92, 93, 93, 93, 0, 94, 7, 0, 95, 96, 97, 0, 9, 98]), (13, [8, 99, 100, 0, 101, 102, 0, 102, 103, 104, 105, 106, 107, 0]), (0, [0, 108, 85, 0, 109, 110, 0, 110, 111, 112, 113, 114, 115, 110]), (11, [116, 117, 117, 117, 117, 118, 119, 119, 119, 120, 121, 0, 0, 0]), (8, [54, 55, 56, 0, 57, 54, 54, 54, 0, 0, 58, 11, 59, 17]), (10, [60, 61, 0, 61, 12, 60, 60, 60, 60, 60, 0, 0, 62, 63]), (2, [64, 65, 0, 66, 0, 67, 13, 0, 68, 69, 70, 71, 72, 73]), (0, [0, 122, 123, 0, 76, 77, 0, 77, 78, 79, 80, 81, 82, 14]), (13, [83, 84, 15, 0, 86, 83, 0, 83, 87, 88, 89, 90, 91, 0]), (4, [92, 93, 93, 93, 0, 94, 124, 0, 95, 125, 97, 0, 16, 98]), (11, [119, 126, 127, 126, 128, 119, 119, 119, 119, 119, 119, 0, 0, 0]), (4, [92, 93, 93, 93, 0, 94, 18, 0, 95, 96, 97, 0, 27, 98]), (0, [0, 129, 130, 0, 131, 132, 0, 132, 19, 133, 134, 135, 136, 22]), (6, [137, 138, 138, 138, 138, 137, 0, 137, 0, 0, 139, 20, 140, 141]), (10, [142, 61, 0, 61, 21, 142, 60, 142, 142, 142, 0, 0, 143, 144]), (2, [64, 65, 0, 66, 0, 67, 145, 0, 68, 69, 70, 71, 72, 73]), (10, [60, 146, 0, 146, 23, 60, 60, 60, 60, 60, 0, 0, 62, 25]), (2, [64, 65, 0, 66, 0, 67, 24, 0, 68, 147, 70, 71, 72, 73]), (13, [110, 108, 124, 0, 86, 110, 0, 110, 111, 112, 113, 114, 115, 0]), (12, [148, 149, 149, 149, 149, 150, 26, 0, 151, 152, 153, 149, 0, 0]), (13, [110, 108, 154, 0, 155, 110, 0, 110, 111, 112, 113, 114, 115, 0]), (11, [116, 117, 117, 117, 117, 118, 119, 119, 119, 120, 121, 0, 0, 0]), (10, [60, 156, 0, 156, 29, 60, 60, 60, 60, 60, 0, 0, 62, 157]), (2, [64, 65, 0, 66, 0, 67, 30, 0, 68, 45, 70, 71, 72, 73]), (0, [0, 74, 123, 0, 76, 77, 0, 77, 31, 79, 80, 81, 82, 32]), (6, [137, 158, 158, 158, 159, 137, 0, 137, 0, 0, 160, 145, 140, 161])]
private def br_1 : List (Nat × List Nat) := [(9, [162, 163, 164, 33, 165, 162, 162, 162, 162, 0, 0, 0, 166, 35]), (8, [167, 34, 168, 0, 169, 167, 167, 167, 0, 0, 170, 171, 172, 167]), (13, [173, 84, 174, 0, 175, 173, 0, 173, 176, 88, 177, 178, 179, 0]), (8, [54, 36, 180, 0, 181, 54, 54, 54, 0, 0, 182, 183, 59, 43]), (3, [184, 0, 0, 0, 185, 186, 37, 39, 187, 188, 189, 190, 191, 192]), (13, [83, 84, 193, 0, 86, 83, 0, 83, 38, 88, 89, 90, 91, 0]), (12, [194, 195, 195, 195, 195, 196, 197, 0, 198, 197, 199, 195, 0, 0]), (4, [92, 93, 93, 93, 0, 94, 40, 0, 95, 200, 97, 0, 42, 98]), (13, [110, 108, 124, 0, 86, 110, 0, 110, 41, 112, 113, 114, 115, 0]), (12, [194, 195, 195, 195, 195, 196, 197, 0, 198, 197, 199, 195, 0, 0]), (11, [201, 202, 202, 202, 202, 203, 119, 119, 204, 119, 205, 0, 0, 0]), (12, [194, 195, 195, 195, 195, 196, 44, 0, 198, 152, 199, 195, 0, 0]), (13, [206, 207, 208, 0, 86, 206, 0, 206, 209, 210, 89, 90, 91, 0]), (8, [54, 211, 212, 0, 213, 54, 54, 54, 0, 0, 214, 69, 59, 147])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(11, 16372), (10, 16373), (10266, 2021), (43, 16340), (266, 16117), (10250, 2037), (12298, 2037), (8202, 8181), (10270, 481), (10268, 483), (11786, 501), (11786, 497), (10762, 1525), (10270, 4577), (10270, 2017), (1546, 14817), (10270, 6113), (9738, 6625), (15, 16368), (14, 16369), (12, 16369), (47, 16336), (270, 16113), (1550, 14817), (1038, 15329), (10254, 2033), (12302, 2033), (8206, 8177), (332, 7859), (330, 6325), (334, 6321), (10270, 161)]
private def lf_1 : List (Nat × Nat) := [(1614, 6561), (334, 7857), (334, 7345), (334, 6305), (10270, 4257), (334, 8353), (332, 16051), (330, 14517), (334, 14513), (1614, 14753), (334, 16049), (334, 15537), (334, 14497), (334, 12449), (31, 16352), (30, 16353), (63, 16320), (286, 16097), (1566, 8673), (1054, 15329), (8222, 8161), (348, 16034), (330, 14516), (330, 14512), (350, 8352), (1630, 8608), (350, 16032), (350, 15520), (350, 14496), (350, 12448), (348, 16035), (330, 14513)]
private def lf_2 : List (Nat × Nat) := [(350, 8353), (1630, 8609), (350, 16033), (350, 15521), (350, 14497), (350, 12449), (2079, 8672), (2078, 8673), (2111, 8640), (12318, 4065), (2590, 8673), (3102, 8673), (10268, 163), (11802, 165), (1626, 8357), (1566, 14817), (2570, 12469), (13850, 2533), (3610, 8357), (348, 7843), (11786, 181), (11786, 177), (350, 161), (350, 7841), (350, 7329), (350, 6305), (350, 4257), (10270, 225), (94, 8097), (1118, 7073), (10270, 4321), (8286, 8097)]
private def lf_3 : List (Nat × Nat) := [(10334, 1953), (10334, 6049), (9738, 6369), (10318, 1969), (1546, 8673), (1550, 8673), (6175, 10208), (6174, 10209), (6207, 10176), (6430, 9953), (6686, 8673), (7198, 8673), (7754, 8373), (7754, 8369), (1034, 15329), (9226, 7137), (78, 8113), (11786, 241), (1102, 7073), (8270, 8113), (10270, 993), (10268, 995), (11290, 997), (11274, 1009), (10270, 5089), (522, 8673), (522, 14837), (522, 14833), (522, 15861), (522, 14817), (522, 12769), (522, 8353)]
private def lf_4 : List (Nat × Nat) := [(522, 14517), (522, 14513), (588, 15795), (522, 15541), (522, 14497), (522, 12449), (8714, 6645), (8714, 6641), (8714, 7669), (8714, 6625), (9, 16374), (10264, 2023), (41, 16342), (264, 16117), (8712, 7671), (11288, 487), (10248, 2039), (12296, 2039), (8200, 8183), (328, 14517), (6175, 9184), (6174, 9185), (6207, 9152), (6732, 9651), (6430, 8929), (7198, 9185), (8732, 7651), (2079, 9184), (2078, 9185), (2111, 9152), (2334, 8929), (3102, 9185)]
private def lf_5 : List (Nat × Nat) := [(6494, 8353), (6492, 8867), (7770, 8357), (6750, 8609), (6494, 8865), (10764, 1523), (11802, 485), (1550, 14833), (10766, 1521)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 46 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 46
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 1 (extend g_0 1 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 7

private def g_s2 : Graph := extend g_s1 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 12 (extend g_s2 10 4) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 1546) (b := 14817) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1546) (b := 14817) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_1
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10270) (b := 6113) sub' (by decide)
  · exact good_sound (a := 9738) (b := 6625) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 17 (extend g_s1 8 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10270) (b := 481) sub' (by decide)
  · exact good_sound (a := 10268) (b := 483) sub' (by decide)
  · exact good_sound (a := 11786) (b := 501) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11786) (b := 497) sub' (by decide)
  · exact good_sound (a := 10270) (b := 481) sub' (by decide)
  · exact good_sound (a := 10270) (b := 481) sub' (by decide)
  · exact good_sound (a := 10270) (b := 481) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10762) (b := 1525) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 10270) (b := 4577) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_2

private def g_s3 : Graph := extend g_0 1 10

private def g_s4 : Graph := extend g_s3 10 4

private def g_s5 : Graph := extend g_s4 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 31 (extend g_s5 0 8) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 0 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 33 (extend g_s6 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 35 (extend g_s6 9 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10270) (b := 993) sub' (by decide)
  · exact good_sound (a := 10268) (b := 995) sub' (by decide)
  · exact good_sound (a := 11290) (b := 997) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_4
  · exact good_sound (a := 11274) (b := 1009) sub' (by decide)
  · exact good_sound (a := 10270) (b := 993) sub' (by decide)
  · exact good_sound (a := 10270) (b := 993) sub' (by decide)
  · exact good_sound (a := 10270) (b := 993) sub' (by decide)
  · exact good_sound (a := 10270) (b := 993) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10270) (b := 5089) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_5

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 332) (b := 7859) sub' (by decide)
  · exact good_sound (a := 11802) (b := 165) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 334) (b := 6321) sub' (by decide)
  · exact good_sound (a := 10270) (b := 161) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10270) (b := 161) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_3
  · exact good_sound (a := 334) (b := 7857) sub' (by decide)
  · exact good_sound (a := 334) (b := 7345) sub' (by decide)
  · exact good_sound (a := 334) (b := 6305) sub' (by decide)
  · exact good_sound (a := 10270) (b := 4257) sub' (by decide)
  · exact node_6 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 45 (extend g_s4 2 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 16368) sub' (by decide)
  · exact good_sound (a := 14) (b := 16369) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12) (b := 16369) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 47) (b := 16336) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 270) (b := 16113) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_6
  · exact good_sound (a := 1038) (b := 15329) sub' (by decide)
  · exact good_sound (a := 10254) (b := 2033) sub' (by decide)
  · exact good_sound (a := 12302) (b := 2033) sub' (by decide)
  · exact good_sound (a := 8206) (b := 8177) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 1034) (b := 15329) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1034) (b := 15329) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact good_sound (a := 10270) (b := 2017) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10270) (b := 6113) sub' (by decide)
  · exact good_sound (a := 9226) (b := 7137) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 16372) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10) (b := 16373) sub' (by decide)
  · exact good_sound (a := 10266) (b := 2021) sub' (by decide)
  · exact good_sound (a := 43) (b := 16340) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 266) (b := 16117) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 10250) (b := 2037) sub' (by decide)
  · exact good_sound (a := 12298) (b := 2037) sub' (by decide)
  · exact good_sound (a := 8202) (b := 8181) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29859

theorem PEqualNP.Outside.L_lib_29859 : let N : List (List ℕ) := [[3, 6], [2, 9], [4, 7], [1, 2], [7, 11], [0, 13], [8, 9], [5, 6], [3, 9], [10, 11], [2, 11], [12, 13], [7, 13], [3, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29859.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

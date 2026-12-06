import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30379

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 8], [8, 9], [9, 10], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [0, 10, 19], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 8 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 22, 5, 0, 0, 0, 23, 6, 22, 7, 22, 24, 25, 22, 22, 26, 27, 28, 29, 30]), (14, [2, 31, 0, 0, 32, 33, 34, 35, 31, 31, 31, 36, 37, 31, 0, 38, 39, 40, 31, 31]), (19, [0, 3, 41, 41, 42, 43, 44, 45, 46, 46, 0, 47, 48, 49, 50, 51, 52, 53, 46, 0]), (6, [54, 4, 55, 55, 55, 55, 0, 0, 0, 56, 57, 58, 59, 60, 61, 62, 55, 63, 64, 65]), (12, [66, 0, 0, 67, 68, 69, 70, 71, 66, 66, 66, 66, 0, 72, 73, 74, 75, 76, 66, 66]), (14, [77, 77, 0, 0, 78, 79, 80, 81, 77, 77, 77, 77, 77, 77, 0, 82, 83, 84, 77, 77]), (17, [85, 86, 87, 86, 87, 87, 0, 0, 86, 88, 86, 89, 90, 91, 92, 93, 94, 0, 95, 96]), (17, [97, 86, 98, 86, 98, 98, 0, 0, 86, 8, 86, 99, 100, 101, 102, 103, 104, 0, 105, 106]), (14, [9, 107, 0, 0, 108, 109, 110, 111, 107, 13, 107, 112, 113, 107, 0, 114, 115, 116, 117, 118]), (6, [119, 10, 55, 55, 55, 55, 0, 0, 0, 56, 12, 58, 59, 60, 61, 62, 55, 63, 120, 121]), (19, [0, 11, 41, 41, 41, 41, 41, 122, 123, 123, 0, 47, 48, 49, 124, 125, 41, 126, 123, 0]), (12, [66, 0, 0, 67, 68, 69, 70, 71, 66, 66, 66, 66, 0, 72, 73, 74, 75, 76, 66, 66]), (19, [0, 127, 41, 41, 41, 41, 41, 41, 128, 41, 0, 47, 48, 49, 129, 125, 41, 130, 131, 0]), (6, [132, 14, 55, 55, 55, 55, 0, 0, 0, 56, 17, 58, 59, 60, 61, 62, 55, 63, 133, 134]), (7, [135, 15, 136, 136, 136, 136, 137, 0, 0, 0, 16, 138, 139, 140, 141, 142, 136, 143, 144, 145]), (12, [66, 0, 0, 67, 146, 69, 147, 71, 66, 66, 66, 66, 0, 72, 73, 148, 75, 76, 66, 66]), (10, [0, 0, 149, 149, 149, 149, 149, 150, 151, 151, 0, 152, 153, 154, 155, 156, 149, 157, 151, 151]), (10, [0, 0, 158, 158, 158, 158, 158, 159, 160, 18, 0, 161, 162, 163, 164, 165, 158, 166, 167, 168]), (7, [135, 169, 136, 136, 136, 136, 137, 0, 0, 0, 19, 138, 139, 140, 170, 142, 136, 143, 144, 145]), (8, [171, 172, 20, 173, 174, 175, 176, 177, 0, 0, 0, 178, 179, 180, 181, 182, 183, 184, 185, 186]), (12, [187, 0, 0, 188, 189, 190, 191, 192, 187, 187, 21, 187, 0, 193, 194, 195, 196, 197, 187, 187]), (19, [0, 198, 199, 199, 199, 199, 199, 199, 200, 199, 0, 201, 202, 203, 204, 205, 199, 206, 207, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(330485, 25866), (330421, 25930), (332533, 27914), (330485, 29962), (330421, 58698), (395957, 91466), (330421, 157002), (592629, 288010), (330485, 550154), (2061, 812802), (2061, 1042418), (2061, 1009634), (2061, 812994), (2061, 812930), (4109, 814850), (2061, 816898), (2061, 1042402), (2061, 1009602), (2061, 944066), (590588, 32003), (2061, 1016816), (2061, 984032), (2061, 787392), (2061, 787328), (2061, 787200), (854780, 29955), (856828, 27907), (860924, 23811), (869108, 15627), (2061, 1016800), (2061, 984000), (2061, 918464)]
private def lf_1 : List (Nat × Nat) := [(34901, 1009578), (65660, 818947), (297557, 222634), (35925, 1008554), (67708, 816899), (69756, 814851), (73852, 810755), (82036, 802571), (98428, 818947), (196732, 818947), (297045, 747434), (559189, 485290), (73854, 794369), (73846, 794377), (860846, 40273), (41054, 991137), (860862, 7489), (73854, 794497), (82038, 802569), (73854, 810753), (860862, 40257), (139390, 860033), (73854, 925569), (12, 818947), (12, 1048563), (12, 1015779), (12, 819139), (12, 819075), (12, 1048547), (12, 1015747), (12, 950211), (198709, 812938)]
private def lf_2 : List (Nat × Nat) := [(297685, 222506), (131124, 819083), (461365, 25994), (198708, 817035), (200756, 814987), (204852, 810891), (213044, 802699), (229428, 819083), (196660, 819083), (460853, 550794), (722997, 288650), (198709, 812810), (131124, 818955), (198708, 816907), (200756, 814859), (204852, 810763), (213044, 802571), (229428, 818955), (196660, 818955), (460853, 550666), (722997, 288522), (330493, 25858), (330413, 58706), (264717, 222690), (330429, 25922), (461373, 25986), (332541, 27906), (330493, 29954), (330429, 58690), (395965, 91458), (330429, 156994), (592637, 288002)]
private def lf_3 : List (Nat × Nat) := [(330493, 550146), (67701, 812810), (329845, 550666), (591989, 288522), (73854, 787328), (73854, 787200), (73846, 803592), (885500, 32003), (73854, 918400), (68725, 811786), (68733, 787200), (68725, 803592), (983804, 32003), (852732, 32003), (67709, 812802), (329853, 550658), (591997, 288514), (67837, 812802), (65724, 818947), (65788, 818947), (67836, 816899), (69884, 814851), (73980, 810755), (82164, 802571), (98556, 818947), (196860, 818947), (329981, 550658), (592125, 288514), (73902, 827217), (73918, 794433), (73918, 827201), (66812, 817923)]
private def lf_4 : List (Nat × Nat) := [(73854, 788352), (73854, 788224), (68860, 815875), (70908, 813827), (75004, 809731), (73854, 804608), (99580, 817923), (73854, 919424), (66684, 817923), (461373, 1408), (330493, 1280), (68732, 815875), (70780, 813827), (74876, 809731), (83060, 801547), (99452, 817923), (197756, 817923), (592637, 263424), (330493, 525568), (73982, 788224), (82172, 788224), (296532, 227755), (35925, 221610), (35925, 197032), (329388, 33104), (35933, 197024), (329404, 320), (68733, 384), (37973, 223658), (35925, 225706), (35925, 221608), (35925, 213416)]
private def lf_5 : List (Nat × Nat) := [(329404, 33088), (134269, 65920), (68733, 131456), (558676, 489899), (296532, 752043), (75006, 793345), (74998, 793353), (74926, 826193), (42206, 989985), (74942, 793409), (74878, 793473), (83190, 801545), (75006, 809729), (74942, 826177), (140414, 859009), (75006, 924417), (860926, 7425), (590588, 7425), (68861, 787200), (854780, 5377), (68861, 815874), (860924, 7425), (869116, 7425), (885500, 7425), (983804, 7425), (852732, 7425)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 22 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 22
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
private theorem cert_0 : check 5 1 (extend g_0 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_0 3 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 9

private def g_s2 : Graph := extend g_s1 17 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 9 (extend g_s2 14 0) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 14 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 14 (extend g_s3 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 17 (extend g_s3 6 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67709) (b := 812802) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_4
  · exact good_sound (a := 65660) (b := 818947) sub' (by decide)
  · exact good_sound (a := 65660) (b := 818947) sub' (by decide)
  · exact good_sound (a := 65660) (b := 818947) sub' (by decide)
  · exact good_sound (a := 65660) (b := 818947) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297557) (b := 222634) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_5
  · exact good_sound (a := 67708) (b := 816899) sub' (by decide)
  · exact good_sound (a := 69756) (b := 814851) sub' (by decide)
  · exact good_sound (a := 73852) (b := 810755) sub' (by decide)
  · exact good_sound (a := 82036) (b := 802571) sub' (by decide)
  · exact good_sound (a := 98428) (b := 818947) sub' (by decide)
  · exact good_sound (a := 65660) (b := 818947) sub' (by decide)
  · exact good_sound (a := 196732) (b := 818947) sub' (by decide)
  · exact good_sound (a := 329853) (b := 550658) sub' (by decide)
  · exact good_sound (a := 591997) (b := 288514) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 9 _ sub' cert_3
  · exact good_sound (a := 330493) (b := 25858) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 330413) (b := 58706) sub' (by decide)
  · exact good_sound (a := 264717) (b := 222690) sub' (by decide)
  · exact good_sound (a := 330429) (b := 25922) sub' (by decide)
  · exact good_sound (a := 461373) (b := 25986) sub' (by decide)
  · exact good_sound (a := 330493) (b := 25858) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 330493) (b := 25858) sub' (by decide)
  · exact good_sound (a := 332541) (b := 27906) sub' (by decide)
  · exact good_sound (a := 330493) (b := 29954) sub' (by decide)
  · exact good_sound (a := 330493) (b := 25858) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 330429) (b := 58690) sub' (by decide)
  · exact good_sound (a := 395965) (b := 91458) sub' (by decide)
  · exact good_sound (a := 330429) (b := 156994) sub' (by decide)
  · exact good_sound (a := 592637) (b := 288002) sub' (by decide)
  · exact good_sound (a := 330493) (b := 550146) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 198709) (b := 812810) sub' (by decide)
  · exact good_sound (a := 297685) (b := 222506) sub' (by decide)
  · exact good_sound (a := 131124) (b := 818955) sub' (by decide)
  · exact good_sound (a := 297685) (b := 222506) sub' (by decide)
  · exact good_sound (a := 131124) (b := 818955) sub' (by decide)
  · exact good_sound (a := 131124) (b := 818955) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297685) (b := 222506) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 297685) (b := 222506) sub' (by decide)
  · exact good_sound (a := 198708) (b := 816907) sub' (by decide)
  · exact good_sound (a := 200756) (b := 814859) sub' (by decide)
  · exact good_sound (a := 204852) (b := 810763) sub' (by decide)
  · exact good_sound (a := 213044) (b := 802571) sub' (by decide)
  · exact good_sound (a := 229428) (b := 818955) sub' (by decide)
  · exact good_sound (a := 196660) (b := 818955) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 460853) (b := 550666) sub' (by decide)
  · exact good_sound (a := 722997) (b := 288522) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 330485) (b := 25866) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 330421) (b := 25930) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact good_sound (a := 330485) (b := 25866) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 330485) (b := 25866) sub' (by decide)
  · exact good_sound (a := 332533) (b := 27914) sub' (by decide)
  · exact good_sound (a := 330485) (b := 29962) sub' (by decide)
  · exact good_sound (a := 330485) (b := 25866) sub' (by decide)
  · exact good_sound (a := 330485) (b := 25866) sub' (by decide)
  · exact good_sound (a := 330421) (b := 58698) sub' (by decide)
  · exact good_sound (a := 395957) (b := 91466) sub' (by decide)
  · exact good_sound (a := 330421) (b := 157002) sub' (by decide)
  · exact good_sound (a := 592629) (b := 288010) sub' (by decide)
  · exact good_sound (a := 330485) (b := 550154) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30379

theorem PEqualNP.Outside.L_lib_30379 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [16, 17], [7, 8], [8, 9], [9, 10], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [6, 7, 17], [6, 7], [0, 10, 19], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30379.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

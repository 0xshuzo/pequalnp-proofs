import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30244

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 3], [3, 11], [4, 5], [5, 13], [6, 8], [7, 14], [8, 14], [9, 14], [10, 11], [1, 11], [12, 13], [3, 13], [6, 15], [0, 1], [5, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 14 ∧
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
  a.testBit 6 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [38, 39, 40, 41, 42, 43, 0, 0, 1, 44, 45, 46, 47, 48, 0, 32]), (5, [49, 49, 49, 49, 49, 0, 0, 50, 0, 2, 51, 8, 52, 15, 49, 53]), (8, [3, 54, 55, 56, 57, 58, 59, 60, 0, 0, 61, 62, 63, 64, 0, 65]), (0, [0, 0, 66, 67, 68, 69, 70, 70, 70, 0, 4, 71, 72, 73, 74, 75]), (9, [76, 77, 77, 77, 77, 77, 78, 79, 78, 0, 0, 0, 80, 5, 77, 81]), (10, [82, 0, 6, 83, 84, 85, 82, 82, 82, 86, 0, 0, 87, 88, 89, 90]), (2, [91, 92, 0, 0, 93, 94, 91, 91, 91, 95, 96, 0, 7, 97, 92, 98]), (11, [99, 100, 100, 101, 101, 101, 99, 99, 99, 101, 102, 0, 0, 0, 100, 103]), (8, [9, 54, 104, 56, 57, 58, 59, 60, 0, 0, 61, 12, 105, 64, 0, 65]), (0, [0, 0, 106, 67, 107, 69, 108, 108, 108, 0, 10, 109, 110, 111, 74, 112]), (9, [113, 114, 115, 116, 117, 118, 119, 119, 119, 0, 0, 0, 120, 121, 11, 122]), (7, [123, 124, 125, 126, 127, 128, 129, 0, 0, 130, 131, 132, 133, 134, 0, 135]), (10, [136, 0, 13, 137, 138, 139, 140, 140, 140, 140, 0, 0, 141, 142, 143, 144]), (2, [145, 146, 0, 0, 147, 148, 149, 149, 149, 149, 149, 0, 14, 150, 146, 151]), (11, [152, 152, 153, 152, 152, 152, 154, 155, 154, 156, 157, 0, 0, 0, 152, 158]), (7, [123, 16, 159, 27, 160, 29, 129, 0, 0, 130, 161, 132, 133, 134, 0, 135]), (0, [0, 0, 106, 162, 163, 164, 17, 165, 166, 0, 23, 109, 167, 168, 169, 170]), (10, [171, 0, 18, 172, 173, 174, 140, 140, 175, 171, 0, 0, 176, 21, 171, 177]), (2, [178, 179, 0, 0, 180, 181, 179, 179, 182, 178, 183, 0, 19, 184, 178, 185]), (11, [186, 20, 187, 188, 189, 190, 191, 191, 192, 186, 186, 0, 0, 0, 186, 193]), (8, [108, 54, 104, 194, 195, 196, 59, 60, 0, 0, 61, 197, 198, 199, 0, 200]), (12, [201, 202, 202, 0, 22, 203, 202, 202, 204, 201, 201, 201, 0, 0, 201, 205]), (4, [206, 207, 207, 207, 0, 0, 207, 207, 208, 206, 206, 206, 206, 0, 206, 209]), (9, [124, 114, 115, 210, 211, 212, 119, 119, 213, 0, 0, 0, 214, 24, 124, 215]), (10, [171, 0, 25, 172, 173, 174, 140, 140, 175, 171, 0, 0, 176, 216, 171, 177]), (2, [178, 179, 0, 0, 180, 181, 179, 179, 182, 217, 183, 0, 26, 184, 178, 185]), (11, [186, 218, 218, 188, 189, 190, 218, 218, 192, 186, 186, 0, 0, 0, 186, 193]), (12, [219, 219, 219, 0, 28, 220, 221, 221, 222, 219, 219, 219, 0, 0, 219, 223]), (4, [224, 224, 224, 225, 0, 0, 225, 225, 226, 224, 224, 224, 224, 0, 224, 227]), (4, [228, 228, 228, 228, 0, 0, 30, 229, 230, 228, 228, 228, 228, 0, 228, 227]), (12, [231, 231, 231, 0, 232, 233, 221, 221, 234, 231, 231, 231, 0, 0, 231, 31]), (13, [235, 235, 235, 235, 235, 236, 0, 237, 238, 235, 235, 235, 235, 0, 235, 0])]
private def br_1 : List (Nat × List Nat) := [(13, [239, 239, 239, 239, 239, 33, 0, 240, 241, 239, 239, 239, 239, 0, 239, 0]), (4, [242, 242, 242, 242, 0, 0, 34, 243, 244, 245, 246, 245, 247, 0, 242, 36]), (7, [123, 207, 248, 225, 249, 35, 129, 0, 0, 130, 250, 132, 133, 134, 0, 251]), (15, [252, 252, 252, 252, 252, 0, 253, 0, 254, 252, 252, 252, 252, 252, 252, 0]), (7, [255, 256, 257, 258, 160, 37, 129, 0, 0, 259, 260, 261, 262, 263, 0, 251]), (15, [252, 252, 252, 252, 252, 0, 253, 0, 254, 252, 252, 252, 252, 252, 252, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(11841, 16702), (110, 65409), (108, 65409), (104, 65415), (112, 65415), (96, 65439), (11840, 16703), (1134, 64385), (10304, 18239), (12352, 18239), (8256, 24383), (12224, 16447), (12096, 16575), (11200, 17471), (12224, 20543), (12224, 49215), (366, 65153), (10692, 17979), (360, 65159), (8656, 24111), (352, 65183), (320, 65215), (448, 65087), (1390, 64129), (10688, 17983), (12736, 17983), (8640, 24127), (33216, 24127), (10693, 17978), (361, 63622), (8657, 24110), (353, 63646)]
private def lf_1 : List (Nat × Nat) := [(449, 65086), (10689, 17982), (12737, 17982), (8641, 24126), (2030, 16385), (33217, 24126), (833, 63646), (11713, 16958), (832, 64671), (11585, 17086), (11713, 21054), (11713, 49726), (1473, 64062), (1897, 63622), (9681, 23086), (1889, 63646), (1857, 63646), (5993, 59526), (9665, 23102), (9152, 17409), (34241, 23102), (1477, 64058), (9153, 16390), (9685, 23082), (1893, 57498), (1861, 57498), (9153, 17414), (9669, 23098), (34245, 23098), (3521, 62014), (9153, 18438), (13765, 19002)]
private def lf_2 : List (Nat × Nat) := [(9153, 19462), (13765, 51770), (364, 65153), (4456, 61063), (1898, 63621), (8657, 22574), (449, 63550), (1902, 63617), (4457, 59526), (8641, 22590), (33217, 22590), (961, 63550), (878, 64641), (876, 64641), (873, 63622), (9169, 22574), (865, 63646), (960, 64575), (4969, 59526), (9153, 22590), (33729, 22590), (11969, 16702), (238, 16897), (236, 16897), (232, 16897), (240, 16897), (224, 16897), (192, 65343), (11968, 16703), (1262, 16897), (10432, 18239), (12480, 18239)]
private def lf_3 : List (Nat × Nat) := [(8384, 24383), (32960, 24383), (1985, 63550), (1896, 63623), (10192, 22575), (1888, 63647), (1984, 63551), (5992, 59527), (10176, 22591), (10688, 17921), (34752, 22591), (1989, 63546), (12224, 16391), (10196, 22571), (1892, 57499), (1988, 63547), (10180, 22587), (34756, 22587), (14276, 18491), (3908, 57499), (2368, 63135), (14148, 18619), (2880, 61599), (3904, 61599), (14276, 51259), (10436, 18235), (8400, 24367), (11456, 16703), (10438, 16697), (10438, 16689), (8414, 16673), (1902, 16513)]
private def lf_4 : List (Nat × Nat) := [(238, 16641), (10438, 20793), (1902, 57473), (238, 16385), (8414, 49441), (238, 17921), (10438, 18233), (10438, 18225), (8414, 18209), (238, 18177), (10438, 22329), (8414, 50977), (234, 17925), (198, 65337), (8406, 24361), (8410, 18213), (234, 18181), (1222, 64313), (8390, 24377), (32966, 24377), (238, 19969), (234, 19973), (12486, 20281), (12486, 20273), (8414, 20257), (3008, 61503), (238, 20225), (8414, 53025), (488, 19975), (496, 19975), (480, 19975), (2410, 63109)]
private def lf_5 : List (Nat × Nat) := [(12736, 19975), (8640, 19975), (33216, 19975), (238, 24065), (6342, 59169), (8414, 24353), (238, 24321), (8414, 57121), (238, 24081), (222, 65313), (238, 24337), (10048, 55455), (10438, 17209), (10438, 17201), (8414, 17185), (238, 17153), (10438, 21305), (8414, 49953), (7016, 58497), (8902, 23865), (2246, 58145), (232, 24071), (8408, 24359), (8128, 57407), (232, 24327), (8408, 57127), (232, 24087), (216, 65319), (232, 24343), (12096, 49311), (224, 24095), (12096, 16543)]
private def lf_6 : List (Nat × Nat) := [(224, 24351), (224, 24071), (8144, 57391), (8032, 57503), (224, 24327), (224, 32287), (40896, 24639), (40800, 24735), (224, 32543), (32864, 32287), (32864, 32671), (32864, 32543), (12224, 16415), (32864, 24479), (32864, 24351), (32864, 24095), (11200, 17439), (12224, 20511), (220, 65313), (208, 65327), (1246, 64289), (32960, 32575), (224, 65055), (32832, 32575), (224, 65311), (11969, 49470), (32990, 32545), (32988, 32545), (32984, 32551), (11968, 49471), (34014, 31521), (10432, 51007)]
private def lf_7 : List (Nat × Nat) := [(12480, 51007), (8384, 57151)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 38 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 38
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

private def g_s1 : Graph := extend g_0 6 8

private def g_s2 : Graph := extend g_s1 5 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 8 0) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 366) (b := 65153) sub' (by decide)
  · exact good_sound (a := 10692) (b := 17979) sub' (by decide)
  · exact good_sound (a := 360) (b := 65159) sub' (by decide)
  · exact good_sound (a := 8656) (b := 24111) sub' (by decide)
  · exact good_sound (a := 352) (b := 65183) sub' (by decide)
  · exact good_sound (a := 320) (b := 65215) sub' (by decide)
  · exact good_sound (a := 448) (b := 65087) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1390) (b := 64129) sub' (by decide)
  · exact good_sound (a := 10688) (b := 17983) sub' (by decide)
  · exact good_sound (a := 12736) (b := 17983) sub' (by decide)
  · exact good_sound (a := 8640) (b := 24127) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 33216) (b := 24127) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 8 (extend g_s1 5 11) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 5 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 16 (extend g_s3 7 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 27 (extend g_s3 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 29 (extend g_s3 7 5) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11969) (b := 16702) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_2
  · exact good_sound (a := 10436) (b := 18235) sub' (by decide)
  · exact sound deg 3 27 _ sub' cert_3
  · exact good_sound (a := 8400) (b := 24367) sub' (by decide)
  · exact sound deg 4 29 _ sub' cert_4
  · exact good_sound (a := 192) (b := 65343) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 11968) (b := 16703) sub' (by decide)
  · exact good_sound (a := 11456) (b := 16703) sub' (by decide)
  · exact good_sound (a := 10432) (b := 18239) sub' (by decide)
  · exact good_sound (a := 12480) (b := 18239) sub' (by decide)
  · exact good_sound (a := 8384) (b := 24383) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 32960) (b := 24383) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12224) (b := 16447) sub' (by decide)
  · exact good_sound (a := 12224) (b := 16447) sub' (by decide)
  · exact good_sound (a := 12224) (b := 16447) sub' (by decide)
  · exact good_sound (a := 12224) (b := 16447) sub' (by decide)
  · exact good_sound (a := 12224) (b := 16447) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12096) (b := 16575) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 11200) (b := 17471) sub' (by decide)
  · exact sound deg 5 8 _ sub' cert_1
  · exact good_sound (a := 12224) (b := 20543) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 12224) (b := 16447) sub' (by decide)
  · exact good_sound (a := 12224) (b := 49215) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 32 (extend g_0 6 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11841) (b := 16702) sub' (by decide)
  · exact good_sound (a := 110) (b := 65409) sub' (by decide)
  · exact good_sound (a := 108) (b := 65409) sub' (by decide)
  · exact good_sound (a := 104) (b := 65415) sub' (by decide)
  · exact good_sound (a := 112) (b := 65415) sub' (by decide)
  · exact good_sound (a := 96) (b := 65439) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 11840) (b := 16703) sub' (by decide)
  · exact good_sound (a := 1134) (b := 64385) sub' (by decide)
  · exact good_sound (a := 10304) (b := 18239) sub' (by decide)
  · exact good_sound (a := 12352) (b := 18239) sub' (by decide)
  · exact good_sound (a := 8256) (b := 24383) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 32 _ sub' cert_5

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30244

theorem PEqualNP.Outside.L_lib_30244 : let N : List (List ℕ) := [[1, 9], [2, 3], [3, 11], [4, 5], [5, 13], [6, 8], [7, 14], [8, 14], [9, 14], [10, 11], [1, 11], [12, 13], [3, 13], [6, 15], [0, 1], [5, 7]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30244.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29854

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [2, 3], [3, 10], [4, 5], [5, 12], [6, 7], [7, 14], [0, 9], [9, 10], [1, 10], [11, 12], [3, 12], [13, 14], [5, 14], [0, 15], [7, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 12 ∧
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
  a.testBit 8 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [35, 1, 36, 0, 10, 37, 38, 39, 40, 40, 40, 0, 0, 41, 42, 43]), (0, [0, 0, 44, 45, 46, 47, 48, 47, 0, 2, 49, 50, 51, 51, 51, 47]), (9, [52, 0, 3, 53, 54, 55, 56, 57, 58, 0, 0, 59, 52, 60, 61, 62]), (2, [63, 63, 0, 0, 64, 65, 66, 67, 68, 68, 0, 4, 63, 69, 70, 71]), (10, [72, 5, 73, 74, 75, 76, 77, 78, 79, 80, 0, 0, 0, 81, 82, 83]), (7, [0, 84, 6, 85, 86, 87, 87, 0, 84, 0, 88, 89, 87, 87, 87, 87]), (6, [90, 91, 7, 92, 93, 94, 0, 0, 91, 91, 95, 96, 94, 94, 0, 97]), (1, [98, 0, 0, 0, 99, 8, 100, 101, 102, 102, 103, 104, 105, 105, 106, 107]), (4, [108, 109, 110, 109, 0, 0, 111, 112, 109, 109, 113, 114, 0, 9, 115, 116]), (13, [117, 118, 119, 120, 121, 0, 122, 123, 118, 118, 124, 125, 126, 0, 0, 127]), (4, [128, 11, 129, 15, 0, 0, 130, 131, 132, 132, 132, 132, 0, 22, 133, 134]), (0, [0, 0, 135, 136, 46, 137, 137, 137, 0, 12, 138, 139, 137, 137, 137, 137]), (9, [140, 0, 13, 53, 54, 55, 56, 57, 58, 0, 0, 59, 140, 60, 61, 62]), (2, [63, 63, 0, 0, 64, 65, 66, 67, 68, 68, 0, 14, 63, 69, 70, 71]), (10, [72, 141, 73, 74, 75, 76, 77, 78, 79, 80, 0, 0, 0, 81, 82, 83]), (0, [0, 0, 135, 16, 46, 137, 137, 137, 0, 18, 138, 139, 137, 137, 137, 137]), (2, [142, 143, 0, 0, 64, 144, 145, 146, 143, 143, 0, 17, 142, 147, 148, 149]), (10, [72, 150, 150, 151, 151, 152, 153, 154, 79, 80, 0, 0, 0, 155, 156, 157]), (9, [158, 0, 19, 159, 159, 55, 56, 57, 58, 0, 0, 160, 158, 60, 61, 62]), (1, [110, 0, 0, 0, 161, 110, 110, 110, 20, 162, 163, 164, 110, 110, 110, 110]), (2, [142, 142, 0, 0, 64, 65, 66, 67, 68, 68, 0, 21, 142, 69, 70, 71]), (10, [72, 165, 73, 151, 151, 76, 77, 78, 79, 80, 0, 0, 0, 81, 82, 83]), (12, [166, 166, 167, 166, 168, 166, 166, 166, 23, 169, 170, 171, 0, 0, 0, 172]), (9, [24, 0, 27, 53, 54, 55, 56, 57, 58, 0, 0, 59, 33, 60, 61, 62]), (7, [0, 173, 174, 175, 176, 177, 177, 0, 25, 0, 178, 179, 177, 177, 177, 177]), (13, [180, 181, 182, 183, 184, 0, 26, 185, 186, 186, 187, 188, 189, 0, 0, 190]), (6, [191, 192, 193, 194, 195, 196, 0, 0, 197, 197, 198, 199, 196, 196, 0, 200]), (2, [63, 63, 0, 0, 64, 65, 66, 67, 68, 68, 0, 28, 63, 69, 70, 71]), (10, [72, 29, 73, 74, 75, 76, 77, 78, 79, 80, 0, 0, 0, 81, 82, 83]), (0, [0, 0, 44, 150, 201, 202, 202, 202, 0, 30, 49, 203, 202, 202, 202, 202]), (7, [0, 84, 31, 85, 86, 87, 87, 0, 84, 0, 84, 89, 87, 87, 87, 87]), (3, [204, 205, 206, 0, 0, 0, 207, 32, 205, 205, 208, 209, 210, 210, 211, 212])]
private def br_1 : List (Nat × List Nat) := [(6, [90, 91, 213, 92, 93, 94, 0, 0, 91, 91, 214, 96, 94, 94, 0, 215]), (13, [216, 217, 119, 218, 219, 0, 34, 185, 186, 186, 220, 221, 222, 0, 0, 190]), (6, [223, 224, 122, 225, 226, 225, 0, 0, 197, 197, 227, 228, 229, 229, 0, 200])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(3329, 62206), (3844, 61691), (4000, 28703), (4032, 28703), (3968, 28799), (3840, 61695), (12192, 20511), (52992, 12543), (36608, 28927), (954, 31749), (3846, 61689), (942, 28689), (3846, 61665), (958, 28737), (958, 31745), (958, 30721), (958, 28673), (3334, 62177), (952, 31751), (944, 31751), (928, 31775), (960, 31775), (896, 31871), (768, 64767), (3000, 29703), (9120, 23583), (49920, 15615), (33536, 31999), (4024, 28679), (4008, 28695), (932, 28699), (964, 28699)]
private def lf_1 : List (Nat × Nat) := [(900, 28795), (772, 61691), (9124, 20507), (49924, 12539), (33540, 28923), (1281, 64254), (1796, 61691), (1976, 30727), (1968, 30727), (1956, 28699), (1988, 28699), (1924, 28795), (1280, 64255), (1792, 63743), (10148, 20507), (50948, 12539), (34564, 28923), (1466, 31237), (1798, 61688), (1798, 61680), (1798, 61664), (2822, 62688), (1798, 63736), (891, 64644), (890, 64644), (1798, 12408), (1798, 12400), (1798, 12384), (2822, 13408), (1798, 14456), (34170, 31237), (771, 64764)]
private def lf_2 : List (Nat × Nat) := [(876, 61587), (17219, 15548), (898, 15484), (770, 64764), (1794, 63740), (2818, 62716), (892, 61571), (17155, 15612), (33538, 15612), (795, 64740), (794, 64740), (796, 61667), (17243, 15524), (922, 15460), (1818, 63716), (2842, 62692), (17179, 15588), (33562, 15588), (8987, 56452), (8986, 56452), (954, 15364), (1798, 12312), (1798, 12304), (954, 15428), (17275, 15492), (2822, 13312), (1798, 14360), (1798, 12288), (17275, 48260), (3345, 62190), (3860, 61675), (53072, 12463)]
private def lf_3 : List (Nat × Nat) := [(3984, 28783), (3856, 61679), (53008, 12527), (36624, 28911), (794, 64741), (3862, 61673), (798, 61665), (798, 64737), (798, 63713), (3354, 62177), (1306, 64229), (3864, 61671), (774, 61689), (934, 28697), (966, 28697), (902, 28793), (9126, 20505), (49926, 12537), (33542, 28921), (1798, 61689), (1816, 63719), (1958, 28697), (1990, 28697), (1926, 28793), (10150, 20505), (50950, 12537), (34566, 28921), (3352, 62177), (792, 64743), (2840, 62695), (940, 28691), (3352, 62179)]
private def lf_4 : List (Nat × Nat) := [(796, 64739), (796, 63715), (1282, 64253), (61200, 4335), (954, 7172), (942, 4112), (27921, 4846), (958, 7168), (958, 6144), (27921, 37614), (769, 64766), (769, 64764), (769, 61688), (769, 61680), (769, 61664), (769, 64760), (769, 63736), (11537, 53998), (769, 15390), (769, 15388), (769, 12312), (769, 12304), (12176, 20591), (12048, 53487), (769, 15384), (769, 14360), (769, 12288), (44816, 20719), (11601, 53934), (769, 15486), (769, 15484), (769, 12408)]
private def lf_5 : List (Nat × Nat) := [(769, 12400), (769, 12384), (12112, 53423), (769, 15480), (769, 14456), (44880, 20655), (1798, 61681), (1798, 61665), (1798, 63737), (779, 64756), (778, 64756), (4016, 28687), (17227, 15540), (1802, 63732), (2826, 62692), (4020, 28683), (17163, 15604), (33546, 15604), (906, 15476), (910, 15472), (36724, 28811), (11545, 53888), (11546, 53888), (11544, 53888), (942, 12304), (958, 15360), (958, 14336), (958, 12288), (3449, 62080), (3450, 62080), (3448, 62080), (942, 12368)]
private def lf_6 : List (Nat × Nat) := [(958, 15424), (958, 14400), (958, 12352)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 35 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 35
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

private def g_s1 : Graph := extend g_0 11 1

private def g_s2 : Graph := extend g_s1 0 9

private def g_s3 : Graph := extend g_s2 9 2

private def g_s4 : Graph := extend g_s3 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 5 (extend g_s4 10 1) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1281) (b := 64254) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_0
  · exact good_sound (a := 1796) (b := 61691) sub' (by decide)
  · exact good_sound (a := 1976) (b := 30727) sub' (by decide)
  · exact good_sound (a := 1968) (b := 30727) sub' (by decide)
  · exact good_sound (a := 1956) (b := 28699) sub' (by decide)
  · exact good_sound (a := 1988) (b := 28699) sub' (by decide)
  · exact good_sound (a := 1924) (b := 28795) sub' (by decide)
  · exact good_sound (a := 1280) (b := 64255) sub' (by decide)
  · exact good_sound (a := 1792) (b := 63743) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10148) (b := 20507) sub' (by decide)
  · exact good_sound (a := 50948) (b := 12539) sub' (by decide)
  · exact good_sound (a := 34564) (b := 28923) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4024) (b := 28679) sub' (by decide)
  · exact good_sound (a := 4024) (b := 28679) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4008) (b := 28695) sub' (by decide)
  · exact good_sound (a := 932) (b := 28699) sub' (by decide)
  · exact good_sound (a := 964) (b := 28699) sub' (by decide)
  · exact good_sound (a := 900) (b := 28795) sub' (by decide)
  · exact good_sound (a := 772) (b := 61691) sub' (by decide)
  · exact good_sound (a := 772) (b := 61691) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 4024) (b := 28679) sub' (by decide)
  · exact good_sound (a := 9124) (b := 20507) sub' (by decide)
  · exact good_sound (a := 49924) (b := 12539) sub' (by decide)
  · exact good_sound (a := 33540) (b := 28923) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3334) (b := 62177) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 952) (b := 31751) sub' (by decide)
  · exact good_sound (a := 944) (b := 31751) sub' (by decide)
  · exact good_sound (a := 928) (b := 31775) sub' (by decide)
  · exact good_sound (a := 960) (b := 31775) sub' (by decide)
  · exact good_sound (a := 896) (b := 31871) sub' (by decide)
  · exact good_sound (a := 768) (b := 64767) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3000) (b := 29703) sub' (by decide)
  · exact good_sound (a := 3334) (b := 62177) sub' (by decide)
  · exact good_sound (a := 9120) (b := 23583) sub' (by decide)
  · exact good_sound (a := 49920) (b := 15615) sub' (by decide)
  · exact good_sound (a := 33536) (b := 31999) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 954) (b := 31749) sub' (by decide)
  · exact good_sound (a := 3846) (b := 61689) sub' (by decide)
  · exact good_sound (a := 942) (b := 28689) sub' (by decide)
  · exact good_sound (a := 3846) (b := 61665) sub' (by decide)
  · exact good_sound (a := 958) (b := 28737) sub' (by decide)
  · exact good_sound (a := 3846) (b := 61665) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 958) (b := 31745) sub' (by decide)
  · exact good_sound (a := 958) (b := 30721) sub' (by decide)
  · exact good_sound (a := 958) (b := 28673) sub' (by decide)
  · exact good_sound (a := 958) (b := 28673) sub' (by decide)
  · exact good_sound (a := 958) (b := 28673) sub' (by decide)
  · exact good_sound (a := 3846) (b := 61665) sub' (by decide)

private def g_s5 : Graph := extend g_0 11 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 11 (extend g_s5 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 15 (extend g_s5 4 3) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 13

private def g_s7 : Graph := extend g_s6 12 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 24 (extend g_s7 9 0) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 28 (extend g_s8 2 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4024) (b := 28679) sub' (by decide)
  · exact good_sound (a := 4024) (b := 28679) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4008) (b := 28695) sub' (by decide)
  · exact good_sound (a := 932) (b := 28699) sub' (by decide)
  · exact good_sound (a := 964) (b := 28699) sub' (by decide)
  · exact good_sound (a := 900) (b := 28795) sub' (by decide)
  · exact good_sound (a := 772) (b := 61691) sub' (by decide)
  · exact good_sound (a := 772) (b := 61691) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 28 _ sub' cert_4
  · exact good_sound (a := 4024) (b := 28679) sub' (by decide)
  · exact good_sound (a := 9124) (b := 20507) sub' (by decide)
  · exact good_sound (a := 49924) (b := 12539) sub' (by decide)
  · exact good_sound (a := 33540) (b := 28923) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 33 (extend g_s7 9 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 24 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 952) (b := 31751) sub' (by decide)
  · exact good_sound (a := 944) (b := 31751) sub' (by decide)
  · exact good_sound (a := 928) (b := 31775) sub' (by decide)
  · exact good_sound (a := 960) (b := 31775) sub' (by decide)
  · exact good_sound (a := 896) (b := 31871) sub' (by decide)
  · exact good_sound (a := 768) (b := 64767) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3000) (b := 29703) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_5
  · exact good_sound (a := 9120) (b := 23583) sub' (by decide)
  · exact good_sound (a := 49920) (b := 15615) sub' (by decide)
  · exact good_sound (a := 33536) (b := 31999) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 61200) (b := 4335) sub' (by decide)
  · exact good_sound (a := 61200) (b := 4335) sub' (by decide)
  · exact good_sound (a := 954) (b := 7172) sub' (by decide)
  · exact good_sound (a := 61200) (b := 4335) sub' (by decide)
  · exact good_sound (a := 942) (b := 4112) sub' (by decide)
  · exact good_sound (a := 61200) (b := 4335) sub' (by decide)
  · exact good_sound (a := 61200) (b := 4335) sub' (by decide)
  · exact good_sound (a := 61200) (b := 4335) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 27921) (b := 4846) sub' (by decide)
  · exact good_sound (a := 958) (b := 7168) sub' (by decide)
  · exact good_sound (a := 958) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 27921) (b := 37614) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3345) (b := 62190) sub' (by decide)
  · exact sound deg 5 11 _ sub' cert_1
  · exact good_sound (a := 3860) (b := 61675) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 53072) (b := 12463) sub' (by decide)
  · exact good_sound (a := 3984) (b := 28783) sub' (by decide)
  · exact good_sound (a := 3856) (b := 61679) sub' (by decide)
  · exact good_sound (a := 3856) (b := 61679) sub' (by decide)
  · exact good_sound (a := 3856) (b := 61679) sub' (by decide)
  · exact good_sound (a := 3856) (b := 61679) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 53008) (b := 12527) sub' (by decide)
  · exact good_sound (a := 36624) (b := 28911) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3329) (b := 62206) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 3844) (b := 61691) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 4000) (b := 28703) sub' (by decide)
  · exact good_sound (a := 4032) (b := 28703) sub' (by decide)
  · exact good_sound (a := 3968) (b := 28799) sub' (by decide)
  · exact good_sound (a := 3840) (b := 61695) sub' (by decide)
  · exact good_sound (a := 3840) (b := 61695) sub' (by decide)
  · exact good_sound (a := 3840) (b := 61695) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12192) (b := 20511) sub' (by decide)
  · exact good_sound (a := 52992) (b := 12543) sub' (by decide)
  · exact good_sound (a := 36608) (b := 28927) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29854

theorem PEqualNP.Outside.L_lib_29854 : let N : List (List ℕ) := [[1, 8], [2, 3], [3, 10], [4, 5], [5, 12], [6, 7], [7, 14], [0, 9], [9, 10], [1, 10], [11, 12], [3, 12], [13, 14], [5, 14], [0, 15], [7, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29854.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

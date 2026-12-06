import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29765

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 13 ∧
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
  a.testBit 4 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 51, 7, 51, 52, 53, 54, 55, 24, 51, 48, 51]), (14, [0, 0, 56, 57, 58, 58, 58, 59, 60, 61, 62, 63, 64, 2, 0]), (5, [65, 66, 67, 68, 69, 0, 0, 65, 70, 71, 72, 73, 74, 0, 3]), (6, [0, 4, 75, 76, 77, 77, 0, 78, 79, 80, 81, 82, 83, 84, 0]), (10, [85, 5, 85, 0, 0, 86, 87, 85, 85, 85, 0, 88, 89, 85, 90]), (9, [91, 0, 0, 92, 93, 93, 94, 91, 91, 0, 6, 95, 96, 91, 97]), (2, [98, 99, 0, 0, 100, 101, 99, 98, 98, 98, 0, 102, 103, 98, 104]), (14, [0, 0, 105, 106, 107, 8, 107, 108, 109, 110, 111, 112, 107, 20, 0]), (12, [113, 114, 115, 116, 117, 0, 0, 118, 119, 120, 121, 122, 0, 9, 19]), (10, [123, 123, 123, 0, 0, 124, 10, 123, 123, 123, 0, 125, 126, 123, 17]), (4, [127, 128, 129, 130, 0, 0, 11, 131, 132, 133, 134, 135, 0, 14, 136]), (11, [137, 137, 137, 137, 0, 0, 12, 137, 137, 137, 137, 0, 138, 137, 13]), (5, [139, 140, 141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 0, 150]), (5, [139, 140, 141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 0, 151]), (11, [137, 137, 137, 137, 0, 0, 15, 137, 137, 137, 137, 0, 138, 137, 16]), (5, [139, 140, 141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 0, 150]), (5, [139, 140, 141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 0, 151]), (6, [0, 152, 153, 154, 155, 155, 0, 156, 157, 158, 159, 160, 161, 18, 0]), (5, [162, 163, 164, 142, 165, 0, 0, 166, 167, 168, 169, 148, 170, 0, 171]), (6, [0, 172, 153, 173, 174, 175, 0, 176, 177, 178, 159, 179, 174, 180, 0]), (5, [65, 181, 182, 183, 184, 0, 0, 185, 186, 187, 188, 189, 190, 0, 21]), (6, [0, 22, 191, 192, 193, 23, 0, 194, 195, 196, 197, 198, 199, 200, 0]), (11, [201, 202, 201, 201, 0, 0, 203, 201, 201, 201, 201, 0, 204, 201, 205]), (10, [206, 206, 206, 0, 0, 124, 207, 206, 206, 206, 0, 125, 208, 206, 155]), (14, [0, 0, 209, 210, 107, 25, 107, 211, 212, 213, 111, 32, 107, 44, 0]), (12, [113, 114, 214, 215, 117, 0, 0, 118, 119, 120, 121, 216, 0, 26, 31]), (3, [217, 217, 217, 0, 0, 218, 27, 217, 217, 217, 217, 0, 219, 217, 29]), (5, [220, 221, 222, 28, 223, 0, 0, 224, 225, 226, 227, 228, 229, 0, 230]), (10, [142, 142, 142, 0, 0, 124, 142, 142, 142, 142, 0, 125, 231, 142, 142]), (6, [0, 232, 233, 234, 235, 235, 0, 236, 237, 238, 239, 240, 241, 30, 0]), (5, [242, 243, 164, 244, 223, 0, 0, 245, 246, 247, 227, 228, 229, 0, 171]), (6, [0, 248, 249, 234, 174, 175, 0, 250, 251, 252, 159, 253, 174, 180, 0])]
private def br_1 : List (Nat × List Nat) := [(3, [254, 254, 254, 0, 0, 255, 33, 254, 254, 254, 254, 0, 35, 254, 42]), (5, [220, 221, 222, 34, 223, 0, 0, 224, 225, 226, 227, 228, 229, 0, 256]), (10, [142, 142, 142, 0, 0, 257, 142, 142, 142, 142, 0, 125, 231, 142, 142]), (4, [258, 259, 260, 261, 0, 0, 262, 263, 264, 265, 266, 267, 0, 36, 268]), (5, [269, 270, 271, 37, 272, 0, 0, 273, 274, 275, 276, 277, 38, 0, 278]), (10, [142, 142, 142, 0, 0, 257, 142, 142, 142, 142, 0, 125, 231, 142, 142]), (10, [170, 170, 170, 0, 0, 257, 170, 170, 170, 170, 0, 125, 39, 170, 170]), (11, [149, 149, 149, 149, 0, 0, 149, 149, 149, 149, 149, 0, 40, 149, 149]), (12, [279, 279, 279, 279, 117, 0, 0, 279, 279, 279, 279, 280, 0, 279, 41]), (6, [0, 281, 282, 283, 284, 284, 0, 285, 286, 287, 288, 289, 174, 290, 0]), (6, [0, 232, 233, 234, 235, 235, 0, 236, 237, 238, 239, 240, 241, 43, 0]), (5, [242, 243, 164, 244, 223, 0, 0, 245, 246, 247, 227, 228, 229, 0, 291]), (5, [292, 66, 182, 183, 184, 0, 0, 293, 294, 295, 188, 189, 190, 0, 45]), (3, [296, 46, 296, 0, 0, 218, 297, 296, 296, 296, 296, 0, 298, 296, 47]), (6, [0, 299, 300, 299, 301, 301, 0, 302, 303, 304, 305, 306, 307, 308, 0]), (6, [0, 232, 233, 309, 235, 235, 0, 236, 237, 238, 239, 240, 241, 308, 0]), (14, [0, 0, 56, 57, 58, 58, 58, 59, 60, 61, 62, 63, 64, 49, 0]), (5, [292, 66, 67, 68, 69, 0, 0, 293, 294, 295, 72, 73, 74, 0, 50]), (6, [0, 310, 75, 76, 77, 77, 0, 78, 79, 80, 81, 82, 83, 308, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(20562, 12205), (20690, 12077), (20818, 11949), (21074, 11693), (21586, 11181), (16508, 9091), (16504, 9091), (16496, 9091), (16636, 8963), (16764, 8835), (17020, 8579), (17520, 9091), (18544, 9091), (20592, 9091), (179, 24640), (58, 24640), (60, 25539), (56, 25539), (48, 25539), (307, 24640), (563, 24640), (1072, 25539), (2096, 25539), (4144, 25539), (124, 9091), (120, 9091), (112, 9091), (252, 8963), (380, 8835), (636, 8579), (1136, 9091), (2160, 9091)]
private def lf_1 : List (Nat × Nat) := [(4208, 9091), (16563, 8256), (122, 10117), (4186, 26533), (16442, 10181), (4186, 28581), (16442, 14277), (122, 26501), (122, 9089), (17337, 9286), (16945, 9286), (16442, 9153), (19377, 9286), (21425, 9286), (122, 25473), (122, 9093), (18353, 8262), (4182, 28585), (4186, 25509), (4186, 27557), (18353, 12358), (122, 25477), (20572, 9123), (20568, 9123), (20560, 12207), (20700, 8995), (20828, 8867), (21084, 8611), (21584, 11183), (22608, 9123), (4251, 24672), (4122, 24672)]
private def lf_2 : List (Nat × Nat) := [(4124, 25571), (4120, 25571), (4112, 28655), (4250, 24672), (4378, 24672), (4634, 24672), (5136, 27631), (6160, 25571), (16496, 10119), (20570, 10149), (20570, 12197), (16496, 14215), (155, 24672), (26, 26597), (28, 25571), (24, 26599), (154, 26469), (282, 26341), (538, 26085), (1040, 27631), (2064, 26599), (16410, 10181), (16496, 12175), (16496, 16271), (1205, 26698), (50, 28621), (1076, 27595), (56, 26567), (48, 28623), (178, 28493), (306, 28365), (562, 28109)]
private def lf_3 : List (Nat × Nat) := [(1072, 27599), (2096, 26567), (4144, 28623), (16432, 12239), (16432, 10183), (114, 26501), (4188, 9123), (120, 26503), (112, 26503), (242, 26373), (370, 26245), (626, 25989), (5200, 11183), (2160, 26503), (4208, 26503), (179, 8256), (50, 26565), (60, 8256), (48, 26567), (178, 26437), (306, 26309), (562, 26053), (1072, 8256), (4144, 26567), (16432, 8256), (20637, 8290), (4184, 9123), (4176, 12207), (20635, 8288), (4316, 8995), (4444, 8867), (4700, 8611)]
private def lf_4 : List (Nat × Nat) := [(6224, 9123), (20635, 8256), (50, 24640), (60, 24640), (56, 24640), (48, 24640), (178, 24640), (306, 24640), (562, 24640), (1072, 24640), (2096, 24640), (4144, 24640), (4188, 25507), (4184, 25507), (4176, 28591), (4316, 25379), (4444, 25251), (4700, 24995), (5200, 27567), (6224, 25507), (16434, 12352), (16434, 8256), (114, 12173), (17589, 10314), (16434, 12237), (16434, 16333), (114, 28557), (112, 10119), (16434, 10181), (16434, 14277), (20572, 11171), (20568, 11171)]
private def lf_5 : List (Nat × Nat) := [(20700, 11043), (20828, 10915), (21084, 10659), (4124, 27619), (4120, 27619), (6160, 24672), (16496, 10127), (22610, 10157), (16496, 14223), (1205, 24650), (2098, 26573), (1076, 25547), (48, 26575), (2226, 26445), (2354, 26317), (2610, 26061), (1072, 25551), (2096, 26575), (4144, 26575), (16432, 10191), (56, 30663), (2162, 26509), (1140, 25483), (4184, 11171), (112, 26511), (2290, 26381), (2418, 26253), (2674, 25997), (1136, 25487), (2160, 26511), (4208, 26511), (187, 8256)]
private def lf_6 : List (Nat × Nat) := [(58, 8256), (56, 8256), (186, 8256), (314, 8256), (570, 8256), (20637, 10338), (4188, 11171), (4316, 11043), (4444, 10915), (4700, 10659), (20635, 10336), (18544, 10127), (22608, 10159), (18480, 10191), (22608, 10151), (155, 26720), (26, 26720), (28, 27619), (24, 27619), (18512, 14255), (154, 26720), (282, 26720), (538, 26720), (1040, 31727), (2064, 30703), (18448, 14319), (1205, 28746), (2098, 30669), (1076, 29643), (48, 30671), (2226, 30541), (2354, 30413)]
private def lf_7 : List (Nat × Nat) := [(2610, 30157), (1072, 29647), (2096, 30671), (18480, 14287), (18544, 14223), (16506, 16261), (122, 32645), (124, 31619), (120, 32647), (112, 32655), (250, 32517), (378, 32389), (634, 32133), (1136, 31631), (2160, 30607), (4144, 8256), (18480, 8256), (187, 24640), (186, 24640), (314, 24640), (570, 24640), (18546, 10125), (18482, 10189), (18482, 14285), (17589, 8266), (1140, 9099), (112, 10127), (1268, 8971), (1396, 8843), (1652, 8587), (1136, 9103), (2160, 10127)]
private def lf_8 : List (Nat × Nat) := [(4208, 10127), (16571, 8256), (4184, 27555), (16573, 8258)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 51 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 51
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

private def g_s1 : Graph := extend g_0 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 14 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16508) (b := 9091) sub' (by decide)
  · exact good_sound (a := 16504) (b := 9091) sub' (by decide)
  · exact good_sound (a := 16496) (b := 9091) sub' (by decide)
  · exact good_sound (a := 16496) (b := 9091) sub' (by decide)
  · exact good_sound (a := 16496) (b := 9091) sub' (by decide)
  · exact good_sound (a := 16636) (b := 8963) sub' (by decide)
  · exact good_sound (a := 16764) (b := 8835) sub' (by decide)
  · exact good_sound (a := 17020) (b := 8579) sub' (by decide)
  · exact good_sound (a := 17520) (b := 9091) sub' (by decide)
  · exact good_sound (a := 18544) (b := 9091) sub' (by decide)
  · exact good_sound (a := 20592) (b := 9091) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact absurd rfl hne

private def g_s2 : Graph := extend g_0 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 8 (extend g_s2 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 20 (extend g_s2 14 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20572) (b := 9123) sub' (by decide)
  · exact good_sound (a := 20568) (b := 9123) sub' (by decide)
  · exact good_sound (a := 20560) (b := 12207) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_1
  · exact good_sound (a := 20560) (b := 12207) sub' (by decide)
  · exact good_sound (a := 20700) (b := 8995) sub' (by decide)
  · exact good_sound (a := 20828) (b := 8867) sub' (by decide)
  · exact good_sound (a := 21084) (b := 8611) sub' (by decide)
  · exact good_sound (a := 21584) (b := 11183) sub' (by decide)
  · exact good_sound (a := 22608) (b := 9123) sub' (by decide)
  · exact good_sound (a := 20560) (b := 12207) sub' (by decide)
  · exact sound deg 4 20 _ sub' cert_2
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_0 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 25 (extend g_s3 14 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 33 (extend g_s4 3 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 36 (extend g_s5 4 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 155) (b := 26720) sub' (by decide)
  · exact good_sound (a := 26) (b := 26720) sub' (by decide)
  · exact good_sound (a := 28) (b := 27619) sub' (by decide)
  · exact good_sound (a := 24) (b := 27619) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 18512) (b := 14255) sub' (by decide)
  · exact good_sound (a := 154) (b := 26720) sub' (by decide)
  · exact good_sound (a := 282) (b := 26720) sub' (by decide)
  · exact good_sound (a := 538) (b := 26720) sub' (by decide)
  · exact good_sound (a := 1040) (b := 31727) sub' (by decide)
  · exact good_sound (a := 2064) (b := 30703) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 36 _ sub' cert_5
  · exact good_sound (a := 18448) (b := 14319) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 42 (extend g_s4 3 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18544) (b := 10127) sub' (by decide)
  · exact good_sound (a := 18544) (b := 10127) sub' (by decide)
  · exact good_sound (a := 18544) (b := 10127) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 22608) (b := 10159) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_4
  · exact good_sound (a := 18544) (b := 10127) sub' (by decide)
  · exact good_sound (a := 18544) (b := 10127) sub' (by decide)
  · exact good_sound (a := 18544) (b := 10127) sub' (by decide)
  · exact good_sound (a := 18544) (b := 10127) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 18544) (b := 10127) sub' (by decide)
  · exact sound deg 3 42 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 44 (extend g_s3 14 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20572) (b := 11171) sub' (by decide)
  · exact good_sound (a := 20568) (b := 11171) sub' (by decide)
  · exact good_sound (a := 20560) (b := 12207) sub' (by decide)
  · exact sound deg 5 25 _ sub' cert_3
  · exact good_sound (a := 20560) (b := 12207) sub' (by decide)
  · exact good_sound (a := 20700) (b := 11043) sub' (by decide)
  · exact good_sound (a := 20828) (b := 10915) sub' (by decide)
  · exact good_sound (a := 21084) (b := 10659) sub' (by decide)
  · exact good_sound (a := 21584) (b := 11183) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 20560) (b := 12207) sub' (by decide)
  · exact sound deg 4 44 _ sub' cert_7
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 48 (extend g_0 1 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20562) (b := 12205) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 20562) (b := 12205) sub' (by decide)
  · exact good_sound (a := 20690) (b := 12077) sub' (by decide)
  · exact good_sound (a := 20818) (b := 11949) sub' (by decide)
  · exact good_sound (a := 21074) (b := 11693) sub' (by decide)
  · exact good_sound (a := 21586) (b := 11181) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 20562) (b := 12205) sub' (by decide)
  · exact sound deg 4 48 _ sub' cert_8
  · exact good_sound (a := 20562) (b := 12205) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29765

theorem PEqualNP.Outside.L_lib_29765 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29765.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

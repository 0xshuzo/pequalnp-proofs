import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30277

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [11, 12], [5, 6], [6, 13], [0, 14], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 13 ∧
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
  a.testBit 5 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [43, 1, 43, 12, 0, 0, 0, 43, 43, 22, 43, 44, 45, 43, 31]), (5, [2, 46, 3, 47, 5, 0, 0, 48, 49, 50, 6, 51, 52, 0, 53]), (14, [0, 0, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 58, 0]), (9, [65, 65, 0, 0, 66, 4, 65, 65, 65, 0, 67, 68, 69, 65, 65]), (12, [70, 70, 71, 70, 0, 0, 70, 70, 70, 70, 71, 70, 0, 70, 70]), (12, [72, 72, 72, 72, 0, 0, 72, 72, 72, 72, 72, 72, 0, 72, 72]), (2, [73, 74, 0, 0, 75, 7, 74, 73, 73, 74, 0, 76, 77, 73, 74]), (12, [78, 78, 78, 78, 0, 0, 78, 78, 78, 78, 8, 78, 0, 78, 78]), (8, [79, 0, 0, 80, 81, 9, 82, 79, 0, 83, 80, 80, 80, 79, 82]), (9, [84, 71, 0, 0, 85, 71, 71, 86, 87, 0, 10, 88, 89, 84, 71]), (10, [90, 91, 90, 0, 0, 92, 11, 90, 90, 93, 0, 94, 95, 90, 96]), (14, [0, 0, 97, 55, 98, 57, 57, 99, 100, 101, 102, 103, 104, 105, 0]), (5, [13, 46, 16, 47, 17, 0, 0, 48, 49, 50, 18, 51, 52, 0, 53]), (9, [14, 106, 0, 0, 107, 108, 106, 109, 110, 0, 111, 112, 113, 106, 106]), (14, [0, 0, 114, 115, 115, 57, 116, 117, 118, 15, 119, 115, 115, 116, 0]), (1, [120, 0, 0, 121, 122, 120, 123, 120, 124, 0, 125, 126, 127, 123, 123]), (9, [65, 65, 0, 0, 66, 108, 65, 65, 65, 0, 67, 68, 69, 65, 65]), (12, [72, 72, 72, 72, 0, 0, 72, 72, 72, 72, 72, 72, 0, 72, 72]), (2, [73, 74, 0, 0, 75, 19, 74, 73, 73, 74, 0, 76, 77, 73, 74]), (8, [79, 0, 0, 128, 128, 20, 82, 79, 0, 129, 130, 128, 128, 79, 82]), (9, [84, 108, 0, 0, 131, 108, 108, 132, 133, 0, 21, 134, 135, 84, 108]), (10, [90, 136, 90, 0, 0, 92, 136, 90, 90, 136, 0, 137, 138, 90, 136]), (1, [23, 0, 0, 139, 25, 140, 140, 141, 142, 0, 27, 143, 144, 30, 140]), (5, [24, 46, 145, 47, 146, 0, 0, 48, 49, 147, 148, 51, 52, 0, 53]), (14, [0, 0, 120, 120, 120, 57, 149, 150, 151, 120, 120, 120, 120, 149, 0]), (5, [122, 46, 152, 47, 26, 0, 0, 48, 49, 153, 154, 51, 52, 0, 53]), (12, [72, 72, 72, 72, 0, 0, 72, 72, 72, 72, 72, 72, 0, 72, 72]), (10, [90, 155, 90, 0, 0, 155, 155, 90, 90, 28, 0, 156, 157, 90, 155]), (5, [125, 46, 158, 47, 159, 0, 0, 48, 49, 160, 29, 51, 52, 0, 53]), (9, [84, 84, 0, 0, 131, 93, 84, 84, 84, 0, 93, 161, 89, 84, 84]), (5, [123, 46, 145, 47, 146, 0, 0, 48, 49, 147, 148, 51, 52, 0, 53]), (5, [32, 46, 33, 47, 36, 0, 0, 48, 49, 50, 37, 51, 52, 0, 53])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 162, 163, 164, 165, 166, 0, 167, 168, 169, 170, 171, 172, 173, 0]), (6, [0, 162, 34, 164, 174, 166, 0, 175, 176, 169, 177, 178, 179, 180, 0]), (9, [65, 65, 0, 0, 66, 35, 65, 65, 65, 0, 67, 68, 69, 65, 65]), (12, [70, 70, 71, 70, 0, 0, 70, 70, 70, 70, 71, 70, 0, 70, 70]), (12, [72, 72, 72, 72, 0, 0, 72, 72, 72, 72, 72, 72, 0, 72, 72]), (2, [73, 74, 0, 0, 75, 38, 74, 73, 73, 74, 0, 76, 77, 73, 74]), (6, [0, 162, 181, 164, 182, 166, 0, 183, 184, 169, 39, 185, 186, 187, 0]), (12, [188, 188, 188, 188, 0, 0, 78, 188, 188, 188, 40, 188, 0, 188, 189]), (8, [190, 0, 0, 80, 191, 41, 82, 190, 0, 83, 80, 192, 193, 190, 194]), (9, [195, 195, 0, 0, 196, 71, 71, 195, 195, 0, 42, 197, 198, 195, 199]), (10, [90, 200, 201, 0, 0, 92, 202, 203, 204, 205, 0, 206, 207, 90, 96])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(19050, 9621), (21098, 11669), (19050, 13717), (2602, 26069), (2088, 26583), (2730, 25941), (2858, 25813), (2600, 26071), (2080, 30687), (4128, 28639), (18986, 9685), (2731, 25684), (18536, 10135), (2223, 24656), (16480, 16287), (2223, 24640), (2859, 25812), (2731, 25940), (19048, 9623), (2223, 25680), (4271, 26704), (2223, 28752), (2092, 25539), (2092, 25555), (2092, 26579), (4140, 27603), (2092, 29651), (1076, 31691), (16994, 15757), (48, 32719), (19050, 8581), (1072, 25543)]
private def lf_1 : List (Nat × Nat) := [(3112, 25559), (5160, 27607), (3112, 29655), (1072, 31695), (16486, 8577), (16486, 15753), (3112, 25041), (1072, 25025), (16486, 16265), (1072, 25539), (17010, 15757), (17122, 15629), (17250, 15501), (19042, 13709), (3112, 29651), (19050, 9605), (1570, 31197), (1056, 31711), (1568, 31199), (3104, 29663), (19050, 13701), (17954, 14813), (16484, 16283), (16496, 16271), (16612, 16155), (16736, 16031), (18016, 14751), (17504, 15263), (18528, 14239), (20576, 12191), (1072, 24640), (2221, 25154)]
private def lf_2 : List (Nat × Nat) := [(2221, 25170), (16994, 15773), (2349, 25282), (2221, 25410), (2221, 26194), (4269, 27218), (2221, 29266), (675, 31836), (675, 30808), (675, 24640), (803, 31964), (675, 32092), (675, 31832), (163, 32348), (2219, 26196), (2221, 24658), (2221, 24642), (419, 32348), (2221, 25682), (2211, 30300), (4259, 28252), (16486, 14745), (16486, 15257), (16486, 15769), (3112, 25555), (17122, 15645), (17250, 15517), (19042, 13725), (21090, 11677), (18018, 14749), (20066, 12701), (22114, 10653)]
private def lf_3 : List (Nat × Nat) := [(18538, 10133), (16482, 16285), (16610, 16157), (16738, 16029), (18530, 14237), (20578, 12189), (2092, 25027), (48, 25027), (2604, 25027), (1072, 25027), (163, 24640), (291, 32476), (163, 32604), (2092, 25043), (2604, 25043), (3112, 25043), (17506, 15261), (19554, 13213), (21602, 11165), (2092, 26067), (48, 26567), (2604, 26067), (5160, 27603), (2666, 26005), (2731, 9300), (2152, 26519), (2223, 8272), (96, 32671), (2859, 9428), (2731, 9556), (2664, 26007), (2223, 9296)]
private def lf_4 : List (Nat × Nat) := [(4271, 10320), (2223, 12368), (2223, 8256), (2092, 8272), (2794, 25877), (2922, 25749), (2092, 9296), (4140, 10320), (2092, 12368), (2092, 8256), (100, 31643), (3112, 8272), (228, 31515), (356, 31387), (2144, 30623), (4192, 28575), (1072, 8256), (1136, 15247), (1136, 31631), (1136, 8577), (3176, 24977), (5224, 27025), (3176, 29073), (1136, 24961), (1136, 9091), (3176, 25491), (5224, 27539), (3176, 29587), (1136, 25475), (1634, 31133), (1124, 31643), (1120, 31647)]
private def lf_5 : List (Nat × Nat) := [(1252, 31515), (1376, 31391), (1632, 31135), (3168, 29599), (5216, 27551)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 43 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 43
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

private def g_s1 : Graph := extend g_0 4 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 3 (extend g_s1 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 5 (extend g_s1 5 4) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 7 (extend g_s2 2 5) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19050) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1072) (b := 25543) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3112) (b := 25559) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_3
  · exact good_sound (a := 1072) (b := 25543) sub' (by decide)
  · exact good_sound (a := 19050) (b := 8581) sub' (by decide)
  · exact good_sound (a := 19050) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1072) (b := 25543) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5160) (b := 27607) sub' (by decide)
  · exact good_sound (a := 3112) (b := 29655) sub' (by decide)
  · exact good_sound (a := 19050) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1072) (b := 25543) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 2602) (b := 26069) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_1
  · exact good_sound (a := 2088) (b := 26583) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2730) (b := 25941) sub' (by decide)
  · exact good_sound (a := 2858) (b := 25813) sub' (by decide)
  · exact good_sound (a := 2600) (b := 26071) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2080) (b := 30687) sub' (by decide)
  · exact good_sound (a := 4128) (b := 28639) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18986) (b := 9685) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 12 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 22 (extend g_0 4 9) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 32 (extend g_s3 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 33 (extend g_s3 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 36 (extend g_s3 5 4) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 38 (extend g_s4 2 5) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19050) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1072) (b := 25543) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3112) (b := 25559) sub' (by decide)
  · exact sound deg 6 38 _ sub' cert_9
  · exact good_sound (a := 1072) (b := 25543) sub' (by decide)
  · exact good_sound (a := 19050) (b := 8581) sub' (by decide)
  · exact good_sound (a := 19050) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1072) (b := 25543) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5160) (b := 27607) sub' (by decide)
  · exact good_sound (a := 3112) (b := 29655) sub' (by decide)
  · exact good_sound (a := 19050) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1072) (b := 25543) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 32 _ sub' cert_6
  · exact good_sound (a := 2602) (b := 26069) sub' (by decide)
  · exact sound deg 4 33 _ sub' cert_7
  · exact good_sound (a := 2088) (b := 26583) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2730) (b := 25941) sub' (by decide)
  · exact good_sound (a := 2858) (b := 25813) sub' (by decide)
  · exact good_sound (a := 2600) (b := 26071) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2080) (b := 30687) sub' (by decide)
  · exact good_sound (a := 4128) (b := 28639) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18986) (b := 9685) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19050) (b := 9621) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 19050) (b := 9621) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19050) (b := 9621) sub' (by decide)
  · exact good_sound (a := 19050) (b := 9621) sub' (by decide)
  · exact sound deg 5 22 _ sub' cert_5
  · exact good_sound (a := 19050) (b := 9621) sub' (by decide)
  · exact good_sound (a := 21098) (b := 11669) sub' (by decide)
  · exact good_sound (a := 19050) (b := 13717) sub' (by decide)
  · exact good_sound (a := 19050) (b := 9621) sub' (by decide)
  · exact node_3 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30277

theorem PEqualNP.Outside.L_lib_30277 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [11, 12], [5, 6], [6, 13], [0, 14], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30277.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

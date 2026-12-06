import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29880

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 15 ∧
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
  a.testBit 5 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [28, 0, 0, 29, 1, 28, 2, 28, 30, 0, 15, 31, 32, 16, 28, 25]), (10, [33, 34, 34, 0, 0, 33, 35, 36, 37, 38, 0, 39, 40, 41, 33, 34]), (14, [0, 42, 43, 44, 45, 46, 0, 47, 48, 49, 50, 51, 52, 53, 0, 3]), (12, [4, 54, 54, 54, 0, 0, 55, 56, 57, 58, 54, 54, 0, 59, 60, 54]), (1, [5, 0, 0, 0, 61, 7, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]), (6, [0, 6, 72, 73, 74, 75, 0, 76, 77, 78, 79, 80, 81, 82, 83, 0]), (13, [84, 85, 85, 85, 85, 0, 0, 86, 87, 84, 85, 85, 85, 0, 88, 85]), (15, [0, 0, 89, 90, 91, 8, 92, 93, 94, 95, 96, 97, 98, 99, 100, 0]), (5, [9, 101, 102, 103, 104, 0, 0, 105, 106, 107, 108, 109, 110, 111, 0, 12]), (6, [0, 112, 113, 10, 74, 75, 0, 114, 115, 78, 79, 80, 11, 82, 83, 0]), (13, [116, 117, 117, 117, 117, 0, 0, 86, 87, 116, 117, 117, 117, 0, 118, 117]), (13, [119, 117, 117, 117, 117, 0, 0, 86, 87, 119, 117, 117, 117, 0, 118, 117]), (6, [0, 112, 113, 13, 74, 75, 0, 114, 115, 78, 79, 80, 14, 82, 83, 0]), (13, [116, 85, 85, 85, 85, 0, 0, 86, 87, 116, 85, 85, 85, 0, 88, 85]), (13, [119, 119, 119, 119, 119, 0, 0, 119, 119, 119, 119, 119, 85, 0, 120, 119]), (2, [121, 122, 0, 0, 123, 121, 124, 125, 126, 127, 0, 128, 129, 130, 121, 122]), (10, [33, 131, 131, 0, 0, 33, 132, 133, 134, 38, 0, 39, 40, 17, 33, 131]), (4, [18, 135, 136, 135, 0, 0, 137, 138, 139, 140, 136, 135, 135, 0, 20, 135]), (6, [0, 141, 142, 143, 19, 144, 0, 145, 146, 147, 148, 149, 150, 151, 152, 0]), (12, [74, 74, 74, 74, 0, 0, 55, 74, 74, 74, 74, 74, 0, 59, 153, 74]), (5, [154, 155, 156, 157, 158, 0, 0, 159, 160, 161, 162, 163, 164, 165, 0, 21]), (14, [0, 166, 167, 166, 166, 46, 0, 168, 169, 170, 167, 166, 166, 22, 0, 166]), (12, [171, 172, 173, 172, 0, 0, 174, 175, 176, 58, 173, 172, 0, 59, 23, 172]), (6, [0, 177, 178, 179, 153, 180, 0, 181, 182, 183, 184, 185, 186, 187, 24, 0]), (13, [188, 188, 188, 188, 188, 0, 0, 188, 188, 188, 188, 188, 188, 0, 189, 188]), (6, [0, 190, 191, 192, 193, 194, 0, 195, 196, 26, 197, 198, 199, 200, 201, 0]), (1, [202, 0, 0, 0, 203, 27, 204, 205, 206, 65, 207, 208, 209, 210, 211, 212]), (12, [213, 172, 213, 172, 0, 0, 214, 175, 215, 58, 213, 172, 0, 216, 217, 172])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(17057, 48222), (19369, 42070), (17313, 48222), (19361, 46174), (21409, 44126), (17829, 47194), (1009, 33798), (17329, 33862), (881, 33926), (753, 34054), (18341, 47194), (19877, 45146), (21925, 43098), (17329, 42054), (18478, 33729), (18476, 33729), (18472, 42967), (16432, 33729), (16416, 49119), (18606, 33601), (18734, 33473), (18986, 42453), (17456, 33729), (18464, 47071), (20512, 45023), (24608, 33729), (737, 39950), (17845, 38986), (865, 40078), (737, 40206), (1525, 39434), (17845, 47178)]
private def lf_1 : List (Nat × Nat) := [(737, 56334), (18861, 41042), (18861, 32834), (865, 32898), (737, 33026), (2541, 33282), (18861, 42066), (20909, 43090), (18861, 45138), (18861, 41026), (737, 49154), (737, 32770), (2156, 33667), (2152, 33667), (112, 40847), (96, 40847), (736, 40207), (864, 40079), (608, 40335), (1136, 39823), (2144, 38799), (4192, 33667), (8288, 40847), (16480, 40847), (2154, 42901), (737, 48158), (865, 48286), (737, 48414), (737, 64542), (16547, 48220), (16547, 47192), (16547, 41040)]
private def lf_2 : List (Nat × Nat) := [(16547, 32832), (16675, 48860), (16547, 48988), (16547, 48732), (16547, 48216), (16547, 47184), (16547, 45136), (16547, 41024), (227, 49152), (34, 49117), (2092, 33729), (2088, 42967), (48, 40911), (162, 48989), (290, 48861), (546, 48605), (1072, 39887), (2080, 47071), (4128, 45023), (8224, 40911), (98, 40845), (1140, 39819), (226, 40717), (354, 40589), (2152, 42903), (993, 48158), (993, 64542), (4192, 44959), (4192, 61343), (16805, 47194), (2033, 32774), (20393, 41046)]
private def lf_3 : List (Nat × Nat) := [(18353, 32838), (1905, 32902), (1777, 33030), (17317, 47194), (18853, 45146), (20901, 43098), (18353, 41030), (9185, 33798), (25505, 33862), (9057, 33926), (8929, 34054), (9701, 38938), (9185, 39966), (26021, 39002), (9573, 39578), (8929, 40222), (9701, 39450), (2154, 34709), (9316, 39835), (2152, 34711), (96, 40863), (2282, 34581), (2410, 34453), (8800, 40351), (9312, 39839), (2144, 38815), (4192, 36767), (8288, 40863), (16480, 40863), (112, 57231), (9637, 55386), (2094, 41921)]
private def lf_4 : List (Nat × Nat) := [(2092, 41921), (2088, 59351), (48, 42951), (2222, 41793), (2350, 41665), (8736, 56799), (1072, 41921), (2080, 63455), (4128, 61407), (8224, 57311), (9701, 55322), (9185, 56350), (9573, 55962), (8929, 56606), (9701, 55834), (24608, 40847), (1525, 38922), (9185, 39950), (24608, 40911), (1397, 39562), (8929, 40206), (2154, 51093), (1140, 56203), (2152, 51095), (96, 57247), (2282, 50965), (2410, 50837), (8800, 56735), (1136, 56207), (2144, 55199), (4192, 53151), (8288, 57247)]
private def lf_5 : List (Nat × Nat) := [(16480, 49055), (1525, 63498), (2158, 33665), (2156, 33665), (2152, 33665), (112, 33665), (96, 33665), (2286, 33537), (2414, 33409), (1136, 33665), (2144, 33665), (4192, 33665), (8288, 33665), (16480, 33665), (2668, 33155), (18861, 41554), (18861, 33346), (2413, 33410), (2797, 33026), (18861, 42578), (20909, 43602), (18861, 45650), (18861, 41538), (2668, 49539), (2541, 32770), (610, 40333), (17845, 39498), (1781, 39178), (17845, 47690), (610, 56717)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 28 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 28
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 9 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 6

private def g_s2 : Graph := extend g_s1 14 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s2 12 0) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 737) (b := 39950) sub' (by decide)
  · exact good_sound (a := 737) (b := 39950) sub' (by decide)
  · exact good_sound (a := 737) (b := 39950) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17845) (b := 38986) sub' (by decide)
  · exact good_sound (a := 865) (b := 40078) sub' (by decide)
  · exact good_sound (a := 737) (b := 40206) sub' (by decide)
  · exact good_sound (a := 1525) (b := 39434) sub' (by decide)
  · exact good_sound (a := 737) (b := 39950) sub' (by decide)
  · exact good_sound (a := 737) (b := 39950) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17845) (b := 47178) sub' (by decide)
  · exact good_sound (a := 737) (b := 56334) sub' (by decide)
  · exact good_sound (a := 737) (b := 39950) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 18478) (b := 33729) sub' (by decide)
  · exact good_sound (a := 18476) (b := 33729) sub' (by decide)
  · exact good_sound (a := 18472) (b := 42967) sub' (by decide)
  · exact good_sound (a := 16432) (b := 33729) sub' (by decide)
  · exact good_sound (a := 16416) (b := 49119) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18606) (b := 33601) sub' (by decide)
  · exact good_sound (a := 18734) (b := 33473) sub' (by decide)
  · exact good_sound (a := 18986) (b := 42453) sub' (by decide)
  · exact good_sound (a := 17456) (b := 33729) sub' (by decide)
  · exact good_sound (a := 18464) (b := 47071) sub' (by decide)
  · exact good_sound (a := 20512) (b := 45023) sub' (by decide)
  · exact good_sound (a := 24608) (b := 33729) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 15 (extend g_0 9 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 9 13

private def g_s4 : Graph := extend g_s3 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 18 (extend g_s4 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 20 (extend g_s4 4 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 18 _ sub' cert_3
  · exact good_sound (a := 9701) (b := 38938) sub' (by decide)
  · exact good_sound (a := 9185) (b := 39966) sub' (by decide)
  · exact good_sound (a := 9701) (b := 38938) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 26021) (b := 39002) sub' (by decide)
  · exact good_sound (a := 9573) (b := 39578) sub' (by decide)
  · exact good_sound (a := 8929) (b := 40222) sub' (by decide)
  · exact good_sound (a := 9701) (b := 39450) sub' (by decide)
  · exact good_sound (a := 9185) (b := 39966) sub' (by decide)
  · exact good_sound (a := 9701) (b := 38938) sub' (by decide)
  · exact good_sound (a := 9701) (b := 38938) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 20 _ sub' cert_4
  · exact good_sound (a := 9701) (b := 38938) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17829) (b := 47194) sub' (by decide)
  · exact good_sound (a := 9185) (b := 33798) sub' (by decide)
  · exact good_sound (a := 9185) (b := 33798) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17829) (b := 47194) sub' (by decide)
  · exact good_sound (a := 25505) (b := 33862) sub' (by decide)
  · exact good_sound (a := 9057) (b := 33926) sub' (by decide)
  · exact good_sound (a := 8929) (b := 34054) sub' (by decide)
  · exact good_sound (a := 18341) (b := 47194) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 19877) (b := 45146) sub' (by decide)
  · exact good_sound (a := 21925) (b := 43098) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 17829) (b := 47194) sub' (by decide)
  · exact good_sound (a := 9185) (b := 33798) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 25 (extend g_0 9 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17057) (b := 48222) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19369) (b := 42070) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 17057) (b := 48222) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 17057) (b := 48222) sub' (by decide)
  · exact good_sound (a := 17313) (b := 48222) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 15 _ sub' cert_2
  · exact good_sound (a := 19361) (b := 46174) sub' (by decide)
  · exact good_sound (a := 21409) (b := 44126) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 17057) (b := 48222) sub' (by decide)
  · exact sound deg 4 25 _ sub' cert_5

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29880

theorem PEqualNP.Outside.L_lib_29880 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29880.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

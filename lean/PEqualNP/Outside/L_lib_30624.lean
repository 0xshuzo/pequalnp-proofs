import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30624

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 3], [0, 5], [4, 6], [1, 5], [3, 8], [7, 9], [4, 8], [6, 11], [10, 12], [7, 11], [9, 14], [13, 15], [10, 14], [12, 17], [16, 18], [13, 17], [15, 20], [19, 21], [16, 20], [18, 23], [22, 23], [19, 23], [1, 21]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 21, 0, 1, 22, 23, 23, 23, 24, 25, 24, 26, 27, 26, 28, 29, 28, 30, 31, 30, 32, 33, 32]), (2, [0, 34, 0, 2, 35, 0, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36]), (4, [37, 0, 38, 39, 0, 0, 40, 41, 3, 42, 43, 44, 45, 46, 45, 47, 48, 47, 49, 50, 49, 51, 52, 51]), (5, [53, 54, 54, 0, 55, 0, 4, 56, 0, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57]), (3, [58, 59, 59, 0, 0, 60, 0, 5, 61, 62, 62, 62, 63, 64, 63, 65, 66, 65, 67, 68, 67, 69, 70, 69]), (7, [71, 72, 72, 71, 0, 72, 72, 0, 0, 73, 74, 6, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75]), (8, [76, 77, 77, 76, 76, 77, 0, 78, 0, 7, 79, 0, 80, 81, 80, 82, 83, 82, 84, 85, 84, 86, 87, 86]), (6, [88, 89, 89, 88, 90, 89, 0, 0, 91, 0, 8, 92, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93, 93]), (10, [94, 95, 95, 94, 94, 95, 95, 0, 94, 94, 0, 0, 96, 97, 9, 98, 99, 100, 101, 102, 101, 103, 104, 103]), (11, [105, 106, 106, 105, 105, 106, 106, 106, 105, 0, 107, 0, 10, 108, 0, 109, 109, 109, 109, 109, 109, 109, 109, 109]), (9, [110, 111, 111, 110, 110, 111, 111, 112, 110, 0, 0, 113, 0, 11, 114, 115, 115, 115, 116, 117, 116, 118, 119, 118]), (13, [120, 121, 121, 120, 120, 121, 121, 121, 120, 120, 0, 121, 121, 0, 0, 122, 123, 12, 124, 124, 124, 124, 124, 124]), (14, [125, 126, 126, 125, 125, 126, 126, 126, 125, 125, 125, 126, 0, 127, 0, 13, 128, 0, 129, 130, 129, 131, 132, 131]), (12, [133, 134, 134, 133, 133, 134, 134, 134, 133, 133, 135, 134, 0, 0, 136, 0, 14, 137, 138, 138, 138, 138, 138, 138]), (16, [139, 140, 140, 139, 139, 140, 140, 140, 139, 139, 139, 140, 140, 0, 139, 139, 0, 0, 141, 142, 15, 143, 144, 143]), (17, [145, 146, 146, 145, 145, 146, 146, 146, 145, 145, 145, 146, 146, 146, 145, 0, 147, 0, 16, 148, 0, 149, 149, 149]), (15, [150, 151, 151, 150, 150, 151, 151, 151, 150, 150, 150, 151, 151, 152, 150, 0, 0, 153, 0, 17, 154, 155, 156, 155]), (19, [157, 158, 158, 157, 157, 158, 158, 158, 157, 157, 157, 158, 158, 158, 157, 157, 0, 158, 158, 0, 0, 159, 160, 18]), (20, [161, 162, 162, 161, 161, 162, 162, 162, 161, 161, 161, 162, 162, 162, 161, 161, 161, 162, 0, 163, 0, 19, 164, 0]), (18, [165, 166, 166, 165, 165, 166, 166, 166, 165, 165, 165, 166, 166, 166, 165, 165, 167, 166, 0, 0, 168, 0, 20, 169]), (22, [170, 171, 171, 170, 170, 171, 171, 171, 170, 170, 170, 171, 171, 171, 170, 170, 170, 171, 171, 0, 170, 170, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(5, 16777210), (481, 26), (449, 62), (3585, 510), (1473, 62), (28673, 4094), (9665, 62), (229377, 32766), (75201, 62), (1835009, 262142), (599489, 62), (10485761, 2097150), (4793793, 62), (57, 6), (457, 22), (57, 16777158), (17, 16777198), (21, 16777162), (25, 16777190), (217, 16776998), (153, 16777062), (1689, 16775462), (1177, 16776038), (3609, 486), (28697, 4070), (9369, 16767846), (229401, 32742), (74905, 16702310), (1835033, 262118), (599193, 16178022), (10485785, 2097126), (4793497, 11983718)]
private def lf_1 : List (Nat × Nat) := [(49, 16777166), (473, 38), (457, 54), (3657, 182), (473, 16776742), (9, 16777206), (241, 14), (465, 46), (3849, 246), (3593, 502), (28681, 4086), (11785, 502), (229385, 32758), (77321, 502), (1835017, 262134), (601609, 502), (10485769, 2097142), (4795913, 502), (137, 16777062), (3865, 230), (31001, 1766), (31513, 1254), (3865, 16773350), (281, 16776934), (3785, 294), (409, 16776806), (1433, 16773734), (28953, 3814), (9625, 16749158), (229657, 32486), (75161, 16552550), (1835289, 261862)]
private def lf_2 : List (Nat × Nat) := [(599449, 14979686), (10486041, 2096870), (4793753, 10785382), (73, 16777142), (1945, 102), (1929, 118), (3721, 358), (1945, 16775270), (1945, 16773222), (1817, 16775398), (29465, 1126), (14105, 16763110), (10009, 16767206), (108313, 16664806), (75545, 16701670), (231193, 30950), (1836825, 260326), (599833, 16177382), (10487577, 2095334), (4794137, 11983078), (2329, 16774758), (30489, 2278), (29465, 3302), (234265, 11494), (30489, 16746726), (793, 16776422), (15641, 614), (921, 16776294), (2841, 16774246), (246553, 15590), (230169, 31974), (1835801, 261350)]
private def lf_3 : List (Nat × Nat) := [(754457, 31974), (10486553, 2096358), (4948761, 31974), (8985, 16768230), (247577, 14566), (1984281, 112870), (2017049, 80102), (247577, 16529638), (18201, 16759014), (242457, 19686), (26393, 16750822), (91929, 16554214), (1853209, 243942), (616217, 14981350), (10503961, 2078950), (4810521, 10787046), (4889, 16772326), (124697, 6374), (123673, 7398), (238361, 23782), (124697, 16652518), (124697, 16521446), (116505, 16660710), (1885977, 71910), (902937, 15874278), (640793, 16136422), (10602265, 1980646), (4835097, 11942118), (149273, 16619750), (1951513, 145638), (1885977, 211174), (10798873, 735462)]
private def lf_4 : List (Nat × Nat) := [(1951513, 14825702), (50969, 16726246), (1001241, 39142), (59161, 16718054), (182041, 16586982), (11585305, 997606), (10536729, 2046182), (14731033, 2046182), (575257, 16201958), (11650841, 932070), (7128857, 9648358), (11650841, 5126374), (1165081, 15612134), (11323161, 1259750), (1689369, 15087846), (5883673, 10893542), (313113, 16464102), (11650841, 407782), (7915289, 473318), (11061017, 1521894), (7980825, 8796390), (7456537, 9320678), (11650841, 4602086)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 21 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 21
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 0 4

private def g_s2 : Graph := extend g_s1 2 3

private def g_s3 : Graph := extend g_s2 4 8

private def g_s4 : Graph := extend g_s3 5 6

private def g_s5 : Graph := extend g_s4 3 7

private def g_s6 : Graph := extend g_s5 7 11

private def g_s7 : Graph := extend g_s6 8 9

private def g_s8 : Graph := extend g_s7 6 10

private def g_s9 : Graph := extend g_s8 10 14

private def g_s10 : Graph := extend g_s9 11 12

private def g_s11 : Graph := extend g_s10 9 13

private def g_s12 : Graph := extend g_s11 13 17

private def g_s13 : Graph := extend g_s12 14 15

private def g_s14 : Graph := extend g_s13 12 16

private def g_s15 : Graph := extend g_s14 16 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 16 (extend g_s15 17 18) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 149273) (b := 16619750) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 145638) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 145638) sub' (by decide)
  · exact good_sound (a := 149273) (b := 16619750) sub' (by decide)
  · exact good_sound (a := 149273) (b := 16619750) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 145638) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 145638) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 145638) sub' (by decide)
  · exact good_sound (a := 149273) (b := 16619750) sub' (by decide)
  · exact good_sound (a := 149273) (b := 16619750) sub' (by decide)
  · exact good_sound (a := 149273) (b := 16619750) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 145638) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 145638) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 145638) sub' (by decide)
  · exact good_sound (a := 149273) (b := 16619750) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1885977) (b := 211174) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 16 _ sub' cert_0
  · exact good_sound (a := 10798873) (b := 735462) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1951513) (b := 14825702) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 14825702) sub' (by decide)
  · exact good_sound (a := 1951513) (b := 14825702) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 116505) (b := 16660710) sub' (by decide)
  · exact good_sound (a := 1885977) (b := 71910) sub' (by decide)
  · exact good_sound (a := 1885977) (b := 71910) sub' (by decide)
  · exact good_sound (a := 116505) (b := 16660710) sub' (by decide)
  · exact good_sound (a := 116505) (b := 16660710) sub' (by decide)
  · exact good_sound (a := 1885977) (b := 71910) sub' (by decide)
  · exact good_sound (a := 1885977) (b := 71910) sub' (by decide)
  · exact good_sound (a := 1885977) (b := 71910) sub' (by decide)
  · exact good_sound (a := 116505) (b := 16660710) sub' (by decide)
  · exact good_sound (a := 116505) (b := 16660710) sub' (by decide)
  · exact good_sound (a := 116505) (b := 16660710) sub' (by decide)
  · exact good_sound (a := 1885977) (b := 71910) sub' (by decide)
  · exact good_sound (a := 1885977) (b := 71910) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 116505) (b := 16660710) sub' (by decide)
  · exact good_sound (a := 116505) (b := 16660710) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 902937) (b := 15874278) sub' (by decide)
  · exact good_sound (a := 640793) (b := 16136422) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 10602265) (b := 1980646) sub' (by decide)
  · exact good_sound (a := 4835097) (b := 11942118) sub' (by decide)
  · exact good_sound (a := 10602265) (b := 1980646) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4889) (b := 16772326) sub' (by decide)
  · exact good_sound (a := 124697) (b := 6374) sub' (by decide)
  · exact good_sound (a := 124697) (b := 6374) sub' (by decide)
  · exact good_sound (a := 4889) (b := 16772326) sub' (by decide)
  · exact good_sound (a := 4889) (b := 16772326) sub' (by decide)
  · exact good_sound (a := 124697) (b := 6374) sub' (by decide)
  · exact good_sound (a := 124697) (b := 6374) sub' (by decide)
  · exact good_sound (a := 124697) (b := 6374) sub' (by decide)
  · exact good_sound (a := 4889) (b := 16772326) sub' (by decide)
  · exact good_sound (a := 4889) (b := 16772326) sub' (by decide)
  · exact good_sound (a := 123673) (b := 7398) sub' (by decide)
  · exact good_sound (a := 124697) (b := 6374) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 238361) (b := 23782) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 124697) (b := 16652518) sub' (by decide)
  · exact good_sound (a := 124697) (b := 16521446) sub' (by decide)
  · exact good_sound (a := 124697) (b := 16521446) sub' (by decide)
  · exact good_sound (a := 124697) (b := 16521446) sub' (by decide)
  · exact good_sound (a := 124697) (b := 16521446) sub' (by decide)
  · exact good_sound (a := 124697) (b := 16521446) sub' (by decide)
  · exact good_sound (a := 124697) (b := 16521446) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18201) (b := 16759014) sub' (by decide)
  · exact good_sound (a := 242457) (b := 19686) sub' (by decide)
  · exact good_sound (a := 242457) (b := 19686) sub' (by decide)
  · exact good_sound (a := 18201) (b := 16759014) sub' (by decide)
  · exact good_sound (a := 18201) (b := 16759014) sub' (by decide)
  · exact good_sound (a := 242457) (b := 19686) sub' (by decide)
  · exact good_sound (a := 242457) (b := 19686) sub' (by decide)
  · exact good_sound (a := 242457) (b := 19686) sub' (by decide)
  · exact good_sound (a := 18201) (b := 16759014) sub' (by decide)
  · exact good_sound (a := 18201) (b := 16759014) sub' (by decide)
  · exact good_sound (a := 18201) (b := 16759014) sub' (by decide)
  · exact good_sound (a := 242457) (b := 19686) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 26393) (b := 16750822) sub' (by decide)
  · exact absurd rfl hne
  · exact node_13 deg sub'
  · exact good_sound (a := 91929) (b := 16554214) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1853209) (b := 243942) sub' (by decide)
  · exact good_sound (a := 616217) (b := 14981350) sub' (by decide)
  · exact good_sound (a := 1853209) (b := 243942) sub' (by decide)
  · exact good_sound (a := 10503961) (b := 2078950) sub' (by decide)
  · exact good_sound (a := 4810521) (b := 10787046) sub' (by decide)
  · exact good_sound (a := 10503961) (b := 2078950) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8985) (b := 16768230) sub' (by decide)
  · exact good_sound (a := 247577) (b := 14566) sub' (by decide)
  · exact good_sound (a := 247577) (b := 14566) sub' (by decide)
  · exact good_sound (a := 8985) (b := 16768230) sub' (by decide)
  · exact good_sound (a := 8985) (b := 16768230) sub' (by decide)
  · exact good_sound (a := 247577) (b := 14566) sub' (by decide)
  · exact good_sound (a := 247577) (b := 14566) sub' (by decide)
  · exact good_sound (a := 247577) (b := 14566) sub' (by decide)
  · exact good_sound (a := 8985) (b := 16768230) sub' (by decide)
  · exact good_sound (a := 8985) (b := 16768230) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 247577) (b := 14566) sub' (by decide)
  · exact good_sound (a := 247577) (b := 14566) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1984281) (b := 112870) sub' (by decide)
  · exact good_sound (a := 2017049) (b := 80102) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 247577) (b := 16529638) sub' (by decide)
  · exact good_sound (a := 247577) (b := 16529638) sub' (by decide)
  · exact good_sound (a := 247577) (b := 16529638) sub' (by decide)
  · exact good_sound (a := 247577) (b := 16529638) sub' (by decide)
  · exact good_sound (a := 247577) (b := 16529638) sub' (by decide)
  · exact good_sound (a := 247577) (b := 16529638) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 793) (b := 16776422) sub' (by decide)
  · exact good_sound (a := 15641) (b := 614) sub' (by decide)
  · exact good_sound (a := 15641) (b := 614) sub' (by decide)
  · exact good_sound (a := 793) (b := 16776422) sub' (by decide)
  · exact good_sound (a := 793) (b := 16776422) sub' (by decide)
  · exact good_sound (a := 15641) (b := 614) sub' (by decide)
  · exact good_sound (a := 15641) (b := 614) sub' (by decide)
  · exact good_sound (a := 921) (b := 16776294) sub' (by decide)
  · exact good_sound (a := 793) (b := 16776422) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2841) (b := 16774246) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 246553) (b := 15590) sub' (by decide)
  · exact good_sound (a := 230169) (b := 31974) sub' (by decide)
  · exact good_sound (a := 230169) (b := 31974) sub' (by decide)
  · exact good_sound (a := 230169) (b := 31974) sub' (by decide)
  · exact good_sound (a := 1835801) (b := 261350) sub' (by decide)
  · exact good_sound (a := 754457) (b := 31974) sub' (by decide)
  · exact good_sound (a := 1835801) (b := 261350) sub' (by decide)
  · exact good_sound (a := 10486553) (b := 2096358) sub' (by decide)
  · exact good_sound (a := 4948761) (b := 31974) sub' (by decide)
  · exact good_sound (a := 10486553) (b := 2096358) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2329) (b := 16774758) sub' (by decide)
  · exact good_sound (a := 30489) (b := 2278) sub' (by decide)
  · exact good_sound (a := 30489) (b := 2278) sub' (by decide)
  · exact good_sound (a := 2329) (b := 16774758) sub' (by decide)
  · exact good_sound (a := 2329) (b := 16774758) sub' (by decide)
  · exact good_sound (a := 30489) (b := 2278) sub' (by decide)
  · exact good_sound (a := 30489) (b := 2278) sub' (by decide)
  · exact good_sound (a := 30489) (b := 2278) sub' (by decide)
  · exact good_sound (a := 2329) (b := 16774758) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29465) (b := 3302) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 234265) (b := 11494) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)
  · exact good_sound (a := 30489) (b := 16746726) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1817) (b := 16775398) sub' (by decide)
  · exact good_sound (a := 29465) (b := 1126) sub' (by decide)
  · exact good_sound (a := 29465) (b := 1126) sub' (by decide)
  · exact good_sound (a := 1817) (b := 16775398) sub' (by decide)
  · exact good_sound (a := 1817) (b := 16775398) sub' (by decide)
  · exact good_sound (a := 29465) (b := 1126) sub' (by decide)
  · exact good_sound (a := 29465) (b := 1126) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1817) (b := 16775398) sub' (by decide)
  · exact good_sound (a := 1817) (b := 16775398) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 14105) (b := 16763110) sub' (by decide)
  · exact good_sound (a := 10009) (b := 16767206) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 108313) (b := 16664806) sub' (by decide)
  · exact good_sound (a := 75545) (b := 16701670) sub' (by decide)
  · exact good_sound (a := 231193) (b := 30950) sub' (by decide)
  · exact good_sound (a := 1836825) (b := 260326) sub' (by decide)
  · exact good_sound (a := 599833) (b := 16177382) sub' (by decide)
  · exact good_sound (a := 1836825) (b := 260326) sub' (by decide)
  · exact good_sound (a := 10487577) (b := 2095334) sub' (by decide)
  · exact good_sound (a := 4794137) (b := 11983078) sub' (by decide)
  · exact good_sound (a := 10487577) (b := 2095334) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 73) (b := 16777142) sub' (by decide)
  · exact good_sound (a := 1945) (b := 102) sub' (by decide)
  · exact good_sound (a := 1945) (b := 102) sub' (by decide)
  · exact good_sound (a := 73) (b := 16777142) sub' (by decide)
  · exact good_sound (a := 1929) (b := 118) sub' (by decide)
  · exact good_sound (a := 1945) (b := 102) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3721) (b := 358) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 1945) (b := 16775270) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)
  · exact good_sound (a := 1945) (b := 16773222) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 281) (b := 16776934) sub' (by decide)
  · exact good_sound (a := 3785) (b := 294) sub' (by decide)
  · exact good_sound (a := 3785) (b := 294) sub' (by decide)
  · exact good_sound (a := 281) (b := 16776934) sub' (by decide)
  · exact good_sound (a := 281) (b := 16776934) sub' (by decide)
  · exact good_sound (a := 3785) (b := 294) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 409) (b := 16776806) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact good_sound (a := 1433) (b := 16773734) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 28953) (b := 3814) sub' (by decide)
  · exact good_sound (a := 9625) (b := 16749158) sub' (by decide)
  · exact good_sound (a := 28953) (b := 3814) sub' (by decide)
  · exact good_sound (a := 229657) (b := 32486) sub' (by decide)
  · exact good_sound (a := 75161) (b := 16552550) sub' (by decide)
  · exact good_sound (a := 229657) (b := 32486) sub' (by decide)
  · exact good_sound (a := 1835289) (b := 261862) sub' (by decide)
  · exact good_sound (a := 599449) (b := 14979686) sub' (by decide)
  · exact good_sound (a := 1835289) (b := 261862) sub' (by decide)
  · exact good_sound (a := 10486041) (b := 2096870) sub' (by decide)
  · exact good_sound (a := 4793753) (b := 10785382) sub' (by decide)
  · exact good_sound (a := 10486041) (b := 2096870) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 137) (b := 16777062) sub' (by decide)
  · exact good_sound (a := 3865) (b := 230) sub' (by decide)
  · exact good_sound (a := 3865) (b := 230) sub' (by decide)
  · exact good_sound (a := 137) (b := 16777062) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3865) (b := 230) sub' (by decide)
  · exact good_sound (a := 3865) (b := 230) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 31001) (b := 1766) sub' (by decide)
  · exact good_sound (a := 31513) (b := 1254) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)
  · exact good_sound (a := 3865) (b := 16773350) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 16777206) sub' (by decide)
  · exact good_sound (a := 241) (b := 14) sub' (by decide)
  · exact good_sound (a := 241) (b := 14) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 465) (b := 46) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 3849) (b := 246) sub' (by decide)
  · exact good_sound (a := 3593) (b := 502) sub' (by decide)
  · exact good_sound (a := 3593) (b := 502) sub' (by decide)
  · exact good_sound (a := 3593) (b := 502) sub' (by decide)
  · exact good_sound (a := 28681) (b := 4086) sub' (by decide)
  · exact good_sound (a := 11785) (b := 502) sub' (by decide)
  · exact good_sound (a := 28681) (b := 4086) sub' (by decide)
  · exact good_sound (a := 229385) (b := 32758) sub' (by decide)
  · exact good_sound (a := 77321) (b := 502) sub' (by decide)
  · exact good_sound (a := 229385) (b := 32758) sub' (by decide)
  · exact good_sound (a := 1835017) (b := 262134) sub' (by decide)
  · exact good_sound (a := 601609) (b := 502) sub' (by decide)
  · exact good_sound (a := 1835017) (b := 262134) sub' (by decide)
  · exact good_sound (a := 10485769) (b := 2097142) sub' (by decide)
  · exact good_sound (a := 4795913) (b := 502) sub' (by decide)
  · exact good_sound (a := 10485769) (b := 2097142) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49) (b := 16777166) sub' (by decide)
  · exact good_sound (a := 473) (b := 38) sub' (by decide)
  · exact good_sound (a := 473) (b := 38) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 457) (b := 54) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 3657) (b := 182) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)
  · exact good_sound (a := 473) (b := 16776742) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17) (b := 16777198) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 21) (b := 16777162) sub' (by decide)
  · exact good_sound (a := 25) (b := 16777190) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 217) (b := 16776998) sub' (by decide)
  · exact good_sound (a := 153) (b := 16777062) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1689) (b := 16775462) sub' (by decide)
  · exact good_sound (a := 1177) (b := 16776038) sub' (by decide)
  · exact good_sound (a := 3609) (b := 486) sub' (by decide)
  · exact good_sound (a := 28697) (b := 4070) sub' (by decide)
  · exact good_sound (a := 9369) (b := 16767846) sub' (by decide)
  · exact good_sound (a := 28697) (b := 4070) sub' (by decide)
  · exact good_sound (a := 229401) (b := 32742) sub' (by decide)
  · exact good_sound (a := 74905) (b := 16702310) sub' (by decide)
  · exact good_sound (a := 229401) (b := 32742) sub' (by decide)
  · exact good_sound (a := 1835033) (b := 262118) sub' (by decide)
  · exact good_sound (a := 599193) (b := 16178022) sub' (by decide)
  · exact good_sound (a := 1835033) (b := 262118) sub' (by decide)
  · exact good_sound (a := 10485785) (b := 2097126) sub' (by decide)
  · exact good_sound (a := 4793497) (b := 11983718) sub' (by decide)
  · exact good_sound (a := 10485785) (b := 2097126) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 57) (b := 6) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 457) (b := 22) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)
  · exact good_sound (a := 57) (b := 16777158) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5) (b := 16777210) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 481) (b := 26) sub' (by decide)
  · exact good_sound (a := 449) (b := 62) sub' (by decide)
  · exact good_sound (a := 449) (b := 62) sub' (by decide)
  · exact good_sound (a := 449) (b := 62) sub' (by decide)
  · exact good_sound (a := 3585) (b := 510) sub' (by decide)
  · exact good_sound (a := 1473) (b := 62) sub' (by decide)
  · exact good_sound (a := 3585) (b := 510) sub' (by decide)
  · exact good_sound (a := 28673) (b := 4094) sub' (by decide)
  · exact good_sound (a := 9665) (b := 62) sub' (by decide)
  · exact good_sound (a := 28673) (b := 4094) sub' (by decide)
  · exact good_sound (a := 229377) (b := 32766) sub' (by decide)
  · exact good_sound (a := 75201) (b := 62) sub' (by decide)
  · exact good_sound (a := 229377) (b := 32766) sub' (by decide)
  · exact good_sound (a := 1835009) (b := 262142) sub' (by decide)
  · exact good_sound (a := 599489) (b := 62) sub' (by decide)
  · exact good_sound (a := 1835009) (b := 262142) sub' (by decide)
  · exact good_sound (a := 10485761) (b := 2097150) sub' (by decide)
  · exact good_sound (a := 4793793) (b := 62) sub' (by decide)
  · exact good_sound (a := 10485761) (b := 2097150) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30624

theorem PEqualNP.Outside.L_lib_30624 : let N : List (List ℕ) := [[1, 3], [2, 3], [0, 5], [4, 6], [1, 5], [3, 8], [7, 9], [4, 8], [6, 11], [10, 12], [7, 11], [9, 14], [13, 15], [10, 14], [12, 17], [16, 18], [13, 17], [15, 20], [19, 21], [16, 20], [18, 23], [22, 23], [19, 23], [1, 21]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30624.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

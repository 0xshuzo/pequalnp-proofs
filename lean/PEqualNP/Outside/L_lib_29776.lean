import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29776

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 10], [4, 11], [7, 8, 9], [1, 4], [5, 12], [13, 14], [0, 2], [0, 3, 8, 9], [0, 3, 9], [0, 3], [1, 3], [4, 5], [5, 6], [2, 6, 14], [2, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [0, 51, 51, 0, 1, 51, 22, 51, 51, 0, 52, 51, 42, 51, 51]), (10, [53, 0, 2, 0, 54, 4, 55, 56, 57, 58, 0, 7, 59, 60, 61]), (6, [0, 62, 0, 63, 62, 62, 0, 64, 65, 66, 3, 62, 62, 62, 62]), (3, [67, 0, 68, 0, 0, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]), (6, [0, 79, 0, 80, 79, 5, 0, 81, 82, 83, 6, 79, 79, 84, 85]), (12, [86, 87, 88, 86, 86, 0, 0, 89, 90, 91, 92, 87, 0, 93, 94]), (3, [67, 0, 68, 0, 0, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]), (11, [95, 96, 8, 9, 0, 0, 97, 98, 99, 100, 101, 0, 102, 103, 104]), (14, [105, 106, 0, 107, 108, 106, 0, 109, 110, 111, 112, 106, 108, 106, 0]), (0, [0, 10, 113, 0, 114, 115, 116, 117, 118, 119, 0, 18, 120, 121, 122]), (1, [11, 0, 123, 124, 0, 125, 16, 126, 127, 128, 129, 0, 17, 130, 131]), (3, [132, 0, 12, 0, 0, 13, 70, 133, 134, 15, 74, 135, 76, 77, 78]), (6, [0, 136, 0, 137, 136, 136, 0, 138, 139, 140, 68, 136, 136, 136, 136]), (6, [0, 141, 0, 137, 141, 14, 0, 142, 143, 144, 69, 141, 141, 145, 146]), (12, [86, 147, 88, 86, 86, 0, 0, 89, 90, 91, 92, 147, 0, 93, 94]), (6, [0, 148, 0, 149, 148, 148, 0, 150, 151, 149, 73, 148, 148, 148, 148]), (12, [152, 153, 154, 155, 152, 0, 0, 156, 157, 158, 152, 152, 0, 159, 160]), (4, [161, 162, 163, 164, 0, 0, 165, 166, 167, 168, 161, 161, 0, 169, 170]), (6, [0, 171, 0, 137, 171, 19, 0, 150, 151, 149, 172, 21, 171, 173, 174]), (3, [132, 0, 136, 0, 0, 20, 70, 133, 134, 148, 74, 135, 76, 77, 78]), (12, [86, 147, 88, 86, 86, 0, 0, 89, 90, 91, 92, 147, 0, 93, 94]), (3, [132, 0, 136, 0, 0, 141, 70, 133, 134, 148, 74, 135, 76, 77, 78]), (10, [53, 0, 23, 0, 54, 25, 55, 56, 57, 58, 0, 26, 59, 60, 61]), (6, [0, 62, 0, 63, 62, 62, 0, 64, 65, 66, 24, 62, 62, 62, 62]), (12, [175, 176, 177, 175, 175, 0, 0, 178, 179, 180, 181, 176, 0, 182, 183]), (12, [184, 87, 185, 184, 184, 0, 0, 186, 187, 188, 181, 87, 0, 189, 190]), (12, [184, 153, 154, 184, 184, 0, 0, 186, 187, 191, 181, 27, 0, 159, 160]), (0, [0, 28, 192, 0, 193, 194, 116, 117, 118, 119, 0, 35, 120, 121, 122]), (1, [29, 0, 195, 196, 0, 197, 195, 195, 195, 195, 129, 0, 34, 198, 199]), (3, [132, 0, 200, 0, 0, 147, 201, 133, 134, 202, 74, 30, 32, 203, 204]), (11, [135, 96, 31, 135, 0, 0, 97, 205, 206, 100, 101, 0, 207, 103, 104]), (14, [208, 106, 0, 208, 208, 208, 0, 209, 210, 111, 211, 106, 212, 213, 0])]
private def br_1 : List (Nat × List Nat) := [(4, [214, 215, 163, 214, 0, 0, 33, 216, 217, 218, 219, 215, 0, 220, 221]), (14, [222, 223, 0, 222, 224, 223, 0, 225, 226, 227, 228, 223, 229, 223, 0]), (4, [230, 162, 163, 230, 0, 0, 165, 231, 232, 168, 233, 234, 0, 169, 170]), (1, [36, 0, 195, 196, 0, 197, 195, 195, 195, 195, 129, 0, 41, 198, 199]), (3, [132, 0, 200, 0, 0, 147, 201, 133, 134, 202, 74, 37, 39, 203, 204]), (11, [235, 96, 38, 135, 0, 0, 97, 205, 206, 100, 101, 0, 207, 103, 104]), (14, [208, 106, 0, 208, 208, 208, 0, 209, 210, 111, 211, 106, 212, 213, 0]), (4, [214, 215, 163, 214, 0, 0, 40, 216, 217, 218, 219, 215, 0, 220, 221]), (14, [222, 223, 0, 222, 224, 223, 0, 225, 226, 227, 228, 223, 229, 223, 0]), (4, [230, 162, 163, 230, 0, 0, 165, 231, 232, 168, 233, 234, 0, 169, 170]), (10, [53, 0, 43, 0, 54, 45, 55, 56, 57, 58, 0, 46, 59, 60, 61]), (4, [230, 236, 44, 230, 0, 0, 237, 231, 232, 238, 233, 236, 0, 239, 240]), (6, [0, 241, 0, 63, 62, 241, 0, 242, 243, 244, 245, 241, 246, 241, 241]), (4, [230, 247, 248, 230, 0, 0, 237, 231, 232, 249, 233, 247, 0, 239, 240]), (4, [230, 162, 163, 230, 0, 0, 237, 231, 232, 218, 233, 47, 0, 239, 240]), (1, [48, 0, 234, 250, 0, 234, 234, 234, 234, 234, 251, 0, 234, 234, 234]), (3, [132, 0, 252, 0, 0, 253, 70, 133, 134, 254, 74, 49, 215, 77, 78]), (11, [135, 96, 50, 135, 0, 0, 255, 205, 206, 100, 101, 0, 102, 256, 257]), (14, [258, 106, 0, 258, 258, 258, 0, 259, 260, 261, 262, 106, 263, 264, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(4185, 27558), (4185, 28582), (1025, 31742), (5201, 27566), (1089, 31678), (1153, 31614), (1281, 31486), (1537, 31230), (5185, 27582), (9281, 23486), (17473, 15294), (1157, 30834), (1157, 30842), (1285, 31482), (1157, 31610), (1157, 31354), (9, 32758), (141, 31858), (8365, 7250), (73, 31670), (137, 32630), (265, 32502), (521, 31858), (1033, 31734), (10413, 5202), (4169, 27574), (8265, 23478), (16457, 15286), (9381, 6226), (9381, 6234), (9509, 6874), (9381, 7002)]
private def lf_1 : List (Nat × Nat) := [(9381, 6746), (17573, 14418), (9381, 22610), (4121, 26722), (9313, 6162), (4253, 26722), (4249, 26722), (4377, 26722), (4633, 26722), (5145, 26722), (12445, 18530), (20637, 10338), (3073, 29694), (8313, 2050), (3137, 29630), (3201, 29566), (3329, 29438), (3585, 29182), (8313, 3074), (7233, 25534), (11329, 21438), (19521, 13246), (19489, 5086), (4185, 26658), (3205, 28730), (3205, 28722), (3333, 29370), (3205, 29498), (3205, 29242), (4185, 27682), (133, 2058), (8305, 2058)]
private def lf_2 : List (Nat × Nat) := [(8289, 2058), (65, 31678), (129, 31614), (257, 31486), (513, 31230), (4161, 27582), (8257, 23486), (16449, 15294), (11377, 910), (11377, 10), (7249, 25518), (11377, 906), (11377, 778), (11377, 522), (8313, 1026), (19569, 9102), (11377, 17294), (9, 31734), (137, 31606), (265, 31478), (2057, 29686), (141, 30834), (11429, 4186), (269, 31474), (141, 31602), (141, 31346), (8365, 6226), (8493, 6866), (8365, 6994), (8365, 6738), (16557, 14418), (8365, 22610)]
private def lf_3 : List (Nat × Nat) := [(8297, 6162), (521, 30834), (11429, 4698), (11557, 4826), (11429, 4954), (7185, 974), (11361, 4114), (11361, 5022), (11361, 4122), (7313, 846), (7441, 718), (7697, 462), (19553, 13214), (11361, 21406), (3089, 29678), (11361, 18), (11361, 926), (11361, 26), (3153, 29614), (3217, 29550), (3345, 29422), (3601, 29166), (11345, 21422), (19537, 13230), (11429, 4178), (10405, 5210), (19621, 12370), (11429, 20562), (4121, 28646), (1157, 6162), (4253, 27746), (4249, 28518)]
private def lf_4 : List (Nat × Nat) := [(4377, 28390), (4633, 27746), (5145, 27622), (12445, 19554), (20637, 11362), (4121, 27622), (9313, 7070), (4249, 27494), (4377, 27366), (9313, 6682), (17505, 15262), (9313, 23454), (11361, 4634), (133, 6162), (4177, 27566), (8289, 6162), (6169, 966), (7185, 10), (6169, 25574), (6169, 25542), (6169, 17350), (141, 6162), (73, 6162), (521, 6162), (8265, 6162), (16457, 6162), (2185, 29558), (2313, 29430), (8313, 6146), (16441, 3014), (24761, 2886), (24889, 2758)]
private def lf_5 : List (Nat × Nat) := [(25657, 3014), (28729, 3014), (24633, 3014), (25, 27622), (4169, 2066), (153, 27494), (281, 27366), (11361, 538), (1049, 27622), (19553, 9118), (11361, 17310), (20521, 3030), (89, 26658), (4169, 26674), (28841, 2902), (28969, 2774), (28193, 4574), (89, 27682), (89, 30754), (25, 31718), (153, 31590), (281, 31462), (1049, 31718), (2073, 29670), (2049, 29694), (1157, 2066), (89, 31654), (1157, 2586), (8281, 23462), (16473, 15270), (157, 26722), (285, 31458)]
private def lf_6 : List (Nat × Nat) := [(157, 31586), (157, 31330), (157, 27746), (157, 30818), (9313, 2066), (9313, 2974), (9313, 2586), (3089, 10), (2073, 1026), (141, 2066), (8297, 2066), (521, 2066), (2121, 29622), (10313, 21430), (18505, 13238), (16441, 7110), (24761, 6982), (24889, 6854), (2189, 29234), (25657, 7110), (2189, 28722), (24633, 7110)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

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

private def g_s1 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_s1 10 5) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 8 (extend g_s2 11 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_s2 11 3) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3073) (b := 29694) sub' (by decide)
  · exact good_sound (a := 8313) (b := 2050) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_2
  · exact sound deg 6 9 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3137) (b := 29630) sub' (by decide)
  · exact good_sound (a := 3201) (b := 29566) sub' (by decide)
  · exact good_sound (a := 3329) (b := 29438) sub' (by decide)
  · exact good_sound (a := 3585) (b := 29182) sub' (by decide)
  · exact good_sound (a := 8313) (b := 3074) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7233) (b := 25534) sub' (by decide)
  · exact good_sound (a := 11329) (b := 21438) sub' (by decide)
  · exact good_sound (a := 19521) (b := 13246) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1025) (b := 31742) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 5201) (b := 27566) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 1089) (b := 31678) sub' (by decide)
  · exact good_sound (a := 1153) (b := 31614) sub' (by decide)
  · exact good_sound (a := 1281) (b := 31486) sub' (by decide)
  · exact good_sound (a := 1537) (b := 31230) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 5185) (b := 27582) sub' (by decide)
  · exact good_sound (a := 9281) (b := 23486) sub' (by decide)
  · exact good_sound (a := 17473) (b := 15294) sub' (by decide)

private def g_s3 : Graph := extend g_0 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 23 (extend g_s3 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 25 (extend g_s3 10 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 27 (extend g_s4 12 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4121) (b := 27622) sub' (by decide)
  · exact good_sound (a := 11361) (b := 4114) sub' (by decide)
  · exact good_sound (a := 11361) (b := 5022) sub' (by decide)
  · exact good_sound (a := 4121) (b := 27622) sub' (by decide)
  · exact good_sound (a := 4121) (b := 27622) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4249) (b := 27494) sub' (by decide)
  · exact good_sound (a := 4377) (b := 27366) sub' (by decide)
  · exact good_sound (a := 11361) (b := 4634) sub' (by decide)
  · exact good_sound (a := 5145) (b := 27622) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 19553) (b := 13214) sub' (by decide)
  · exact good_sound (a := 11361) (b := 21406) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1025) (b := 31742) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 23 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 5201) (b := 27566) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_5
  · exact good_sound (a := 1089) (b := 31678) sub' (by decide)
  · exact good_sound (a := 1153) (b := 31614) sub' (by decide)
  · exact good_sound (a := 1281) (b := 31486) sub' (by decide)
  · exact good_sound (a := 1537) (b := 31230) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 5185) (b := 27582) sub' (by decide)
  · exact good_sound (a := 9281) (b := 23486) sub' (by decide)
  · exact good_sound (a := 17473) (b := 15294) sub' (by decide)

private def g_s5 : Graph := extend g_0 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 43 (extend g_s5 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 45 (extend g_s5 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 46 (extend g_s5 10 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1025) (b := 31742) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 43 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 5201) (b := 27566) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_8
  · exact good_sound (a := 1089) (b := 31678) sub' (by decide)
  · exact good_sound (a := 1153) (b := 31614) sub' (by decide)
  · exact good_sound (a := 1281) (b := 31486) sub' (by decide)
  · exact good_sound (a := 1537) (b := 31230) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 46 _ sub' cert_9
  · exact good_sound (a := 5185) (b := 27582) sub' (by decide)
  · exact good_sound (a := 9281) (b := 23486) sub' (by decide)
  · exact good_sound (a := 17473) (b := 15294) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4185) (b := 27558) sub' (by decide)
  · exact good_sound (a := 4185) (b := 27558) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 4185) (b := 27558) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 4185) (b := 27558) sub' (by decide)
  · exact good_sound (a := 4185) (b := 27558) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4185) (b := 28582) sub' (by decide)
  · exact good_sound (a := 4185) (b := 27558) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 4185) (b := 27558) sub' (by decide)
  · exact good_sound (a := 4185) (b := 27558) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29776

theorem PEqualNP.Outside.L_lib_29776 : let N : List (List ℕ) := [[3, 10], [4, 11], [7, 8, 9], [1, 4], [5, 12], [13, 14], [0, 2], [0, 3, 8, 9], [0, 3, 9], [0, 3], [1, 3], [4, 5], [5, 6], [2, 6, 14], [2, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29776.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

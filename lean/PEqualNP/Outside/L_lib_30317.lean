import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30317

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 1], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 9 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 57, 18, 57, 58, 59, 57, 26, 57, 46]), (2, [60, 2, 0, 0, 3, 61, 6, 62, 63, 0, 64, 7, 65]), (8, [66, 0, 0, 66, 66, 66, 66, 66, 0, 66, 66, 66, 66]), (10, [4, 67, 68, 68, 0, 0, 69, 70, 71, 72, 0, 73, 5]), (12, [0, 74, 75, 75, 76, 76, 0, 77, 78, 76, 75, 76, 0]), (5, [79, 80, 81, 81, 82, 0, 0, 83, 84, 82, 81, 82, 0]), (12, [0, 85, 75, 75, 86, 75, 0, 77, 78, 86, 75, 86, 0]), (12, [0, 87, 75, 75, 88, 75, 0, 77, 78, 88, 75, 8, 0]), (4, [89, 89, 9, 90, 0, 0, 91, 89, 89, 92, 90, 0, 17]), (9, [93, 93, 10, 0, 0, 94, 95, 93, 93, 0, 96, 94, 94]), (5, [11, 97, 81, 81, 98, 0, 0, 83, 84, 98, 81, 14, 0]), (10, [76, 99, 68, 68, 0, 0, 100, 70, 71, 101, 0, 12, 102]), (6, [0, 0, 103, 103, 104, 13, 0, 105, 106, 104, 103, 104, 107]), (11, [108, 108, 109, 110, 111, 0, 0, 108, 108, 111, 110, 0, 112]), (10, [76, 99, 68, 68, 0, 0, 100, 70, 71, 113, 0, 15, 82]), (11, [114, 16, 109, 110, 115, 0, 0, 116, 117, 115, 110, 0, 118]), (6, [0, 0, 108, 108, 119, 108, 0, 120, 121, 119, 108, 119, 122]), (5, [123, 97, 124, 124, 98, 0, 0, 125, 126, 98, 124, 127, 0]), (2, [60, 19, 0, 0, 20, 61, 21, 62, 63, 0, 64, 23, 65]), (8, [66, 0, 0, 66, 66, 66, 66, 66, 0, 66, 66, 66, 66]), (10, [128, 67, 68, 68, 0, 0, 69, 70, 71, 72, 0, 73, 129]), (8, [130, 0, 0, 130, 130, 130, 22, 130, 0, 130, 130, 130, 130]), (12, [0, 131, 132, 132, 86, 132, 0, 133, 134, 86, 132, 86, 0]), (10, [128, 135, 68, 68, 0, 0, 136, 70, 71, 137, 0, 24, 129]), (11, [138, 25, 109, 110, 115, 0, 0, 116, 117, 115, 110, 0, 139]), (6, [0, 0, 103, 103, 119, 140, 0, 105, 106, 119, 103, 119, 140]), (2, [60, 27, 0, 0, 28, 61, 29, 62, 63, 0, 64, 31, 65]), (8, [66, 0, 0, 66, 66, 66, 66, 66, 0, 66, 66, 66, 66]), (3, [141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 0, 149, 150]), (8, [130, 0, 0, 130, 130, 130, 30, 130, 0, 130, 130, 130, 130]), (12, [0, 131, 132, 132, 86, 132, 0, 133, 134, 86, 132, 86, 0]), (3, [141, 151, 143, 0, 0, 144, 152, 146, 147, 153, 0, 32, 150])]
private def br_1 : List (Nat × List Nat) := [(8, [154, 0, 0, 155, 154, 154, 33, 154, 0, 154, 156, 35, 154]), (11, [157, 158, 109, 159, 115, 0, 0, 160, 161, 115, 34, 0, 162]), (10, [163, 164, 165, 165, 0, 0, 136, 166, 167, 137, 0, 168, 169]), (12, [0, 131, 132, 132, 170, 132, 0, 133, 171, 170, 132, 36, 0]), (4, [172, 173, 37, 90, 0, 0, 174, 175, 176, 92, 177, 0, 45]), (9, [96, 96, 38, 0, 0, 96, 96, 96, 96, 0, 96, 96, 96]), (5, [39, 178, 179, 179, 180, 0, 0, 181, 182, 180, 179, 42, 0]), (10, [76, 164, 165, 165, 0, 0, 183, 166, 184, 101, 0, 40, 185]), (6, [0, 0, 186, 186, 104, 41, 0, 187, 188, 104, 189, 104, 107]), (11, [190, 140, 109, 159, 111, 0, 0, 191, 192, 111, 193, 0, 194]), (10, [76, 164, 165, 165, 0, 0, 183, 166, 184, 113, 0, 43, 82]), (11, [195, 44, 109, 159, 115, 0, 0, 196, 197, 115, 198, 0, 199]), (6, [0, 0, 186, 186, 119, 140, 0, 187, 200, 119, 201, 119, 140]), (5, [202, 203, 204, 204, 180, 0, 0, 205, 206, 180, 204, 207, 0]), (2, [60, 47, 0, 0, 48, 61, 50, 62, 63, 0, 64, 51, 65]), (8, [66, 0, 0, 66, 66, 66, 66, 66, 0, 66, 66, 66, 66]), (10, [128, 67, 68, 68, 0, 0, 69, 70, 71, 72, 0, 73, 49]), (5, [208, 80, 124, 124, 82, 0, 0, 125, 126, 82, 124, 82, 0]), (5, [208, 209, 124, 124, 210, 0, 0, 125, 126, 210, 124, 210, 0]), (5, [208, 97, 124, 124, 98, 0, 0, 125, 126, 98, 124, 52, 0]), (4, [127, 127, 53, 211, 0, 0, 127, 127, 127, 212, 211, 0, 127]), (9, [213, 213, 54, 0, 0, 94, 213, 213, 213, 0, 96, 94, 213]), (10, [128, 214, 68, 68, 0, 0, 215, 70, 71, 113, 0, 55, 82]), (11, [138, 56, 109, 110, 115, 0, 0, 116, 117, 115, 110, 0, 216]), (6, [0, 0, 112, 112, 119, 112, 0, 217, 218, 119, 112, 119, 140])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(5293, 2642), (5421, 2770), (5293, 2898), (133, 7802), (4261, 3674), (132, 8059), (260, 7931), (5285, 2650), (4229, 3706), (6, 8185), (245, 1546), (1036, 7155), (4277, 1610), (1164, 7027), (1292, 6899), (118, 1544), (4277, 3658), (2261, 5674), (5164, 3027), (1165, 6704), (5292, 2899), (5420, 2771), (181, 5706), (2261, 1578), (1068, 3027), (5261, 2608), (1196, 2899), (1324, 2771), (197, 7738), (70, 7736), (2245, 5690), (2118, 5688)]
private def lf_1 : List (Nat × Nat) := [(7212, 915), (6180, 1560), (7212, 979), (1134, 528), (28, 899), (28, 7139), (28, 963), (28, 8163), (2245, 1594), (2118, 1592), (1038, 6704), (1102, 6704), (6180, 1544), (2213, 5706), (3148, 5043), (1197, 2640), (3276, 4915), (3404, 4787), (1197, 6736), (1132, 2963), (2052, 6139), (3084, 5107), (1132, 2576), (1132, 7059), (2084, 1544), (2181, 5754), (1134, 2576), (3212, 4979), (3340, 4851), (1134, 6672), (5293, 2640), (1260, 2835)]
private def lf_2 : List (Nat × Nat) := [(1388, 2707), (5228, 2963), (2213, 5722), (1068, 7123), (1196, 6995), (1324, 6867), (3116, 5075), (1165, 6770), (5261, 2674), (70, 8121), (5166, 3025), (5164, 3025), (5292, 2897), (197, 7994), (2277, 1546), (6309, 1610), (2150, 1544), (3213, 4722), (7309, 626), (3086, 4720), (141, 7794), (245, 522), (12, 8179), (4269, 3666), (4277, 586), (140, 8051), (268, 7923), (118, 520), (4277, 2634), (4237, 3698), (2277, 522), (6309, 586)]
private def lf_3 : List (Nat × Nat) := [(2150, 520), (2126, 5041), (2118, 6073), (2126, 6065), (2189, 5746), (2062, 5105), (2060, 6131), (2188, 6003), (2316, 5875), (6285, 1650), (3205, 4730), (1038, 7153), (1036, 7153), (1164, 7025), (2277, 1802), (3084, 5105), (7301, 634), (2126, 4656), (2253, 5938), (6188, 1939), (6188, 1554), (6188, 2003), (6188, 1938), (6188, 1810), (6188, 1552), (1070, 3025), (1068, 3025), (2126, 560), (1196, 2897), (2253, 1842), (1102, 7089), (1292, 6704)]
private def lf_4 : List (Nat × Nat) := [(5198, 2993), (2124, 6067), (2252, 5939), (1197, 2896), (3140, 5051), (1132, 2961), (1132, 2960), (1132, 2832), (3084, 4720), (1132, 7057), (1134, 2961), (1134, 2960), (1134, 2832), (3076, 5115), (1134, 7057), (5293, 2896), (2062, 5744), (2221, 5714), (1070, 7121), (1068, 7121), (1196, 6993), (2348, 5843), (2092, 6099), (1197, 6738), (197, 3642), (70, 3640), (2084, 1560), (3116, 528), (28, 5059), (1038, 2608), (1102, 2608), (6277, 1658)]
private def lf_5 : List (Nat × Nat) := [(1260, 6931), (1388, 6803)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 57 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 57
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
private theorem cert_0 : check 2 2 (extend g_s1 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 3 (extend g_s1 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_s1 2 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 11

private def g_s3 : Graph := extend g_s2 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_s3 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 17 (extend g_s3 4 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7212) (b := 915) sub' (by decide)
  · exact good_sound (a := 7212) (b := 915) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_3
  · exact good_sound (a := 6180) (b := 1560) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7212) (b := 979) sub' (by decide)
  · exact good_sound (a := 7212) (b := 915) sub' (by decide)
  · exact good_sound (a := 7212) (b := 915) sub' (by decide)
  · exact good_sound (a := 1134) (b := 528) sub' (by decide)
  · exact good_sound (a := 6180) (b := 1560) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 17 _ sub' cert_4

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2245) (b := 5690) sub' (by decide)
  · exact good_sound (a := 5164) (b := 3027) sub' (by decide)
  · exact good_sound (a := 5164) (b := 3027) sub' (by decide)
  · exact good_sound (a := 2118) (b := 5688) sub' (by decide)
  · exact good_sound (a := 5164) (b := 3027) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5292) (b := 2899) sub' (by decide)
  · exact good_sound (a := 5420) (b := 2771) sub' (by decide)
  · exact good_sound (a := 2118) (b := 5688) sub' (by decide)
  · exact good_sound (a := 5164) (b := 3027) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 7802) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 3 _ sub' cert_1
  · exact good_sound (a := 4261) (b := 3674) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact good_sound (a := 132) (b := 8059) sub' (by decide)
  · exact good_sound (a := 260) (b := 7931) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5285) (b := 2650) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4229) (b := 3706) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 18 (extend g_0 1 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 27 (extend g_s4 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 28 (extend g_s4 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 29 (extend g_s4 2 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 11

private def g_s6 : Graph := extend g_s5 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 33 (extend g_s6 8 6) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 8 11

private def g_s8 : Graph := extend g_s7 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 37 (extend g_s8 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 45 (extend g_s8 4 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6188) (b := 1939) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1554) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_10
  · exact good_sound (a := 6180) (b := 1560) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6188) (b := 2003) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1938) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1810) sub' (by decide)
  · exact good_sound (a := 1134) (b := 528) sub' (by decide)
  · exact good_sound (a := 6188) (b := 1552) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 45 _ sub' cert_11

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5166) (b := 3025) sub' (by decide)
  · exact good_sound (a := 5164) (b := 3025) sub' (by decide)
  · exact good_sound (a := 5164) (b := 3025) sub' (by decide)
  · exact good_sound (a := 2126) (b := 4656) sub' (by decide)
  · exact good_sound (a := 5164) (b := 3025) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5292) (b := 2897) sub' (by decide)
  · exact good_sound (a := 2253) (b := 5938) sub' (by decide)
  · exact good_sound (a := 2126) (b := 4656) sub' (by decide)
  · exact good_sound (a := 5164) (b := 3025) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2126) (b := 5041) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2118) (b := 6073) sub' (by decide)
  · exact good_sound (a := 2126) (b := 5041) sub' (by decide)
  · exact good_sound (a := 2126) (b := 5041) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_9
  · exact good_sound (a := 2126) (b := 5041) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2126) (b := 5041) sub' (by decide)
  · exact good_sound (a := 2126) (b := 6065) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 2126) (b := 5041) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 7794) sub' (by decide)
  · exact good_sound (a := 2277) (b := 522) sub' (by decide)
  · exact good_sound (a := 12) (b := 8179) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4269) (b := 3666) sub' (by decide)
  · exact good_sound (a := 6309) (b := 586) sub' (by decide)
  · exact good_sound (a := 140) (b := 8051) sub' (by decide)
  · exact good_sound (a := 268) (b := 7923) sub' (by decide)
  · exact good_sound (a := 2150) (b := 520) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 4237) (b := 3698) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 7802) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_6
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 28 _ sub' cert_7
  · exact good_sound (a := 4261) (b := 3674) sub' (by decide)
  · exact sound deg 3 29 _ sub' cert_8
  · exact good_sound (a := 132) (b := 8059) sub' (by decide)
  · exact good_sound (a := 260) (b := 7931) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5285) (b := 2650) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 4229) (b := 3706) sub' (by decide)

private def g_s9 : Graph := extend g_0 1 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 47 (extend g_s9 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 48 (extend g_s9 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 50 (extend g_s9 2 6) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 52 (extend g_s10 5 11) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1197) (b := 6738) sub' (by decide)
  · exact good_sound (a := 2245) (b := 1594) sub' (by decide)
  · exact good_sound (a := 1068) (b := 7123) sub' (by decide)
  · exact good_sound (a := 1068) (b := 7123) sub' (by decide)
  · exact good_sound (a := 2118) (b := 1592) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1196) (b := 6995) sub' (by decide)
  · exact good_sound (a := 1324) (b := 6867) sub' (by decide)
  · exact good_sound (a := 2118) (b := 1592) sub' (by decide)
  · exact good_sound (a := 1068) (b := 7123) sub' (by decide)
  · exact sound deg 6 52 _ sub' cert_15
  · exact absurd (by decide) hn

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 7802) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 48 _ sub' cert_13
  · exact good_sound (a := 4261) (b := 3674) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_14
  · exact good_sound (a := 132) (b := 8059) sub' (by decide)
  · exact good_sound (a := 260) (b := 7931) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5285) (b := 2650) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 4229) (b := 3706) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5293) (b := 2642) sub' (by decide)
  · exact sound deg 5 18 _ sub' cert_5
  · exact good_sound (a := 5293) (b := 2642) sub' (by decide)
  · exact good_sound (a := 5421) (b := 2770) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2898) sub' (by decide)
  · exact good_sound (a := 5293) (b := 2642) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 5293) (b := 2642) sub' (by decide)
  · exact node_9 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30317

theorem PEqualNP.Outside.L_lib_30317 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 1], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30317.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

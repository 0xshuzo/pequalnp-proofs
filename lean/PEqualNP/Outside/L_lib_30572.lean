import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30572

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [16, 17], [6, 18], [7, 8], [8, 19], [9, 10], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6, 17], [5, 6], [6, 7], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 19 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [17, 1, 17, 0, 0, 18, 3, 19, 4, 17, 5, 17, 17, 20, 21, 0, 22, 23, 24, 17, 13]), (12, [25, 0, 0, 26, 27, 28, 29, 30, 25, 25, 25, 25, 0, 31, 32, 2, 33, 34, 35, 25, 25]), (2, [36, 37, 0, 0, 38, 39, 40, 41, 42, 36, 43, 44, 36, 37, 45, 0, 46, 47, 48, 36, 49]), (17, [50, 51, 50, 51, 51, 0, 0, 52, 53, 50, 54, 55, 56, 51, 57, 50, 58, 0, 59, 50, 60]), (6, [61, 62, 61, 62, 62, 63, 0, 0, 0, 61, 64, 65, 66, 62, 67, 61, 62, 68, 69, 61, 70]), (17, [50, 71, 50, 71, 71, 0, 0, 52, 6, 50, 7, 72, 73, 71, 74, 50, 75, 0, 59, 50, 76]), (6, [61, 62, 61, 62, 62, 63, 0, 0, 0, 61, 77, 65, 66, 62, 67, 61, 62, 68, 69, 61, 70]), (8, [8, 78, 11, 79, 80, 81, 82, 83, 0, 0, 0, 84, 85, 78, 86, 12, 87, 88, 89, 90, 91]), (6, [61, 62, 61, 62, 62, 63, 0, 0, 0, 61, 9, 65, 66, 62, 67, 61, 62, 68, 69, 61, 70]), (20, [0, 0, 92, 93, 94, 95, 96, 97, 10, 98, 98, 99, 100, 101, 102, 103, 104, 105, 106, 98, 0]), (7, [107, 108, 108, 108, 108, 108, 108, 0, 0, 109, 110, 111, 112, 108, 113, 114, 108, 115, 116, 0, 117]), (12, [118, 0, 0, 119, 120, 121, 122, 123, 124, 118, 118, 118, 0, 125, 126, 127, 128, 129, 130, 118, 118]), (2, [131, 132, 0, 0, 133, 134, 135, 136, 137, 138, 139, 140, 141, 132, 142, 0, 143, 144, 145, 146, 147]), (10, [0, 148, 14, 149, 150, 151, 152, 153, 154, 154, 0, 155, 156, 148, 157, 15, 158, 159, 160, 154, 0]), (12, [161, 0, 0, 162, 163, 164, 165, 166, 167, 161, 167, 161, 0, 168, 169, 170, 171, 172, 173, 161, 174]), (7, [175, 176, 176, 176, 177, 176, 177, 0, 0, 178, 110, 179, 180, 176, 181, 16, 182, 183, 176, 0, 184]), (2, [185, 186, 0, 0, 187, 188, 189, 190, 191, 192, 191, 193, 194, 186, 195, 0, 196, 197, 198, 191, 199])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1123834, 563717), (1123674, 826021), (1123706, 563845), (1132026, 571909), (1123834, 580101), (1189210, 891557), (1123674, 957093), (1123706, 825989), (40966, 1580801), (40966, 2039801), (40966, 2039793), (40966, 1843169), (40966, 1580993), (40966, 1580929), (49158, 2047993), (40966, 2056185), (40966, 2039777), (40966, 1974241), (40966, 1843137), (1123834, 530949), (8198, 2072569), (1123670, 826025), (1123674, 793253), (1058118, 1022649), (1123706, 531077), (1058054, 1022713), (1057798, 1022969), (10246, 2070521), (24582, 2072569), (1123654, 957113), (1189190, 891577), (1123706, 793221)]
private def lf_1 : List (Nat × Nat) := [(1056774, 1023993), (1058282, 760341), (139290, 1613765), (1058154, 760469), (1254682, 563909), (1254426, 564165), (206874, 1611717), (208922, 1609669), (221210, 1613765), (204826, 1613765), (1058154, 1022613), (1253402, 565189), (1320362, 760405), (73818, 1613573), (73850, 1613573), (1123450, 563973), (75898, 1611525), (77946, 1609477), (90234, 1613573), (204922, 1613573), (335994, 1613573), (1122426, 564997), (139290, 1613573), (206874, 1611525), (208922, 1609477), (221210, 1613573), (204826, 1613573), (1253402, 564997), (1057898, 760597), (74106, 1613317), (1287190, 786920), (1090566, 983536)]
private def lf_2 : List (Nat × Nat) := [(1254430, 786912), (1254430, 524736), (1254430, 524672), (76282, 1611269), (78330, 1609221), (1287190, 803304), (1188894, 852448), (1090566, 917984), (1254430, 786880), (1254430, 524544), (1122810, 564741), (76283, 1607172), (108887, 1836712), (10735, 1771024), (76127, 1836704), (338367, 1574464), (76159, 1574528), (76287, 1574400), (78331, 1609220), (76283, 1611268), (117079, 1844904), (108887, 1853096), (76287, 1607168), (403903, 1640000), (76287, 1705472), (76159, 1836672), (76031, 1574656), (73982, 1574656), (76543, 1574144), (1320106, 760661), (76030, 1574656), (78078, 1574656)]
private def lf_3 : List (Nat × Nat) := [(90366, 1574656), (106750, 1574656), (205054, 1574656), (336126, 1574656), (1122554, 564997), (74110, 1580545), (106838, 1842857), (8558, 1777169), (74078, 1842849), (1254430, 531393), (74110, 1580673), (1254430, 531201), (115030, 1851049), (106838, 1859241), (74110, 1613313), (139614, 1908385), (74110, 1711617), (74110, 1842817), (10247, 1016312), (8198, 1016312), (1254422, 819688), (106842, 1842853), (1254426, 531397), (106874, 1580677), (1254426, 531205), (10759, 1016312), (1057798, 1016312), (10246, 1016312), (12294, 1016312), (24582, 1016312), (1254406, 819688), (1188870, 885240)]
private def lf_4 : List (Nat × Nat) := [(106874, 1842821), (107002, 1580549), (1056774, 1016312), (75258, 1612293), (1089542, 985080), (1089542, 985072), (1089542, 788448), (1089542, 526272), (1089542, 526208), (1089542, 526080), (77306, 1610245), (79354, 1608197), (1089542, 1001464), (1089542, 985056), (1089542, 919520), (1089542, 788416), (75262, 530945), (1089542, 991225), (1089542, 991217), (75102, 793249), (1089542, 532417), (75134, 531073), (1089542, 532225), (1097734, 999417), (1089542, 1007609), (75262, 1612289), (140638, 858785), (75102, 924321), (75134, 793217), (75262, 1579521), (272559, 755536), (270510, 755536)]
private def lf_5 : List (Nat × Nat) := [(73978, 1613573), (273071, 755024), (272558, 755536), (274606, 755536), (286894, 755536), (336046, 690000), (401582, 624464), (1319086, 755536), (10247, 1017848), (8198, 1017848), (303274, 1777493), (107866, 793253), (368826, 1580869), (107898, 531077), (106746, 1580805), (10759, 1017336), (10246, 1017848), (12294, 1017848), (24582, 1017848), (434362, 1646405), (368826, 1711941), (107898, 793221), (1056774, 1017848)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 15 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_0 15 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 4 (extend g_0 15 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 5 (extend g_0 15 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 13 (extend g_0 15 20) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1123834) (b := 563717) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 1123834) (b := 563717) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1123674) (b := 826021) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_1
  · exact good_sound (a := 1123706) (b := 563845) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_2
  · exact good_sound (a := 1123834) (b := 563717) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_3
  · exact good_sound (a := 1123834) (b := 563717) sub' (by decide)
  · exact good_sound (a := 1123834) (b := 563717) sub' (by decide)
  · exact good_sound (a := 1132026) (b := 571909) sub' (by decide)
  · exact good_sound (a := 1123834) (b := 580101) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1189210) (b := 891557) sub' (by decide)
  · exact good_sound (a := 1123674) (b := 957093) sub' (by decide)
  · exact good_sound (a := 1123706) (b := 825989) sub' (by decide)
  · exact good_sound (a := 1123834) (b := 563717) sub' (by decide)
  · exact sound deg 4 13 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30572

theorem PEqualNP.Outside.L_lib_30572 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [16, 17], [6, 18], [7, 8], [8, 19], [9, 10], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6, 17], [5, 6], [6, 7], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30572.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

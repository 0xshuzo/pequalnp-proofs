import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30520

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [17, 18], [7, 19], [8, 20], [9, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7, 18], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 14 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(21, [17, 1, 18, 2, 19, 12, 19, 13, 19, 0, 0, 20, 21, 14, 19, 22, 19, 23, 24, 19, 15, 0, 25]), (10, [0, 0, 26, 27, 28, 29, 28, 30, 28, 30, 0, 31, 32, 33, 28, 34, 28, 35, 36, 28, 30, 28, 37]), (13, [38, 38, 0, 0, 39, 40, 39, 38, 39, 38, 38, 38, 41, 0, 39, 3, 39, 42, 43, 39, 38, 39, 44]), (1, [45, 0, 0, 4, 46, 47, 46, 48, 46, 48, 48, 45, 49, 0, 46, 8, 46, 50, 51, 46, 48, 46, 52]), (10, [0, 0, 53, 5, 28, 54, 28, 55, 28, 55, 0, 56, 57, 58, 28, 59, 28, 60, 61, 28, 55, 28, 62]), (3, [63, 64, 65, 0, 0, 0, 66, 6, 67, 68, 69, 70, 71, 72, 73, 7, 74, 75, 76, 77, 78, 79, 80]), (18, [81, 82, 83, 84, 85, 85, 0, 0, 86, 87, 88, 89, 90, 91, 85, 85, 85, 85, 0, 92, 93, 94, 95]), (2, [96, 97, 0, 98, 99, 100, 101, 96, 96, 96, 96, 96, 102, 103, 0, 0, 104, 105, 106, 107, 108, 109, 110]), (10, [0, 0, 26, 9, 28, 54, 28, 55, 28, 55, 0, 31, 32, 111, 28, 112, 28, 60, 61, 28, 55, 28, 62]), (3, [63, 64, 65, 0, 0, 0, 66, 10, 67, 68, 69, 70, 71, 72, 73, 11, 74, 75, 76, 77, 78, 79, 80]), (18, [81, 82, 83, 84, 85, 85, 0, 0, 86, 87, 88, 89, 90, 91, 85, 85, 85, 85, 0, 92, 93, 94, 95]), (2, [96, 97, 0, 98, 99, 100, 101, 96, 96, 96, 96, 96, 102, 103, 0, 0, 104, 105, 106, 107, 108, 109, 110]), (3, [113, 64, 114, 0, 0, 0, 115, 116, 117, 118, 119, 120, 121, 72, 73, 122, 123, 124, 125, 126, 127, 128, 129]), (18, [130, 131, 132, 133, 133, 133, 0, 0, 134, 135, 136, 137, 138, 139, 133, 133, 133, 133, 0, 140, 141, 142, 143]), (1, [144, 0, 0, 145, 46, 146, 46, 147, 46, 147, 147, 144, 148, 0, 46, 149, 46, 150, 151, 46, 147, 46, 152]), (19, [153, 154, 155, 156, 157, 156, 157, 0, 0, 158, 159, 160, 161, 162, 157, 163, 157, 164, 165, 0, 166, 16, 167]), (8, [168, 169, 170, 171, 172, 173, 172, 174, 0, 0, 175, 176, 177, 178, 172, 179, 172, 180, 181, 172, 182, 0, 183])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1189546, 2742613), (1191595, 2736468), (1216175, 2703696), (1193643, 2738516), (1191595, 2740564), (1191595, 2736464), (1347247, 2834768), (1216175, 2965840), (1189546, 6936917), (5384875, 2737492), (1181352, 2744662), (5409455, 2704720), (1181344, 2744670), (1050240, 3137918), (5386923, 2739540), (5384875, 2741588), (1189544, 2736470), (1214120, 2711894), (1181312, 3006846), (1312384, 2875774), (5244544, 3137918), (1060483, 3129720), (5409453, 2712914), (1191587, 2736472), (1064579, 3129720), (1191555, 2998648), (1322627, 2867576), (5254787, 3129720), (1052291, 3129720), (5409453, 2704722), (1183395, 2736472), (1050242, 3129720)]
private def lf_1 : List (Nat × Nat) := [(1056387, 3129720), (1183363, 2998648), (1314435, 2867576), (5246595, 3129720), (5376683, 2737492), (1181344, 2736472), (1050240, 3129720), (5378731, 2739540), (5376683, 2741588), (5376683, 2745684), (5376683, 2737488), (1181312, 2998648), (1312384, 2867576), (5244544, 3129720), (174002, 22541), (167861, 24586), (176051, 16396), (1216183, 2638152), (1216183, 2113800), (2270642, 4217357), (4361143, 17416), (178099, 18444), (176051, 20492), (167863, 24584), (167863, 16392), (1216183, 2703688), (1347255, 2769224), (1216183, 2900296), (1216183, 2638088), (2270642, 5265933), (167863, 2113544), (174002, 4216845)]
private def lf_2 : List (Nat × Nat) := [(1928, 522295), (1928, 516150), (1928, 507956), (102359, 409640), (1928, 507952), (1150679, 2507048), (2097544, 4718135), (4295639, 410664), (1928, 522294), (1928, 520246), (1928, 516148), (1150679, 3031336), (2097544, 5766711), (102359, 2506792), (1928, 4716599), (3973, 49160), (3975, 49160), (5376685, 2745682), (135095, 49160), (135079, 49160), (4039, 49160), (8071, 49160), (12167, 49160), (69575, 49160), (135047, 49160), (266119, 49160), (528263, 49160), (1052551, 49160), (2101127, 49160), (4198279, 49160), (5409451, 2712916), (5384875, 2737488)]
private def lf_3 : List (Nat × Nat) := [(2228640, 63503), (2228640, 49164), (5409461, 2647370), (1085071, 3096944), (5409461, 2123018), (2228640, 4259343), (4361141, 25610), (169909, 26634), (167861, 28682), (2228640, 49160), (5409461, 2712906), (1216143, 2965872), (1347215, 2834800), (5409461, 2647306), (2228640, 5307919), (4361141, 2122762), (2228640, 4258831), (2097536, 522303), (2097536, 516158), (2097536, 507964), (2097536, 507960), (5343957, 2516266), (2097536, 4718143), (2097536, 523327), (2097536, 522302), (2097536, 520254), (2097536, 516156), (5343957, 3040554), (2097536, 5766719), (4295637, 2516010), (2097536, 4717631), (1052291, 3137916)]
private def lf_4 : List (Nat × Nat) := [(1183403, 2744660), (1183395, 2744668), (1050242, 3137916), (1056387, 3137916), (1216171, 2711892), (1183363, 3006844), (1314435, 2875772), (5246595, 3137916), (141226, 645205), (3146112, 1040510), (143275, 639060), (3146112, 1032312), (167855, 606288), (3146112, 5242495), (3146112, 1047679), (145323, 641108), (143275, 643156), (3146112, 1040508), (143275, 639056), (298927, 737360), (167855, 868432), (2237866, 5888597), (141226, 4839509), (1189546, 645461), (139690, 7986773), (1191595, 639316), (131496, 7994967), (1216175, 606544), (131488, 7994975), (384, 8388223), (140714, 7985749), (141738, 7984725)]
private def lf_5 : List (Nat × Nat) := [(143786, 7982677), (139688, 7986775), (164264, 7962199), (131456, 8257151), (262528, 8126079), (1048960, 7339647), (1189546, 4839765)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 21 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 21 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 12 (extend g_0 21 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 13 (extend g_0 21 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 14 (extend g_0 21 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 15 (extend g_0 21 20) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1189546) (b := 2742613) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 1191595) (b := 2736468) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact good_sound (a := 1216175) (b := 2703696) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_2
  · exact good_sound (a := 1216175) (b := 2703696) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_3
  · exact good_sound (a := 1216175) (b := 2703696) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1193643) (b := 2738516) sub' (by decide)
  · exact good_sound (a := 1191595) (b := 2740564) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_4
  · exact good_sound (a := 1216175) (b := 2703696) sub' (by decide)
  · exact good_sound (a := 1191595) (b := 2736464) sub' (by decide)
  · exact good_sound (a := 1216175) (b := 2703696) sub' (by decide)
  · exact good_sound (a := 1347247) (b := 2834768) sub' (by decide)
  · exact good_sound (a := 1216175) (b := 2965840) sub' (by decide)
  · exact good_sound (a := 1216175) (b := 2703696) sub' (by decide)
  · exact sound deg 3 15 _ sub' cert_5
  · exact absurd rfl hne
  · exact good_sound (a := 1189546) (b := 6936917) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30520

theorem PEqualNP.Outside.L_lib_30520 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [17, 18], [7, 19], [8, 20], [9, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7, 18], [6, 7], [7, 8], [8, 9], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30520.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

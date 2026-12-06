import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29780

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 5], [5, 6], [12, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [0, 6, 13, 14], [0, 6, 14], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 4 ∧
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
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 43, 0, 0, 43, 16, 43, 44, 45, 46, 0, 47, 48, 49, 50]), (1, [2, 0, 0, 6, 51, 10, 51, 52, 53, 54, 0, 55, 56, 57, 58]), (11, [59, 3, 60, 0, 0, 61, 5, 62, 63, 64, 65, 0, 66, 67, 68]), (9, [69, 0, 0, 70, 69, 69, 69, 69, 69, 0, 71, 4, 69, 69, 69]), (14, [0, 72, 73, 73, 74, 73, 0, 75, 76, 77, 78, 79, 73, 80, 0]), (14, [0, 81, 82, 82, 83, 82, 0, 84, 85, 77, 86, 79, 82, 87, 0]), (11, [59, 7, 60, 0, 0, 61, 9, 62, 63, 64, 88, 0, 66, 67, 68]), (9, [69, 0, 0, 70, 69, 69, 69, 69, 69, 0, 71, 8, 69, 69, 69]), (14, [0, 72, 73, 73, 74, 73, 0, 75, 76, 77, 89, 79, 73, 80, 0]), (14, [0, 81, 82, 82, 83, 82, 0, 84, 85, 77, 90, 79, 82, 87, 0]), (3, [91, 11, 92, 0, 0, 0, 13, 93, 94, 95, 96, 97, 98, 99, 100]), (9, [101, 0, 0, 12, 101, 101, 101, 101, 101, 0, 102, 103, 101, 101, 101]), (11, [59, 70, 60, 0, 0, 61, 104, 62, 63, 64, 88, 0, 66, 67, 68]), (6, [0, 0, 105, 105, 106, 14, 0, 107, 108, 109, 110, 111, 112, 113, 114]), (11, [59, 115, 60, 0, 0, 61, 15, 62, 63, 64, 65, 0, 66, 67, 68]), (14, [0, 116, 82, 82, 117, 82, 0, 84, 85, 77, 90, 79, 82, 87, 0]), (1, [17, 0, 0, 21, 51, 35, 51, 52, 53, 54, 0, 55, 56, 57, 58]), (3, [118, 18, 92, 0, 0, 0, 20, 93, 94, 95, 96, 97, 119, 120, 121]), (9, [101, 0, 0, 19, 101, 101, 101, 101, 101, 0, 102, 103, 101, 101, 101]), (11, [59, 70, 60, 0, 0, 61, 104, 62, 63, 64, 88, 0, 66, 67, 68]), (14, [0, 122, 123, 123, 117, 123, 0, 124, 125, 126, 86, 127, 123, 128, 0]), (11, [59, 22, 60, 0, 0, 61, 24, 62, 63, 64, 88, 0, 66, 67, 68]), (9, [69, 0, 0, 70, 69, 69, 69, 69, 69, 0, 71, 23, 69, 69, 69]), (3, [118, 103, 129, 0, 0, 0, 130, 131, 132, 95, 133, 97, 119, 120, 121]), (6, [0, 0, 134, 25, 106, 31, 0, 135, 136, 137, 138, 111, 112, 113, 114]), (2, [139, 140, 0, 0, 26, 141, 29, 142, 143, 144, 145, 0, 146, 147, 148]), (3, [118, 27, 92, 0, 0, 0, 105, 93, 94, 95, 28, 97, 149, 150, 151]), (9, [101, 0, 0, 104, 101, 101, 101, 101, 101, 0, 102, 103, 101, 101, 101]), (9, [152, 0, 0, 153, 152, 152, 152, 152, 152, 0, 153, 133, 152, 152, 152]), (9, [154, 0, 0, 155, 154, 154, 30, 154, 154, 0, 156, 157, 154, 154, 154]), (3, [118, 101, 92, 0, 0, 0, 105, 93, 94, 95, 152, 97, 149, 150, 151]), (3, [118, 158, 92, 0, 0, 0, 32, 93, 94, 95, 159, 97, 119, 120, 121])]
private def br_1 : List (Nat × List Nat) := [(4, [160, 161, 33, 162, 0, 0, 0, 163, 164, 165, 166, 167, 168, 169, 170]), (9, [171, 0, 0, 104, 171, 171, 34, 171, 171, 0, 172, 130, 171, 171, 171]), (14, [0, 173, 174, 174, 117, 174, 0, 175, 176, 177, 178, 179, 174, 180, 0]), (3, [118, 36, 92, 0, 0, 0, 38, 93, 94, 95, 96, 97, 119, 120, 121]), (9, [101, 0, 0, 37, 101, 101, 101, 101, 101, 0, 102, 103, 101, 101, 101]), (11, [59, 70, 60, 0, 0, 61, 104, 62, 63, 64, 88, 0, 66, 67, 68]), (6, [0, 0, 105, 105, 106, 39, 0, 107, 108, 109, 110, 111, 112, 113, 114]), (11, [59, 115, 60, 0, 0, 61, 40, 62, 63, 64, 65, 0, 66, 67, 68]), (4, [160, 161, 41, 162, 0, 0, 0, 163, 164, 165, 166, 167, 168, 169, 170]), (9, [171, 0, 0, 104, 171, 171, 42, 171, 171, 0, 172, 130, 171, 171, 171]), (14, [0, 173, 174, 174, 117, 174, 0, 175, 176, 177, 178, 179, 174, 180, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(4269, 1106), (4397, 1746), (4269, 1874), (4269, 1618), (4269, 3154), (8365, 21586), (4269, 25682), (4269, 17490), (4269, 82), (4397, 722), (4269, 850), (4269, 594), (4269, 2130), (8365, 20562), (4269, 24658), (4269, 16466), (2181, 29818), (2052, 30715), (6309, 1114), (2180, 30587), (2308, 30459), (2564, 30203), (3076, 29683), (6277, 25722), (10373, 21626), (18565, 13434), (2054, 29681), (2054, 29689), (2054, 30713), (28718, 3025), (20524, 4051), (2054, 28720)]
private def lf_1 : List (Nat × Nat) := [(28844, 3923), (28972, 3795), (29228, 1491), (29740, 3027), (30764, 2003), (28716, 4051), (2245, 29754), (20524, 2003), (2118, 28720), (28844, 1875), (28972, 1747), (29740, 979), (28716, 2003), (3076, 29691), (29740, 3025), (2118, 29752), (141, 28786), (12, 30707), (140, 30579), (268, 30451), (524, 30195), (1036, 29683), (2060, 30707), (4237, 24690), (8333, 20594), (16525, 12402), (14, 29681), (14, 30705), (14, 31729), (2118, 29625), (76, 30643), (4269, 80)]
private def lf_2 : List (Nat × Nat) := [(204, 30515), (332, 30387), (588, 30131), (1100, 29619), (4269, 2128), (8365, 20560), (4269, 24656), (4269, 16464), (2054, 28784), (205, 28722), (78, 28720), (141, 29810), (4237, 25714), (8333, 21618), (16525, 13426), (205, 29746), (20524, 979), (28844, 851), (28972, 723), (29228, 467), (30764, 979), (28716, 979), (12, 32755), (78, 31665), (140, 32627), (268, 32499), (1036, 31729), (2116, 30651), (2244, 30523), (2372, 30395), (2628, 30139), (3140, 29627)]
private def lf_3 : List (Nat × Nat) := [(133, 29818), (6, 28792), (4261, 1114), (132, 30587), (260, 30459), (516, 30203), (1028, 29691), (4229, 25722), (8325, 21626), (16517, 13434), (4172, 26547), (8268, 22451), (16460, 14259), (1036, 29681), (2118, 30649), (70, 29617), (70, 29625), (70, 30649), (70, 31673), (14, 28784), (1036, 28784), (6244, 1947), (2245, 1050), (2118, 24), (2373, 1690), (2245, 1818), (2245, 1562), (2118, 1048), (4204, 2064), (10340, 22427), (6244, 26523), (6244, 18331)]
private def lf_4 : List (Nat × Nat) := [(78, 29617), (78, 30641), (28718, 977), (20524, 977), (28844, 849), (28972, 721), (205, 30258), (29740, 977), (30764, 977), (28716, 977)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 1 (extend g_0 10 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 17 (extend g_s1 1 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 22 (extend g_s2 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 24 (extend g_s2 11 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2181) (b := 29818) sub' (by decide)
  · exact sound deg 3 22 _ sub' cert_2
  · exact good_sound (a := 2052) (b := 30715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6309) (b := 1114) sub' (by decide)
  · exact sound deg 6 24 _ sub' cert_3
  · exact good_sound (a := 2180) (b := 30587) sub' (by decide)
  · exact good_sound (a := 2308) (b := 30459) sub' (by decide)
  · exact good_sound (a := 2564) (b := 30203) sub' (by decide)
  · exact good_sound (a := 3076) (b := 29691) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6277) (b := 25722) sub' (by decide)
  · exact good_sound (a := 10373) (b := 21626) sub' (by decide)
  · exact good_sound (a := 18565) (b := 13434) sub' (by decide)

private def g_s3 : Graph := extend g_s1 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 36 (extend g_s3 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 38 (extend g_s3 3 6) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 29810) sub' (by decide)
  · exact sound deg 3 36 _ sub' cert_4
  · exact good_sound (a := 12) (b := 30707) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 38 _ sub' cert_5
  · exact good_sound (a := 140) (b := 30579) sub' (by decide)
  · exact good_sound (a := 268) (b := 30451) sub' (by decide)
  · exact good_sound (a := 524) (b := 30195) sub' (by decide)
  · exact good_sound (a := 1036) (b := 29683) sub' (by decide)
  · exact good_sound (a := 2060) (b := 30707) sub' (by decide)
  · exact good_sound (a := 4237) (b := 25714) sub' (by decide)
  · exact good_sound (a := 8333) (b := 21618) sub' (by decide)
  · exact good_sound (a := 16525) (b := 13426) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 17 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 4269) (b := 82) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 4269) (b := 82) sub' (by decide)
  · exact good_sound (a := 4397) (b := 722) sub' (by decide)
  · exact good_sound (a := 4269) (b := 850) sub' (by decide)
  · exact good_sound (a := 4269) (b := 594) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4269) (b := 2130) sub' (by decide)
  · exact good_sound (a := 8365) (b := 20562) sub' (by decide)
  · exact good_sound (a := 4269) (b := 24658) sub' (by decide)
  · exact good_sound (a := 4269) (b := 16466) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 4269) (b := 1106) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4269) (b := 1106) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4269) (b := 1106) sub' (by decide)
  · exact good_sound (a := 4397) (b := 1746) sub' (by decide)
  · exact good_sound (a := 4269) (b := 1874) sub' (by decide)
  · exact good_sound (a := 4269) (b := 1618) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4269) (b := 3154) sub' (by decide)
  · exact good_sound (a := 8365) (b := 21586) sub' (by decide)
  · exact good_sound (a := 4269) (b := 25682) sub' (by decide)
  · exact good_sound (a := 4269) (b := 17490) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29780

theorem PEqualNP.Outside.L_lib_29780 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 6], [12, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [0, 6, 13, 14], [0, 6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29780.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

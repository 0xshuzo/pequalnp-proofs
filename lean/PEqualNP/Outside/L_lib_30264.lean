import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30264

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 12], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 5], [5, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 12 ∧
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
  a.testBit 7 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 0, 32, 1, 32, 14, 32, 32, 32, 33, 32, 32, 27, 32, 32, 0]), (13, [34, 35, 35, 2, 35, 0, 0, 35, 36, 37, 35, 35, 9, 0, 12, 13]), (11, [38, 39, 39, 0, 0, 40, 41, 39, 42, 43, 39, 0, 3, 8, 44, 45]), (0, [0, 0, 46, 47, 4, 48, 48, 0, 49, 50, 51, 52, 48, 6, 48, 48]), (1, [53, 0, 0, 0, 5, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]), (3, [65, 66, 67, 0, 0, 68, 69, 66, 70, 71, 72, 73, 0, 74, 75, 76]), (4, [77, 78, 78, 78, 0, 0, 79, 78, 80, 81, 82, 83, 7, 0, 84, 85]), (3, [86, 66, 67, 0, 0, 87, 88, 66, 70, 71, 72, 73, 0, 89, 90, 76]), (4, [77, 91, 91, 92, 0, 0, 93, 91, 94, 95, 91, 91, 96, 0, 97, 98]), (3, [99, 100, 101, 0, 0, 102, 103, 100, 104, 105, 106, 107, 0, 10, 108, 109]), (1, [53, 0, 0, 0, 110, 54, 111, 112, 113, 114, 115, 116, 117, 11, 118, 119]), (4, [120, 121, 121, 122, 0, 0, 123, 121, 124, 125, 126, 127, 128, 0, 129, 130]), (6, [0, 131, 132, 133, 132, 134, 0, 132, 132, 135, 132, 132, 134, 132, 0, 136]), (14, [0, 137, 138, 139, 138, 140, 140, 138, 138, 141, 138, 138, 140, 138, 0, 0]), (13, [142, 143, 143, 143, 143, 0, 0, 143, 144, 145, 146, 147, 15, 0, 25, 26]), (3, [148, 149, 150, 0, 0, 102, 103, 149, 151, 152, 153, 154, 0, 16, 108, 109]), (5, [0, 155, 156, 157, 158, 0, 0, 17, 159, 160, 161, 162, 163, 24, 164, 165]), (11, [166, 167, 167, 0, 0, 168, 169, 167, 170, 171, 167, 0, 18, 23, 172, 173]), (12, [174, 174, 175, 176, 0, 0, 174, 19, 177, 178, 179, 180, 0, 181, 174, 174]), (4, [182, 183, 183, 183, 0, 0, 20, 183, 184, 185, 186, 187, 188, 0, 21, 22]), (0, [0, 0, 189, 190, 191, 192, 191, 0, 193, 194, 195, 196, 192, 79, 191, 191]), (0, [0, 0, 197, 47, 198, 199, 200, 0, 201, 202, 203, 204, 199, 84, 198, 198]), (0, [0, 0, 205, 206, 207, 208, 208, 0, 209, 210, 211, 212, 208, 85, 208, 207]), (4, [182, 183, 183, 183, 0, 0, 213, 183, 184, 185, 186, 187, 188, 0, 214, 215]), (4, [216, 217, 217, 217, 0, 0, 218, 217, 219, 220, 221, 222, 188, 0, 223, 224]), (6, [0, 131, 132, 133, 132, 134, 0, 132, 132, 135, 132, 132, 134, 132, 0, 225]), (14, [0, 137, 138, 139, 138, 140, 140, 138, 138, 141, 138, 138, 140, 138, 0, 0]), (13, [142, 143, 143, 143, 143, 0, 0, 143, 144, 145, 146, 147, 28, 0, 30, 31]), (3, [148, 149, 150, 0, 0, 226, 103, 149, 151, 152, 153, 154, 0, 29, 108, 109]), (4, [182, 183, 183, 183, 0, 0, 227, 183, 184, 185, 186, 187, 128, 0, 228, 229]), (6, [0, 131, 132, 133, 132, 134, 0, 132, 132, 135, 132, 132, 134, 132, 0, 225]), (14, [0, 137, 138, 139, 138, 140, 140, 138, 138, 141, 138, 138, 140, 138, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(60884, 4139), (61396, 4139), (11415, 53352), (11414, 53352), (11670, 53352), (11926, 53352), (3207, 61560), (3206, 61560), (3239, 61528), (3271, 12312), (3462, 61560), (3718, 61560), (19591, 12312), (35974, 12312), (8346, 56421), (60630, 4137), (8350, 53345), (8346, 57189), (8346, 56933), (8350, 56417), (8350, 55393), (131, 61560), (163, 61528), (195, 12312), (130, 61561), (898, 61561), (642, 61561), (8604, 56419), (8604, 55395), (8604, 53347), (57538, 4145), (16515, 12312)]
private def lf_1 : List (Nat × Nat) := [(32898, 28793), (397, 61554), (138, 61553), (142, 61553), (429, 61522), (49358, 12337), (398, 61553), (654, 61553), (1166, 61553), (2190, 61553), (8334, 53361), (49294, 12401), (32910, 28785), (3223, 53352), (158, 61537), (49374, 12321), (414, 61537), (670, 61537), (1182, 61537), (2206, 61537), (49310, 12385), (32926, 28769), (143, 4112), (175, 4112), (207, 4112), (8334, 4112), (16527, 4112), (3222, 53352), (11431, 4120), (11431, 53336), (3478, 53352), (3734, 53352)]
private def lf_2 : List (Nat × Nat) := [(11431, 4112), (11431, 53272), (11431, 36888), (143, 12304), (138, 12304), (142, 12304), (175, 12304), (207, 12304), (398, 12304), (654, 12304), (1166, 12304), (2190, 12304), (16527, 12304), (32910, 12304), (57804, 4147), (195, 12304), (130, 61560), (898, 61560), (642, 61560), (57804, 7219), (57804, 6195), (57820, 4131), (16515, 12304), (32898, 12304), (3223, 61544), (3222, 61544), (8355, 4120), (8355, 53336), (3478, 61544), (3734, 61544), (8367, 7184), (8367, 6160)]
private def lf_3 : List (Nat × Nat) := [(8367, 4112), (8355, 53272), (8355, 36888), (28053, 4202), (11732, 4139), (27799, 4200), (24735, 4192), (12244, 4139), (27799, 36968), (44437, 20586), (28116, 4139), (44182, 20584), (41118, 20576), (28628, 4139), (8351, 53344), (8350, 53344), (8606, 53344), (8862, 53344), (9374, 53344), (10398, 53344), (143, 61552), (138, 61552), (142, 61552), (398, 61552), (654, 61552), (1166, 61552), (2190, 61552), (11733, 4138), (8395, 7220), (11479, 4136), (8399, 4144), (8395, 7988)]
private def lf_4 : List (Nat × Nat) := [(8395, 7732), (8399, 7216), (8399, 6192), (8415, 4128), (8415, 53280), (8415, 36896), (3207, 61552), (3206, 61552), (3238, 12304), (3271, 12304), (3462, 61552), (3718, 61552), (19591, 12304), (35974, 12304), (3508, 61515), (186, 7172), (3254, 12296), (186, 7940), (186, 7684), (190, 7168), (190, 6144), (190, 12288), (159, 53344), (158, 53344), (414, 53344), (670, 53344), (1182, 53344), (2206, 53344), (8366, 4112), (49370, 7205), (52438, 12329), (8366, 53329)]
private def lf_5 : List (Nat × Nat) := [(49374, 4129), (49370, 7973), (49370, 7717), (49374, 7201), (49374, 6177), (57562, 7205), (8366, 53265), (57566, 4129), (49310, 4193), (57562, 7973), (57562, 7717), (57566, 7201), (57566, 6177), (32922, 23653), (35990, 28777), (8366, 36881), (32926, 20577), (32922, 24421), (32922, 24165), (32926, 23649), (32926, 22625), (11684, 53339), (11684, 53275), (11684, 36891), (159, 61536), (158, 61536), (223, 12320), (414, 61536), (670, 61536), (1182, 61536), (2206, 61536), (16543, 12320)]
private def lf_6 : List (Nat × Nat) := [(32926, 12320), (24735, 36960), (175, 61520), (8367, 53328), (8367, 53264), (8367, 36880)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 32 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 32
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
private theorem cert_0 : check 6 1 (extend g_0 15 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 15 5

private def g_s2 : Graph := extend g_s1 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 16 (extend g_s2 3 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 61552) sub' (by decide)
  · exact good_sound (a := 138) (b := 61552) sub' (by decide)
  · exact good_sound (a := 142) (b := 61552) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 175) (b := 12304) sub' (by decide)
  · exact good_sound (a := 207) (b := 12304) sub' (by decide)
  · exact good_sound (a := 138) (b := 61552) sub' (by decide)
  · exact good_sound (a := 398) (b := 61552) sub' (by decide)
  · exact good_sound (a := 654) (b := 61552) sub' (by decide)
  · exact good_sound (a := 1166) (b := 61552) sub' (by decide)
  · exact good_sound (a := 2190) (b := 61552) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 16 _ sub' cert_1
  · exact good_sound (a := 16527) (b := 12304) sub' (by decide)
  · exact good_sound (a := 32910) (b := 12304) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 25 (extend g_s1 13 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 26 (extend g_s1 13 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8351) (b := 53344) sub' (by decide)
  · exact good_sound (a := 8350) (b := 53344) sub' (by decide)
  · exact good_sound (a := 8350) (b := 53344) sub' (by decide)
  · exact good_sound (a := 8350) (b := 53344) sub' (by decide)
  · exact good_sound (a := 8350) (b := 53344) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8350) (b := 53344) sub' (by decide)
  · exact good_sound (a := 8606) (b := 53344) sub' (by decide)
  · exact good_sound (a := 8862) (b := 53344) sub' (by decide)
  · exact good_sound (a := 9374) (b := 53344) sub' (by decide)
  · exact good_sound (a := 10398) (b := 53344) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 25 _ sub' cert_2
  · exact sound deg 2 26 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 27 (extend g_0 15 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact good_sound (a := 61396) (b := 4139) sub' (by decide)
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact sound deg 4 27 _ sub' cert_4
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact good_sound (a := 60884) (b := 4139) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30264

theorem PEqualNP.Outside.L_lib_30264 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 12], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 5], [5, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30264.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31047

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 5], [0, 23], [1, 4], [1, 2], [2, 6], [0, 7], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 30).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 30) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 30, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 30) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 30 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 30 ∧ st.testBit v = true}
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
  a.testBit 10 && b.testBit 18 && closed g a && closed g b &&
    (List.range 30).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 30, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 30) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 30) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [8, 0, 0, 8, 0, 9, 10, 11, 12, 13, 8, 14, 15, 16, 17, 18, 19, 20, 21, 21, 22, 23, 24, 1, 2, 25, 26, 27, 28, 29]), (2, [0, 30, 0, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 46, 46, 46, 46, 0, 47, 48, 49, 50, 51, 52]), (23, [0, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 54, 54, 54, 54, 54, 0, 0, 3, 70, 71, 72, 73]), (24, [74, 0, 75, 76, 77, 78, 79, 80, 81, 82, 74, 83, 84, 85, 86, 87, 88, 89, 75, 75, 75, 75, 75, 75, 0, 0, 4, 90, 91, 92]), (25, [0, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 94, 94, 94, 94, 94, 94, 94, 0, 0, 5, 110, 111]), (26, [112, 0, 113, 114, 115, 116, 117, 118, 119, 120, 112, 121, 122, 123, 124, 125, 126, 127, 113, 113, 113, 113, 113, 113, 113, 113, 0, 0, 6, 128]), (27, [0, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 130, 130, 130, 130, 130, 130, 130, 130, 130, 0, 0, 7]), (28, [146, 0, 147, 148, 149, 150, 151, 152, 153, 154, 146, 155, 156, 157, 158, 159, 160, 161, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1049, 1073480678), (1145, 1073479686), (1113, 1073479718), (1433, 1073479718), (1305, 1073479910), (1561, 1073479910), (7193, 1073480678), (5145, 1073480678), (25625, 1073480678), (17433, 1073480678), (99353, 1073480678), (66585, 1073480678), (25168902, 8257561), (25168902, 8126489), (1049625, 1066140646), (6292505, 1066140646), (4195353, 1069286374), (33555481, 33293286), (201327641, 33293286), (134218777, 133956582), (805307417, 133956582), (536871961, 536609766), (8389657, 8127462), (1123, 8126492), (1123, 8126484), (8389657, 8127460), (8389657, 8127428), (1123, 8127364), (1123, 8127236), (1123, 8126980), (3076, 1073480187), (1123, 8386564)]
private def lf_1 : List (Nat × Nat) := [(1123, 8384516), (1123, 8380420), (1123, 8372228), (1123, 8355844), (1123, 8323076), (1123, 8257540), (1123, 8126468), (8389657, 1065092070), (8389657, 1048314854), (8389657, 1014760422), (8389657, 947651558), (8389657, 813433830), (8389657, 544998374), (50332697, 16516070), (1123, 16515076), (1123, 16515100), (1123, 16515092), (50332697, 16516068), (50332697, 16516036), (1123, 16515972), (1123, 16515844), (1123, 16515588), (8391684, 1065091579), (1123, 16775172), (1123, 16773124), (1123, 16769028), (1123, 16760836), (1123, 16744452), (1123, 16711684), (1123, 16646148), (50332697, 1023149030), (50332697, 956040166)]
private def lf_2 : List (Nat × Nat) := [(50332697, 821822438), (50332697, 553386982), (16778265, 1056703462), (1123, 33292292), (1123, 33292316), (1123, 33292308), (16778361, 1056702470), (16778329, 1056702502), (1123, 33293188), (1123, 33293060), (1123, 33292804), (1123, 33552388), (1123, 33550340), (1123, 33546244), (1123, 33538052), (1123, 33521668), (1123, 33488900), (1123, 33423364), (150995993, 117179366), (822084633, 117179366), (553649177, 519832550), (218104857, 50070502), (1123, 66846724), (1123, 66846748), (1123, 66846740), (218104857, 50070500), (218104857, 50070468), (1123, 66847620), (1123, 66847492), (1123, 66847236), (41946116, 1031537147), (1123, 67106820)]
private def lf_3 : List (Nat × Nat) := [(1123, 67104772), (1123, 67100676), (1123, 67092484), (1123, 67076100), (1123, 67043332), (1123, 66977796), (218104857, 855376870), (218104857, 586941414), (83887129, 989594598), (1123, 133955588), (1123, 133955612), (1123, 133955604), (83887225, 989593606), (83887193, 989593638), (1123, 133956484), (1123, 133956356), (1123, 133956100), (1123, 134215684), (1123, 134213636), (1123, 134209540), (1123, 134201348), (1123, 134184964), (1123, 134152196), (1123, 134086660), (620758041, 452723686), (889193497, 184288230), (1123, 268173316), (1123, 268173340), (1123, 268173332), (889193497, 184288228), (889193497, 184288196), (1123, 268174212)]
private def lf_4 : List (Nat × Nat) := [(1123, 268174084), (1123, 268173828), (192941060, 8126971), (1123, 268433412), (1123, 268431364), (1123, 268427268), (1123, 268419076), (1123, 268402692), (1123, 268369924), (1123, 268304388), (352322585, 721159142), (1123, 536608772), (1123, 536608796), (1123, 536608788), (352322681, 721158150), (352322649, 721158182), (1123, 536609668), (1123, 536609540), (1123, 536609284), (1123, 536868868), (1123, 536866820), (1123, 536862724), (1123, 536854532), (1123, 536838148), (1123, 536805380), (1123, 536739844)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (30, [])
      decide (v < 30 ∧ (g v).length < 3) && (List.range 30).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 30) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 30, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 30, w ≠ v → w ∉ g v →
      (∀ u < 30, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 30, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (30, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 4 23) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 24

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 23 25) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 30, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 23 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 50332697) (b := 16516070) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515100) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515092) sub' (by decide)
  · exact good_sound (a := 50332697) (b := 16516068) sub' (by decide)
  · exact good_sound (a := 50332697) (b := 16516036) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515972) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515844) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515588) sub' (by decide)
  · exact good_sound (a := 8391684) (b := 1065091579) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16775172) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16773124) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16769028) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16760836) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16744452) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16711684) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16646148) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515076) sub' (by decide)
  · exact good_sound (a := 1123) (b := 16515076) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 50332697) (b := 1023149030) sub' (by decide)
  · exact good_sound (a := 50332697) (b := 956040166) sub' (by decide)
  · exact good_sound (a := 50332697) (b := 821822438) sub' (by decide)
  · exact good_sound (a := 50332697) (b := 553386982) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 30, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1049) (b := 1073480678) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1049) (b := 1073480678) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1145) (b := 1073479686) sub' (by decide)
  · exact good_sound (a := 1113) (b := 1073479718) sub' (by decide)
  · exact good_sound (a := 1433) (b := 1073479718) sub' (by decide)
  · exact good_sound (a := 1305) (b := 1073479910) sub' (by decide)
  · exact good_sound (a := 1561) (b := 1073479910) sub' (by decide)
  · exact good_sound (a := 1049) (b := 1073480678) sub' (by decide)
  · exact good_sound (a := 7193) (b := 1073480678) sub' (by decide)
  · exact good_sound (a := 5145) (b := 1073480678) sub' (by decide)
  · exact good_sound (a := 25625) (b := 1073480678) sub' (by decide)
  · exact good_sound (a := 17433) (b := 1073480678) sub' (by decide)
  · exact good_sound (a := 99353) (b := 1073480678) sub' (by decide)
  · exact good_sound (a := 66585) (b := 1073480678) sub' (by decide)
  · exact good_sound (a := 25168902) (b := 8257561) sub' (by decide)
  · exact good_sound (a := 25168902) (b := 8126489) sub' (by decide)
  · exact good_sound (a := 25168902) (b := 8126489) sub' (by decide)
  · exact good_sound (a := 1049625) (b := 1066140646) sub' (by decide)
  · exact good_sound (a := 6292505) (b := 1066140646) sub' (by decide)
  · exact good_sound (a := 4195353) (b := 1069286374) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 33555481) (b := 33293286) sub' (by decide)
  · exact good_sound (a := 201327641) (b := 33293286) sub' (by decide)
  · exact good_sound (a := 134218777) (b := 133956582) sub' (by decide)
  · exact good_sound (a := 805307417) (b := 133956582) sub' (by decide)
  · exact good_sound (a := 536871961) (b := 536609766) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 30, (∀ w ∈ m v, w < 30 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 30, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_31047

theorem PEqualNP.Outside.L_lib_31047 : let N : List (List ℕ) := [[1, 3], [2, 5], [0, 23], [1, 4], [1, 2], [2, 6], [0, 7], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 1]]
∀ M : List (List ℕ), M.length = 30 →
  (∀ v : ℕ, v < 30 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 30 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31047.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

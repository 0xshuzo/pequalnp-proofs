import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30528

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [17, 18], [7, 19], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7, 18], [6, 7], [7, 8], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 12 && b.testBit 18 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [7, 1, 8, 2, 9, 3, 10, 4, 0, 0, 0, 11, 12, 5, 13, 14, 15, 16, 10, 10, 17, 6]), (21, [0, 0, 18, 19, 20, 21, 22, 23, 22, 23, 23, 24, 25, 26, 27, 28, 29, 30, 23, 22, 23, 0]), (13, [31, 32, 0, 0, 33, 34, 35, 36, 37, 38, 39, 40, 32, 0, 41, 42, 43, 44, 45, 46, 47, 48]), (3, [49, 50, 50, 0, 0, 0, 51, 52, 53, 54, 55, 56, 50, 57, 50, 58, 59, 60, 61, 62, 63, 64]), (19, [65, 66, 66, 66, 66, 66, 66, 0, 0, 67, 68, 69, 66, 70, 66, 71, 72, 66, 73, 0, 74, 75]), (1, [76, 0, 0, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 0, 87, 88, 89, 90, 91, 92, 93, 94]), (10, [0, 95, 96, 97, 98, 99, 100, 101, 100, 101, 0, 102, 95, 103, 104, 105, 106, 107, 101, 100, 101, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2242218, 903509), (145067, 901460), (153263, 852304), (153279, 786752), (145067, 903508), (610644, 3550891), (169647, 868688), (153263, 885072), (153279, 852288), (741716, 3419819), (2242218, 1952085), (1192619, 2999636), (610646, 3540648), (1200815, 2950480), (610654, 3540640), (1200831, 2884928), (676222, 3409536), (1192619, 3001684), (2708820, 1452715), (610646, 3548840), (1217199, 2966864), (1200815, 2983248), (1200831, 2950464), (610654, 3540608), (12291, 983544), (12290, 4182013), (2700626, 1493677), (145059, 852312), (2635074, 1559229), (13955, 983416), (2110722, 2083581), (13827, 983544)]
private def lf_1 : List (Nat × Nat) := [(13315, 983544), (14338, 983544), (2717010, 1477293), (2733394, 1460909), (2700610, 1493693), (2766146, 1428157), (676220, 3419779), (2635010, 1559293), (1060867, 983544), (2109442, 2084861), (20495, 917984), (20494, 917984), (2635082, 1559221), (22159, 917856), (2110730, 2083573), (22031, 917984), (21519, 917984), (22542, 917984), (28686, 917984), (53262, 917984), (2700618, 1493685), (153231, 786784), (676212, 3419787), (2635018, 1559285), (1069071, 917984), (2117646, 917984), (675967, 262528), (675966, 262528), (677503, 262528), (676991, 262528), (678014, 262528), (684158, 262528)]
private def lf_2 : List (Nat × Nat) := [(708734, 262528), (741502, 262528), (151998, 786496), (1724543, 262528), (2773118, 262528), (4099, 1040892), (136875, 909652), (2692434, 1493677), (136867, 909660), (2626882, 1559229), (5763, 1040764), (2102530, 2083581), (5635, 1040892), (5123, 1040892), (6146, 1040892), (4098, 4190205), (153259, 893268), (169643, 876884), (2692418, 1493693), (2757954, 1428157), (684412, 3411587), (2626818, 1559293), (1052675, 1040892), (2101250, 2093053), (145066, 3000661), (1192619, 902484), (2707798, 1443496), (1200815, 853328), (2707806, 1443488), (1200831, 787776), (2773374, 1312384), (1192619, 904532)]
private def lf_3 : List (Nat × Nat) := [(2707798, 1451688), (1217199, 869712), (1200815, 886096), (1200831, 853312), (2707806, 1443456)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30528

theorem PEqualNP.Outside.L_lib_30528 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [17, 18], [7, 19], [8, 9], [9, 10], [10, 20], [0, 21], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7, 18], [6, 7], [7, 8], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30528.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

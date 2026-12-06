import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31035

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 24], [0, 26], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 2], [2, 25], [0, 2], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 27).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 27) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 27) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 27 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 27 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 17 && closed g a && closed g b &&
    (List.range 27).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(25, [0, 10, 0, 1, 7, 11, 12, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 24, 25, 26, 27, 10, 0, 28]), (0, [0, 0, 29, 0, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 29, 29, 29, 29, 29, 29, 29, 2, 4, 29]), (1, [3, 0, 0, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 57, 58, 59, 60, 61, 62, 0, 63, 64]), (26, [0, 0, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 65, 65, 65, 65, 65, 65, 65, 80, 81, 0]), (24, [5, 82, 0, 83, 84, 85, 86, 82, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 96, 97, 98, 99, 100, 101, 0, 0, 102]), (26, [0, 0, 103, 104, 105, 106, 107, 70, 108, 109, 110, 111, 112, 113, 114, 115, 116, 103, 103, 103, 103, 103, 103, 103, 6, 117, 0]), (1, [80, 0, 0, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 118, 119, 119, 58, 59, 60, 61, 62, 0, 120, 121]), (26, [0, 0, 122, 123, 124, 125, 126, 70, 127, 128, 129, 130, 131, 132, 133, 134, 135, 122, 122, 122, 122, 122, 122, 122, 8, 9, 0]), (1, [136, 0, 0, 137, 138, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 139, 140, 140, 58, 59, 60, 61, 62, 0, 120, 141]), (24, [142, 82, 0, 143, 144, 85, 86, 82, 87, 88, 89, 90, 91, 92, 93, 94, 145, 146, 146, 97, 98, 99, 100, 101, 0, 0, 147])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(50331778, 83755133), (50331810, 83755037), (50331842, 83755037), (50332546, 83755133), (50332290, 83755133), (50334850, 83755133), (50333826, 83755133), (50344066, 83755133), (50339970, 83755133), (50380930, 83755133), (50364546, 83755133), (413, 67043330), (413, 66977794), (50856066, 67502205), (53477506, 67502205), (52428930, 69075069), (62914690, 69075069), (58720386, 75366525), (117440642, 16646269), (50331786, 83755013), (50331786, 83755125), (50331786, 83755109), (50331786, 83755077), (389, 66977850), (50331786, 83885829), (50331786, 83885573), (50331786, 83885061), (50331786, 83884037), (50331786, 83881989), (50331786, 83877893), (50331786, 83869701), (50331786, 83853317)]
private def lf_1 : List (Nat × Nat) := [(50331786, 83820549), (138, 134086661), (178, 134086661), (162, 134086685), (194, 134086685), (130, 134086781), (898, 134086781), (642, 134086781), (3202, 134086781), (2178, 134086781), (12418, 134086781), (8322, 134086781), (49282, 134086781), (32898, 134086781), (16777605, 16711682), (16777605, 16646146), (524418, 117833853), (3145858, 117833853), (2097282, 119406717), (12583042, 119406717), (8388738, 125698173), (33554570, 100532229), (67108994, 66977917), (131, 83755012), (131, 83755132), (131, 83755124), (131, 83755108), (131, 83755076), (67109252, 66977851), (131, 83885828), (131, 83885572), (131, 83885060)]
private def lf_2 : List (Nat × Nat) := [(131, 83884036), (131, 83881988), (131, 83877892), (131, 83869700), (131, 83853316), (131, 83820548), (131, 134086780), (131, 117309564), (16777346, 117309565), (16777354, 117309445), (16777394, 117309445), (16777378, 117309469), (16777410, 117309469), (16778114, 117309565), (16777858, 117309565), (16780418, 117309565), (16779394, 117309565), (16789634, 117309565), (16785538, 117309565), (16826498, 117309565), (16810114, 117309565), (33554821, 33488898), (33554821, 33423362), (17301634, 101056637), (19923074, 101056637), (18874498, 102629501), (29360258, 102629501), (25165954, 108920957), (83886210, 50200701), (16777347, 83755012), (16777347, 83755132), (16777347, 83755124)]
private def lf_3 : List (Nat × Nat) := [(16777347, 83755108), (16777347, 83755076), (16777347, 83885828), (16777347, 83885572), (16777347, 83885060), (16777347, 83884036), (16777347, 83881988), (16777347, 83877892), (16777347, 83869700), (16777347, 83853316), (16777347, 83820548), (16777347, 117309564), (33554821, 16711682), (33554821, 16646146), (33554563, 100532228), (67108994, 50200701), (50331779, 83755012), (50331779, 83755132), (50331779, 83755124), (50331779, 83755108), (50331779, 83755076), (50331779, 83885828), (50331779, 83885572), (50331779, 83885060), (50331779, 83884036), (50331779, 83881988), (50331779, 83877892), (50331779, 83869700), (50331779, 83853316), (50331779, 83820548), (131, 134086772), (138, 134086772)]
private def lf_4 : List (Nat × Nat) := [(178, 134086660), (413, 16711682), (413, 16646146), (67108994, 16646269), (16777347, 117309556), (16777354, 117309556), (16777394, 117309444), (413, 33488898), (413, 33423362), (83886210, 16646269)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (27, [])
      decide (v < 27 ∧ (g v).length < 3) && (List.range 27).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 27) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 27, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 27, w ≠ v → w ∉ g v →
      (∀ u < 27, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (27, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 27, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31035

theorem PEqualNP.Outside.L_lib_31035 : let N : List (List ℕ) := [[1, 3], [2, 24], [0, 26], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 2], [2, 25], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31035.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

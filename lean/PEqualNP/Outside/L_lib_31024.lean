import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31024

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [0, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [3, 21], [1, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [9, 10, 11, 0, 0, 0, 12, 1, 13, 2, 14, 3, 15, 4, 16, 5, 17, 6, 18, 7, 19, 8]), (5, [20, 20, 21, 20, 21, 0, 0, 0, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]), (7, [36, 36, 37, 36, 37, 36, 37, 0, 0, 0, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]), (9, [50, 50, 51, 50, 51, 50, 51, 50, 51, 0, 0, 0, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]), (11, [62, 62, 63, 62, 63, 62, 63, 62, 63, 62, 63, 0, 0, 0, 64, 65, 66, 67, 68, 69, 70, 71]), (13, [72, 72, 73, 72, 73, 72, 73, 72, 73, 72, 73, 72, 73, 0, 0, 0, 74, 75, 76, 77, 78, 79]), (15, [80, 80, 81, 80, 81, 80, 81, 80, 81, 80, 81, 80, 81, 80, 81, 0, 0, 0, 82, 83, 84, 85]), (17, [86, 86, 87, 86, 87, 86, 87, 86, 87, 86, 87, 86, 87, 86, 87, 86, 87, 0, 0, 0, 88, 89]), (19, [90, 90, 91, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 0, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(11, 4194292), (10, 4194292), (3145715, 12), (1398091, 2796212), (1398027, 2796276), (1397771, 2796532), (1396747, 2797556), (1392651, 2801652), (1376267, 2818036), (1310731, 2883572), (1048587, 3145716), (43, 4194260), (1572747, 52), (1398059, 2796244), (1398155, 2796084), (1397803, 2796500), (1398667, 2795572), (1396779, 2797524), (1400715, 2793524), (1392683, 2801620), (1408907, 2785332), (1376299, 2818004), (1441675, 2752564), (1310763, 2883540), (1572747, 2621492), (1048619, 3145684), (1572747, 2097204), (171, 4194132), (1572363, 244), (1397931, 2796372), (1398283, 2795764), (1396907, 2797396)]
private def lf_1 : List (Nat × Nat) := [(1400331, 2793716), (1392811, 2801492), (1408523, 2785524), (1376427, 2817876), (1441291, 2752756), (1310891, 2883412), (1572363, 2621684), (1048747, 3145556), (1572363, 2097396), (683, 4193620), (1570827, 1012), (1397419, 2796884), (1398795, 2794484), (1393323, 2800980), (1406987, 2786292), (1376939, 2817364), (1439755, 2753524), (1311403, 2882900), (1570827, 2622452), (1049259, 3145044), (1570827, 2098164), (2731, 4191572), (1564683, 4084), (1395371, 2798932), (1400843, 2789364), (1378987, 2815316), (1433611, 2756596), (1313451, 2880852), (1564683, 2625524), (1051307, 3142996), (1564683, 2101236), (10923, 4183380)]
private def lf_2 : List (Nat × Nat) := [(1540107, 16372), (1387179, 2807124), (1409035, 2768884), (1321643, 2872660), (1540107, 2637812), (1059499, 3134804), (1540107, 2113524), (43691, 4150612), (1441803, 65524), (1354411, 2839892), (1441803, 2686964), (1092267, 3102036), (1441803, 2162676), (174763, 4019540), (1572875, 262132), (1223339, 2970964), (1572875, 2359284), (699051, 3495252), (2097163, 1048564)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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

end PEqualNP.Outside.L_lib_31024

theorem PEqualNP.Outside.L_lib_31024 : let N : List (List ℕ) := [[3, 4], [0, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [3, 21], [1, 2]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31024.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

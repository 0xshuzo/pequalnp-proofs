import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31037

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 24], [0, 26], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 2], [2, 25], [0, 2], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 13 ∧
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
  a.testBit 3 && b.testBit 13 && closed g a && closed g b &&
    (List.range 27).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(25, [0, 10, 0, 1, 7, 11, 12, 13, 14, 15, 16, 17, 18, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 0, 19]), (0, [0, 0, 20, 0, 21, 22, 23, 24, 25, 26, 27, 28, 29, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 2, 4, 20]), (1, [3, 0, 0, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 0, 50, 51]), (26, [0, 0, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 64, 0]), (24, [5, 65, 0, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 0, 0, 85]), (26, [0, 0, 86, 53, 87, 88, 89, 90, 91, 92, 93, 94, 95, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 86, 6, 96, 0]), (1, [63, 0, 0, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 0, 97, 98]), (26, [0, 0, 99, 53, 100, 101, 102, 103, 104, 105, 106, 107, 108, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 8, 9, 0]), (1, [109, 0, 0, 110, 111, 112, 113, 114, 115, 116, 117, 118, 39, 40, 40, 119, 120, 121, 122, 123, 124, 125, 126, 127, 0, 128, 129]), (24, [130, 131, 0, 131, 132, 133, 134, 135, 136, 137, 138, 139, 74, 75, 75, 140, 141, 142, 143, 144, 145, 146, 147, 148, 0, 0, 149])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(29, 67100674), (29, 67108834), (29, 67108802), (29, 67108738), (29, 67108610), (29, 67108354), (29, 67107842), (29, 67106818), (29, 67104770), (29, 134209538), (50331658, 83877893), (50331658, 83886069), (50331658, 83886053), (50331658, 83886021), (50331658, 83885957), (50331658, 83885829), (50331658, 83885573), (50331658, 83885061), (50331658, 83884037), (50331658, 83881989), (10, 134209541), (58, 134209541), (42, 134209541), (202, 134209541), (138, 134209541), (778, 134209541), (522, 134209541), (3082, 134209541), (2058, 134209541), (29, 16773122), (29, 16769026), (32778, 117465093)]
private def lf_1 : List (Nat × Nat) := [(196618, 117465093), (131082, 117563397), (786442, 117563397), (524298, 117956613), (3145738, 117956613), (2097162, 119529477), (12582922, 119529477), (8388618, 125820933), (33554442, 100655109), (67108874, 67100677), (11, 83877892), (67108892, 67100675), (11, 83886068), (11, 83886052), (11, 83886020), (11, 83885956), (11, 83885828), (11, 83885572), (11, 83885060), (11, 83884036), (11, 83881988), (11, 134209540), (11, 117432324), (16777226, 117432325), (16777274, 117432325), (16777258, 117432325), (16777418, 117432325), (16777354, 117432325), (16777994, 117432325), (16777738, 117432325), (16780298, 117432325), (16779274, 117432325)]
private def lf_2 : List (Nat × Nat) := [(29, 33550338), (29, 33546242), (16809994, 100687877), (16973834, 100687877), (16908298, 100786181), (17563658, 100786181), (17301514, 101179397), (19922954, 101179397), (18874378, 102752261), (29360138, 102752261), (25165834, 109043717), (83886090, 50323461), (16777227, 83877892), (16777227, 83886068), (16777227, 83886052), (16777227, 83886020), (16777227, 83885956), (16777227, 83885828), (16777227, 83885572), (16777227, 83885060), (16777227, 83884036), (16777227, 83881988), (16777227, 117432324), (33554442, 100655108), (67108874, 50323461), (50331659, 83877892), (50331659, 83886068), (50331659, 83886052), (50331659, 83886020), (50331659, 83885956), (50331659, 83885828), (50331659, 83885572)]
private def lf_3 : List (Nat × Nat) := [(50331659, 83885060), (50331659, 83884036), (50331659, 83881988), (11, 134217716), (10, 134217716), (58, 134209540), (42, 134209556), (202, 134209556), (138, 134209652), (778, 134209652), (522, 134210036), (3082, 134210036), (2058, 134211572), (32778, 117473268), (196618, 117473268), (131082, 117571572), (786442, 117571572), (524298, 117964788), (3145738, 117964788), (2097162, 119537652), (12582922, 119537652), (8388618, 125829108), (33554443, 100655108), (29, 83877890), (16777227, 117440500), (16777226, 117440500), (16777274, 117432324), (16777258, 117432340), (16777418, 117432340), (16777354, 117432436), (16777994, 117432436), (16777738, 117432820)]
private def lf_4 : List (Nat × Nat) := [(16780298, 117432820), (16779274, 117434356), (16809994, 100696052), (16973834, 100696052), (16908298, 100794356), (17563658, 100794356), (17301514, 101187572), (19922954, 101187572), (18874378, 102760436), (29360138, 102760436), (25165834, 109051892), (29, 100655106)]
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

end PEqualNP.Outside.L_lib_31037

theorem PEqualNP.Outside.L_lib_31037 : let N : List (List ℕ) := [[1, 3], [2, 24], [0, 26], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 2], [2, 25], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31037.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

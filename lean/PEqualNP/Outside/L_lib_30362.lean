import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30362

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 5 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 17, 4, 17, 18, 19, 20, 7, 17, 12, 17]), (11, [21, 2, 22, 23, 24, 0, 0, 25, 26, 27, 28, 0, 29, 3]), (13, [0, 0, 30, 31, 32, 33, 33, 34, 35, 36, 37, 32, 33, 0]), (6, [0, 38, 39, 40, 41, 42, 0, 43, 44, 45, 46, 41, 42, 0]), (11, [47, 5, 22, 23, 24, 0, 0, 25, 26, 27, 28, 0, 48, 6]), (13, [0, 0, 49, 50, 32, 33, 33, 51, 52, 53, 37, 32, 33, 0]), (6, [0, 54, 39, 40, 41, 55, 0, 43, 44, 45, 46, 41, 55, 0]), (11, [56, 8, 57, 58, 24, 0, 0, 59, 60, 27, 9, 0, 61, 11]), (13, [0, 0, 62, 50, 32, 33, 33, 63, 64, 53, 37, 32, 33, 0]), (3, [65, 65, 65, 0, 0, 65, 65, 65, 65, 65, 0, 10, 65, 65]), (4, [66, 67, 68, 69, 0, 0, 70, 71, 72, 73, 74, 0, 75, 76]), (6, [0, 77, 78, 79, 41, 55, 0, 80, 81, 45, 82, 41, 55, 0]), (5, [83, 84, 85, 86, 13, 0, 0, 87, 88, 89, 90, 16, 0, 91]), (11, [47, 14, 22, 23, 24, 0, 0, 25, 26, 27, 28, 0, 29, 15]), (13, [0, 0, 92, 50, 32, 33, 33, 93, 94, 95, 37, 32, 33, 0]), (6, [0, 54, 39, 40, 41, 55, 0, 43, 44, 45, 46, 41, 55, 0]), (4, [96, 97, 98, 99, 0, 0, 100, 101, 102, 73, 103, 0, 104, 105])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(10322, 6061), (10450, 5933), (10578, 5805), (10834, 5549), (2709, 13418), (2076, 12771), (2072, 12771), (2064, 14319), (2204, 12643), (2332, 12515), (2576, 13807), (3088, 12771), (6805, 9322), (2195, 13932), (2195, 13416), (10320, 6063), (2074, 12384), (2323, 14060), (2195, 14188), (2195, 13928), (2074, 13408), (10901, 5226), (2140, 4515), (2136, 4515), (2128, 6063), (10387, 4192), (2268, 4387), (2396, 4259), (2640, 5551), (3152, 4515), (2205, 12386), (6301, 8290)]
private def lf_1 : List (Nat × Nat) := [(10332, 4515), (2582, 13416), (10460, 4387), (10588, 4259), (10832, 5551), (10397, 4194), (10395, 4192), (2205, 13410), (2076, 13795), (2072, 13795), (2204, 13667), (2332, 13539), (6301, 9314), (10332, 5539), (10460, 5411), (10588, 5283), (3088, 13295), (157, 13410), (1042, 15341), (28, 13795), (24, 13795), (9298, 7085), (1170, 15213), (1298, 15085), (528, 15855), (1040, 15343), (4253, 9314), (9234, 7149), (10397, 5218), (2140, 5539), (2136, 5539), (2268, 5411)]
private def lf_2 : List (Nat × Nat) := [(2396, 5283), (10395, 5216), (14418, 1965), (2773, 1066), (6355, 1580), (6355, 1064), (6483, 1708), (6355, 1836), (6355, 1576), (2267, 1056), (2773, 9258), (6291, 9836), (6419, 9964), (6291, 10092), (6291, 9832), (155, 2080), (26, 2080), (28, 14819), (24, 14819), (219, 2080), (154, 2080), (282, 2080), (1040, 14819), (4243, 2080), (8347, 2080)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30362

theorem PEqualNP.Outside.L_lib_30362 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [6, 12], [0, 13], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30362.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

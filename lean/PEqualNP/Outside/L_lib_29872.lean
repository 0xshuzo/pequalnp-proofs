import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29872

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 11], [4, 12], [13, 14], [6, 15], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6, 14], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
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
  a.testBit 1 && b.testBit 4 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 13, 1, 14, 9, 0, 15, 16, 17, 18, 19, 10, 14, 14, 11]), (11, [20, 21, 21, 0, 0, 22, 2, 23, 24, 21, 25, 0, 26, 27, 28, 29]), (10, [30, 31, 0, 0, 3, 32, 33, 34, 35, 36, 0, 37, 38, 39, 40, 41]), (14, [42, 4, 43, 44, 45, 0, 0, 46, 47, 48, 49, 50, 51, 45, 0, 52]), (2, [53, 54, 0, 0, 5, 55, 7, 56, 57, 54, 58, 0, 59, 60, 61, 62]), (15, [0, 63, 6, 64, 65, 65, 0, 66, 67, 63, 68, 69, 70, 65, 65, 0]), (8, [71, 0, 0, 72, 71, 73, 71, 71, 0, 74, 75, 76, 77, 71, 71, 73]), (8, [78, 0, 0, 79, 78, 78, 8, 78, 0, 80, 81, 82, 83, 78, 78, 78]), (15, [0, 71, 71, 84, 85, 85, 0, 86, 67, 71, 87, 88, 89, 85, 85, 0]), (12, [90, 91, 91, 91, 0, 0, 92, 93, 94, 91, 95, 96, 0, 97, 98, 99]), (3, [100, 101, 102, 0, 0, 103, 104, 105, 106, 101, 107, 108, 0, 109, 110, 111]), (5, [112, 113, 113, 113, 12, 0, 0, 114, 115, 113, 116, 117, 113, 118, 119, 0]), (12, [90, 91, 91, 91, 0, 0, 120, 93, 94, 91, 95, 96, 0, 121, 122, 123])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(37547, 26708), (37551, 24656), (37675, 26836), (37547, 26964), (38059, 27220), (37547, 27732), (37551, 26704), (2695, 61560), (2566, 61560), (35495, 28760), (2694, 61560), (2822, 61560), (3590, 61560), (39591, 24664), (43687, 20568), (51879, 12376), (35463, 28792), (1667, 61560), (1026, 63997), (34467, 28760), (1602, 63933), (1666, 63869), (1794, 63741), (1538, 63997), (3650, 61885), (38563, 24664), (9794, 55741), (17986, 47549), (34435, 28792), (4714, 27029), (4714, 26644), (2630, 28696)]
private def lf_1 : List (Nat × Nat) := [(4718, 24592), (4714, 27028), (4714, 26900), (3142, 29208), (4718, 25616), (4718, 26640), (2630, 28688), (4714, 59797), (647, 61560), (518, 61560), (33447, 28760), (646, 61560), (774, 61560), (1542, 61560), (37543, 24664), (41639, 20568), (16902, 45176), (33415, 28792), (37418, 27093), (2630, 61496), (2630, 57392), (37546, 26965), (37674, 26837), (2630, 62520), (39466, 25045), (2630, 61488), (37422, 25041), (2630, 61881), (2630, 57777), (3142, 62393), (37422, 26065), (37422, 27089)]
private def lf_2 : List (Nat × Nat) := [(2630, 61873), (582, 57777), (582, 61881), (1094, 62393), (582, 62905), (582, 63929), (582, 61873), (582, 61496), (582, 57392), (37550, 24913), (582, 62520), (582, 63544), (582, 61488), (4751, 57456), (4622, 57456), (4682, 59829), (4750, 57456), (4878, 57456), (5646, 57456), (6670, 57456), (12874, 51637), (21066, 43445), (37519, 24688), (655, 61552), (522, 63989), (526, 61552), (33455, 28752), (586, 59829), (654, 61552), (782, 61552), (1550, 61552), (2574, 61552)]
private def lf_3 : List (Nat × Nat) := [(41647, 20560), (49839, 12368), (33423, 28784), (4783, 57424), (4654, 57424), (4782, 57424), (4910, 57424), (5678, 57424), (6702, 57424), (12846, 49232), (21038, 41040), (4686, 24624), (12878, 16432), (21070, 8240), (37454, 24624)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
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

private def g_s1 : Graph := extend g_0 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 11 6) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2695) (b := 61560) sub' (by decide)
  · exact good_sound (a := 2566) (b := 61560) sub' (by decide)
  · exact good_sound (a := 2566) (b := 61560) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35495) (b := 28760) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 2694) (b := 61560) sub' (by decide)
  · exact good_sound (a := 2822) (b := 61560) sub' (by decide)
  · exact good_sound (a := 2566) (b := 61560) sub' (by decide)
  · exact good_sound (a := 3590) (b := 61560) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 39591) (b := 24664) sub' (by decide)
  · exact good_sound (a := 43687) (b := 20568) sub' (by decide)
  · exact good_sound (a := 51879) (b := 12376) sub' (by decide)
  · exact good_sound (a := 35463) (b := 28792) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 9 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 10 (extend g_0 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 11 (extend g_0 6 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 37547) (b := 26708) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 37551) (b := 24656) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 37675) (b := 26836) sub' (by decide)
  · exact good_sound (a := 37547) (b := 26964) sub' (by decide)
  · exact good_sound (a := 38059) (b := 27220) sub' (by decide)
  · exact good_sound (a := 37547) (b := 27732) sub' (by decide)
  · exact good_sound (a := 37551) (b := 26704) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_2
  · exact good_sound (a := 37551) (b := 24656) sub' (by decide)
  · exact good_sound (a := 37551) (b := 24656) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_3

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29872

theorem PEqualNP.Outside.L_lib_29872 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [13, 14], [6, 15], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6, 14], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29872.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

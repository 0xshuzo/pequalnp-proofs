import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29823

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 11 ∧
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
  a.testBit 9 && b.testBit 11 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 16, 0, 0, 17, 2, 18, 3, 6, 16, 0, 19, 20, 15]), (13, [0, 21, 22, 23, 23, 23, 0, 24, 25, 21, 21, 23, 23, 0]), (3, [26, 27, 28, 0, 0, 0, 29, 30, 31, 27, 27, 32, 32, 33]), (0, [0, 0, 34, 35, 35, 35, 35, 0, 36, 37, 4, 35, 35, 35]), (2, [38, 39, 0, 0, 40, 41, 42, 43, 44, 45, 5, 0, 46, 47]), (1, [48, 0, 0, 48, 49, 48, 50, 51, 52, 53, 0, 48, 54, 48]), (6, [0, 0, 55, 56, 57, 56, 0, 58, 59, 7, 14, 57, 57, 56]), (9, [60, 0, 0, 61, 62, 63, 64, 65, 66, 0, 67, 8, 68, 69]), (2, [38, 9, 0, 0, 70, 41, 71, 72, 73, 45, 11, 0, 74, 47]), (7, [75, 0, 76, 75, 75, 75, 75, 0, 0, 10, 77, 75, 75, 75]), (8, [78, 79, 0, 78, 78, 78, 78, 78, 0, 0, 80, 78, 78, 78]), (1, [48, 0, 0, 48, 49, 48, 50, 48, 12, 53, 0, 48, 54, 48]), (7, [81, 0, 82, 81, 81, 81, 81, 0, 0, 13, 82, 81, 81, 81]), (8, [83, 84, 0, 83, 83, 83, 83, 83, 0, 0, 79, 83, 83, 83]), (1, [85, 0, 0, 86, 87, 88, 89, 90, 91, 53, 0, 92, 93, 94]), (5, [95, 96, 97, 96, 98, 0, 0, 99, 100, 96, 96, 98, 98, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1538, 14845), (1618, 14765), (1602, 14781), (9133, 7250), (5714, 10669), (9770, 6613), (1539, 14396), (1539, 14392), (1539, 14780), (1539, 14652), (1634, 6541), (1546, 14837), (1634, 6156), (1610, 14773), (1634, 6540), (1634, 6412), (1634, 6152), (1634, 14733), (1666, 14461), (1666, 14457), (1666, 14717), (8749, 7378), (901, 15482), (518, 15481), (598, 15401), (9125, 7258), (582, 15417), (646, 15481), (774, 15481), (516, 15611), (4694, 11305), (9093, 7290)]
private def lf_1 : List (Nat × Nat) := [(1540, 14587), (594, 15789), (578, 15805), (642, 15485), (770, 15485), (514, 15869), (4690, 11693), (1794, 14460), (1794, 14456), (8751, 6224), (9771, 6612), (9771, 6484), (897, 15486), (9129, 7254), (592, 15791), (9121, 7262), (576, 15807), (896, 15487), (768, 15615), (1792, 14591), (4688, 11695), (9089, 7294), (596, 15531), (580, 15547), (900, 15483), (772, 15611), (4692, 11435), (518, 14585), (1794, 14589), (518, 15609), (518, 14841), (8877, 7506)]
private def lf_2 : List (Nat × Nat) := [(518, 15865), (770, 14585), (770, 15613), (1542, 14841), (1540, 14843), (515, 15740), (8747, 7508), (594, 14765), (8739, 7516), (578, 14781), (642, 15740), (770, 15484), (9133, 6226), (4690, 10669), (8707, 7548), (9794, 6589), (1578, 6613), (9731, 6204), (9731, 6200), (9731, 6588), (9731, 6460)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 2 1 (extend g_0 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 3 (extend g_0 10 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 7 (extend g_s1 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 14 (extend g_s1 6 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1794) (b := 14460) sub' (by decide)
  · exact good_sound (a := 1794) (b := 14456) sub' (by decide)
  · exact good_sound (a := 8751) (b := 6224) sub' (by decide)
  · exact good_sound (a := 1794) (b := 14456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9771) (b := 6612) sub' (by decide)
  · exact good_sound (a := 9771) (b := 6484) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_3
  · exact sound deg 2 14 _ sub' cert_4
  · exact good_sound (a := 8751) (b := 6224) sub' (by decide)
  · exact good_sound (a := 8751) (b := 6224) sub' (by decide)
  · exact good_sound (a := 1794) (b := 14456) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 15 (extend g_0 10 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 1538) (b := 14845) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1618) (b := 14765) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 1602) (b := 14781) sub' (by decide)
  · exact sound deg 4 3 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 1538) (b := 14845) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9133) (b := 7250) sub' (by decide)
  · exact good_sound (a := 5714) (b := 10669) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_5

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29823

theorem PEqualNP.Outside.L_lib_29823 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29823.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

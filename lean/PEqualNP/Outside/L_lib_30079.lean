import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30079

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 12 ∧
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
  a.testBit 5 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 14, 0, 0, 15, 10, 14, 16, 17, 18, 0, 13, 14, 14, 14]), (5, [0, 19, 20, 21, 22, 0, 0, 23, 24, 25, 26, 27, 2, 28, 29]), (11, [3, 30, 6, 30, 0, 0, 30, 31, 32, 33, 30, 0, 30, 30, 30]), (12, [34, 4, 35, 36, 37, 0, 0, 38, 39, 40, 5, 41, 0, 42, 43]), (14, [0, 0, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 48, 48, 0]), (1, [54, 0, 0, 55, 56, 54, 57, 54, 58, 59, 0, 60, 61, 62, 63]), (9, [64, 0, 0, 65, 66, 64, 7, 64, 67, 0, 68, 69, 8, 70, 71]), (12, [34, 72, 35, 35, 37, 0, 0, 38, 39, 40, 73, 35, 0, 74, 75]), (12, [76, 9, 35, 35, 37, 0, 0, 38, 39, 40, 77, 35, 0, 78, 79]), (14, [0, 0, 44, 44, 46, 47, 48, 49, 50, 51, 52, 44, 48, 48, 0]), (12, [80, 11, 35, 36, 37, 0, 0, 38, 39, 40, 12, 41, 0, 81, 82]), (14, [0, 0, 44, 45, 46, 83, 48, 49, 50, 51, 84, 53, 48, 48, 0]), (1, [54, 0, 0, 55, 56, 54, 57, 54, 58, 59, 0, 60, 61, 62, 63]), (3, [85, 86, 85, 0, 0, 85, 86, 85, 87, 88, 86, 0, 86, 86, 86])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(181, 29762), (2221, 29778), (309, 30402), (181, 30530), (181, 30274), (3114, 29653), (52, 30659), (56, 30659), (48, 30659), (3242, 29525), (3370, 29397), (3626, 29141), (3112, 29655), (2080, 30687), (11306, 21461), (19498, 13269), (181, 31818), (309, 32458), (181, 32586), (181, 32330), (11370, 5013), (1187, 6172), (1187, 6168), (1187, 4112), (1315, 6812), (1187, 6940), (1187, 6684), (1187, 6160), (19562, 13205), (11370, 21397), (1187, 30812), (1187, 30808)]
private def lf_1 : List (Nat × Nat) := [(1187, 28752), (16480, 8095), (1187, 28736), (1315, 31452), (1187, 31580), (1187, 31324), (27752, 4118), (1187, 30800), (163, 7196), (2219, 5140), (2221, 28754), (8419, 7196), (419, 7196), (675, 7196), (2211, 5148), (181, 28738), (8355, 7196), (16547, 7196), (673, 31838), (2985, 29782), (945, 31822), (929, 31838), (1953, 30814), (2977, 29790), (9121, 23646), (17313, 15454), (9185, 7198), (9185, 7196), (17377, 15390), (9185, 23582), (8310, 4993), (8310, 6017)]
private def lf_2 : List (Nat × Nat) := [(16502, 13185), (8310, 21377), (9314, 7069), (17506, 15261), (9314, 23453), (16480, 7198), (25696, 6174), (173, 31826), (181, 29770), (181, 30538), (181, 30282)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 10 (extend g_0 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_0 10 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 181) (b := 29762) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2221) (b := 29778) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_1
  · exact good_sound (a := 181) (b := 29762) sub' (by decide)
  · exact good_sound (a := 309) (b := 30402) sub' (by decide)
  · exact good_sound (a := 181) (b := 30530) sub' (by decide)
  · exact good_sound (a := 181) (b := 30274) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 181) (b := 29762) sub' (by decide)
  · exact good_sound (a := 181) (b := 29762) sub' (by decide)
  · exact good_sound (a := 181) (b := 29762) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30079

theorem PEqualNP.Outside.L_lib_30079 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [13, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 1, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30079.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

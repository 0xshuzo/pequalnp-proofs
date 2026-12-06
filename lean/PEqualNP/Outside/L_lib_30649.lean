import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30649

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [5, 17], [6, 7], [18, 19], [8, 9], [20, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8, 19], [7, 8], [9, 10, 21], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 13 ∧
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
  a.testBit 0 && b.testBit 13 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 9, 0, 0, 10, 2, 11, 3, 12, 4, 13, 14, 15, 16, 0, 17, 8, 18, 19, 20, 21, 22]), (9, [0, 23, 24, 24, 24, 24, 24, 24, 24, 0, 0, 25, 26, 24, 27, 24, 24, 24, 24, 24, 24, 24]), (16, [28, 29, 30, 31, 0, 0, 32, 33, 34, 35, 36, 28, 37, 31, 38, 30, 0, 39, 40, 41, 42, 43]), (5, [44, 45, 46, 47, 46, 0, 0, 0, 48, 49, 50, 44, 51, 47, 52, 46, 47, 46, 53, 54, 55, 56]), (21, [57, 5, 58, 58, 58, 58, 58, 58, 58, 0, 0, 57, 59, 58, 60, 58, 58, 58, 58, 58, 58, 0]), (10, [0, 0, 61, 61, 61, 61, 61, 61, 61, 62, 0, 63, 64, 61, 6, 61, 61, 61, 61, 61, 61, 61]), (1, [65, 0, 66, 67, 68, 69, 70, 71, 72, 73, 7, 65, 74, 0, 0, 75, 76, 77, 78, 79, 80, 81]), (9, [0, 82, 83, 83, 83, 83, 83, 83, 83, 0, 0, 84, 85, 83, 83, 83, 83, 83, 83, 83, 83, 83]), (3, [86, 87, 88, 0, 0, 89, 90, 91, 92, 93, 94, 86, 95, 96, 97, 88, 0, 98, 99, 100, 101, 102])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(264957, 24578), (68269, 4089170), (2749, 3958082), (264957, 3171586), (264957, 25602), (267005, 26626), (264957, 28674), (264957, 24576), (68269, 4121938), (2749, 4089154), (527101, 3433730), (264957, 3695874), (264957, 3171330), (264957, 2122754), (1477973, 90794), (18435, 4170748), (20483, 4172796), (18435, 4174844), (1477973, 90792), (67597, 3958754), (297717, 90122), (281315, 106508), (314103, 73736), (35509, 4023626), (68237, 3958114), (297717, 3237130), (68109, 3958242), (297717, 91146), (281315, 110604), (297717, 90120), (35509, 4154698), (330381, 3695970)]
private def lf_1 : List (Nat × Nat) := [(592525, 3433826), (1116685, 2909666), (2165261, 1861090), (2109, 3172226), (428757, 90154), (19075, 237628), (445143, 73768), (428757, 3237162), (2621, 3171714), (428757, 91178), (19075, 241724), (428757, 90152), (690901, 3499306), (428757, 3761450), (1051197, 2123138), (2099773, 1074562), (2361853, 26114), (18947, 4170236), (18947, 4174332), (3590485, 75434), (18947, 4171260), (2541911, 75432), (20995, 1322492), (18947, 4175356), (2051, 4188156), (2361855, 26112), (2361851, 26112), (2361843, 26112), (2361827, 26112), (2361795, 26112), (2691, 4187516), (2099459, 1042172)]
private def lf_2 : List (Nat × Nat) := [(2563, 4187644), (6147, 4188156), (2394619, 26112), (2427379, 26112), (2492899, 26112), (264835, 3925372), (526979, 3663228), (1051139, 3139068), (2099203, 2091004), (1314301, 25090), (3075, 4187132), (5123, 1321980), (3075, 4191228), (2061, 4155378), (297717, 24586), (346867, 40972), (2733, 4154706), (35509, 3958090), (2701, 4154738), (297717, 3171594), (2573, 4154866), (297717, 25610), (346867, 45068), (314103, 8200), (297717, 24584), (35509, 4089162), (264845, 3892594), (526989, 3630450), (1051149, 3106290), (2099725, 2057714)]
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30649

theorem PEqualNP.Outside.L_lib_30649 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 17], [6, 7], [18, 19], [8, 9], [20, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8, 19], [7, 8], [9, 10, 21], [9, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30649.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

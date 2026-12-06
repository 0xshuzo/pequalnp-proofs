import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30272

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [11, 12], [4, 5], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4, 12], [3, 4], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 14 ∧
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
  a.testBit 5 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 12, 8, 13, 10, 0, 0, 14, 15, 16, 17, 18, 19, 11, 0, 20]), (3, [2, 21, 5, 0, 0, 0, 21, 22, 23, 24, 21, 25, 26, 27, 21, 21]), (10, [3, 28, 0, 0, 29, 30, 28, 31, 32, 33, 0, 34, 35, 36, 28, 28]), (15, [0, 0, 37, 38, 39, 40, 41, 42, 43, 44, 4, 45, 46, 47, 41, 0]), (1, [48, 0, 0, 49, 50, 48, 51, 48, 52, 53, 0, 54, 55, 56, 51, 51]), (10, [6, 28, 0, 0, 29, 30, 28, 31, 32, 33, 0, 34, 35, 36, 28, 28]), (15, [0, 0, 37, 37, 39, 40, 41, 42, 43, 44, 7, 37, 37, 47, 41, 0]), (1, [48, 0, 0, 49, 57, 48, 51, 48, 52, 53, 0, 54, 55, 58, 51, 51]), (3, [59, 59, 9, 0, 0, 0, 59, 59, 59, 59, 59, 60, 61, 62, 59, 59]), (10, [63, 63, 0, 0, 64, 30, 63, 63, 63, 63, 0, 65, 66, 67, 63, 63]), (3, [68, 68, 68, 0, 0, 0, 68, 68, 68, 68, 68, 68, 68, 69, 68, 68]), (4, [70, 70, 70, 70, 0, 0, 70, 70, 70, 70, 70, 70, 70, 0, 70, 70])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1066, 64469), (40, 65495), (1194, 64341), (1322, 64213), (1578, 63957), (1064, 64471), (2088, 63447), (4136, 61399), (33834, 31701), (2229, 50250), (2357, 50890), (2229, 51018), (2229, 50762), (4277, 52298), (2229, 54346), (2229, 58442), (2221, 50242), (2221, 58450), (33890, 23437), (2349, 50882), (2221, 51010), (2221, 50754), (4269, 60498), (2221, 62546), (2221, 58434), (1187, 63580), (1187, 57432), (1187, 57424), (32864, 24463), (1187, 49216), (1315, 64220), (1187, 64348)]
private def lf_1 : List (Nat × Nat) := [(1187, 64092), (1187, 63576), (1187, 61528), (1187, 57408), (163, 64604), (171, 64596), (2221, 57426), (2221, 49218), (419, 64604), (675, 64604), (2219, 62548), (4267, 60500), (2221, 57410), (179, 56396), (8355, 56396), (2100, 51147), (4148, 53195), (2100, 55243), (2100, 59339), (2092, 51139), (2092, 59347), (4140, 61395), (2092, 63443), (2092, 59331), (48, 57295), (48, 65487), (8224, 57311)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30272

theorem PEqualNP.Outside.L_lib_30272 : let N : List (List ℕ) := [[7, 8], [2, 10], [11, 12], [4, 5], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4, 12], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30272.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

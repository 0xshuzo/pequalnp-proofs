import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30324

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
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
  a.testBit 4 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [0, 17, 0, 1, 9, 18, 17, 17, 17, 17, 17, 17, 0, 19, 20, 21]), (15, [0, 0, 22, 23, 22, 2, 24, 24, 4, 5, 25, 26, 27, 22, 22, 0]), (5, [28, 0, 29, 30, 31, 0, 0, 3, 32, 33, 34, 35, 36, 29, 29, 29]), (7, [37, 0, 0, 38, 39, 40, 41, 0, 42, 43, 44, 45, 46, 47, 48, 49]), (1, [50, 0, 0, 51, 52, 53, 54, 54, 0, 55, 56, 57, 58, 59, 60, 61]), (8, [62, 63, 0, 64, 65, 66, 63, 63, 0, 0, 6, 67, 68, 69, 70, 71]), (9, [0, 72, 73, 74, 73, 75, 72, 72, 72, 0, 0, 7, 76, 77, 78, 79]), (10, [80, 81, 0, 82, 83, 84, 81, 81, 81, 81, 0, 0, 8, 85, 86, 87]), (11, [0, 88, 89, 90, 89, 91, 88, 88, 88, 88, 88, 0, 0, 92, 93, 94]), (15, [0, 0, 22, 23, 22, 10, 24, 24, 12, 13, 25, 26, 27, 22, 22, 0]), (5, [28, 0, 29, 30, 31, 0, 0, 11, 32, 33, 34, 35, 36, 29, 29, 29]), (7, [37, 0, 0, 38, 39, 40, 41, 0, 42, 43, 95, 96, 97, 47, 48, 49]), (1, [50, 0, 0, 51, 52, 53, 54, 54, 0, 55, 56, 57, 58, 59, 60, 61]), (8, [62, 63, 0, 64, 65, 66, 63, 63, 0, 0, 14, 67, 68, 69, 70, 71]), (9, [0, 72, 73, 74, 73, 75, 72, 72, 72, 0, 0, 15, 76, 77, 78, 79]), (10, [80, 81, 0, 82, 83, 84, 81, 81, 81, 81, 0, 0, 16, 85, 86, 87]), (11, [0, 88, 89, 90, 89, 91, 88, 88, 88, 88, 88, 0, 0, 92, 93, 94])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(29, 8130), (29, 8162), (29, 65474), (29, 57282), (29, 40898), (57364, 8139), (57372, 8131), (819, 57540), (58388, 971), (63508, 971), (61460, 4043), (57, 65478), (57396, 8139), (57404, 8131), (48, 65487), (825, 57542), (569, 57798), (58420, 971), (63540, 971), (61492, 4043), (185, 65350), (184, 65351), (176, 65359), (23, 224), (23, 192), (953, 57414), (697, 57670), (3257, 57670), (2233, 59206), (4280, 61255), (23, 57568), (23, 49376)]
private def lf_1 : List (Nat × Nat) := [(23, 32992), (57620, 203), (57620, 202), (50, 65476), (29, 226), (29, 194), (57620, 7883), (57620, 7371), (57620, 6347), (57620, 4299), (29, 57538), (29, 49346), (29, 32962), (58900, 459), (29, 450), (58900, 458), (306, 65220), (29, 482), (58900, 6603), (58900, 4555), (29, 57794), (29, 49602), (29, 33218), (29, 962), (57876, 7627), (57884, 7619), (29, 994), (61972, 3531), (29, 58306), (29, 50114), (29, 33730), (64020, 1483)]
private def lf_2 : List (Nat × Nat) := [(29, 1986), (64020, 1482), (1330, 64196), (29, 2018), (29, 59330), (29, 51138), (29, 34754), (29, 4034), (59924, 5579), (59932, 5571), (29, 4066), (29, 61378), (29, 53186), (29, 36802), (7344, 58191), (6320, 59215), (4272, 61263)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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
private theorem cert_0 : check 6 1 (extend g_0 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 9 (extend g_0 12 4) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 1 _ sub' cert_0
  · exact sound deg 6 9 _ sub' cert_1
  · exact good_sound (a := 29) (b := 8162) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact good_sound (a := 29) (b := 8130) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 29) (b := 65474) sub' (by decide)
  · exact good_sound (a := 29) (b := 57282) sub' (by decide)
  · exact good_sound (a := 29) (b := 40898) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30324

theorem PEqualNP.Outside.L_lib_30324 : let N : List (List ℕ) := [[1, 3], [2, 8], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 12], [0, 2], [0, 14], [1, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30324.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

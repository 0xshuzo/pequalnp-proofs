import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30524

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [6, 19], [7, 20], [21, 22], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7], [7, 8], [8, 9, 22], [8, 9]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 14 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [9, 1, 10, 0, 0, 11, 5, 12, 6, 13, 7, 9, 14, 15, 10, 0, 16, 17, 18, 19, 8, 20, 21]), (8, [22, 2, 23, 24, 24, 24, 24, 24, 0, 0, 0, 22, 25, 26, 24, 23, 24, 24, 24, 24, 24, 24, 24]), (10, [0, 0, 27, 28, 28, 28, 28, 28, 28, 28, 0, 29, 30, 3, 28, 27, 28, 28, 28, 28, 28, 28, 28]), (1, [31, 0, 32, 33, 34, 35, 36, 37, 38, 39, 4, 31, 40, 0, 0, 41, 42, 43, 44, 45, 46, 47, 48]), (9, [0, 49, 50, 50, 50, 50, 50, 50, 50, 0, 0, 51, 52, 53, 50, 50, 50, 50, 50, 50, 50, 50, 50]), (18, [54, 55, 56, 57, 57, 0, 0, 58, 59, 60, 61, 54, 62, 63, 57, 56, 57, 57, 0, 64, 65, 66, 67]), (20, [68, 69, 70, 71, 71, 71, 71, 0, 0, 72, 73, 68, 74, 75, 71, 70, 71, 71, 71, 71, 0, 76, 77]), (8, [22, 78, 23, 79, 79, 79, 79, 79, 0, 0, 0, 22, 25, 80, 79, 23, 79, 79, 79, 79, 79, 79, 79]), (6, [81, 82, 83, 84, 84, 84, 0, 0, 85, 86, 87, 81, 88, 89, 84, 83, 84, 84, 84, 84, 0, 90, 91])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(34821, 8349690), (2239227, 49156), (2656933, 1533274), (2132613, 2057594), (35333, 8349178), (2239227, 53252), (43013, 8341498), (2722469, 1467738), (2788005, 1402202), (2919077, 1271130), (2656901, 1533306), (2132485, 6252026), (4229637, 4154874), (1214805, 6907562), (2697899, 1491284), (43015, 8339960), (2697899, 1495380), (1222997, 6899370), (2697899, 1492308), (43015, 8341496), (2699947, 1494356), (2697899, 1496404), (2051, 8382460), (34823, 8349688), (2689707, 1500500), (1182035, 6940332), (2624163, 1566044), (1050947, 7333564), (2099843, 2090364), (2307, 8382204), (2563, 8381948), (6147, 8382460)]
private def lf_1 : List (Nat × Nat) := [(34819, 8349692), (2689699, 1500508), (2755235, 1434972), (2886307, 1303900), (2624131, 1566076), (1050883, 7333628), (2099459, 6285052), (4196611, 4187900), (1215829, 6906538), (3075, 8373244), (5123, 8375292), (3075, 8377340), (3075, 8381436), (296981, 7956458), (2132677, 483354), (2173675, 442388), (2140871, 475160), (2525845, 1664362), (2132677, 484634), (428565, 7955946), (2132677, 484378), (2173675, 446484), (436245, 7948266), (3050133, 1140074), (2132677, 1533210), (2525717, 5858794), (4622869, 3761642), (1214549, 6907818), (35589, 2056314), (2697899, 1491028), (43783, 2048120), (1215061, 6907306)]
private def lf_2 : List (Nat × Nat) := [(35589, 2057338), (2697899, 1495124), (1222741, 6899626), (3312213, 4810154), (5409365, 2713002), (35845, 8348154), (44039, 8339960), (35845, 8348152), (165973, 6907818), (3181189, 1007738), (2697899, 442452), (3189383, 999544), (3181189, 1009018), (166485, 6907306), (3181189, 1008762), (2697899, 446548), (174165, 6899626), (2263637, 4810154), (4360789, 2713002)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30524

theorem PEqualNP.Outside.L_lib_30524 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [6, 19], [7, 20], [21, 22], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7], [7, 8], [8, 9, 22], [8, 9]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30524.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

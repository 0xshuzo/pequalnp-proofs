import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30594

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [16, 17], [18, 19], [6, 7], [20, 21], [22, 23], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6, 19], [5, 6], [7, 8, 21], [7, 8], [8, 9, 23], [8, 9]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 7 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [5, 1, 6, 2, 7, 3, 8, 4, 0, 0, 0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 8, 18, 19, 20]), (10, [0, 0, 21, 22, 23, 24, 25, 26, 25, 26, 0, 27, 28, 29, 30, 31, 32, 33, 34, 35, 25, 36, 26, 26]), (14, [37, 37, 0, 0, 38, 39, 40, 37, 40, 37, 37, 37, 37, 37, 0, 41, 42, 43, 44, 45, 40, 46, 37, 37]), (17, [47, 47, 47, 47, 0, 0, 48, 47, 48, 47, 47, 47, 47, 47, 47, 47, 47, 0, 49, 50, 48, 51, 47, 47]), (21, [52, 53, 54, 55, 56, 57, 58, 0, 0, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 0, 71, 72])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1345877, 12805802), (1343828, 12811947), (1311056, 12844719), (1048896, 13631167), (1345876, 12809899), (1347924, 12807851), (1352020, 12803755), (1360212, 12795563), (1343824, 12811951), (1376592, 12779183), (1442128, 12713647), (1311040, 13369023), (1573184, 13106879), (3146048, 13631167), (5243200, 9436863), (9437504, 5242559), (1344852, 12810923), (1352022, 12781224), (1312080, 12843695), (1384798, 12584608), (1049920, 13630143), (1122670, 12584576), (1346900, 12808875), (1348948, 12806827), (1360214, 12789416), (1352022, 12797608), (1344848, 12810927), (1450334, 12650144), (1384798, 12715680), (1646942, 12846752), (1384798, 13108896), (1122670, 14681728)]
private def lf_1 : List (Nat × Nat) := [(1114472, 12615299), (1336658, 12819117), (1376600, 12615331), (1066306, 13605565), (1369426, 12786349), (1442136, 12680867), (1376600, 12746403), (1638744, 12877475), (1376600, 13139619), (1114472, 14712451), (1048928, 12844687), (1189194, 13408949), (1516874, 13146805), (1779018, 12884661), (1048928, 14941839), (3221615, 12583296), (3219566, 12583296), (3211372, 12583296), (3211368, 12583296), (3407952, 12844975), (3145824, 12583296), (2097216, 13631423), (3222127, 12583296), (3222639, 12583296), (3221614, 12583296), (3223662, 12583296), (3219564, 12583296), (3227756, 12583296), (3244136, 12583296), (3211360, 12583296), (3276896, 12583296), (3407936, 13369279)]
private def lf_2 : List (Nat × Nat) := [(3670080, 13107135), (3145792, 13631423), (7416431, 8388992), (11610735, 4194688)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30594

theorem PEqualNP.Outside.L_lib_30594 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [18, 19], [6, 7], [20, 21], [22, 23], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [5, 6, 19], [5, 6], [7, 8, 21], [7, 8], [8, 9, 23], [8, 9]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30594.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

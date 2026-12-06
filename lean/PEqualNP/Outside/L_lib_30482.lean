import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30482

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 6], [6, 7], [18, 19], [20, 21], [9, 10], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [7, 8, 19], [7, 8], [8, 9, 21], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 12 ∧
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
  a.testBit 8 && b.testBit 12 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 10, 2, 10, 5, 0, 0, 0, 11, 9, 12, 13, 10, 10, 10, 14, 15, 10, 16, 17, 18, 19, 20]), (9, [0, 21, 22, 21, 23, 21, 24, 25, 26, 0, 0, 27, 28, 29, 30, 31, 32, 21, 33, 34, 35, 36, 37]), (17, [38, 38, 3, 38, 0, 0, 39, 40, 38, 38, 41, 38, 42, 38, 43, 44, 45, 0, 46, 47, 48, 49, 50]), (14, [51, 51, 0, 0, 52, 53, 54, 55, 51, 51, 56, 51, 57, 58, 0, 59, 60, 4, 61, 62, 63, 64, 65]), (3, [66, 66, 67, 0, 0, 68, 69, 70, 66, 66, 71, 66, 67, 66, 72, 73, 74, 0, 75, 76, 77, 78, 79]), (16, [80, 6, 81, 0, 0, 82, 83, 84, 80, 80, 85, 80, 81, 86, 87, 81, 0, 88, 89, 90, 91, 92, 93]), (17, [38, 38, 7, 38, 0, 0, 39, 40, 38, 38, 41, 38, 42, 38, 43, 44, 45, 0, 46, 47, 48, 49, 50]), (14, [51, 51, 0, 0, 94, 94, 54, 55, 51, 51, 56, 51, 57, 58, 0, 95, 96, 8, 61, 62, 63, 64, 65]), (3, [66, 66, 97, 0, 0, 98, 69, 70, 66, 66, 71, 66, 97, 66, 72, 73, 74, 0, 75, 76, 77, 78, 79]), (21, [99, 100, 101, 100, 101, 100, 101, 101, 0, 0, 102, 103, 101, 104, 105, 101, 101, 100, 101, 101, 101, 0, 106])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(297813, 159786), (4334890, 4037333), (297813, 4355114), (4336938, 4035285), (330581, 192554), (297813, 225322), (4597034, 3775189), (4859178, 3513045), (5383466, 2988757), (6432042, 1940181), (297813, 4354090), (298325, 3306154), (295764, 161835), (262992, 260143), (262976, 260159), (1049472, 260159), (768, 260159), (297812, 159787), (142635, 4035284), (303956, 153643), (312148, 145451), (295760, 227375), (328528, 194607), (262912, 260159), (525056, 260159), (1049344, 260159), (2097920, 260159), (298325, 7500458), (142091, 102452), (404299, 102452), (1190795, 102452), (143115, 102452)]
private def lf_1 : List (Nat × Nat) := [(35637, 159754), (158475, 102452), (174859, 69684), (207627, 36916), (404235, 102452), (666379, 102452), (1190667, 102452), (2239243, 102452), (4336395, 102452), (19203, 233532), (289651, 233484), (289635, 233484), (289603, 233532), (1076099, 233532), (28419, 233532), (166669, 28674), (27395, 233532), (322419, 200716), (355187, 167948), (289539, 233532), (551683, 233532), (1075971, 233532), (2124547, 233532), (4221699, 233532), (11019, 102452), (420723, 102412), (420691, 102444), (273227, 102452), (1059723, 102452), (12043, 102452), (27403, 102452), (43787, 69684)]
private def lf_2 : List (Nat × Nat) := [(76555, 36916), (273163, 102452), (535307, 102452), (1059595, 102452), (2108171, 102452), (4205323, 102452), (68357, 159802), (11067, 102404), (4466010, 3250853), (363333, 159802), (1149829, 159802), (102149, 159802), (19259, 110596), (11067, 118788), (4466010, 3381925), (363269, 159802), (625413, 159802), (1149701, 159802), (2198277, 159802), (4295429, 159802), (27443, 233484), (60211, 200716), (92931, 167996), (158515, 102412), (4613458, 3250861), (4335402, 4036821), (297813, 3305642), (142123, 4034772), (297813, 7500970), (4335402, 4036820), (150315, 4042964), (142123, 4051156)]
private def lf_3 : List (Nat × Nat) := [(297813, 7499946)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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

end PEqualNP.Outside.L_lib_30482

theorem PEqualNP.Outside.L_lib_30482 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 6], [6, 7], [18, 19], [20, 21], [9, 10], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [7, 8, 19], [7, 8], [8, 9, 21], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30482.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30487

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [16, 17], [18, 19], [8, 9], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 7 ∧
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
  a.testBit 6 && b.testBit 7 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(21, [0, 0, 12, 1, 13, 2, 14, 3, 14, 7, 14, 15, 16, 17, 18, 19, 20, 21, 14, 22, 14, 0]), (14, [23, 24, 0, 0, 25, 26, 24, 23, 24, 23, 24, 27, 28, 29, 0, 30, 31, 32, 24, 33, 24, 24]), (3, [34, 35, 34, 0, 0, 0, 35, 34, 35, 34, 35, 36, 37, 35, 38, 34, 39, 40, 35, 41, 35, 35]), (20, [42, 43, 44, 45, 46, 47, 48, 4, 48, 0, 0, 49, 50, 51, 52, 53, 54, 55, 48, 56, 0, 6]), (19, [57, 58, 59, 60, 61, 62, 63, 0, 0, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 0, 5, 74]), (8, [75, 76, 77, 78, 79, 80, 81, 82, 0, 0, 83, 84, 85, 86, 87, 88, 89, 90, 81, 91, 0, 92]), (10, [0, 93, 94, 95, 96, 97, 98, 99, 98, 99, 0, 100, 101, 102, 103, 104, 105, 106, 98, 107, 98, 0]), (7, [108, 109, 110, 111, 112, 113, 8, 0, 0, 0, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125]), (20, [42, 43, 44, 45, 46, 47, 48, 9, 48, 0, 0, 49, 50, 51, 52, 53, 54, 55, 48, 56, 0, 11]), (19, [57, 58, 59, 60, 61, 62, 63, 0, 0, 126, 65, 66, 67, 68, 69, 70, 71, 72, 73, 0, 10, 74]), (8, [75, 76, 77, 78, 79, 80, 81, 82, 0, 0, 127, 84, 85, 86, 87, 88, 89, 90, 81, 91, 0, 128]), (10, [0, 93, 94, 95, 96, 97, 98, 99, 98, 99, 0, 100, 101, 102, 103, 104, 105, 106, 98, 107, 98, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(3442004, 228011), (3409232, 260783), (3409216, 260799), (3444052, 225963), (3446100, 223915), (3450196, 219819), (3458388, 211627), (3442000, 228015), (3474752, 195263), (3540288, 129727), (3933504, 260799), (3409240, 31363), (3425602, 236221), (3433810, 236205), (3409240, 228003), (3435842, 234173), (3437890, 232125), (3433794, 236221), (3466578, 203437), (3499330, 170685), (3564866, 105149), (3958082, 236221), (3474784, 64143), (3417418, 236213), (3419466, 234165), (3421514, 232117), (3433802, 236213), (3482954, 170677), (3548490, 105141), (3941706, 236213), (1321311, 2098816), (1319262, 2098816)]
private def lf_1 : List (Nat × Nat) := [(1311068, 2098816), (1311064, 2098816), (1311056, 2358959), (1376608, 2098816), (1311040, 2358975), (1321310, 2098816), (1323358, 2098816), (1319260, 2098816), (1327452, 2098816), (1343824, 2326191), (1376576, 2293439), (1442112, 2227903), (1835328, 2358975), (796767, 3147648), (794718, 3147648), (786524, 3147648), (786520, 3147648), (786512, 3407791), (852064, 3147648), (524352, 3407807), (797279, 3147136), (797791, 1048960), (796766, 3147648), (798814, 3147648), (794716, 3147648), (802908, 3147648), (819280, 3375023), (852032, 3342271), (917568, 3276735), (786496, 3407807), (2893919, 1048960), (272735, 2098816)]
private def lf_2 : List (Nat × Nat) := [(270686, 2098816), (262492, 2098816), (262488, 2098816), (262480, 2358959), (328032, 2098816), (262464, 2358975), (1845855, 384), (1845855, 2098560), (272734, 2098816), (274782, 2098816), (270684, 2098816), (278876, 2098816), (295248, 2326191), (328000, 2293439), (393536, 2227903), (786752, 2358975), (1845855, 2097536), (3443029, 222890), (1344852, 228011), (3451223, 198312), (1312080, 260783), (3418463, 198304), (1312064, 260799), (3418463, 1664), (1346900, 225963), (1348948, 223915), (1353044, 219819), (1361236, 211627), (1344848, 228015), (1377600, 195263), (1443136, 129727), (1836352, 260799)]
private def lf_3 : List (Nat × Nat) := [(2361152, 260287), (297813, 221354), (2361152, 229564), (306007, 196776), (2361152, 196784), (273247, 196768), (297813, 2319530), (299861, 223402), (297813, 225450), (314199, 204968), (306007, 213160), (2361152, 229560), (273247, 196736), (273247, 131200), (535391, 262272), (273247, 524416), (297813, 3368106), (297813, 2318506), (797279, 1048960), (1870421, 2319786), (1870421, 2318762)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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

end PEqualNP.Outside.L_lib_30487

theorem PEqualNP.Outside.L_lib_30487 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [16, 17], [18, 19], [8, 9], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30487.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

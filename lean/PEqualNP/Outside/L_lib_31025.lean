import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31025

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 3], [0, 4], [3, 5], [5, 6], [0, 2], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [1, 20], [1, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 10, 0, 0, 1, 11, 2, 12, 3, 13, 4, 14, 5, 15, 6, 16, 7, 17, 8, 18, 9]), (1, [0, 0, 19, 20, 0, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]), (3, [37, 37, 38, 0, 38, 0, 0, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]), (6, [53, 53, 54, 53, 54, 54, 0, 0, 0, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66]), (8, [67, 67, 68, 67, 68, 68, 67, 68, 0, 0, 0, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]), (10, [79, 79, 80, 79, 80, 80, 79, 80, 79, 80, 0, 0, 0, 81, 82, 83, 84, 85, 86, 87, 88]), (12, [89, 89, 90, 89, 90, 90, 89, 90, 89, 90, 89, 90, 0, 0, 0, 91, 92, 93, 94, 95, 96]), (14, [97, 97, 98, 97, 98, 98, 97, 98, 97, 98, 97, 98, 97, 98, 0, 0, 0, 99, 100, 101, 102]), (16, [103, 103, 104, 103, 104, 104, 103, 104, 103, 104, 103, 104, 103, 104, 103, 104, 0, 0, 0, 105, 106]), (18, [107, 107, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 0, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(3, 2097148), (699043, 1398108), (699011, 1398140), (698883, 1398268), (698371, 1398780), (696323, 1400828), (688131, 1409020), (655363, 1441788), (524291, 1572860), (786414, 17), (786410, 17), (786402, 17), (786370, 17), (786306, 17), (786178, 17), (785922, 17), (785410, 17), (784386, 17), (782338, 17), (778242, 17), (770050, 17), (753666, 17), (720898, 17), (655362, 1441789), (786434, 17), (524290, 1572861), (1048578, 17), (11, 2097140), (786371, 28), (699019, 1398132), (699075, 1398044), (698891, 1398260)]
private def lf_1 : List (Nat × Nat) := [(699331, 1397788), (698379, 1398772), (700355, 1396764), (696331, 1400820), (704451, 1392668), (688139, 1409012), (720835, 1376284), (655371, 1441780), (786371, 1310748), (524299, 1572852), (786371, 1048604), (75, 2097076), (786179, 124), (698955, 1398196), (699139, 1397884), (698443, 1398708), (700163, 1396860), (696395, 1400756), (704259, 1392764), (688203, 1408948), (720643, 1376380), (655435, 1441716), (786179, 1310844), (524363, 1572788), (786179, 1048700), (331, 2096820), (785411, 508), (698699, 1398452), (699395, 1397244), (696651, 1400500), (703491, 1393148), (688459, 1408692)]
private def lf_2 : List (Nat × Nat) := [(719875, 1376764), (655691, 1441460), (785411, 1311228), (524619, 1572532), (785411, 1049084), (1355, 2095796), (782339, 2044), (697675, 1399476), (700419, 1394684), (689483, 1407668), (716803, 1378300), (656715, 1440436), (782339, 1312764), (525643, 1571508), (782339, 1050620), (5451, 2091700), (770051, 8188), (693579, 1403572), (704515, 1384444), (660811, 1436340), (770051, 1318908), (529739, 1567412), (770051, 1056764), (21835, 2075316), (720899, 32764), (677195, 1419956), (720899, 1343484), (546123, 1551028), (720899, 1081340), (87371, 2009780), (786435, 131068), (611659, 1485492)]
private def lf_3 : List (Nat × Nat) := [(786435, 1179644), (349515, 1747636), (1048579, 524284)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31025

theorem PEqualNP.Outside.L_lib_31025 : let N : List (List ℕ) := [[2, 3], [0, 4], [3, 5], [5, 6], [0, 2], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [1, 20], [1, 4]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31025.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

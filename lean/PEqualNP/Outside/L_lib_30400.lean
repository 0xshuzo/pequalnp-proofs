import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30400

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 5 ∧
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
  a.testBit 4 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 17, 0, 0, 17, 4, 17, 18, 19, 20, 0, 21, 7, 17, 12, 17]), (13, [22, 2, 23, 24, 25, 0, 0, 26, 27, 28, 29, 30, 31, 0, 32, 3]), (15, [0, 0, 33, 34, 35, 36, 36, 37, 38, 39, 40, 41, 42, 35, 36, 0]), (6, [0, 43, 44, 45, 46, 47, 0, 48, 49, 50, 51, 52, 53, 46, 47, 0]), (13, [54, 5, 23, 24, 25, 0, 0, 26, 27, 28, 55, 30, 31, 0, 56, 6]), (15, [0, 0, 57, 34, 35, 36, 36, 58, 59, 60, 61, 62, 42, 35, 36, 0]), (6, [0, 63, 44, 45, 46, 64, 0, 48, 49, 50, 51, 52, 53, 46, 64, 0]), (13, [65, 8, 66, 67, 25, 0, 0, 68, 69, 70, 55, 30, 9, 0, 71, 11]), (15, [0, 0, 72, 34, 35, 36, 36, 73, 74, 60, 75, 62, 42, 35, 36, 0]), (3, [76, 76, 76, 0, 0, 76, 76, 76, 76, 76, 76, 76, 0, 10, 76, 76]), (4, [77, 78, 79, 80, 0, 0, 81, 82, 83, 84, 85, 86, 87, 0, 88, 89]), (6, [0, 90, 91, 92, 46, 64, 0, 93, 94, 95, 51, 52, 96, 46, 64, 0]), (5, [97, 98, 99, 100, 13, 0, 0, 101, 102, 103, 104, 105, 106, 16, 0, 107]), (13, [54, 14, 23, 24, 25, 0, 0, 26, 27, 28, 55, 30, 31, 0, 32, 15]), (15, [0, 0, 108, 34, 35, 36, 36, 109, 110, 60, 61, 111, 42, 35, 36, 0]), (6, [0, 63, 44, 45, 46, 64, 0, 48, 49, 50, 51, 52, 53, 46, 64, 0]), (4, [112, 113, 114, 115, 0, 0, 116, 117, 118, 119, 120, 86, 121, 0, 122, 123])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(42066, 22957), (42706, 22829), (42834, 22701), (42578, 22957), (44626, 20909), (10389, 54890), (8220, 51171), (8216, 51171), (8208, 57327), (8348, 51043), (8476, 50915), (8728, 50659), (11413, 53866), (10256, 55279), (12304, 51171), (26773, 38506), (9875, 55404), (10774, 53352), (41040, 24495), (8730, 49248), (10003, 55532), (9875, 55660), (9363, 55916), (10774, 54376), (9875, 55400), (8730, 53344), (43157, 22122), (8284, 18339), (8280, 18339), (8272, 24495), (42131, 16480), (8412, 18211)]
private def lf_1 : List (Nat × Nat) := [(8540, 18083), (8792, 17827), (11348, 21419), (10320, 22447), (12368, 18339), (8349, 50786), (11284, 54251), (24733, 34402), (41052, 18339), (41180, 18211), (41308, 18083), (11286, 53864), (8730, 50272), (43088, 22447), (41117, 18018), (41627, 16480), (8349, 54882), (8220, 55267), (8216, 55267), (8348, 55139), (8476, 55011), (8728, 54755), (24733, 38498), (41052, 22435), (41180, 22307), (41308, 22179), (8730, 54368), (12304, 53231), (157, 54882), (5650, 59885), (28, 55267), (24, 55267)]
private def lf_2 : List (Nat × Nat) := [(38482, 27053), (5778, 59757), (5906, 59629), (536, 54755), (5136, 60399), (2064, 63471), (4112, 61423), (16541, 38498), (38418, 27117), (41117, 22114), (8284, 22435), (8280, 22435), (8412, 22307), (8540, 22179), (8792, 21923), (41627, 20576), (58962, 6573), (10453, 5674), (26323, 6188), (10967, 4136), (26451, 6316), (26323, 6444), (25811, 6700), (10967, 5160), (26323, 6184), (8923, 4128), (10453, 38442), (26259, 39020), (26387, 39148), (26259, 39276), (26259, 39016), (667, 8224)]
private def lf_3 : List (Nat × Nat) := [(538, 8224), (28, 59363), (24, 59363), (731, 8224), (666, 8224), (794, 8224), (536, 58851), (1048, 8224), (4112, 59363), (17555, 8224), (33435, 8224)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30400

theorem PEqualNP.Outside.L_lib_30400 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30400.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

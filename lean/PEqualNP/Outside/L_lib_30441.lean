import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30441

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [16, 17], [7, 8], [8, 9], [9, 18], [19, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [6, 7, 17], [6, 7], [9, 10], [0, 10, 20], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 14 ∧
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
  a.testBit 6 && b.testBit 14 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 9, 2, 10, 7, 10, 8, 0, 0, 0, 11, 12, 13, 14, 10, 10, 10, 10, 15, 16, 17]), (20, [0, 18, 19, 20, 21, 20, 22, 20, 22, 22, 0, 23, 24, 25, 20, 20, 26, 27, 28, 29, 0]), (12, [30, 0, 0, 31, 32, 31, 30, 31, 30, 30, 33, 34, 0, 3, 31, 31, 35, 36, 37, 30, 38]), (20, [0, 18, 4, 20, 39, 20, 40, 20, 40, 40, 0, 41, 42, 43, 20, 20, 44, 45, 46, 47, 0]), (2, [48, 49, 0, 0, 0, 50, 5, 51, 52, 53, 54, 55, 56, 6, 57, 58, 59, 60, 61, 62, 63]), (4, [64, 65, 66, 67, 0, 0, 0, 68, 69, 70, 71, 72, 73, 74, 67, 67, 75, 76, 77, 78, 79]), (1, [80, 0, 81, 82, 83, 84, 80, 80, 80, 80, 85, 80, 86, 0, 0, 87, 88, 89, 90, 80, 91]), (2, [92, 93, 0, 0, 0, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109]), (4, [110, 111, 112, 112, 0, 0, 0, 113, 114, 115, 116, 117, 118, 119, 112, 112, 120, 121, 122, 123, 124])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(527189, 254122), (535383, 245928), (527189, 255146), (529237, 256170), (527189, 258218), (527189, 254120), (527189, 517290), (1051477, 779434), (527189, 1303722), (265557, 1827498), (1573716, 260267), (273751, 1819304), (1573712, 260271), (1049408, 260287), (1575764, 258219), (1577812, 256171), (1581908, 252075), (1639232, 194751), (1704768, 129215), (1835840, 260287), (1573696, 260287), (529217, 245948), (271702, 1825449), (531281, 245932), (532289, 245948), (531265, 245948), (596801, 180412), (662337, 114876), (793409, 245948), (1579841, 245948), (1573712, 245932), (1049408, 245948)]
private def lf_1 : List (Nat × Nat) := [(267605, 1829546), (265557, 1831594), (265557, 1827496), (1639232, 180412), (1704768, 114876), (1835840, 245948), (1573696, 245948), (534490, 22533), (539609, 16390), (535387, 213156), (535387, 16516), (539353, 279814), (273883, 1589764), (539609, 17414), (537563, 18436), (535515, 20484), (535515, 16388), (535387, 245924), (535387, 213124), (535387, 147588), (539609, 279558), (1063897, 541702), (535515, 1064964), (196, 63515), (196, 57370), (633835, 16404), (196, 49176), (633707, 16532), (196, 1900315), (196, 1637915), (196, 64539), (196, 63514)]
private def lf_2 : List (Nat × Nat) := [(196, 61466), (196, 57368), (699243, 82068), (633707, 147604), (196, 1900059), (196, 1637403), (196, 1113115), (527299, 24580), (263510, 1833641), (527323, 24580), (527315, 24580), (592867, 24580), (528323, 24580), (531395, 24580), (560083, 24580), (592835, 24580), (658371, 24580), (789443, 24580), (1575875, 24580), (208, 30727), (208, 24582), (271706, 1792677), (527173, 245944), (271706, 1596037), (208, 1867527), (208, 1605127), (208, 31751), (208, 30726), (208, 28678), (208, 24580), (208, 16388), (271706, 1825445)]
private def lf_3 : List (Nat × Nat) := [(600903, 180408), (666439, 114872), (208, 1867271), (208, 1604615), (208, 1080327), (192, 63519), (192, 57374), (192, 49180), (370026, 1596053), (192, 1900319), (192, 1637919), (192, 64543), (192, 63518), (192, 61470), (192, 57372), (435562, 1661589), (370026, 1727125), (192, 1900063), (192, 1637407), (192, 1113119)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30441

theorem PEqualNP.Outside.L_lib_30441 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [16, 17], [7, 8], [8, 9], [9, 18], [19, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [6, 7, 17], [6, 7], [9, 10], [0, 10, 20], [0, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30441.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

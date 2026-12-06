import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30321

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 10 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 17, 1, 18, 2, 0, 0, 6, 7, 19, 18, 9, 13]), (9, [20, 0, 0, 21, 22, 21, 20, 20, 20, 0, 21, 23, 24]), (9, [20, 0, 0, 21, 3, 21, 20, 20, 20, 0, 21, 23, 24]), (2, [25, 25, 0, 0, 0, 4, 25, 26, 27, 28, 29, 30, 31]), (1, [32, 0, 0, 33, 34, 5, 35, 36, 37, 38, 0, 39, 40]), (12, [41, 42, 43, 43, 43, 0, 0, 44, 45, 46, 43, 43, 0]), (0, [0, 0, 47, 48, 49, 48, 50, 0, 51, 52, 48, 53, 54]), (7, [55, 0, 56, 57, 58, 57, 55, 0, 0, 8, 57, 59, 60]), (9, [61, 0, 0, 62, 63, 62, 61, 64, 62, 0, 62, 65, 66]), (1, [32, 0, 0, 10, 34, 12, 35, 36, 37, 38, 0, 67, 40]), (2, [25, 25, 0, 0, 0, 33, 25, 26, 27, 28, 68, 11, 31]), (4, [69, 69, 69, 70, 0, 0, 69, 71, 72, 73, 70, 0, 74]), (4, [69, 69, 75, 75, 0, 0, 69, 76, 77, 78, 75, 0, 74]), (1, [32, 0, 0, 14, 34, 16, 35, 36, 37, 38, 0, 67, 79]), (3, [80, 80, 15, 0, 0, 0, 80, 81, 82, 83, 84, 85, 86]), (9, [20, 0, 0, 21, 87, 88, 20, 20, 20, 0, 21, 89, 90]), (11, [91, 91, 92, 92, 92, 0, 91, 93, 94, 95, 92, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(6613, 1066), (6231, 1064), (6613, 1578), (961, 7228), (6230, 1961), (7121, 1068), (7105, 1084), (5057, 3132), (71, 7224), (199, 7224), (327, 7224), (583, 7224), (1009, 1028), (6215, 1080), (4167, 3128), (67, 7228), (6234, 1957), (6226, 1965), (66, 8125), (195, 7228), (835, 7228), (579, 7228), (6211, 1084), (4163, 3132), (98, 8093), (485, 7194), (99, 7196), (99, 8092), (99, 7964), (99, 7708), (6229, 1962), (6230, 1065)]
private def lf_1 : List (Nat × Nat) := [(6225, 1966), (65, 8126), (6485, 1194), (6741, 1194), (6209, 1982), (4161, 4030), (193, 7998), (6357, 1834), (6230, 1193), (6353, 1838), (6337, 1854), (4289, 3902), (705, 7484), (6231, 1832), (6865, 1324), (6231, 1960), (6849, 1340), (4801, 3388), (6210, 1981), (107, 1028), (87, 7208), (2151, 1048), (215, 7208), (343, 7208), (599, 7208), (4183, 3112), (99, 1052), (99, 1948), (99, 1820), (99, 1564), (4162, 4029), (75, 7220)]
private def lf_2 : List (Nat × Nat) := [(203, 7220), (843, 7220), (587, 7220), (119, 1032), (6218, 1973), (4170, 4021), (1009, 1036), (993, 1036), (3041, 1036), (5057, 1036), (2135, 5160), (99, 3100), (99, 3996), (99, 3868), (99, 3612)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30321

theorem PEqualNP.Outside.L_lib_30321 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30321.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

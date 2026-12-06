import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30320

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [0, 8], [0, 1], [4, 5], [5, 10], [6, 11], [2, 7], [0, 2], [3, 9], [0, 3], [5, 6], [6, 12], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 16, 17, 16, 5, 16, 0, 0, 16, 16, 12, 16, 0]), (3, [2, 18, 19, 0, 0, 0, 20, 21, 18, 18, 22, 3, 4]), (9, [0, 23, 24, 0, 25, 26, 27, 28, 23, 0, 29, 30, 31]), (5, [32, 33, 34, 33, 32, 0, 0, 35, 33, 36, 37, 0, 38]), (11, [39, 40, 41, 40, 39, 39, 0, 42, 40, 43, 44, 0, 0]), (0, [0, 6, 45, 0, 0, 46, 47, 48, 10, 49, 50, 51, 52]), (3, [7, 18, 19, 0, 0, 0, 20, 21, 18, 18, 22, 8, 9]), (9, [0, 23, 24, 0, 25, 25, 27, 28, 23, 0, 25, 25, 25]), (5, [32, 33, 34, 33, 32, 0, 0, 35, 33, 36, 37, 0, 38]), (11, [39, 40, 41, 40, 39, 39, 0, 42, 40, 43, 44, 0, 0]), (1, [0, 0, 53, 54, 55, 56, 57, 58, 0, 11, 59, 56, 56]), (8, [60, 61, 62, 0, 63, 64, 65, 66, 0, 0, 67, 68, 69]), (3, [13, 18, 19, 0, 0, 0, 70, 71, 18, 18, 72, 14, 15]), (9, [0, 23, 24, 0, 25, 29, 27, 28, 23, 0, 29, 29, 29]), (5, [73, 33, 34, 33, 73, 0, 0, 74, 33, 75, 37, 0, 76]), (10, [77, 78, 79, 78, 77, 0, 0, 80, 78, 78, 0, 81, 78])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1109, 6954), (1233, 6958), (117, 778), (241, 782), (6193, 974), (6193, 910), (6193, 1998), (9, 770), (9, 774), (9, 8182), (9, 7142), (9, 966), (9, 902), (9, 8166), (9, 7110), (9, 5062), (49, 7118), (1109, 810), (1233, 814), (177, 6990), (561, 6606), (1073, 7118), (4145, 3022), (2097, 5070), (1109, 2858), (1233, 2862), (2225, 4942), (2609, 4558), (3121, 5070), (5, 7994), (6305, 1886), (69, 7994)]
private def lf_1 : List (Nat × Nat) := [(129, 8062), (513, 7678), (1093, 6970), (6273, 1918), (4225, 3966), (249, 6), (769, 7422), (6313, 1110), (769, 7414), (6201, 198), (6201, 134), (6201, 1222), (257, 7934), (125, 258), (249, 262), (6313, 1366), (6561, 1630), (6201, 454), (6201, 390), (6201, 1478), (6529, 1662), (4481, 3710), (6321, 846), (7217, 910), (6321, 1870), (49, 8142), (177, 8014), (561, 7630), (4273, 2894), (1041, 7150), (117, 5898), (241, 5902)]
private def lf_2 : List (Nat × Nat) := [(1169, 7022), (117, 7946)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30320

theorem PEqualNP.Outside.L_lib_30320 : let N : List (List ℕ) := [[3, 4], [0, 8], [0, 1], [4, 5], [5, 10], [6, 11], [2, 7], [0, 2], [3, 9], [0, 3], [5, 6], [6, 12], [6, 7]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30320.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

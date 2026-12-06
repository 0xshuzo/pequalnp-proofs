import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30337

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 9 ∧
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
  a.testBit 7 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [14, 1, 15, 0, 0, 16, 11, 17, 18, 15, 15, 15, 0, 19, 12, 13]), (8, [20, 2, 0, 21, 22, 23, 24, 25, 0, 0, 9, 10, 26, 27, 28, 29]), (15, [0, 0, 30, 3, 30, 4, 30, 31, 32, 30, 30, 30, 30, 6, 30, 0]), (1, [33, 0, 0, 0, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]), (1, [33, 0, 0, 0, 34, 5, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]), (3, [46, 47, 48, 0, 0, 0, 49, 47, 50, 48, 48, 48, 51, 52, 53, 54]), (1, [33, 0, 0, 0, 34, 7, 36, 37, 38, 39, 40, 41, 42, 8, 44, 45]), (3, [46, 47, 48, 0, 0, 0, 49, 47, 50, 48, 48, 48, 51, 55, 53, 54]), (5, [56, 57, 58, 57, 58, 0, 0, 57, 59, 58, 58, 58, 60, 0, 61, 62]), (2, [63, 64, 0, 0, 65, 66, 67, 68, 69, 70, 0, 71, 72, 73, 74, 75]), (10, [76, 77, 78, 0, 79, 80, 81, 82, 83, 78, 0, 0, 84, 85, 86, 87]), (4, [88, 89, 90, 89, 0, 0, 0, 91, 92, 90, 90, 90, 90, 93, 94, 95]), (6, [0, 96, 97, 96, 97, 96, 0, 98, 99, 97, 97, 97, 97, 96, 0, 100]), (14, [0, 101, 102, 101, 102, 101, 102, 103, 104, 102, 102, 102, 102, 101, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(7557, 57978), (251, 7684), (15781, 49754), (7556, 57979), (251, 7940), (15749, 49786), (385, 65150), (505, 7686), (497, 7686), (481, 7686), (449, 7686), (384, 65151), (12713, 52822), (8577, 56958), (16769, 7686), (33153, 7686), (8363, 56916), (52692, 8747), (8363, 57172), (131, 65148), (8621, 49746), (8355, 56924), (8637, 49730), (130, 65148), (386, 65148), (509, 514), (7298, 57980), (6274, 59004), (4226, 61052), (8323, 56956), (509, 49666), (509, 33282)]
private def lf_1 : List (Nat × Nat) := [(139, 65140), (138, 65140), (227, 7692), (11701, 49738), (394, 65140), (4234, 61044), (8331, 56948), (3573, 49674), (3573, 33290), (8589, 49762), (171, 65108), (170, 65108), (8323, 7740), (426, 65108), (4266, 61012), (3541, 49706), (3541, 33322), (389, 57978), (1529, 518), (9641, 49750), (8613, 49754), (9657, 49734), (388, 57979), (251, 772), (251, 516), (1529, 6662), (1529, 4614), (8581, 49786), (1529, 49670), (1529, 33286), (1413, 57978), (2545, 1542)]
private def lf_2 : List (Nat × Nat) := [(251, 1540), (14761, 50774), (9637, 49754), (10673, 50758), (1412, 57979), (251, 1796), (2545, 5638), (9605, 49786), (2545, 50694), (2545, 34310), (3477, 57962), (7621, 538), (235, 7700), (3476, 57963), (235, 7956), (11669, 49770), (7621, 49690), (7621, 33306), (23941, 8826), (8363, 7764), (3540, 8747), (8363, 8020), (23941, 41594), (40325, 25210), (8363, 24148), (19924, 8747), (8363, 24404)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30337

theorem PEqualNP.Outside.L_lib_30337 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30337.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

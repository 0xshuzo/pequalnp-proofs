import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31055

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 24], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [0, 2], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 32).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 32) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 32) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 32 ∧ st.testBit v = true}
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
    (List.range 32).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [11, 0, 0, 11, 11, 11, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 1, 6, 29, 30, 31, 32, 33, 34]), (23, [0, 35, 0, 2, 3, 36, 37, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 0, 38, 39, 40, 41, 42, 43, 44, 45]), (0, [0, 0, 46, 0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74]), (3, [75, 0, 76, 0, 0, 4, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102]), (4, [103, 104, 0, 103, 0, 0, 5, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]), (5, [130, 0, 131, 130, 132, 0, 0, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157]), (23, [0, 35, 0, 7, 8, 158, 159, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 0, 38, 39, 40, 41, 42, 43, 44, 45]), (0, [0, 0, 160, 0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 161, 68, 69, 70, 71, 72, 73, 74]), (3, [75, 0, 162, 0, 0, 9, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 163, 96, 97, 98, 99, 100, 101, 102]), (4, [103, 104, 0, 103, 0, 0, 10, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129]), (5, [130, 0, 164, 130, 132, 0, 0, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 165, 151, 152, 153, 154, 155, 156, 157])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(121, 4294967174), (505, 4278190086), (377, 4278190214), (1657, 4278190214), (1145, 4278190982), (6265, 4278190982), (4217, 4278194054), (24697, 4278194054), (16505, 4278206342), (98425, 4278206342), (65657, 4278255494), (393337, 4278255494), (262265, 4278452102), (1572985, 4278452102), (1048697, 4279238534), (6291577, 4279238534), (4194425, 4282384262), (8388729, 4282384262), (67108985, 67108742), (402653305, 67108742), (268435577, 268435334), (1610612857, 268435334), (1073741945, 1073741702), (2147483769, 1073741702), (29, 16777090), (29, 4294967266), (29, 4294967234), (29, 4294967170), (29, 4278189954), (29, 4244635522), (29, 4177526658), (29, 4043308930)]
private def lf_1 : List (Nat × Nat) := [(29, 3774873474), (29, 3238002562), (29, 2164260738), (5, 4294967290), (21, 16777098), (101, 16777098), (69, 16777146), (385, 4278190086), (257, 4278190214), (1537, 4278190214), (1025, 4278190982), (6145, 4278190982), (4097, 4278194054), (24577, 4278194054), (16385, 4278206342), (98305, 4278206342), (65537, 4278255494), (393217, 4278255494), (262145, 4278452102), (1572865, 4278452102), (1048577, 4279238534), (6291457, 4279238534), (4194305, 4282384262), (8388609, 4282384262), (16777217, 16777210), (100663297, 16777210), (67108865, 67108862), (402653185, 67108862), (268435457, 268435454), (1610612737, 268435454), (1073741825, 1073741822), (2147483649, 1073741822)]
private def lf_2 : List (Nat × Nat) := [(9, 4294967286), (13, 4294967282), (77, 16777138), (393, 4278190086), (265, 4278190214), (1545, 4278190214), (1033, 4278190982), (6153, 4278190982), (4105, 4278194054), (24585, 4278194054), (16393, 4278206342), (98313, 4278206342), (65545, 4278255494), (393225, 4278255494), (262153, 4278452102), (1572873, 4278452102), (1048585, 4279238534), (6291465, 4279238534), (4194313, 4282384262), (8388617, 4282384262), (16777225, 16777202), (100663305, 16777202), (67108873, 67108854), (402653193, 67108854), (268435465, 268435446), (1610612745, 268435446), (1073741833, 1073741814), (2147483657, 1073741814), (25, 4294967174), (109, 16777106), (409, 4278190086), (281, 4278190214)]
private def lf_3 : List (Nat × Nat) := [(1561, 4278190214), (1049, 4278190982), (6169, 4278190982), (4121, 4278194054), (24601, 4278194054), (16409, 4278206342), (98329, 4278206342), (65561, 4278255494), (393241, 4278255494), (262169, 4278452102), (1572889, 4278452102), (1048601, 4279238534), (6291481, 4279238534), (4194329, 4282384262), (8388633, 4282384262), (109, 4294967186), (109, 4278189970), (67108889, 67108742), (402653209, 67108742), (268435481, 268435334), (1610612761, 268435334), (1073741849, 1073741702), (2147483673, 1073741702), (41, 4294967254), (45, 4294967250), (57, 4294967174), (441, 4278190086), (313, 4278190214), (1593, 4278190214), (1081, 4278190982), (6201, 4278190982), (4153, 4278194054)]
private def lf_4 : List (Nat × Nat) := [(24633, 4278194054), (16441, 4278206342), (98361, 4278206342), (65593, 4278255494), (393273, 4278255494), (262201, 4278452102), (1572921, 4278452102), (1048633, 4279238534), (6291513, 4279238534), (4194361, 4282384262), (8388665, 4282384262), (16777257, 16777170), (100663337, 16777170), (67108921, 67108742), (402653241, 67108742), (268435513, 268435334), (1610612793, 268435334), (1073741881, 1073741702), (2147483705, 1073741702), (29, 4278190050), (29, 4278190018), (5, 4278190074), (16777217, 4278190074), (13, 4278190066), (16777225, 4278190066), (45, 4278190034), (16777257, 4278190034)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (32, [])
      decide (v < 32 ∧ (g v).length < 3) && (List.range 32).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 32) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 32, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 32, w ≠ v → w ∉ g v →
      (∀ u < 32, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (32, []) = entry at hc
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31055

theorem PEqualNP.Outside.L_lib_31055 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 24], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [0, 2], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31055.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

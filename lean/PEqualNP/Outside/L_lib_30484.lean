import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30484

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [18, 19], [7, 8], [8, 9], [20, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [6, 7, 19], [6, 7], [9, 10, 21], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 12 ∧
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
  a.testBit 10 && b.testBit 12 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(16, [1, 10, 5, 10, 0, 0, 11, 8, 12, 9, 13, 14, 10, 10, 15, 16, 0, 17, 18, 19, 20, 21]), (7, [2, 22, 23, 22, 23, 23, 23, 0, 0, 0, 24, 25, 23, 22, 23, 23, 22, 23, 23, 23, 26, 27]), (9, [0, 28, 29, 28, 29, 29, 29, 29, 29, 0, 0, 3, 29, 28, 29, 29, 28, 29, 29, 29, 29, 29]), (0, [0, 30, 31, 32, 33, 34, 35, 36, 37, 4, 38, 0, 0, 39, 40, 41, 42, 43, 44, 45, 46, 47]), (21, [48, 49, 49, 49, 49, 49, 49, 49, 49, 0, 0, 50, 49, 49, 49, 49, 49, 49, 49, 49, 49, 0]), (12, [51, 0, 0, 52, 53, 54, 55, 56, 57, 58, 6, 59, 0, 60, 61, 62, 63, 64, 65, 66, 67, 68]), (13, [69, 69, 0, 0, 70, 71, 72, 73, 74, 75, 69, 69, 76, 0, 77, 78, 7, 79, 80, 81, 82, 83]), (3, [84, 85, 86, 0, 0, 87, 88, 89, 90, 91, 92, 93, 86, 85, 86, 86, 0, 94, 95, 96, 97, 98]), (19, [99, 100, 101, 100, 101, 101, 0, 0, 102, 103, 104, 105, 101, 100, 101, 101, 100, 101, 101, 0, 106, 107]), (7, [108, 22, 109, 22, 109, 109, 109, 0, 0, 0, 24, 110, 109, 22, 109, 109, 22, 109, 109, 109, 26, 27])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(282357, 77834), (1123658, 973493), (1123594, 973557), (74762, 4119541), (76810, 4117493), (298741, 94218), (282357, 110602), (1254730, 842421), (1385802, 711349), (1647946, 449205), (1123338, 3070965), (2171914, 2022389), (1199445, 864426), (76811, 970996), (337066, 3332949), (339114, 3330901), (1385642, 2284373), (2434218, 1235797), (1199445, 864938), (76811, 4117492), (74763, 4119540), (1197397, 866986), (66569, 4127734), (1181009, 916142), (263329, 3406686), (1049921, 1047230), (1153, 4193150), (1049857, 1047294), (1025, 4193278), (74761, 4119542), (82953, 4111350), (99337, 4094966)]
private def lf_1 : List (Nat × Nat) := [(66561, 4127742), (1180993, 916158), (263297, 3931006), (525441, 3668862), (1049601, 3144702), (2098177, 2096126), (337578, 3332437), (1537, 4190718), (1537, 4192766), (82958, 6145), (1197398, 858793), (82958, 4070385), (82958, 3939297), (82958, 3152833), (82958, 3152769), (82958, 3152641), (82958, 6657), (82958, 6144), (1197398, 866985), (99342, 4086769), (82958, 4103153), (1197406, 858785), (82958, 4070369), (82958, 3939265), (82958, 3677121), (82958, 3152385), (82958, 2103809), (11267, 118796), (274163, 118796), (274147, 118796), (11971, 118796), (11907, 118796)]
private def lf_2 : List (Nat × Nat) := [(1060099, 118796), (11779, 118796), (85005, 12290), (290547, 102412), (306931, 86028), (405219, 118796), (274115, 118796), (536259, 118796), (1059843, 118796), (2108419, 118796), (337650, 55309), (282357, 12298), (339699, 53260), (1254738, 842413), (1058122, 973493), (1385842, 55949), (1058058, 973557), (1385970, 55821), (9226, 4119541), (11274, 4117493), (1189194, 842421), (1320266, 711349), (1582410, 449205), (1057802, 3070965), (2106378, 2022389), (75402, 972853), (151253, 864298), (77451, 970804), (1910058, 187093), (1123722, 973365), (599082, 3333077), (863274, 3331029)]
private def lf_3 : List (Nat × Nat) := [(1909802, 2284501), (2958378, 1235925), (75274, 973045), (77323, 970996), (75274, 973044)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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

end PEqualNP.Outside.L_lib_30484

theorem PEqualNP.Outside.L_lib_30484 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 16], [5, 17], [18, 19], [7, 8], [8, 9], [20, 21], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [4, 5], [5, 6], [6, 7, 19], [6, 7], [9, 10, 21], [9, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30484.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

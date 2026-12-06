import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30446

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 15], [7, 16], [8, 17], [18, 19], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 19], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [15, 1, 16, 11, 0, 0, 0, 17, 12, 18, 13, 19, 20, 21, 22, 23, 14, 24, 25, 26]), (2, [27, 2, 0, 0, 0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]), (15, [3, 43, 4, 43, 7, 43, 0, 0, 44, 9, 45, 46, 47, 43, 48, 0, 49, 10, 50, 51]), (9, [0, 52, 53, 52, 53, 52, 53, 53, 53, 0, 0, 54, 55, 52, 56, 52, 53, 53, 53, 53]), (3, [57, 58, 5, 0, 0, 0, 59, 60, 61, 62, 63, 64, 65, 58, 66, 6, 67, 68, 69, 70]), (14, [71, 72, 0, 0, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 0, 83, 84, 85, 86, 87]), (5, [88, 89, 90, 89, 90, 0, 0, 91, 92, 93, 94, 95, 96, 89, 97, 0, 98, 99, 100, 101]), (14, [71, 72, 0, 0, 73, 8, 75, 76, 77, 78, 79, 80, 81, 82, 0, 102, 84, 85, 86, 87]), (3, [57, 58, 74, 0, 0, 0, 59, 60, 61, 62, 63, 64, 65, 58, 66, 103, 67, 68, 69, 70]), (17, [104, 105, 106, 105, 106, 105, 106, 105, 0, 0, 107, 108, 109, 105, 110, 105, 106, 0, 111, 112]), (7, [113, 114, 115, 114, 115, 114, 115, 0, 0, 116, 117, 118, 119, 114, 120, 114, 115, 0, 121, 122]), (14, [123, 72, 0, 0, 124, 125, 126, 127, 77, 128, 79, 80, 81, 82, 0, 129, 130, 131, 86, 87]), (16, [132, 133, 134, 133, 134, 133, 133, 0, 0, 135, 136, 137, 138, 133, 139, 140, 0, 141, 142, 143]), (19, [144, 145, 146, 145, 146, 145, 145, 145, 145, 0, 0, 147, 148, 145, 149, 150, 151, 152, 153, 0]), (6, [154, 155, 156, 155, 156, 155, 0, 0, 157, 158, 159, 160, 161, 155, 162, 163, 0, 164, 165, 166])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(271850, 6165), (271850, 20), (337258, 137877), (271850, 6677), (271850, 6164), (271850, 4116), (280042, 8212), (271850, 16404), (337258, 170645), (271850, 137749), (533994, 268821), (271850, 530965), (8218, 6149), (8218, 1023973), (8218, 991173), (8218, 925573), (8218, 794373), (8218, 7685), (8218, 7173), (8218, 6148), (8218, 4100), (16410, 8196), (8218, 16388), (8218, 1023941), (8218, 991109), (8218, 925445), (8218, 794117), (8218, 531973), (41002, 991189), (304426, 203477), (42026, 990165), (43050, 989141)]
private def lf_1 : List (Nat × Nat) := [(45098, 987093), (57386, 991189), (369962, 137941), (304170, 728021), (566314, 465877), (172714, 859477), (43051, 984020), (45099, 986068), (43051, 988116), (43051, 1000404), (10251, 32820), (8202, 1023989), (271818, 32820), (271754, 32820), (271626, 236277), (9738, 32820), (9226, 1022965), (10250, 1021941), (12298, 1019893), (24586, 1023989), (337290, 32820), (402698, 32820), (271370, 760821), (533514, 498677), (26627, 32828), (16386, 1023997), (24594, 1023981), (288226, 12), (288194, 32828), (288130, 32828), (288002, 236285), (26114, 32828)]
private def lf_2 : List (Nat × Nat) := [(25602, 1022973), (26626, 1021949), (28674, 1019901), (24578, 1023997), (320962, 12), (353666, 32828), (419074, 32828), (287746, 760829), (549890, 498685), (304586, 6197), (8234, 991189), (304586, 52), (369994, 137909), (271658, 203477), (304586, 6709), (9258, 990165), (10282, 989141), (12330, 987093), (24618, 991189), (337194, 137941), (304586, 137781), (271402, 728021), (533546, 465877), (57362, 991213), (353634, 170637), (42538, 202965), (172202, 859989), (42538, 196820), (173226, 858965), (174250, 857941), (176298, 855893), (188586, 859989)]
private def lf_3 : List (Nat × Nat) := [(435370, 596821), (697514, 334677), (435498, 71893), (41130, 859989), (435498, 65748), (435498, 72405), (42154, 858965), (43178, 857941), (45226, 855893), (57514, 859989), (304298, 596821), (566442, 334677), (26627, 28), (353618, 170669), (288226, 28), (288194, 28), (288130, 28), (26114, 28), (320962, 28), (353666, 28), (419074, 28), (304554, 71765), (73834, 794389), (304554, 65620), (304554, 72277), (74858, 793365), (75882, 792341), (77930, 790293), (90218, 794389), (106602, 794389), (304554, 203349), (337002, 531221)]
private def lf_4 : List (Nat × Nat) := [(599146, 269077), (173738, 858453), (532970, 7189), (173738, 852308), (797162, 5141), (799210, 3093), (811498, 7189), (827882, 7189), (860650, 7189), (926186, 7189), (795114, 7189), (304554, 6229), (8298, 991125), (304554, 84), (271722, 203413), (304554, 6741), (9322, 990101), (10346, 989077), (12394, 987029), (24682, 991125), (41066, 991125), (304554, 137813), (271466, 727957), (533610, 465813)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30446

theorem PEqualNP.Outside.L_lib_30446 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 15], [7, 16], [8, 17], [18, 19], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 19], [9, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30446.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30568

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[8, 18], [6, 7, 15], [10, 11], [12, 13], [5, 14], [1, 15], [0, 7], [16, 17], [9, 19], [2, 20], [3, 4, 11], [3, 4], [4, 5, 13], [4, 5], [5, 6], [6, 7], [0, 8, 17], [0, 8], [8, 9], [2, 9], [2, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [12, 1, 5, 12, 0, 0, 13, 8, 9, 12, 14, 15, 16, 0, 17, 18, 19, 20, 12, 10, 12]), (6, [0, 21, 22, 23, 24, 2, 0, 0, 25, 26, 27, 28, 29, 30, 31, 3, 32, 33, 34, 35, 36]), (14, [37, 38, 37, 37, 37, 0, 0, 39, 37, 37, 37, 40, 37, 41, 0, 42, 43, 44, 45, 46, 47]), (5, [48, 0, 48, 48, 49, 0, 4, 50, 48, 48, 48, 51, 48, 52, 53, 0, 54, 55, 56, 57, 58]), (14, [59, 60, 59, 59, 59, 0, 0, 61, 59, 59, 59, 62, 59, 63, 0, 64, 65, 66, 67, 68, 69]), (17, [0, 70, 6, 71, 72, 73, 70, 70, 0, 74, 75, 76, 77, 78, 79, 70, 70, 0, 80, 7, 81]), (19, [82, 83, 0, 84, 85, 86, 87, 83, 82, 0, 88, 89, 90, 91, 92, 93, 94, 83, 95, 0, 96]), (8, [97, 98, 99, 100, 101, 102, 103, 98, 0, 0, 104, 105, 106, 107, 108, 109, 110, 98, 111, 0, 112]), (15, [113, 114, 115, 116, 117, 118, 0, 0, 119, 120, 121, 122, 123, 124, 125, 0, 126, 127, 128, 129, 130]), (17, [0, 70, 131, 71, 72, 73, 70, 70, 0, 74, 75, 76, 77, 78, 79, 70, 70, 0, 80, 132, 81]), (17, [0, 133, 134, 71, 135, 136, 137, 133, 0, 74, 138, 139, 140, 78, 141, 142, 133, 0, 80, 11, 81]), (8, [97, 143, 144, 100, 101, 102, 103, 143, 0, 0, 104, 105, 106, 145, 108, 109, 110, 143, 111, 0, 112])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1319433, 773622), (1323593, 773558), (1324553, 772598), (1325577, 771574), (1323529, 773622), (1339977, 757174), (1356361, 740790), (1389065, 708086), (1454601, 642550), (104381, 66), (1151913, 19542), (100277, 12362), (104365, 16466), (1413801, 544086), (624053, 1061450), (105389, 17490), (104365, 18514), (108461, 20562), (104381, 8258), (104381, 16450), (1479337, 609622), (1413801, 675158), (624053, 1323594), (1151913, 543830), (100277, 1060938), (22301, 32866), (1348201, 740758), (87965, 32866), (24349, 32866), (30493, 32866), (120733, 98), (87837, 32866)]
private def lf_1 : List (Nat × Nat) := [(153373, 32866), (284445, 32866), (546589, 32866), (1070877, 32866), (5933, 32834), (5949, 32834), (71613, 32834), (7997, 32834), (14141, 32834), (22333, 32834), (71485, 32834), (137021, 32834), (268093, 32834), (530237, 32834), (1054525, 32834), (22301, 32834), (1356393, 607638), (87965, 32834), (24349, 32834), (30493, 32834), (1323625, 640406), (87837, 32834), (153373, 32834), (284445, 32834), (546589, 32834), (1070877, 32834), (9997, 229570), (18261, 241834), (9997, 246002), (9997, 229602), (542037, 1290922), (11021, 247026)]
private def lf_2 : List (Nat × Nat) := [(9997, 248050), (9997, 250098), (22365, 237730), (9997, 245986), (542037, 1553066), (18261, 1290410), (524545, 261374), (271885, 754114), (280149, 766378), (557425, 212110), (557409, 212110), (524609, 261310), (558449, 211086), (559473, 210062), (561521, 208014), (549201, 236718), (540993, 244926), (557377, 228542), (590081, 195838), (786689, 261374), (280149, 1814954), (257, 1834750), (271885, 229826), (17749, 1815210), (280149, 242090), (33137, 1785486), (33121, 1785486), (321, 1834686), (34161, 1784462), (35185, 1783438), (37233, 1781390), (25941, 1807018)]
private def lf_3 : List (Nat × Nat) := [(16705, 1818302), (33089, 1801918), (65793, 1769214), (262401, 1834750), (280149, 1290666), (1348137, 740822), (22365, 32770), (1127305, 52278), (18261, 45098), (79757, 49202), (22365, 32802), (1389193, 576822), (542037, 1094186), (80781, 50226), (79757, 51250), (26461, 36898), (22365, 40994), (79757, 49186), (1413673, 675286), (1479209, 609750), (542037, 1356330), (1127305, 576566), (18261, 1093674), (1057545, 249078), (1057545, 773366), (38781, 196738), (1585929, 249078), (538381, 246002), (22365, 229538), (538381, 229570), (539405, 247026), (538381, 248050)]
private def lf_4 : List (Nat × Nat) := [(534285, 250098), (538381, 245986), (22365, 229506), (300669, 196994), (34165, 1782410), (24913, 1810094)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30568

theorem PEqualNP.Outside.L_lib_30568 : let N : List (List ℕ) := [[8, 18], [6, 7, 15], [10, 11], [12, 13], [5, 14], [1, 15], [0, 7], [16, 17], [9, 19], [2, 20], [3, 4, 11], [3, 4], [4, 5, 13], [4, 5], [5, 6], [6, 7], [0, 8, 17], [0, 8], [8, 9], [2, 9], [2, 3]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30568.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

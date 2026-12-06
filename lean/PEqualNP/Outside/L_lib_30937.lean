import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30937

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 20], [7, 8, 20], [8, 9], [9, 10, 19], [10, 11, 19], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1], [11, 12], [8, 9]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 1, 20, 5, 21, 8, 22, 10, 23, 24]), (11, [2, 25, 26, 27, 26, 27, 26, 28, 29, 26, 30, 0, 0, 0, 31, 3, 32, 4, 33, 26, 26]), (17, [0, 34, 35, 36, 35, 36, 35, 37, 38, 35, 39, 40, 35, 35, 35, 35, 35, 0, 0, 35, 35]), (13, [41, 42, 43, 44, 43, 45, 43, 46, 47, 43, 48, 49, 43, 0, 0, 0, 50, 51, 52, 43, 43]), (15, [53, 54, 55, 56, 55, 57, 55, 58, 59, 55, 60, 61, 55, 55, 55, 0, 0, 0, 62, 55, 55]), (13, [6, 63, 49, 64, 49, 64, 49, 65, 66, 49, 67, 49, 64, 0, 0, 0, 68, 7, 69, 49, 49]), (17, [0, 70, 71, 72, 71, 72, 71, 73, 74, 71, 75, 40, 71, 40, 71, 71, 71, 0, 0, 71, 71]), (15, [76, 77, 78, 79, 78, 80, 78, 81, 82, 78, 83, 61, 78, 61, 78, 0, 0, 0, 84, 78, 78]), (15, [9, 85, 61, 86, 61, 86, 61, 87, 88, 61, 89, 61, 86, 61, 86, 0, 0, 0, 90, 61, 61]), (17, [0, 91, 92, 93, 92, 93, 92, 94, 95, 92, 96, 40, 92, 40, 92, 40, 92, 0, 0, 92, 92]), (17, [0, 97, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 98, 0, 0, 98, 98])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(175529, 1921622), (175569, 1921582), (175521, 1921630), (175553, 1921598), (175489, 1921662), (175361, 1921790), (175617, 1921534), (175105, 1922046), (174081, 1923070), (172033, 1925118), (163841, 1933310), (131073, 1966078), (698369, 1398782), (1223937, 873214), (192513, 1576958), (193963, 1575508), (192513, 1576956), (1242411, 527060), (194219, 1575252), (717227, 1052244), (176129, 1921022), (192513, 1904638), (192513, 1839102), (348161, 1748990), (3499, 1831508), (348161, 1748988), (1051947, 783060), (2731, 1832276), (526763, 1308244), (349611, 1747540), (12289, 2068478), (184321, 1585150)]
private def lf_1 : List (Nat × Nat) := [(167339, 1585748), (13737, 2067030), (13729, 2067038), (1215787, 537300), (167595, 1585492), (690603, 1062484), (185771, 1583700), (184321, 1912830), (143361, 1937406), (184321, 1847294), (45057, 1970174), (217089, 1617918), (134571, 1634900), (62889, 1968726), (62881, 1968734), (1183019, 586452), (134827, 1634644), (657835, 1111636), (218539, 1616468), (217089, 1880062), (180225, 1589246), (180225, 1589244), (1234219, 535252), (186027, 1583444), (709035, 1060436), (180225, 1916926), (180225, 1851390), (344065, 1753086), (11691, 1823316), (344065, 1753084), (1060139, 774868), (11947, 1823060)]
private def lf_2 : List (Nat × Nat) := [(534955, 1300052), (49153, 1982462), (212993, 1622014), (142763, 1626708), (54697, 1976918), (54689, 1976926), (1191211, 578260), (143019, 1626452), (666027, 1103444), (212993, 1884158), (196609, 1638398), (196609, 1638396), (1266987, 568020), (218795, 1616212), (741803, 1093204), (196609, 1900542), (327681, 1769470), (44459, 1790548), (327681, 1769468), (1092907, 742100), (44715, 1790292), (567723, 1267284), (262145, 1835006), (262145, 1835004)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30937

theorem PEqualNP.Outside.L_lib_30937 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 20], [7, 8, 20], [8, 9], [9, 10, 19], [10, 11, 19], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1], [11, 12], [8, 9]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30937.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

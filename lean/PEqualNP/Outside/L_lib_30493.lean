import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30493

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [17, 18], [7, 8], [8, 9], [9, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 11 ∧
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
  a.testBit 3 && b.testBit 11 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [9, 1, 10, 4, 0, 0, 0, 11, 5, 12, 6, 10, 13, 7, 10, 14, 15, 16, 17, 8, 18]), (10, [0, 0, 19, 20, 19, 20, 20, 20, 20, 20, 0, 19, 2, 21, 19, 20, 22, 20, 23, 24, 25]), (13, [26, 27, 0, 0, 28, 29, 30, 31, 32, 33, 34, 27, 3, 0, 35, 36, 37, 38, 39, 40, 41]), (0, [0, 42, 43, 44, 44, 44, 44, 44, 44, 44, 44, 0, 0, 45, 46, 44, 47, 44, 48, 49, 50]), (13, [51, 52, 0, 0, 53, 54, 55, 56, 57, 58, 59, 52, 52, 0, 60, 61, 62, 63, 64, 65, 66]), (6, [67, 68, 69, 70, 69, 70, 0, 0, 0, 71, 72, 69, 73, 74, 69, 70, 75, 70, 76, 77, 78]), (19, [79, 80, 81, 82, 81, 82, 82, 82, 82, 0, 0, 81, 83, 84, 81, 82, 85, 82, 86, 0, 87]), (1, [88, 0, 0, 89, 90, 91, 92, 93, 94, 95, 96, 97, 97, 0, 98, 89, 99, 100, 101, 102, 103]), (8, [104, 105, 106, 107, 106, 107, 107, 108, 0, 0, 109, 106, 110, 111, 106, 107, 112, 107, 113, 0, 114])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(174058, 22549), (178155, 18452), (697706, 1071765), (697834, 1071637), (174058, 22548), (210923, 51220), (178155, 83988), (828778, 1202837), (697706, 1333909), (174058, 1071125), (1225387, 544084), (165864, 30742), (174056, 22550), (231400, 30742), (428008, 30742), (690152, 30742), (1214440, 30742), (169980, 10243), (169981, 10242), (169965, 10258), (562524, 1452707), (1217213, 535874), (693628, 1059459), (1217277, 535810), (693756, 1059331), (1217533, 11266), (169965, 26642), (2054125, 43026), (562524, 1518243), (824700, 1190531), (693628, 1321603), (1217533, 535554)]
private def lf_1 : List (Nat × Nat) := [(169980, 1058819), (1221291, 548180), (165885, 14338), (165881, 14338), (174057, 22550), (182265, 14338), (231417, 14338), (428025, 14338), (690169, 14338), (1214457, 14338), (32792, 14339), (32792, 14338), (1217197, 535890), (32792, 1982435), (32792, 1589187), (32792, 1589123), (32792, 1588995), (32792, 1064451), (32792, 15363), (1217197, 552274), (65560, 2015203), (32792, 2047971), (32792, 1982403), (32792, 1851331), (32792, 1588739), (32792, 1063939), (173994, 22613), (172138, 1597205), (178091, 18516), (163944, 1605399), (697770, 1071701), (173162, 1596181)]
private def lf_2 : List (Nat × Nat) := [(176234, 1593109), (172136, 1597207), (229480, 1605399), (426088, 1605399), (697450, 1071893), (173994, 1071189), (173738, 547157), (696810, 23573), (177835, 543060), (688616, 31767), (700906, 19477), (696808, 23575), (754152, 31767), (950760, 31767), (173738, 1595733), (40984, 6147), (165866, 30740), (1217197, 527698), (40984, 1974243), (40984, 1580995), (40984, 1580931), (40984, 1580803), (40984, 1056259), (40984, 7171), (40984, 6146), (1217197, 544082), (40984, 2039779), (40984, 1974211), (40984, 1843139), (40984, 1580547), (40984, 1055747), (173738, 22869)]
private def lf_3 : List (Nat × Nat) := [(172522, 1596949), (177835, 18772), (164200, 1605143), (164328, 1605143), (173546, 1595925), (176618, 1592853), (172520, 1596951), (229864, 1605143), (426472, 1605143), (173738, 1071445)]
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30493

theorem PEqualNP.Outside.L_lib_30493 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [15, 16], [5, 6], [17, 18], [7, 8], [8, 9], [9, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5, 16], [4, 5], [6, 7, 18], [6, 7], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30493.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

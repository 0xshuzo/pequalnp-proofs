import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30580

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [15, 16], [5, 6], [13, 14], [6, 7], [7, 8], [8, 17], [9, 18], [10, 19], [0, 4], [1, 4, 12], [1, 4], [1, 2, 14], [1, 2], [3, 5, 16], [3, 5], [8, 9], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [6, 0, 0, 0, 1, 7, 2, 8, 3, 9, 4, 6, 10, 11, 12, 13, 14, 15, 5, 16]), (12, [17, 0, 18, 19, 0, 20, 21, 22, 23, 24, 25, 26, 0, 27, 28, 29, 30, 31, 32, 33]), (3, [34, 34, 35, 0, 35, 0, 0, 36, 37, 38, 39, 34, 40, 41, 42, 43, 44, 45, 46, 47]), (6, [48, 48, 49, 48, 49, 49, 0, 0, 0, 50, 51, 48, 52, 53, 54, 55, 56, 57, 58, 59]), (18, [60, 60, 61, 61, 61, 61, 61, 61, 61, 0, 0, 60, 62, 61, 61, 61, 61, 61, 0, 63]), (8, [64, 64, 65, 64, 65, 65, 64, 65, 0, 0, 66, 64, 67, 68, 69, 70, 71, 65, 0, 72])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2051, 1042428), (658083, 386396), (658051, 386428), (526851, 517628), (6147, 1042428), (10243, 1034236), (18435, 1026044), (690851, 353628), (723619, 320860), (657923, 386556), (526339, 518140), (4097, 1042430), (40941, 24594), (8169, 24594), (8161, 24594), (8129, 24594), (8065, 24594), (7937, 24594), (7681, 24594), (7169, 24594), (6145, 1042430), (49133, 16402), (57325, 8210), (40937, 24594), (73705, 24594), (139009, 24594), (269313, 24594), (530433, 518142), (2059, 1042420), (4035, 122908), (658059, 386420), (658115, 386332)]
private def lf_1 : List (Nat × Nat) := [(526859, 517620), (527299, 123932), (6155, 1042420), (10251, 1034228), (18443, 1026036), (34827, 1009652), (67595, 976884), (657931, 386548), (527299, 386076), (526347, 518132), (2123, 1042356), (3843, 123004), (526923, 517556), (527107, 124028), (6219, 1042356), (10315, 1034164), (18507, 1025972), (34891, 1009588), (67659, 976820), (657995, 386484), (527107, 386172), (526411, 518068), (264523, 779956), (3075, 516604), (3075, 520700), (788811, 255668), (2379, 779956), (265219, 254460), (788995, 255484), (6475, 779956), (10571, 771764), (18763, 763572)]
private def lf_2 : List (Nat × Nat) := [(35147, 747188), (67915, 714420), (526667, 255668)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30580

theorem PEqualNP.Outside.L_lib_30580 : let N : List (List ℕ) := [[11, 12], [2, 3], [15, 16], [5, 6], [13, 14], [6, 7], [7, 8], [8, 17], [9, 18], [10, 19], [0, 4], [1, 4, 12], [1, 4], [1, 2, 14], [1, 2], [3, 5, 16], [3, 5], [8, 9], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30580.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

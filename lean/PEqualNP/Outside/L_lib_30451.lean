import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30451

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 5], [5, 6], [6, 14], [15, 16], [8, 9], [9, 17], [10, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3], [6, 7], [7, 8, 16], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 11 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 7, 2, 0, 0, 0, 8, 3, 9, 4, 10, 7, 11, 7, 5, 8, 12, 13, 6]), (18, [0, 14, 15, 14, 16, 17, 18, 18, 18, 18, 0, 19, 20, 14, 21, 18, 22, 23, 0]), (12, [24, 0, 0, 25, 26, 27, 24, 24, 24, 24, 24, 28, 0, 29, 30, 24, 31, 32, 33]), (14, [34, 35, 36, 35, 36, 36, 0, 0, 37, 38, 39, 36, 40, 35, 0, 41, 42, 43, 44]), (7, [45, 46, 47, 46, 48, 49, 50, 0, 0, 0, 51, 52, 53, 46, 54, 50, 55, 56, 57]), (5, [58, 59, 60, 59, 60, 0, 0, 61, 62, 63, 64, 60, 65, 59, 0, 66, 67, 68, 69]), (9, [70, 71, 72, 71, 73, 74, 75, 75, 76, 0, 0, 77, 78, 71, 79, 75, 80, 81, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(38869, 10250), (173386, 285365), (299733, 142602), (299989, 11274), (177482, 281269), (299733, 208138), (299989, 142346), (169301, 289450), (295892, 14347), (295888, 14351), (295904, 14351), (295872, 14351), (177483, 281268), (299988, 10251), (312256, 14351), (361408, 14351), (426944, 14351), (38849, 10254), (165206, 285353), (38865, 10254), (38881, 10254), (34766, 6144), (165206, 293545), (55233, 10254), (104385, 10254), (169921, 10254), (300993, 10254), (42954, 22581), (38869, 26666), (47051, 18484), (299733, 159018), (173514, 285237)]
private def lf_1 : List (Nat × Nat) := [(299989, 27690), (42954, 22580), (332501, 191786), (299733, 224554), (299989, 158762), (42954, 284725), (37077, 273930), (38741, 26794), (32980, 278027), (32976, 278031), (32992, 278031), (32960, 278031), (299861, 27818), (46923, 18612), (37076, 273931), (49344, 278031), (98496, 278031), (299861, 158890), (299221, 11786), (59338, 6197), (38869, 10282), (63435, 2100), (189770, 268981), (299733, 142634), (189898, 268853), (299989, 11306), (59338, 6196), (332501, 175402), (299733, 208170), (299989, 142378), (59338, 268341), (37845, 273418)]
private def lf_2 : List (Nat × Nat) := [(169301, 27306), (33748, 277515), (33744, 277519), (33760, 277519), (33472, 277519), (33728, 277519), (439627, 19124), (37844, 273419), (50112, 277519), (99264, 277519), (164800, 277519)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30451

theorem PEqualNP.Outside.L_lib_30451 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 6], [6, 14], [15, 16], [8, 9], [9, 17], [10, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3], [6, 7], [7, 8, 16], [7, 8], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30451.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

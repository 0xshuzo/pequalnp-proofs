import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30959

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 13], [14, 15], [5, 16], [6, 17], [7, 18], [19, 20, 21], [0, 22], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5, 15], [4, 5], [5, 6], [6, 7], [7, 8], [0, 8, 20, 21], [0, 8, 21], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 14 && b.testBit 20 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 5, 0, 0, 6, 2, 7, 3, 5, 8, 9, 5, 0, 10, 6, 11, 12, 4, 13, 14, 5, 5, 5]), (21, [0, 15, 16, 17, 18, 18, 18, 18, 0, 19, 20, 21, 22, 23, 18, 24, 25, 26, 27, 28, 29, 0, 30]), (15, [31, 32, 31, 32, 0, 0, 33, 34, 32, 35, 36, 32, 32, 31, 37, 0, 38, 39, 40, 41, 32, 32, 32]), (17, [42, 43, 44, 45, 46, 46, 0, 0, 43, 47, 48, 49, 43, 50, 46, 51, 52, 0, 53, 54, 43, 55, 43]), (5, [56, 57, 58, 59, 60, 0, 0, 61, 57, 62, 63, 64, 57, 65, 66, 67, 68, 0, 69, 70, 57, 71, 57])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(541437, 7346434), (4542802, 3843757), (672445, 7608642), (541949, 7346946), (541437, 7347458), (4553042, 3835565), (672429, 7706962), (672445, 7674178), (541437, 7608578), (2114301, 5773570), (353109, 3840170), (2638076, 5250819), (2638072, 5250819), (2113776, 5250819), (2638588, 5250307), (2639100, 5249795), (2640120, 5248771), (355159, 3838120), (2646256, 5250819), (2670832, 5250819), (2703600, 5250819), (2769136, 5250819), (2900208, 5250819), (2638064, 5250819), (545523, 3145728), (353109, 8034474), (4739570, 3188237), (549621, 7379210), (680629, 7641418), (4477298, 3712653), (550133, 7379722), (549621, 7380234)]
private def lf_1 : List (Nat × Nat) := [(49152, 8339447), (680629, 7706954), (4477298, 3843725), (549621, 7641354), (2122485, 5806346), (148029, 7870850), (615125, 7510314), (147516, 7872387), (147512, 7872387), (147504, 7872387), (148028, 7871875), (148540, 7871363), (149560, 7870339), (155696, 7872387), (180272, 7872387), (213040, 7872387), (615125, 7772458), (672317, 7346562), (2245181, 5773698), (16957, 8264130), (615125, 7379242), (16444, 8265667), (16440, 8265667), (16432, 8265667), (541373, 7739714), (16956, 8265155), (17468, 8264643), (18488, 8263619), (24624, 8265667), (16416, 8372191), (49200, 8265667), (81968, 8265667)]
private def lf_2 : List (Nat × Nat) := [(615125, 7641386), (541245, 7739842), (2114109, 6166978)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30959

theorem PEqualNP.Outside.L_lib_30959 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [14, 15], [5, 16], [6, 17], [7, 18], [19, 20, 21], [0, 22], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5, 15], [4, 5], [5, 6], [6, 7], [7, 8], [0, 8, 20, 21], [0, 8, 21], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30959.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

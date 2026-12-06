import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31171

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 20], [2, 39], [3, 22], [1, 4], [5, 24], [1, 6], [7, 26], [1, 8], [9, 28], [1, 10], [11, 30], [1, 12], [13, 32], [1, 14], [15, 34], [1, 16], [17, 36], [1, 18], [19, 38], [0, 1], [13, 21], [1, 22], [13, 23], [3, 24], [13, 25], [5, 26], [13, 27], [7, 28], [13, 29], [9, 30], [13, 31], [11, 32], [13, 33], [13, 34], [20, 35], [15, 36], [20, 37], [17, 38], [20, 39], [19, 20]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 20 ∧ q 0 = 33 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 40).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 40) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 40) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 40 ∧ st.testBit v = true}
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
  a.testBit 20 && b.testBit 33 && closed g a && closed g b &&
    (List.range 40).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 20 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 33 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 14, 14, 14, 0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 14, 14, 14, 14, 14, 27, 27])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(549756870658, 274874736637), (549756870658, 274862153721), (549756870658, 274862153713), (549756870658, 274811822049), (549756870658, 274811822017), (549756870658, 274610495361), (549756870658, 274610495233), (549756870658, 273805188609), (549756870658, 273805188097), (549756870658, 270583961601), (549756870658, 270583959553), (549758959618, 266289012737), (549756870658, 266289004545), (549756870658, 266288988161), (549756870658, 274876833785), (549756870658, 274874736633), (549756870658, 274870542329), (549756870658, 274862153697), (549756870658, 274845376481), (549756870658, 274811821953), (549756870658, 274744713089), (549756870658, 274610494977), (549756870658, 274342059521), (549756870658, 273805187073), (549756870658, 272731445249), (549756870658, 270583955457), (1056782, 1090922708993)]
def leaves : List (List (Nat × Nat)) := [lf_0]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 1 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (40, [])
      decide (v < 40 ∧ (g v).length < 3) && (List.range 40).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 1
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 40) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 40, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 40, w ≠ v → w ∉ g v →
      (∀ u < 40, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (40, []) = entry at hc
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
private theorem cert_0 : check 2 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 2 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31171

theorem PEqualNP.Outside.L_lib_31171 : let N : List (List ℕ) := [[1, 20], [2, 39], [3, 22], [1, 4], [5, 24], [1, 6], [7, 26], [1, 8], [9, 28], [1, 10], [11, 30], [1, 12], [13, 32], [1, 14], [15, 34], [1, 16], [17, 36], [1, 18], [19, 38], [0, 1], [13, 21], [1, 22], [13, 23], [3, 24], [13, 25], [5, 26], [13, 27], [7, 28], [13, 29], [9, 30], [13, 31], [11, 32], [13, 33], [13, 34], [20, 35], [15, 36], [20, 37], [17, 38], [20, 39], [19, 20]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 20 ∧ q 0 = 33 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31171.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

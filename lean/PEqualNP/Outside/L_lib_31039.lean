import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31039

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [0, 2], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 23 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 26).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 26) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 26) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 26 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 23 && closed g a && closed g b &&
    (List.range 26).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 23 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [7, 0, 0, 7, 7, 7, 7, 7, 7, 0, 8, 9, 10, 11, 12, 1, 4, 13, 14, 15, 16, 17, 18, 7, 7, 7]), (25, [0, 0, 19, 20, 21, 22, 23, 24, 25, 26, 2, 3, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 38, 0]), (14, [0, 39, 0, 40, 41, 42, 43, 44, 45, 46, 47, 47, 47, 47, 0, 48, 49, 50, 51, 52, 53, 54, 55, 47, 47, 47]), (14, [0, 39, 0, 56, 57, 58, 59, 60, 61, 62, 47, 63, 63, 63, 0, 64, 65, 66, 67, 68, 69, 70, 71, 63, 63, 63]), (25, [0, 0, 19, 72, 73, 74, 75, 76, 77, 78, 5, 6, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 38, 0]), (14, [0, 39, 0, 79, 80, 81, 82, 83, 84, 85, 47, 47, 47, 47, 0, 48, 49, 50, 51, 52, 53, 54, 55, 47, 47, 47]), (14, [0, 39, 0, 86, 87, 88, 89, 90, 91, 92, 47, 63, 63, 63, 0, 64, 65, 66, 67, 68, 69, 70, 71, 63, 63, 63])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(98310, 58721273), (98310, 58753017), (98310, 58751993), (98310, 58749945), (98310, 58745849), (98310, 58737657), (98310, 66978809), (98310, 66847737), (98310, 66585593), (98310, 66061305), (98310, 65012729), (98310, 62915577), (3075, 67076100), (7, 67077112), (7, 67077104), (7, 67077088), (7, 67077056), (7, 67076992), (7, 67076864), (7, 67076608), (3075, 67104772), (3075, 67100676), (3075, 67092484), (7, 67076096), (7, 67043328), (7, 66977792), (7, 66846720), (7, 66584576), (7, 66060288), (7, 65011712), (7, 62914560), (7, 58720256)]
private def lf_1 : List (Nat × Nat) := [(31746, 67077117), (7, 67108856), (7, 67108848), (7, 67108832), (7, 67108800), (7, 67108736), (7, 67108608), (7, 67108352), (7, 58752000), (7, 67107840), (7, 67075072), (7, 67009536), (7, 66878464), (7, 66616320), (7, 66092032), (7, 65043456), (7, 62946304), (7, 67107832), (7, 67107824), (7, 67107808), (7, 67107776), (7, 67107712), (7, 67107584), (7, 67107328), (7, 58750976), (7, 67106816), (7, 67074048), (7, 67008512), (7, 66877440), (7, 66615296), (7, 66091008), (7, 65042432)]
private def lf_2 : List (Nat × Nat) := [(7, 62945280), (7, 67044344), (7, 67044336), (7, 67044320), (7, 67044288), (7, 67044224), (7, 67044096), (7, 67043840), (7, 67076088), (7, 67076080), (7, 67076064), (7, 67076032), (7, 67075968), (7, 67075840), (7, 67075584), (7, 67075064), (7, 67075056), (7, 67075040), (7, 67075008), (7, 67074944), (7, 67074816), (7, 67074560)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (26, [])
      decide (v < 26 ∧ (g v).length < 3) && (List.range 26).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 26) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 26, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 26, w ≠ v → w ∉ g v →
      (∀ u < 26, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (26, []) = entry at hc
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
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31039

theorem PEqualNP.Outside.L_lib_31039 : let N : List (List ℕ) := [[1, 3], [2, 10], [0, 15], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 14], [0, 2], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 1]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31039.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

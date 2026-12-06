import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31207

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 12], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 24 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 27).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 27) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 27) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 27 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 27 ∧ st.testBit v = true}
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
  a.testBit 17 && b.testBit 24 && closed g a && closed g b &&
    (List.range 27).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 17 < 27) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 24 < 27) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [11, 0, 0, 11, 11, 11, 0, 12, 13, 14, 15, 16, 1, 6, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 11, 11, 11]), (11, [0, 27, 0, 2, 3, 28, 29, 27, 27, 27, 27, 0, 30, 31, 32, 33, 34, 27, 35, 36, 37, 38, 39, 40, 41, 42, 43]), (0, [0, 0, 44, 0, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 65, 65]), (3, [66, 0, 67, 0, 0, 4, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 66, 66, 66]), (4, [86, 87, 0, 86, 0, 0, 5, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 87, 98, 99, 100, 101, 102, 103, 86, 86, 86]), (5, [104, 0, 105, 104, 104, 0, 0, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 104, 104, 104]), (11, [0, 27, 0, 7, 8, 28, 29, 27, 27, 27, 27, 0, 30, 31, 32, 33, 34, 27, 35, 36, 37, 38, 39, 40, 41, 42, 43]), (0, [0, 0, 44, 0, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 65, 65]), (3, [66, 0, 67, 0, 0, 9, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 66, 66, 66]), (4, [86, 87, 0, 86, 0, 0, 10, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 87, 98, 99, 100, 101, 102, 103, 86, 86, 86]), (5, [104, 0, 105, 104, 104, 0, 0, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 104, 104, 104])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(143366, 117440633), (143366, 117444601), (143366, 117444473), (143366, 117444217), (143366, 117443705), (143366, 117442681), (143366, 117555321), (143366, 117538937), (143366, 117506169), (393337, 117505926), (143366, 133955705), (143366, 133693561), (143366, 133169273), (143366, 132120697), (143366, 130023545), (143366, 125829241), (135042, 117567613), (135074, 117567517), (135106, 117567517), (147330, 117440637), (143234, 117444733), (184194, 117444733), (167810, 117469309), (200578, 117469309), (921474, 117567613), (659330, 117567613), (3280770, 117567613), (2232194, 117567613), (12717954, 117567613), (8523650, 117567613), (393245, 117444482), (33689474, 16904317)]
private def lf_1 : List (Nat × Nat) := [(67243906, 16904317), (135050, 117567493), (135050, 117567605), (135050, 117567589), (135050, 117567557), (143366, 117444481), (143366, 117444353), (143366, 117444097), (143366, 117443585), (143366, 117442561), (135050, 117567489), (135050, 117563393), (143366, 117555201), (143366, 117538817), (143366, 117506049), (393217, 117506046), (143366, 133955585), (143366, 133693441), (143366, 133169153), (143366, 132120577), (143366, 130023425), (143366, 125829121), (143366, 117440513), (143366, 117440521), (135090, 117567501), (135090, 117567565), (143366, 117444489), (143366, 117444361), (143366, 117444105), (143366, 117443593), (143366, 117442569), (135090, 117567497)]
private def lf_2 : List (Nat × Nat) := [(135090, 117563401), (143366, 117555209), (143366, 117538825), (143366, 117506057), (393225, 117506038), (143366, 133955593), (143366, 133693449), (143366, 133169161), (143366, 132120585), (143366, 130023433), (143366, 125829129), (143366, 117440537), (135058, 117567597), (143366, 117444505), (143366, 117444377), (143366, 117444121), (143366, 117443609), (143366, 117442585), (147346, 117440621), (143250, 117444717), (143366, 117555225), (143366, 117538841), (143366, 117506073), (143366, 133955609), (143366, 133693465), (143366, 133169177), (143366, 132120601), (143366, 130023449), (143366, 125829145), (143366, 117440569), (135122, 117567533), (143366, 117444537)]
private def lf_3 : List (Nat × Nat) := [(143366, 117444409), (143366, 117444153), (143366, 117443641), (143366, 117442617), (135122, 117567529), (135122, 117563433), (143366, 117555257), (143366, 117538873), (143366, 117506105), (393257, 117506006), (143366, 133955641), (143366, 133693497), (143366, 133169209), (143366, 132120633), (143366, 130023481), (143366, 125829177)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (27, [])
      decide (v < 27 ∧ (g v).length < 3) && (List.range 27).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 27) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 27, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 27, w ≠ v → w ∉ g v →
      (∀ u < 27, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 27, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (27, []) = entry at hc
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
    (deg : ∀ v < 27, (∀ w ∈ m v, w < 27 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 27, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31207

theorem PEqualNP.Outside.L_lib_31207 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 12], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 1]]
∀ M : List (List ℕ), M.length = 27 →
  (∀ v : ℕ, v < 27 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 27 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 24 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31207.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

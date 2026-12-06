import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30538

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [15, 16], [8, 9], [9, 10], [17, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [7, 8, 16], [7, 8], [0, 10, 18], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 15 ∧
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
  a.testBit 14 && b.testBit 15 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [5, 1, 0, 0, 0, 6, 2, 7, 3, 8, 4, 9, 10, 11, 12, 13, 14, 15, 16]), (10, [0, 0, 17, 18, 19, 20, 21, 22, 22, 22, 0, 23, 24, 25, 17, 22, 22, 22, 22]), (4, [26, 27, 28, 27, 0, 0, 0, 29, 27, 30, 27, 31, 32, 27, 28, 27, 33, 34, 35]), (16, [36, 37, 38, 39, 40, 41, 42, 0, 0, 43, 44, 45, 46, 47, 38, 48, 0, 49, 50]), (8, [51, 52, 53, 54, 55, 56, 57, 58, 0, 0, 0, 59, 60, 61, 53, 62, 63, 64, 65])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(18437, 501754), (150181, 107866), (150149, 107898), (150021, 108026), (18436, 505851), (20484, 503803), (83322, 440965), (16388, 507899), (83322, 432773), (215685, 42362), (149509, 370682), (280581, 239610), (83284, 441003), (16390, 493560), (16390, 493552), (16390, 493536), (16390, 493504), (16390, 493440), (85332, 438955), (87380, 436907), (16390, 501752), (18453, 501738), (215749, 42266), (16404, 507883), (150165, 107882), (150037, 108010), (18452, 505835), (20500, 503787), (215701, 42346), (149525, 370666), (280597, 239594), (84053, 436138)]
private def lf_1 : List (Nat × Nat) := [(150277, 106618), (82004, 442283), (150277, 98424), (150445, 98384), (150277, 98400), (150461, 98368), (215637, 42410), (150277, 107642), (84052, 440235), (86100, 438187), (150277, 106616), (150461, 98304), (215125, 305066), (346197, 173994), (84309, 435882), (19461, 107002), (82260, 442027), (17414, 98808), (150189, 98640), (17414, 98784), (150205, 98624), (17414, 98688), (84308, 439979), (86356, 437931), (17414, 107000), (215805, 33024), (150205, 98560), (215381, 304810), (346453, 173738)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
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

end PEqualNP.Outside.L_lib_30538

theorem PEqualNP.Outside.L_lib_30538 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 6], [6, 7], [15, 16], [8, 9], [9, 10], [17, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [7, 8, 16], [7, 8], [0, 10, 18], [0, 10]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30538.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31042

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 4], [0, 25], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [0, 2], [0, 26], [1, 27], [0, 28], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 29).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 29) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 29) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 29 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 29 ∧ st.testBit v = true}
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
  a.testBit 11 && b.testBit 20 && closed g a && closed g b &&
    (List.range 29).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 29) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 29) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [5, 0, 0, 0, 6, 7, 8, 9, 10, 11, 12, 5, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 1, 2, 26, 27]), (2, [0, 28, 0, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 46, 46, 46, 46, 0, 47, 48, 49]), (25, [0, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 51, 51, 51, 51, 51, 0, 0, 3, 69]), (26, [70, 0, 71, 72, 73, 74, 75, 76, 77, 78, 79, 70, 80, 81, 82, 83, 84, 85, 86, 87, 71, 71, 71, 71, 71, 71, 0, 0, 4]), (27, [0, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 89, 89, 89, 89, 89, 89, 89, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2057, 535824374), (2105, 535822342), (2089, 535822358), (2249, 535822358), (2185, 535822454), (2825, 535822454), (2569, 535822838), (3081, 535822838), (14345, 535824374), (10249, 535824374), (51209, 535824374), (34825, 535824374), (198665, 535824374), (133129, 535824374), (788489, 535824374), (526345, 535824374), (100669446, 32505865), (2099209, 504367094), (12584969, 504367094), (8390665, 510658550), (16779273, 510658550), (134219785, 133171190), (268437513, 133171190), (33556489, 32507894), (2099, 32505868), (33556489, 32507892), (33556489, 32507876), (2099, 32507844), (2099, 32507780), (2099, 32507652), (2099, 32507396), (2099, 32506884)]
private def lf_1 : List (Nat × Nat) := [(6148, 535823355), (2099, 33550340), (2099, 33546244), (2099, 33538052), (2099, 33521668), (2099, 33488900), (2099, 33423364), (2099, 33292292), (2099, 33030148), (2099, 32505860), (33556489, 502269942), (33556489, 435161078), (33556489, 300943350), (201328649, 66062326), (2099, 66060292), (2099, 66060300), (201328649, 66062324), (201328649, 66062308), (2099, 66062276), (2099, 66062212), (2099, 66062084), (2099, 66061828), (2099, 66061316), (33560580, 502268923), (2099, 67104772), (2099, 67100676), (2099, 67092484), (2099, 67076100), (2099, 67043332), (2099, 66977796), (2099, 66846724), (2099, 66584580)]
private def lf_2 : List (Nat × Nat) := [(201328649, 334497782), (67110921, 468715510), (2099, 133169156), (2099, 133169164), (67110969, 468713478), (67110953, 468713494), (2099, 133171140), (2099, 133171076), (2099, 133170948), (2099, 133170692), (2099, 133170180), (2099, 134213636), (2099, 134209540), (2099, 134201348), (2099, 134184964), (2099, 134152196), (2099, 134086660), (2099, 133955588), (2099, 133693444), (335546377, 200280054), (2099, 267386884), (2099, 267386892), (335546377, 200280052), (335546377, 200280036), (2099, 267388868), (2099, 267388804), (2099, 267388676), (2099, 267388420), (2099, 267387908), (167778308, 368051195), (2099, 268431364), (2099, 268427268)]
private def lf_3 : List (Nat × Nat) := [(2099, 268419076), (2099, 268402692), (2099, 268369924), (2099, 268304388), (2099, 268173316), (2099, 267911172)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (29, [])
      decide (v < 29 ∧ (g v).length < 3) && (List.range 29).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 29) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 29, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 29, w ≠ v → w ∉ g v →
      (∀ u < 29, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (29, []) = entry at hc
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
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 29, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31042

theorem PEqualNP.Outside.L_lib_31042 : let N : List (List ℕ) := [[1, 3], [2, 4], [0, 25], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 12], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [0, 2], [0, 26], [1, 27], [0, 28], [0, 1]]
∀ M : List (List ℕ), M.length = 29 →
  (∀ v : ℕ, v < 29 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31042.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31041

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 12], [0, 16], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 2], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 28).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 28) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 28, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 28) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 28 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 28 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 21 && closed g a && closed g b &&
    (List.range 28).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 28, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 28) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 28) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 12, 0, 1, 5, 13, 14, 15, 16, 17, 18, 19, 12, 12, 12, 0, 20, 21, 22, 23, 24, 12, 12, 12, 12, 12, 12, 12]), (0, [0, 0, 25, 0, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 2, 43, 44, 45, 46, 47, 48]), (27, [0, 0, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 3, 4, 59, 60, 61, 62, 63, 64, 65, 66, 66, 66, 66, 66, 66, 0]), (1, [67, 0, 0, 68, 69, 70, 71, 72, 73, 74, 75, 76, 0, 77, 78, 79, 80, 81, 82, 83, 84, 85, 85, 85, 85, 85, 85, 85]), (11, [86, 0, 0, 87, 87, 87, 87, 87, 87, 87, 87, 0, 88, 87, 87, 87, 89, 90, 91, 92, 93, 87, 87, 87, 87, 87, 87, 87]), (3, [94, 0, 95, 0, 0, 6, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 9, 111, 112, 113, 114, 115, 116]), (27, [0, 0, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 7, 8, 117, 118, 61, 62, 63, 64, 65, 66, 66, 66, 66, 66, 66, 0]), (1, [119, 0, 0, 120, 69, 121, 122, 123, 124, 125, 126, 127, 0, 77, 78, 79, 80, 81, 82, 83, 84, 85, 85, 85, 85, 85, 85, 85]), (11, [86, 0, 0, 87, 128, 128, 128, 128, 128, 128, 128, 0, 129, 128, 128, 128, 130, 131, 132, 133, 134, 128, 128, 128, 128, 128, 128, 128]), (27, [0, 0, 49, 135, 51, 52, 53, 54, 55, 56, 57, 58, 10, 11, 117, 118, 61, 62, 63, 64, 65, 66, 66, 66, 66, 66, 66, 0]), (1, [119, 0, 0, 120, 69, 121, 122, 123, 124, 125, 126, 127, 0, 77, 78, 79, 80, 81, 82, 83, 84, 85, 85, 85, 85, 85, 85, 85]), (11, [86, 0, 0, 87, 128, 128, 128, 128, 128, 128, 128, 0, 129, 128, 128, 128, 130, 131, 132, 133, 134, 128, 128, 128, 128, 128, 128, 128])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(29, 266399746), (29, 266403810), (29, 266403778), (29, 266403714), (29, 266403586), (29, 266403330), (29, 266402818), (29, 266401794), (29, 268431362), (29, 268365826), (29, 268234754), (29, 267972610), (29, 267448322), (5, 266403834), (21, 266399754), (101, 266399754), (69, 266399802), (389, 266399802), (261, 266399994), (1541, 266399994), (1029, 266400762), (2053, 266400762), (12289, 268369926), (8193, 268374022), (49153, 268374022), (32769, 268398598), (65537, 266403834), (393217, 266403834), (262145, 266600446), (1572865, 266600446), (1048577, 267386878), (4194305, 4194302)]
private def lf_1 : List (Nat × Nat) := [(25165825, 4194302), (16777217, 16777214), (100663297, 16777214), (67108865, 67108862), (134217729, 67108862), (12291, 268369924), (12291, 268374012), (12291, 268374004), (12291, 268373988), (12291, 268373956), (12291, 268373892), (12291, 268373764), (12291, 268373508), (12291, 268372996), (12291, 268371972), (12291, 268423164), (12291, 268406780), (7, 268369920), (7, 268304384), (7, 268173312), (7, 267911168), (7, 267386880), (7, 266338304), (3, 268435452), (11, 268431364), (51, 268431364), (35, 268431388), (195, 268431388), (131, 268431484), (771, 268431484), (515, 268431868), (3075, 268431868)]
private def lf_2 : List (Nat × Nat) := [(2051, 268433404), (8195, 268374020), (49155, 268374020), (32771, 268398596), (29, 268369922), (29, 268304386), (29, 268173314), (29, 267911170), (29, 267386882), (29, 266338306), (4089, 268431366), (7, 266399736), (7, 266403832), (7, 268431352), (7, 268365816), (7, 268234744), (7, 267972600), (7, 267448312), (9, 268435446), (13, 266403826), (77, 266399794), (397, 266399794), (269, 266399986), (1549, 266399986), (1037, 266400754), (2061, 266400754), (12297, 268369926), (8201, 268374022), (49161, 268374022), (32777, 268398598), (65545, 266403826), (393225, 266403826)]
private def lf_3 : List (Nat × Nat) := [(262153, 266600438), (1572873, 266600438), (1048585, 267386870), (4194313, 4194294), (25165833, 4194294), (16777225, 16777206), (100663305, 16777206), (67108873, 67108854), (134217737, 67108854), (12291, 268423156), (12291, 268406772), (3, 268435444), (11, 268435444), (35, 268431380), (195, 268431380), (131, 268431476), (771, 268431476), (515, 268431860), (3075, 268431860), (2051, 268433396), (7, 266399728), (7, 266403824), (7, 268431344), (7, 268365808), (7, 268234736), (7, 267972592), (7, 267448304), (7, 266338312)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (28, [])
      decide (v < 28 ∧ (g v).length < 3) && (List.range 28).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 28) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 28, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 28, w ≠ v → w ∉ g v →
      (∀ u < 28, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 28, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (28, []) = entry at hc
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
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 28, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31041

theorem PEqualNP.Outside.L_lib_31041 : let N : List (List ℕ) := [[1, 3], [2, 12], [0, 16], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 2], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [0, 1]]
∀ M : List (List ℕ), M.length = 28 →
  (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31041.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

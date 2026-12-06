import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31034

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 21], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [1, 2], [2, 22], [0, 2], [0, 24], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 25).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 25) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 25) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 25 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 15 && closed g a && closed g b &&
    (List.range 25).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(22, [0, 12, 0, 1, 5, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 12, 12, 12, 12, 12, 12, 12, 0, 23, 24]), (0, [0, 0, 25, 0, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 2, 37, 38, 39, 40, 41, 42, 43, 44, 45]), (24, [0, 0, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 46, 46, 46, 46, 46, 46, 3, 4, 46, 0]), (1, [59, 0, 0, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 72, 73, 74, 75, 76, 0, 77, 78, 79]), (21, [80, 80, 0, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 93, 94, 95, 96, 97, 0, 0, 98, 99]), (3, [100, 0, 101, 0, 0, 6, 102, 103, 104, 105, 106, 107, 108, 109, 110, 9, 111, 112, 113, 114, 115, 116, 117, 118, 119]), (24, [0, 0, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 46, 46, 46, 46, 46, 46, 7, 8, 46, 0]), (1, [120, 0, 0, 121, 61, 122, 123, 124, 125, 126, 127, 128, 129, 130, 71, 72, 72, 131, 132, 133, 134, 0, 77, 78, 79]), (21, [135, 135, 0, 136, 82, 137, 138, 139, 140, 141, 142, 143, 144, 145, 92, 93, 93, 146, 147, 148, 149, 0, 0, 98, 99]), (24, [0, 0, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 46, 46, 46, 46, 46, 46, 10, 11, 46, 0]), (1, [120, 0, 0, 121, 61, 122, 123, 124, 125, 126, 127, 128, 129, 130, 71, 72, 72, 131, 132, 133, 134, 0, 77, 78, 79]), (21, [135, 135, 0, 136, 82, 137, 138, 139, 140, 141, 142, 143, 144, 145, 92, 93, 93, 146, 147, 148, 149, 0, 0, 98, 99])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(29, 8355842), (29, 8388578), (29, 8388546), (29, 8388482), (29, 8388354), (29, 8388098), (29, 8387586), (29, 8386562), (29, 8384514), (29, 8380418), (29, 8372226), (29, 33521666), (29, 25133058), (5, 8388602), (21, 8355850), (101, 8355850), (69, 8355898), (389, 8355898), (261, 8356090), (1541, 8356090), (1029, 8356858), (6149, 8356858), (4101, 8359930), (24581, 8359930), (16389, 8372218), (65541, 6356986), (393221, 6356986), (262149, 6553594), (1572869, 6553594), (1048581, 7340026), (6291457, 27230214), (4194305, 29327366)]
private def lf_1 : List (Nat × Nat) := [(8388609, 8388602), (16777217, 8388602), (6291459, 27230212), (6291459, 27262972), (6291459, 27262964), (6291459, 27262948), (6291459, 27262916), (6291459, 27262852), (6291459, 27262724), (6291459, 27262468), (6291459, 27261956), (6291459, 27260932), (6291459, 27258884), (6291459, 27254788), (6291459, 27246596), (3, 33554428), (11, 33521668), (51, 33521668), (35, 33521692), (195, 33521692), (131, 33521788), (771, 33521788), (515, 33522172), (3075, 33522172), (2051, 33523708), (12291, 33523708), (8195, 33529852), (29, 2080770), (29, 2064386), (131075, 31588348), (786435, 31588348), (524291, 31981564)]
private def lf_2 : List (Nat × Nat) := [(1048579, 31981564), (4194307, 29327364), (29, 27230210), (29, 18841602), (2097155, 31457276), (2097163, 31424516), (2097203, 31424516), (2097187, 31424540), (2097347, 31424540), (2097283, 31424636), (2097923, 31424636), (2097667, 31425020), (2100227, 31425020), (2099203, 31426556), (2109443, 31426556), (2105347, 31432700), (29, 4177922), (29, 4161538), (2228227, 29491196), (2883587, 29491196), (2621443, 29884412), (3145731, 29884412), (29, 29327362), (29, 20938754), (9, 33554422), (13, 8388594), (77, 8355890), (397, 8355890), (269, 8356082), (1549, 8356082), (1037, 8356850), (6157, 8356850)]
private def lf_3 : List (Nat × Nat) := [(4109, 8359922), (24589, 8359922), (16397, 8372210), (65549, 6356978), (393229, 6356978), (262157, 6553586), (1572877, 6553586), (1048589, 7340018), (6291465, 27230214), (4194313, 29327366), (8388617, 8388594), (16777225, 8388594), (3, 33554420), (11, 33554420), (35, 33521684), (195, 33521684), (131, 33521780), (771, 33521780), (515, 33522164), (3075, 33522164), (2051, 33523700), (12291, 33523700), (8195, 33529844), (131075, 31588340), (786435, 31588340), (524291, 31981556), (1048579, 31981556), (2097155, 31457268), (2097163, 31457268), (2097187, 31424532), (2097347, 31424532), (2097283, 31424628)]
private def lf_4 : List (Nat × Nat) := [(2097923, 31424628), (2097667, 31425012), (2100227, 31425012), (2099203, 31426548), (2109443, 31426548), (2105347, 31432692), (2228227, 29491188), (2883587, 29491188), (2621443, 29884404), (3145731, 29884404)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (v < 25 ∧ (g v).length < 3) && (List.range 25).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 25) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 25, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 25, w ≠ v → w ∉ g v →
      (∀ u < 25, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (25, []) = entry at hc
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31034

theorem PEqualNP.Outside.L_lib_31034 : let N : List (List ℕ) := [[1, 3], [2, 21], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [1, 2], [2, 22], [0, 2], [0, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31034.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

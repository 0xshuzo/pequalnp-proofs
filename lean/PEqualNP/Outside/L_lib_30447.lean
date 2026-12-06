import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30447

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [7, 8], [8, 9], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 15 ∧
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
  a.testBit 6 && b.testBit 15 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(19, [0, 9, 1, 10, 2, 11, 3, 11, 6, 11, 0, 12, 13, 14, 15, 11, 16, 17, 11, 0]), (12, [18, 0, 0, 19, 20, 21, 18, 21, 18, 21, 18, 22, 0, 23, 24, 21, 25, 26, 21, 21]), (2, [27, 28, 0, 0, 0, 29, 27, 29, 27, 29, 27, 27, 30, 28, 31, 29, 32, 33, 29, 29]), (7, [34, 35, 36, 37, 38, 38, 4, 0, 0, 0, 39, 40, 41, 42, 43, 38, 38, 38, 38, 5]), (18, [44, 45, 46, 47, 48, 48, 0, 0, 49, 50, 51, 52, 53, 54, 55, 48, 48, 48, 0, 56]), (9, [57, 58, 59, 60, 61, 62, 63, 62, 63, 0, 0, 64, 65, 66, 67, 62, 68, 69, 62, 0]), (7, [34, 35, 36, 37, 38, 38, 7, 0, 0, 0, 39, 40, 41, 42, 43, 38, 38, 38, 38, 8]), (18, [44, 45, 46, 47, 48, 48, 0, 0, 49, 49, 51, 52, 53, 54, 55, 48, 48, 48, 0, 49]), (9, [57, 58, 59, 60, 61, 62, 63, 62, 63, 0, 0, 64, 65, 66, 67, 62, 68, 69, 62, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(68949, 844458), (77143, 819880), (77151, 819872), (70997, 846506), (68949, 848554), (85335, 828072), (77143, 836264), (142687, 885408), (77151, 950944), (5441, 1016508), (75094, 826025), (73041, 819884), (75102, 826017), (7489, 1016508), (83286, 834217), (75094, 842409), (73025, 950972), (138561, 885436), (3397, 1016496), (11591, 1016496), (75098, 826021), (15687, 1016496), (27975, 1016496), (77127, 950960), (142663, 885424), (525120, 522431), (525120, 516286), (525120, 491708), (525120, 491704), (525120, 491696), (525120, 523455), (525120, 522430)]
private def lf_1 : List (Nat × Nat) := [(525120, 520382), (525120, 516284), (525120, 508092), (192, 522303), (192, 516158), (192, 491580), (192, 491576), (192, 491568), (192, 1048383), (192, 1048127), (192, 523327), (192, 522302), (192, 520254), (192, 516156), (192, 507964), (192, 1047615), (68437, 844970), (68949, 320170), (66388, 851115), (77143, 295592), (66384, 851119), (77151, 295584), (832, 1047743), (68436, 849067), (70484, 847019), (74580, 842923), (82772, 834731), (66368, 982207), (131904, 916671)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30447

theorem PEqualNP.Outside.L_lib_30447 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [16, 17], [6, 18], [7, 8], [8, 9], [9, 10], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6, 17], [5, 6], [6, 7], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30447.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

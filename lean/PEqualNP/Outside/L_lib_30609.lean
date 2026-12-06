import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30609

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [16, 17], [18, 19], [8, 9], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 10 && b.testBit 19 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 6, 2, 7, 3, 8, 4, 0, 0, 0, 9, 10, 11, 12, 13, 5, 14, 15, 16, 17, 18, 19]), (9, [0, 20, 21, 22, 23, 24, 25, 26, 27, 0, 0, 28, 29, 30, 31, 32, 33, 34, 35, 27, 27, 36]), (12, [37, 0, 0, 38, 39, 40, 41, 42, 43, 44, 37, 45, 0, 46, 47, 48, 49, 50, 51, 52, 53, 54]), (15, [55, 55, 55, 0, 0, 56, 57, 58, 59, 60, 55, 55, 61, 55, 62, 0, 63, 64, 65, 66, 67, 68]), (4, [69, 69, 69, 69, 0, 0, 0, 70, 71, 72, 69, 69, 73, 69, 74, 75, 76, 77, 78, 70, 79, 80]), (2, [81, 82, 0, 0, 83, 84, 85, 86, 87, 88, 81, 81, 89, 82, 90, 0, 91, 92, 93, 94, 95, 96])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(298837, 745642), (307031, 721064), (274271, 721056), (2172074, 1874773), (300885, 747690), (298837, 749738), (315223, 729256), (307031, 737448), (405375, 589952), (339839, 655488), (2581674, 559957), (339839, 524416), (3220650, 826197), (298837, 2842794), (1346901, 746154), (76971, 1868628), (1355095, 721576), (76975, 1835856), (1322335, 721568), (76991, 1835840), (1387903, 524928), (76991, 1573632), (79019, 1870676), (76971, 1872724), (1363287, 729768), (1355095, 737960), (76975, 1868624), (142527, 1901376), (76991, 1966912), (76991, 1835776), (1346901, 2843306), (5121, 1016060)]
private def lf_1 : List (Nat × Nat) := [(3450198, 727721), (270161, 753836), (3417438, 727713), (270145, 753852), (3483006, 531073), (7937, 1016060), (7681, 1016060), (7169, 1016060), (3458390, 735913), (3450198, 744105), (302929, 721068), (335681, 688316), (401217, 622780), (270081, 753916), (2172094, 1579777), (1055745, 1016060), (2104321, 1016060), (44039, 983280), (3417434, 760485), (307015, 721072), (3483002, 563845), (44807, 983280), (44551, 983280), (48135, 983280), (60423, 983280), (372551, 655536), (438087, 590000), (306951, 721136), (2172090, 1612549), (1092615, 983280), (2141191, 983280), (11295, 786624)]
private def lf_2 : List (Nat × Nat) := [(3630442, 559765), (12063, 786624), (11807, 786624), (15391, 786624), (27679, 786624), (44063, 786624), (3564906, 625301), (3499370, 690837), (274207, 524480), (1059871, 786624), (2108447, 786624), (3077, 1016056), (11271, 1016056), (274263, 753832), (3417434, 727717), (274247, 753848), (3483002, 531077), (12039, 1016056), (11783, 1016056), (15367, 1016056), (27655, 1016056), (339783, 688312), (405319, 622776), (274183, 753912), (2467066, 1579781), (1059847, 1016056), (2108423, 1016056)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30609

theorem PEqualNP.Outside.L_lib_30609 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [16, 17], [18, 19], [8, 9], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30609.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

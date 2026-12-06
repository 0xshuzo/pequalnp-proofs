import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30576

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [6, 16], [7, 8], [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7], [9, 10], [0, 10, 19], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 11 ∧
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
  a.testBit 10 && b.testBit 11 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [1, 15, 5, 15, 6, 15, 9, 0, 0, 0, 16, 15, 17, 15, 13, 15, 15, 18, 19, 20]), (19, [0, 21, 22, 21, 22, 21, 22, 21, 22, 22, 0, 22, 2, 21, 22, 21, 21, 22, 22, 0]), (0, [0, 23, 24, 25, 26, 27, 28, 29, 30, 3, 31, 0, 0, 32, 33, 34, 35, 36, 37, 4]), (17, [38, 39, 39, 39, 39, 39, 39, 39, 39, 0, 0, 39, 39, 39, 39, 39, 39, 0, 40, 41]), (17, [42, 43, 43, 43, 43, 43, 43, 43, 43, 0, 0, 43, 43, 43, 43, 43, 43, 0, 40, 42]), (12, [44, 0, 0, 45, 46, 47, 48, 49, 50, 51, 44, 52, 0, 53, 54, 55, 56, 57, 58, 59]), (12, [44, 0, 0, 45, 7, 47, 48, 49, 50, 51, 44, 52, 0, 53, 8, 55, 56, 57, 58, 59]), (14, [60, 61, 62, 0, 0, 63, 64, 65, 66, 67, 60, 62, 60, 61, 0, 68, 69, 70, 71, 72]), (2, [73, 74, 0, 0, 75, 76, 77, 78, 79, 80, 73, 81, 73, 74, 0, 82, 83, 84, 85, 86]), (12, [44, 0, 0, 45, 10, 47, 11, 49, 50, 51, 44, 52, 0, 53, 12, 55, 56, 57, 58, 59]), (14, [60, 61, 62, 0, 0, 63, 87, 65, 66, 67, 60, 62, 60, 61, 0, 68, 69, 70, 71, 72]), (4, [88, 89, 90, 89, 0, 0, 0, 91, 92, 93, 88, 90, 88, 89, 90, 89, 94, 95, 96, 97]), (2, [73, 74, 0, 0, 75, 76, 98, 78, 79, 80, 73, 81, 73, 74, 0, 82, 83, 84, 85, 86]), (12, [44, 0, 0, 45, 46, 47, 48, 49, 50, 51, 44, 99, 0, 53, 14, 55, 56, 57, 58, 59]), (2, [100, 74, 0, 0, 101, 76, 102, 78, 103, 104, 100, 105, 100, 74, 0, 82, 83, 106, 107, 108])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(152917, 108714), (107690, 940885), (111786, 936789), (238762, 809813), (369834, 678741), (631978, 416597), (152917, 895658), (111787, 936788), (107691, 940884), (148821, 899754), (99497, 949078), (132433, 916142), (66721, 981854), (132417, 916158), (1153, 1047422), (132353, 916222), (1025, 1047550), (107689, 940886), (148817, 899758), (99489, 949086), (66689, 981886), (132097, 916478), (263169, 785406), (370346, 153941), (263681, 260606), (632490, 416085), (263681, 784894), (370346, 678229), (525313, 260606), (5121, 125182), (148822, 891561), (136529, 125102)]
private def lf_1 : List (Nat × Nat) := [(132446, 858785), (136513, 125118), (132478, 793217), (136449, 125182), (267777, 125182), (1278, 6144), (148822, 899753), (152913, 108718), (132446, 891553), (132478, 858753), (136193, 125182), (267265, 125182), (529409, 125182), (21509, 108794), (5361, 26630), (13563, 18436), (140634, 875173), (152901, 108730), (140666, 809605), (152837, 108794), (284165, 108794), (140634, 907941), (140666, 875141), (152581, 108794), (283653, 108794), (545797, 108794), (5125, 108794), (21753, 10246), (132438, 907945), (140634, 858789), (136517, 108730), (140666, 793221)]
private def lf_2 : List (Nat × Nat) := [(136453, 108794), (267781, 108794), (13563, 2052), (140634, 891557), (140666, 858757), (136197, 108794), (267269, 108794), (529413, 108794), (148806, 858801), (21525, 108778), (5313, 59422), (46315, 18452), (173418, 809621), (152853, 108778), (284181, 108778), (173418, 875157), (152597, 108778), (283669, 108778), (545813, 108778), (132422, 907961), (17662, 6144), (5125, 125178), (136533, 125098), (136517, 125114), (136453, 125178), (267781, 125178), (29947, 2052), (136197, 125178), (267269, 125178), (529413, 125178)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30576

theorem PEqualNP.Outside.L_lib_30576 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [6, 16], [7, 8], [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7], [9, 10], [0, 10, 19], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30576.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

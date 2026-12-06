import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30497

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [6, 7], [7, 8], [8, 17], [9, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [8, 9], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 16 ∧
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
  a.testBit 8 && b.testBit 16 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [1, 11, 2, 12, 3, 13, 9, 13, 0, 0, 14, 15, 16, 17, 18, 19, 13, 0, 20, 10]), (19, [0, 21, 22, 23, 24, 25, 26, 25, 27, 27, 0, 28, 29, 30, 31, 32, 25, 25, 33, 0]), (12, [34, 0, 0, 35, 36, 37, 38, 37, 34, 34, 34, 39, 0, 40, 41, 42, 37, 37, 43, 44]), (2, [45, 46, 0, 0, 0, 47, 48, 47, 45, 45, 45, 45, 49, 46, 50, 4, 47, 47, 51, 52]), (12, [53, 0, 0, 54, 5, 55, 56, 55, 53, 53, 53, 57, 0, 58, 59, 60, 55, 55, 61, 62]), (19, [0, 63, 64, 65, 6, 66, 67, 66, 68, 68, 0, 69, 70, 71, 72, 73, 66, 66, 74, 0]), (4, [75, 76, 77, 78, 0, 0, 0, 79, 7, 80, 81, 82, 83, 84, 85, 8, 86, 87, 88, 89]), (6, [90, 91, 92, 93, 94, 95, 0, 0, 0, 96, 97, 98, 99, 100, 101, 102, 95, 103, 104, 105]), (3, [106, 106, 107, 0, 108, 109, 110, 111, 106, 106, 106, 106, 112, 106, 113, 0, 0, 114, 115, 116]), (4, [117, 117, 117, 118, 0, 0, 0, 119, 117, 117, 117, 117, 120, 117, 121, 118, 86, 122, 123, 124]), (9, [125, 126, 127, 128, 129, 130, 131, 130, 132, 0, 0, 133, 134, 135, 136, 137, 130, 130, 138, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(3925, 254122), (12119, 229544), (44895, 196768), (527189, 255146), (5973, 256170), (3925, 258218), (20311, 237736), (12119, 245928), (12119, 229536), (527189, 517290), (265557, 778922), (525140, 260267), (273751, 754344), (525136, 260271), (306527, 721568), (525120, 260287), (525056, 260351), (527188, 258219), (529236, 256171), (533332, 252075), (541524, 243883), (557904, 227503), (787200, 260351), (5889, 229628), (271702, 760489), (8017, 229548), (304478, 727713), (8001, 229564), (7937, 229628), (279894, 768681), (271702, 776873), (40785, 196780)]
private def lf_1 : List (Nat × Nat) := [(270081, 229628), (532225, 229628), (3845, 196848), (12039, 196848), (320858, 723621), (12103, 196784), (16135, 196848), (28423, 196848), (274183, 196848), (536327, 196848), (5889, 196848), (320854, 727721), (320862, 725665), (8001, 196784), (7937, 196848), (312662, 735913), (304470, 744105), (288086, 760481), (270081, 196848), (532225, 196848), (302421, 729770), (269649, 721580), (326999, 721576), (327007, 721568), (525120, 196784), (525056, 196848), (300373, 731818), (298325, 733866), (318807, 729768), (310615, 737960), (294231, 754336), (787200, 196848)]
private def lf_2 : List (Nat × Nat) := [(42862, 71697), (36709, 90138), (44907, 65556), (44903, 65560), (44911, 196752), (458223, 590352), (559973, 91162), (46955, 67604), (44911, 69648), (53095, 73752), (44903, 81944), (44911, 65552), (44911, 196624), (559973, 353306), (44911, 589840), (42926, 71761), (3861, 122986), (44971, 65620), (12055, 98408), (44975, 65616), (12055, 65632), (458159, 590416), (525072, 130159), (5905, 125038), (44975, 69712), (20247, 106600), (12055, 114792), (12055, 98400), (44975, 196688), (525072, 392303), (44975, 589904), (12043, 229616)]
private def lf_3 : List (Nat × Nat) := [(12047, 229616), (288090, 756389), (12143, 98320), (12111, 229552), (12175, 98320), (16143, 229616), (28431, 229616), (143119, 98320), (274191, 229616), (536335, 229616), (12055, 196832), (44831, 196832), (320874, 723605), (48927, 196832), (61215, 196832), (321002, 723477), (306975, 196832), (569119, 196832), (2901, 779434), (265557, 254634), (852, 785579), (273751, 230056), (848, 785583), (306527, 197280), (832, 785599), (768, 785663), (2900, 783531), (4948, 781483), (9044, 777387), (17236, 769195), (33616, 752815), (262912, 785663)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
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
private theorem cert_0 : check 2 1 (extend g_0 17 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 17 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 3 (extend g_0 17 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 9 (extend g_0 17 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 10 (extend g_0 17 19) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 3925) (b := 254122) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 12119) (b := 229544) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_2
  · exact good_sound (a := 44895) (b := 196768) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_3
  · exact good_sound (a := 44895) (b := 196768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 527189) (b := 255146) sub' (by decide)
  · exact good_sound (a := 5973) (b := 256170) sub' (by decide)
  · exact good_sound (a := 3925) (b := 258218) sub' (by decide)
  · exact good_sound (a := 20311) (b := 237736) sub' (by decide)
  · exact good_sound (a := 12119) (b := 245928) sub' (by decide)
  · exact good_sound (a := 12119) (b := 229536) sub' (by decide)
  · exact good_sound (a := 44895) (b := 196768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 527189) (b := 517290) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30497

theorem PEqualNP.Outside.L_lib_30497 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [6, 7], [7, 8], [8, 17], [9, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [8, 9], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30497.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

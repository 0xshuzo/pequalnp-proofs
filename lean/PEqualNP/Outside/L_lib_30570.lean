import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30570

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [16, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 17], [6, 7], [8, 9], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 16 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [11, 1, 12, 2, 13, 3, 0, 0, 0, 14, 7, 15, 16, 8, 9, 17, 18, 19, 20, 21, 10]), (20, [0, 0, 22, 23, 24, 25, 26, 27, 27, 27, 27, 28, 29, 30, 31, 32, 27, 33, 27, 27, 0]), (13, [34, 34, 0, 0, 35, 36, 37, 34, 34, 34, 34, 34, 34, 0, 38, 39, 34, 40, 34, 34, 34]), (14, [41, 41, 41, 41, 0, 0, 42, 41, 41, 41, 41, 41, 41, 41, 0, 43, 41, 4, 41, 41, 41]), (15, [44, 45, 46, 47, 48, 0, 0, 49, 50, 51, 52, 53, 54, 55, 56, 0, 5, 57, 58, 59, 60]), (2, [61, 61, 0, 0, 0, 62, 6, 61, 61, 61, 61, 61, 61, 61, 63, 64, 61, 65, 61, 61, 61]), (5, [66, 67, 68, 69, 70, 0, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 0, 0, 81, 82, 83]), (8, [84, 85, 86, 87, 88, 89, 90, 91, 0, 0, 0, 92, 93, 94, 95, 96, 91, 97, 91, 98, 99]), (1, [100, 0, 0, 101, 102, 103, 104, 100, 100, 100, 100, 100, 100, 0, 105, 106, 100, 107, 100, 100, 100]), (3, [108, 108, 108, 0, 0, 109, 110, 108, 108, 108, 108, 108, 108, 108, 0, 111, 108, 112, 108, 108, 108]), (10, [0, 113, 114, 115, 116, 117, 118, 119, 119, 119, 0, 120, 121, 122, 123, 124, 119, 125, 119, 119, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(34901, 2058154), (32852, 2064299), (32848, 2064303), (559701, 1533354), (34900, 2062251), (36948, 2060203), (135093, 98368), (135093, 65600), (163920, 1933231), (821845, 1271210), (559189, 1533866), (1082708, 1014443), (32854, 2049960), (1082704, 1014447), (32854, 2033568), (920245, 1115456), (131190, 1902464), (1084756, 1012395), (1086804, 1010347), (32854, 2058152), (32854, 2049952), (920245, 1148224), (32854, 2033536), (131192, 1916803), (1090898, 1006253), (32856, 2047907), (920245, 1123650), (32856, 2064291), (920245, 1156418), (32856, 2047875), (131184, 1933199), (920245, 1140042)]
private def lf_1 : List (Nat × Nat) := [(920245, 1172810), (34837, 2058218), (32790, 196704), (32788, 2064363), (32792, 196704), (32784, 2064367), (36757, 196704), (36629, 196704), (36373, 196704), (35861, 196704), (34836, 2062315), (36884, 2060267), (40980, 196704), (49168, 196704), (167829, 65632), (298773, 196704), (559125, 1533930), (1083413, 196704), (131184, 1916807), (1090906, 989861), (1090906, 1006245), (131184, 1949575), (1090906, 989829), (2101, 2058186), (8250, 2039749), (52, 2064331), (56, 2047943), (48, 2064335), (112, 2064271), (789173, 1271114), (1058106, 989893), (526901, 1533386)]
private def lf_2 : List (Nat × Nat) := [(1057850, 990149), (2100, 2062283), (4148, 2060235), (8248, 2039751), (16432, 2047943), (32816, 2064335), (789045, 1271242), (526389, 1533898), (1056826, 991173), (35157, 2057898), (35925, 483754), (33108, 2064043), (35925, 475560), (33104, 2064047), (35925, 459168), (396981, 65856), (134261, 328064), (35156, 2061995), (37204, 2059947), (35925, 483752), (35925, 475552), (396981, 98624), (164176, 1932975), (559445, 1533610), (35925, 1532330), (139380, 1908611), (41044, 2056107), (1082706, 1006253), (41044, 2039715), (920245, 1115458), (41044, 2056099), (920245, 1148226)]
private def lf_3 : List (Nat × Nat) := [(1213778, 875181), (147568, 1916815), (49232, 2047919), (920245, 1123658), (920245, 1156426), (49232, 2047887), (1083477, 1009578), (34132, 1014443), (1083477, 1001384), (34128, 1014447), (1083477, 984992), (920245, 66880), (1181813, 853888), (36180, 1012395), (38228, 1010347), (1083477, 1009576), (1083477, 1001376), (920245, 99648), (165200, 883375)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30570

theorem PEqualNP.Outside.L_lib_30570 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 14], [5, 15], [16, 17], [7, 8], [8, 18], [9, 10], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 17], [6, 7], [8, 9], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30570.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

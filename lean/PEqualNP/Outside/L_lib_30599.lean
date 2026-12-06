import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30599

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [6, 17], [7, 18], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7], [7, 8], [8, 9], [9, 10, 21], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 19 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [8, 1, 0, 0, 0, 9, 3, 10, 4, 8, 5, 8, 8, 11, 12, 13, 14, 15, 7, 8, 16, 17, 8]), (12, [18, 0, 0, 19, 20, 21, 22, 23, 18, 18, 2, 18, 0, 24, 25, 26, 27, 28, 29, 18, 18, 18, 18]), (22, [0, 30, 30, 31, 32, 33, 34, 35, 36, 36, 0, 37, 38, 30, 30, 39, 40, 41, 42, 36, 36, 36, 0]), (4, [43, 44, 43, 44, 0, 0, 0, 45, 46, 43, 44, 47, 48, 44, 49, 44, 50, 51, 52, 43, 53, 54, 43]), (18, [55, 56, 55, 56, 56, 56, 56, 0, 0, 55, 56, 57, 58, 56, 59, 56, 60, 61, 0, 55, 62, 63, 55]), (12, [18, 0, 0, 19, 20, 21, 22, 23, 18, 18, 6, 18, 0, 24, 25, 26, 27, 28, 29, 18, 18, 18, 18]), (22, [0, 30, 64, 31, 32, 33, 34, 35, 36, 36, 0, 37, 65, 66, 67, 39, 40, 41, 42, 36, 36, 36, 0]), (6, [68, 69, 68, 69, 69, 70, 0, 0, 71, 68, 69, 72, 73, 69, 74, 69, 75, 76, 0, 68, 77, 78, 68])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1091066, 4725253), (1353050, 4856485), (1353082, 4725381), (1099258, 4733445), (1091066, 4741637), (1385818, 4889253), (1353050, 4922021), (1353082, 4856453), (2139642, 5773829), (1091066, 6822405), (9222, 7871233), (9222, 8363001), (9222, 8264689), (9222, 8264673), (9222, 8133569), (9222, 7871361), (17414, 8371193), (9222, 8379385), (9222, 8362993), (9222, 8330225), (9222, 8264641), (9222, 8133505), (5121, 8381438), (5121, 8356856), (5121, 8258544), (5121, 8258528), (5121, 8127424), (5121, 7865216), (5121, 7865088), (5121, 8383486), (1314133, 4977322), (5121, 8356848)]
private def lf_1 : List (Nat × Nat) := [(5121, 8324080), (5121, 8258496), (5121, 8127360), (1091050, 4725269), (42010, 8133573), (1353066, 4725397), (1090842, 4987589), (44058, 8131525), (46106, 8129477), (58394, 8133573), (107546, 8133573), (1353066, 4856469), (1352986, 4725445), (1090586, 7084997), (2139162, 6036421), (1222058, 4987477), (304250, 7871237), (306298, 7869189), (308346, 7867141), (320634, 7871237), (369786, 7871237), (435322, 7871237), (1352826, 6822661), (2401402, 5774085), (5121, 8356860), (3077, 8385530), (5121, 8381436), (5121, 8373244), (1222058, 4725333), (42074, 8133509), (42106, 8133509), (1090938, 4987525)]
private def lf_2 : List (Nat × Nat) := [(44154, 8131461), (46202, 8129413), (58490, 8133509), (107642, 8133509), (173178, 8133509), (1090682, 7084933), (2139258, 6036357)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30599

theorem PEqualNP.Outside.L_lib_30599 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [6, 17], [7, 18], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7], [7, 8], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30599.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

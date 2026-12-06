import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30665

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [6, 15], [7, 8], [8, 16], [9, 17], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7], [8, 9], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 11 ∧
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
  a.testBit 5 && b.testBit 11 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [10, 0, 0, 11, 1, 12, 2, 13, 3, 14, 4, 15, 0, 16, 5, 17, 18, 6, 7]), (2, [19, 20, 0, 0, 0, 21, 22, 23, 24, 25, 26, 20, 27, 20, 28, 29, 30, 31, 32]), (14, [33, 34, 34, 34, 34, 0, 0, 35, 36, 37, 38, 34, 39, 34, 0, 40, 41, 42, 43]), (6, [44, 45, 46, 47, 48, 49, 0, 0, 0, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]), (17, [60, 61, 62, 63, 64, 65, 65, 65, 65, 0, 0, 66, 67, 68, 69, 70, 71, 0, 72]), (4, [73, 74, 74, 74, 0, 0, 75, 76, 77, 78, 79, 74, 80, 74, 0, 81, 82, 83, 84]), (8, [85, 86, 87, 88, 89, 90, 90, 91, 0, 0, 92, 93, 94, 95, 96, 97, 98, 0, 99]), (9, [0, 100, 101, 102, 103, 104, 104, 104, 104, 0, 0, 8, 105, 106, 107, 108, 109, 110, 111]), (10, [0, 112, 113, 114, 115, 116, 116, 116, 116, 116, 0, 117, 9, 118, 119, 120, 121, 122, 0]), (17, [123, 124, 125, 126, 127, 128, 128, 128, 128, 0, 0, 129, 67, 130, 131, 132, 133, 0, 134])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(264174, 6145), (103081, 421206), (103073, 421214), (394606, 72321), (394734, 6657), (264174, 6144), (111273, 413014), (394606, 105089), (394734, 72193), (272362, 6149), (5105, 10246), (103077, 421210), (103089, 404806), (402794, 72325), (70385, 404742), (402922, 6661), (5105, 273414), (272362, 6148), (103089, 421190), (402794, 105093), (402922, 72197), (5105, 404486), (5105, 272390), (272362, 22549), (5089, 26654), (402794, 88725), (70369, 421150), (402922, 23061), (5089, 289822), (272362, 22548), (402794, 121493), (402922, 88597)]
private def lf_1 : List (Nat × Nat) := [(5089, 420894), (5089, 288798), (305066, 22613), (110, 401153), (108, 401153), (104, 401153), (112, 401153), (96, 401153), (435626, 23125), (263278, 137985), (37793, 26718), (305066, 22612), (8296, 401153), (16480, 401153), (32864, 401153), (435626, 88661), (394350, 6913), (262254, 139009), (370346, 153941), (131566, 269313), (131564, 269313), (131560, 269313), (131568, 269313), (131552, 269313), (104097, 158046), (370346, 153940), (139752, 269313), (147936, 269313), (164320, 269313), (197088, 269313), (393710, 7169), (272362, 6165)]
private def lf_2 : List (Nat × Nat) := [(21473, 10270), (119457, 404830), (402794, 72341), (86753, 404766), (402922, 6677), (21473, 273438), (272362, 6164), (402794, 105109), (402922, 72213), (21473, 404510), (21473, 272414), (370346, 22869), (494, 400897), (492, 400897), (488, 400897), (496, 400897), (352, 400897), (480, 400897), (263662, 137729), (234145, 26974), (370346, 22868), (8680, 400897), (16864, 400897), (33248, 400897), (66016, 400897), (262638, 138753), (1006, 268289), (1004, 268289), (1000, 268289), (1008, 268289), (992, 268289), (111274, 413013)]
private def lf_3 : List (Nat × Nat) := [(9192, 268289), (17376, 268289), (33760, 268289), (66528, 268289), (132064, 268289), (369322, 154965), (2030, 268289), (2028, 268289), (2024, 268289), (2032, 268289), (2016, 268289), (365217, 159070), (10216, 268289), (18400, 268289), (34784, 268289), (67552, 268289), (133088, 268289), (112298, 149845), (131566, 268289), (131564, 268289), (131560, 268289), (131568, 268289), (131552, 268289), (365217, 158046), (139752, 268289), (147936, 268289), (164320, 268289), (197088, 268289), (112298, 411989)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30665

theorem PEqualNP.Outside.L_lib_30665 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [6, 15], [7, 8], [8, 16], [9, 17], [0, 10], [0, 18], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7], [8, 9], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30665.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

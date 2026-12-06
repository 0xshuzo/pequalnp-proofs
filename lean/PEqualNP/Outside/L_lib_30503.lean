import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30503

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 13], [4, 5], [14, 15], [6, 7], [7, 16], [8, 9], [9, 17], [10, 18], [0, 1], [1, 2, 12], [1, 2], [3, 4], [5, 6, 15], [5, 6], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 13 ∧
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
  a.testBit 5 && b.testBit 13 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [13, 1, 14, 2, 15, 3, 15, 7, 15, 0, 0, 16, 17, 15, 15, 15, 15, 0, 18]), (10, [0, 0, 19, 20, 21, 22, 21, 22, 21, 22, 0, 23, 24, 21, 25, 26, 21, 21, 27]), (1, [28, 0, 0, 0, 29, 30, 29, 30, 29, 30, 30, 28, 31, 29, 32, 33, 29, 29, 34]), (16, [35, 36, 37, 38, 38, 4, 38, 0, 0, 39, 40, 41, 42, 38, 38, 38, 0, 6, 43]), (15, [44, 45, 46, 47, 47, 0, 0, 48, 49, 50, 51, 52, 53, 47, 47, 0, 5, 54, 55]), (6, [56, 57, 58, 59, 60, 61, 0, 0, 62, 63, 64, 65, 66, 60, 67, 60, 0, 68, 69]), (8, [70, 71, 72, 73, 74, 75, 74, 75, 0, 0, 76, 77, 78, 74, 79, 80, 74, 0, 81]), (5, [82, 83, 84, 85, 8, 0, 0, 0, 86, 87, 88, 89, 90, 9, 91, 92, 93, 94, 95]), (3, [96, 97, 98, 0, 0, 0, 99, 100, 100, 101, 102, 103, 104, 105, 106, 107, 108, 100, 109]), (16, [35, 36, 37, 38, 38, 10, 38, 0, 0, 39, 40, 41, 42, 38, 38, 38, 0, 12, 43]), (15, [44, 45, 46, 47, 47, 0, 0, 48, 48, 50, 51, 52, 53, 47, 47, 0, 11, 48, 55]), (6, [110, 57, 111, 59, 60, 61, 0, 0, 112, 113, 114, 65, 66, 60, 67, 60, 0, 115, 116]), (8, [70, 71, 72, 73, 74, 75, 74, 75, 0, 0, 76, 77, 78, 74, 79, 80, 74, 0, 81])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1706, 260437), (3755, 254292), (3755, 254288), (5803, 256340), (3755, 258388), (1706, 522581), (264875, 255316), (1704, 254294), (264875, 255312), (1696, 254302), (266923, 257364), (264875, 259412), (18080, 237918), (34464, 221534), (263840, 254302), (3747, 254296), (264877, 255314), (1698, 254296), (7843, 254296), (20131, 237912), (36515, 221528), (265891, 254296), (131488, 129119), (131488, 122974), (131488, 122972), (131488, 122968), (131488, 392799), (131488, 130143), (131488, 129118), (131488, 127070), (131488, 392287), (65632, 63519)]
private def lf_1 : List (Nat × Nat) := [(65632, 57374), (65632, 57372), (65632, 57368), (65632, 458655), (65632, 458527), (65632, 327199), (65632, 64543), (65632, 63518), (65632, 61470), (65632, 458271), (65632, 326687), (131488, 63583), (106, 524181), (131488, 57436), (104, 524183), (131488, 57432), (96, 524191), (131424, 392863), (131488, 327263), (1130, 523157), (2154, 522133), (4202, 520085), (16480, 507807), (131168, 393119), (131488, 326751), (1706, 129365), (426, 523861), (3755, 123220), (424, 523863), (3755, 123216), (416, 523871), (1450, 522837)]
private def lf_2 : List (Nat × Nat) := [(2474, 521813), (4522, 519765), (16800, 507487), (33184, 491103), (1706, 391509), (2091, 254416), (42, 524245), (44, 254416), (40, 524247), (132394, 391893), (3627, 254416), (3115, 254416), (2090, 522197), (4138, 520149), (16416, 507871), (32800, 491487), (197930, 326357), (132138, 392149), (264235, 254416), (16432, 14351), (16432, 8206), (16432, 8204), (16432, 475087), (16432, 409487), (16432, 278031), (16432, 15375), (16432, 14350), (16432, 12302), (16432, 8200), (32816, 491471), (16432, 507855), (16432, 475023)]
private def lf_3 : List (Nat × Nat) := [(16432, 277519), (2155, 254352), (108, 254352), (132458, 391829), (3691, 254352), (3179, 254352), (132202, 392085), (264299, 254352)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30503

theorem PEqualNP.Outside.L_lib_30503 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 5], [14, 15], [6, 7], [7, 16], [8, 9], [9, 17], [10, 18], [0, 1], [1, 2, 12], [1, 2], [3, 4], [5, 6, 15], [5, 6], [7, 8], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30503.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30586

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 8], [8, 16], [17, 18], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [8, 9], [9, 10, 18], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 17 ∧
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
  a.testBit 3 && b.testBit 17 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [9, 1, 9, 2, 0, 0, 0, 10, 3, 9, 4, 9, 9, 11, 12, 9, 13, 9, 5]), (10, [0, 0, 14, 15, 16, 17, 18, 19, 20, 21, 0, 22, 23, 24, 25, 26, 27, 21, 21]), (14, [28, 28, 0, 0, 29, 30, 31, 32, 33, 28, 28, 28, 28, 28, 0, 34, 35, 28, 28]), (6, [36, 37, 36, 38, 36, 38, 0, 0, 0, 36, 39, 40, 41, 42, 43, 36, 44, 36, 45]), (18, [46, 47, 48, 49, 50, 51, 52, 53, 54, 0, 0, 55, 56, 57, 58, 59, 60, 61, 0]), (6, [36, 62, 36, 63, 36, 63, 0, 0, 0, 36, 64, 65, 66, 67, 68, 36, 44, 36, 6]), (10, [0, 0, 69, 7, 70, 71, 72, 73, 74, 8, 0, 75, 76, 77, 78, 79, 80, 81, 82]), (14, [83, 83, 0, 0, 84, 85, 86, 87, 88, 83, 89, 83, 83, 83, 0, 90, 91, 83, 92]), (18, [93, 94, 95, 96, 96, 97, 97, 98, 98, 0, 0, 99, 100, 101, 102, 103, 104, 105, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(271850, 170517), (271722, 236181), (280042, 178709), (271850, 186901), (271850, 236053), (76459, 427348), (263656, 195095), (68269, 394576), (8218, 460768), (8218, 460736), (8218, 460672), (8218, 395008), (8218, 394752), (78507, 429396), (76459, 431444), (271848, 186903), (280040, 178711), (68269, 427344), (8218, 460544), (24, 425475), (68269, 419154), (24, 491491), (24, 491459), (24, 491395), (24, 425731), (68269, 451922), (24, 491267), (271786, 170581), (8298, 433941), (104, 458519), (9322, 432917), (10346, 431893)]
private def lf_1 : List (Nat × Nat) := [(12394, 429845), (8296, 450327), (16488, 442135), (271786, 236117), (271466, 170773), (75434, 432469), (270826, 171541), (76459, 426324), (262632, 196119), (68269, 393552), (3101, 459232), (68285, 393536), (3101, 459136), (68349, 393472), (272874, 169493), (274922, 167445), (270824, 187927), (279016, 179735), (68269, 426320), (3101, 459008), (68349, 393216), (8298, 433685), (104, 458263), (9322, 432661), (10346, 431637), (12394, 429589), (8296, 450071), (16488, 441879), (76523, 427028), (68333, 394256), (264797, 198048), (68285, 394560)]
private def lf_2 : List (Nat × Nat) := [(264829, 198016), (68349, 394496), (78571, 429076), (76523, 431124), (84715, 435220), (76523, 443412), (68333, 427024), (264829, 197888), (265213, 132096), (68349, 394240), (263672, 162307), (68333, 418834), (263512, 228003), (68285, 419138), (263544, 227971), (68349, 419074), (265213, 156674), (68333, 451602), (263672, 227843), (68349, 418818), (264701, 132608), (270842, 132608), (262652, 132608), (262168, 132608), (262264, 132608), (262648, 132608), (264700, 132608), (266748, 132608), (270840, 132608), (279032, 132608), (295416, 132608), (328184, 132608)]
private def lf_3 : List (Nat × Nat) := [(67320, 393216)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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

end PEqualNP.Outside.L_lib_30586

theorem PEqualNP.Outside.L_lib_30586 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 8], [8, 16], [17, 18], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [8, 9], [9, 10, 18], [9, 10]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30586.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

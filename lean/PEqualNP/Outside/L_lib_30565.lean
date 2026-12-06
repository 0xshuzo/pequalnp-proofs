import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30565

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 7], [17, 18], [19, 20], [9, 10], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [7, 8, 18], [7, 8], [8, 9, 20], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 21 ∧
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
  a.testBit 13 && b.testBit 21 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [1, 7, 2, 7, 0, 0, 8, 5, 9, 6, 10, 11, 12, 13, 7, 0, 14, 15, 16, 17, 18, 7]), (9, [0, 19, 20, 19, 20, 20, 20, 20, 21, 0, 0, 22, 23, 20, 19, 19, 24, 20, 25, 20, 26, 19]), (12, [27, 0, 0, 28, 29, 30, 31, 32, 33, 34, 35, 27, 0, 28, 3, 28, 36, 37, 38, 39, 40, 27]), (14, [41, 41, 0, 0, 42, 43, 44, 45, 46, 47, 48, 41, 41, 49, 0, 4, 50, 51, 52, 53, 54, 41]), (3, [55, 56, 57, 0, 0, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 0, 68, 69, 70, 71, 72, 67]), (5, [73, 74, 75, 74, 75, 0, 0, 0, 76, 77, 78, 79, 80, 75, 74, 74, 81, 82, 83, 84, 85, 74]), (20, [86, 87, 88, 87, 88, 88, 88, 88, 0, 0, 89, 90, 91, 88, 87, 87, 92, 88, 93, 94, 0, 87])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(666613, 2146314), (535221, 2540874), (666357, 2147594), (666613, 2147338), (668661, 2148362), (666613, 2150410), (40968, 4153335), (535221, 2606410), (797429, 2278666), (666357, 2409738), (1190645, 2671882), (666357, 3196170), (208213, 3719850), (664308, 2152459), (664564, 2152459), (666612, 2150411), (668660, 2148363), (730100, 2152459), (926708, 2152459), (1713140, 2152459), (40972, 2103297), (570025, 2573654), (40972, 4136945), (40972, 4071393), (40972, 4071361), (40972, 3678081), (40972, 2105089), (40972, 2104833), (40972, 2104321), (40972, 4136929), (40972, 4071297), (40972, 3940225)]
private def lf_1 : List (Nat × Nat) := [(40972, 3677953), (40972, 3153665), (40972, 2119683), (40972, 4153331), (40972, 4087779), (40972, 4087747), (40972, 3694467), (40972, 2121475), (40972, 2121219), (40972, 2120707), (24576, 4169725), (40972, 4153315), (40972, 4087683), (40972, 3956611), (40972, 3694339), (40972, 3170051), (10253, 4179954), (8206, 4186097), (8204, 4186099), (535213, 2606418), (535221, 2508106), (535181, 2606450), (666357, 2114826), (10765, 4179442), (666613, 2114570), (10252, 4184051), (12300, 4182003), (8200, 4186103), (666613, 2113546), (535221, 2573642), (666253, 2475378), (797325, 2344306)]
private def lf_2 : List (Nat × Nat) := [(535053, 3655154), (1059341, 3130866), (10293, 3721098), (732117, 2146346), (8244, 3727243), (731861, 2147626), (10805, 3720586), (732117, 2147370), (10292, 3725195), (12340, 3723147), (73780, 3727243), (862933, 2278698), (731861, 2409770), (535093, 3196298), (1059381, 2672010), (1714421, 2147850), (207701, 3719338), (1188084, 2153995), (207701, 3720362), (1714420, 2151947), (1716468, 2149899), (1777908, 2153995), (1974516, 2153995), (1712372, 2153995)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30565

theorem PEqualNP.Outside.L_lib_30565 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 7], [17, 18], [19, 20], [9, 10], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [7, 8, 18], [7, 8], [8, 9, 20], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30565.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

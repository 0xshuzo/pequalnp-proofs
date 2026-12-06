import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30587

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [0, 1], [1, 2, 12], [1, 2], [3, 4], [4, 5], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 16 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 10, 2, 11, 3, 12, 4, 13, 14, 15, 16, 5, 17, 13, 6]), (10, [0, 0, 18, 19, 20, 21, 22, 23, 24, 25, 0, 26, 27, 28, 29, 30, 25, 25]), (14, [31, 32, 31, 31, 0, 0, 33, 34, 35, 36, 32, 31, 37, 38, 0, 39, 32, 40]), (5, [41, 42, 41, 41, 41, 0, 0, 0, 43, 44, 42, 41, 45, 46, 47, 48, 42, 49]), (7, [50, 51, 50, 50, 50, 50, 52, 0, 0, 0, 51, 50, 53, 54, 55, 56, 51, 57]), (3, [58, 59, 58, 0, 0, 60, 61, 62, 63, 64, 59, 58, 65, 66, 0, 67, 59, 68]), (7, [50, 51, 50, 50, 50, 50, 52, 0, 0, 0, 51, 50, 53, 54, 55, 56, 51, 7]), (5, [69, 70, 69, 69, 69, 0, 0, 0, 71, 70, 70, 69, 72, 73, 74, 75, 70, 8]), (9, [76, 9, 77, 78, 79, 80, 81, 82, 83, 0, 0, 76, 84, 85, 86, 87, 88, 0]), (10, [0, 0, 89, 90, 91, 92, 93, 94, 95, 96, 0, 97, 98, 99, 100, 101, 96, 102])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(150189, 99666), (133821, 99650), (133885, 66818), (134141, 66562), (136189, 68610), (134141, 70658), (150189, 107858), (133885, 99586), (2051, 255996), (2051, 247800), (2051, 231408), (2051, 231392), (2051, 231360), (2051, 198528), (2051, 198400), (2051, 198144), (4099, 258044), (2051, 260092), (2051, 255992), (2051, 247792), (2051, 231296), (18445, 231394), (142325, 82954), (142005, 116042), (150157, 99682), (142069, 83210), (150029, 99810), (22541, 231394), (26637, 231394), (142069, 115978), (149517, 100322), (2109, 198530)]
private def lf_1 : List (Nat × Nat) := [(142293, 82986), (142037, 83242), (133693, 66946), (6205, 198530), (10301, 198530), (18493, 198530), (142037, 116010), (133181, 67458), (2237, 198146), (174933, 83114), (2301, 198146), (6397, 198146), (10493, 198146), (18685, 198146), (35069, 198146), (133373, 67074), (2061, 247794), (142325, 66570), (133805, 116050), (142005, 99658), (133773, 116082), (142069, 66826), (133645, 116210), (6157, 247794), (10253, 247794), (142069, 99594), (133133, 116722), (2109, 198146), (141525, 83498), (141525, 83754), (6205, 198146), (10301, 198146)]
private def lf_2 : List (Nat × Nat) := [(18493, 198146), (141525, 116522), (2813, 197634), (133123, 123900), (133123, 115704), (133123, 99312), (133123, 99296), (133123, 99264), (133123, 66432), (133123, 66304), (133123, 127996), (133123, 123896), (133123, 115696), (133123, 99200), (133123, 66048), (133123, 124924), (133123, 116728), (133123, 100336), (133123, 100320), (133123, 100288), (133123, 67456), (133123, 67328), (133123, 67072), (135171, 126972), (133123, 129020), (133123, 124920), (133123, 116720), (133123, 100224), (2815, 197632)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30587

theorem PEqualNP.Outside.L_lib_30587 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [0, 1], [1, 2, 12], [1, 2], [3, 4], [4, 5], [7, 8], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30587.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

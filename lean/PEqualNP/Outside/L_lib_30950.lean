import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30950

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 13], [14, 15, 16], [3, 4], [4, 5], [5, 6], [17, 18, 19, 24], [7, 8], [8, 20], [9, 21], [10, 11], [11, 12], [22, 23], [0, 1], [1, 2], [2, 3, 15, 16], [2, 3, 16], [2, 3], [6, 7, 18, 19], [6, 7, 19], [6, 7], [8, 9], [9, 10], [0, 12, 23], [0, 12], [6, 7, 18, 19]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 23 ∧ q 0 = 24 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 25).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 25) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 25) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 25 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 25 ∧ st.testBit v = true}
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
  a.testBit 23 && b.testBit 24 && closed g a && closed g b &&
    (List.range 25).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 23 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 24 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [7, 1, 0, 0, 0, 8, 2, 9, 3, 10, 4, 11, 5, 7, 12, 13, 14, 15, 16, 17, 18, 6, 19, 7, 20]), (12, [0, 0, 21, 22, 23, 24, 25, 25, 25, 25, 25, 25, 0, 26, 27, 28, 29, 30, 25, 25, 25, 25, 25, 31, 25]), (4, [32, 33, 32, 33, 0, 0, 0, 34, 35, 36, 37, 38, 33, 32, 39, 40, 41, 42, 43, 44, 45, 46, 47, 32, 48]), (6, [49, 50, 51, 52, 53, 54, 0, 0, 0, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 64, 65, 66, 67, 49, 64]), (21, [68, 69, 70, 71, 72, 73, 74, 75, 74, 0, 0, 76, 77, 78, 79, 80, 81, 82, 74, 74, 75, 0, 83, 68, 74]), (10, [84, 85, 86, 87, 88, 89, 90, 90, 90, 90, 0, 0, 0, 91, 92, 93, 94, 95, 90, 90, 90, 90, 96, 84, 90]), (8, [97, 98, 99, 100, 101, 102, 103, 104, 0, 0, 105, 106, 107, 108, 109, 110, 111, 112, 103, 103, 104, 0, 113, 97, 103])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(8396805, 25157626), (9579173, 19780954), (9448069, 19912058), (8399365, 20960762), (8398853, 20961274), (8413189, 25141242), (8429573, 25124858), (8462341, 25092090), (9579141, 19780986), (9710213, 19649914), (9972357, 19387770), (9447941, 19912186), (12591109, 20961274), (10638714, 22817413), (9587371, 19666260), (8404999, 25042936), (8404999, 25042928), (8404999, 25042912), (8404999, 24911808), (9587371, 19674452), (8421383, 25124856), (8404999, 25141240), (8404999, 25108472), (8404999, 25042880), (8392704, 25161727), (8396821, 25157610), (8409114, 24915909), (9448085, 19912042), (10507546, 22817477), (8399381, 20960746), (8410138, 24914885), (8398869, 20961258)]
private def lf_1 : List (Nat × Nat) := [(8413205, 25141226), (8429589, 25124842), (8462357, 25092074), (9579157, 19780970), (9710229, 19649898), (9972373, 19387754), (9447957, 19912170), (10507290, 22817733), (12591125, 20961258), (10638698, 22817429), (8396885, 25157546), (8399621, 17809530), (8539051, 17563732), (8407815, 17694840), (8539055, 17563728), (8407815, 17694816), (8399445, 20960682), (8399621, 17814650), (8398933, 20961194), (8399621, 17813626), (8539051, 17571924), (8424199, 17776760), (8407815, 17793144), (8407815, 17760376), (8670143, 17432640), (8539071, 17563712), (9448021, 19912106), (8399621, 19911802), (12591189, 20961194), (10494293, 23060138), (8399877, 20955642), (9587371, 19661140)]
private def lf_2 : List (Nat × Nat) := [(8408071, 20840952), (9587375, 19661136), (8408071, 20840928), (9587391, 19661120), (8408071, 20709824), (10496341, 18863786), (8399877, 20959738), (9587371, 19669332), (8424455, 20922872), (8408071, 20939256), (8408071, 20906488), (9718463, 19530048), (14688597, 18863786), (10495317, 23059114), (8400901, 20957178), (9587371, 19662164), (8409095, 20842488), (8409095, 20842480), (8409095, 20842464), (8409095, 20711360), (9587371, 19670356), (8425479, 20924408), (8409095, 20940792), (8409095, 20908024), (8409095, 20842432), (9591466, 23864661), (8397141, 23060138), (10496517, 18858490), (9587371, 17563988), (10504711, 18743800), (9587375, 17563984), (10504711, 18743776)]
private def lf_3 : List (Nat × Nat) := [(9587391, 17563968), (10504711, 18612672), (10496517, 18863610), (8399189, 18863786), (10496517, 18862586), (9587371, 17572180), (10521095, 18825720), (10504711, 18842104), (10504711, 18809336), (9718463, 17432896), (12591445, 18863786)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (v < 25 ∧ (g v).length < 3) && (List.range 25).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 25) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 25, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 25, w ≠ v → w ∉ g v →
      (∀ u < 25, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (25, []) = entry at hc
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30950

theorem PEqualNP.Outside.L_lib_30950 : let N : List (List ℕ) := [[1, 13], [14, 15, 16], [3, 4], [4, 5], [5, 6], [17, 18, 19, 24], [7, 8], [8, 20], [9, 21], [10, 11], [11, 12], [22, 23], [0, 1], [1, 2], [2, 3, 15, 16], [2, 3, 16], [2, 3], [6, 7, 18, 19], [6, 7, 19], [6, 7], [8, 9], [9, 10], [0, 12, 23], [0, 12], [6, 7, 18, 19]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 24 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30950.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

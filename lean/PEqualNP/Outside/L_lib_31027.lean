import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31027

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 21], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [1, 2], [2, 22], [0, 2], [0, 24], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 19 ∧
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
  a.testBit 14 && b.testBit 19 && closed g a && closed g b &&
    (List.range 25).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(22, [0, 10, 0, 1, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 10, 10, 10, 0, 25, 26]), (0, [0, 0, 27, 0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 27, 38, 39, 40, 41, 42, 43, 2, 4, 44, 45]), (1, [3, 0, 0, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 62, 0, 63, 64, 65]), (24, [0, 0, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 66, 78, 79, 80, 81, 82, 83, 84, 85, 66, 0]), (21, [5, 86, 0, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 86, 86, 0, 0, 103, 104]), (24, [0, 0, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 66, 78, 79, 80, 81, 105, 83, 6, 106, 66, 0]), (1, [107, 0, 0, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 57, 119, 120, 121, 122, 123, 123, 0, 107, 124, 125]), (24, [0, 0, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 66, 78, 79, 80, 81, 126, 83, 8, 9, 66, 0]), (1, [84, 0, 0, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 57, 138, 139, 140, 141, 142, 142, 0, 107, 143, 144]), (21, [106, 145, 0, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 98, 157, 158, 159, 160, 145, 145, 0, 0, 161, 162])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(16413, 7864322), (16413, 7880674), (16413, 7880642), (16413, 7880578), (16413, 7880450), (16413, 7880194), (16413, 7879682), (16413, 7878658), (16413, 7876610), (16413, 7872514), (6340610, 26746877), (16413, 8355842), (16413, 8323074), (16413, 8257538), (16413, 8126466), (16413, 33030146), (16413, 24641538), (16389, 7880698), (16405, 7864330), (16485, 7864330), (16453, 7864378), (16773, 7864378), (16645, 7864570), (17925, 7864570), (17413, 7865338), (22533, 7865338), (20485, 7868410), (24581, 7868410), (114693, 7880698), (81925, 7880698), (409605, 7880698), (278533, 7880698)]
private def lf_1 : List (Nat × Nat) := [(6340618, 26738693), (1064965, 6832122), (8404997, 7880698), (16793605, 7880698), (2113541, 1589242), (2113541, 1589234), (2113541, 1589218), (2113541, 1589186), (2113541, 1589122), (2113541, 1588994), (2113541, 1588738), (2113541, 1588226), (2113541, 1587202), (2113541, 1585154), (2113541, 1581058), (49154, 33038333), (2113541, 2064386), (2113541, 2031618), (2113541, 1966082), (2113541, 1835010), (2113541, 1572866), (2113541, 5783546), (2113541, 26738690), (2113541, 18350082), (25182212, 7880699), (25182236, 7864323), (25182228, 7864331), (25182308, 7864331), (25182276, 7864379), (25182596, 7864379), (25182468, 7864571), (25183748, 7864571)]
private def lf_2 : List (Nat × Nat) := [(25183236, 7865339), (25188356, 7865339), (25186308, 7868411), (25190404, 7868411), (25280516, 7880699), (25247748, 7880699), (25575428, 7880699), (25444356, 7880699), (49155, 26738692), (26230788, 6832123), (27279364, 1589243), (29376516, 1589243), (4210693, 3670018), (4210693, 3686394), (4210693, 3686386), (4210693, 3686370), (4210693, 3686338), (4210693, 3686274), (4210693, 3686146), (4210693, 3685890), (4210693, 3685378), (4210693, 3684354), (4210693, 3682306), (4210693, 3678210), (2146306, 30941181), (4210693, 4161538), (4210693, 4128770), (4210693, 4063234), (4210693, 3932162), (4210693, 28835842), (4210693, 20447234), (2146307, 26738692)]
private def lf_3 : List (Nat × Nat) := [(29376516, 3686395), (27279364, 5783547), (4210693, 1589242), (4210693, 1589234), (4210693, 1589218), (4210693, 1589186), (4210693, 1589122), (4210693, 1588994), (4210693, 1588738), (4210693, 1588226), (4210693, 1587202), (4210693, 1585154), (4210693, 1581058), (4210693, 2064386), (4210693, 2031618), (4210693, 1966082), (4210693, 1835010), (4210693, 1572866), (4210693, 26738690), (4210693, 18350082), (6340611, 26738692), (27279364, 1589242), (27279364, 1589234), (16413, 1589218), (16413, 1589186), (16413, 1589122), (16413, 1588994), (16413, 1588738), (16413, 1588226), (16413, 1587202), (16413, 1585154), (16413, 1581058)]
private def lf_4 : List (Nat × Nat) := [(16413, 2064386), (16413, 2031618), (16413, 1966082), (16413, 1835010), (16413, 1572866), (16413, 26738690), (16413, 18350082), (16413, 3670018), (29376516, 3686394), (29376516, 3686386), (16413, 3686370), (16413, 3686338), (16413, 3686274), (16413, 3686146), (16413, 3685890), (16413, 3685378), (16413, 3684354), (16413, 3682306), (16413, 3678210), (16413, 4161538), (16413, 4128770), (16413, 4063234), (16413, 3932162), (16413, 28835842), (16413, 20447234)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (v < 25 ∧ (g v).length < 3) && (List.range 25).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 25, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31027

theorem PEqualNP.Outside.L_lib_31027 : let N : List (List ℕ) := [[1, 3], [2, 21], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [1, 2], [2, 22], [0, 2], [0, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31027.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

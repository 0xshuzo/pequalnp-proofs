import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31134

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 17], [18, 19], [20, 21], [6, 22], [7, 8], [23, 24], [0, 25], [1, 2, 10], [1, 2], [2, 3, 12, 13], [2, 3, 13, 14], [2, 3, 14, 15], [2, 3, 15, 16], [2, 3, 16], [2, 3], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21], [5, 6], [6, 7], [0, 8, 24], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 26).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 26) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 26) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 26 ∧ st.testBit v = true}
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
  a.testBit 9 && b.testBit 12 && closed g a && closed g b &&
    (List.range 26).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(16, [1, 5, 0, 0, 6, 2, 7, 3, 8, 5, 9, 5, 10, 10, 10, 10, 0, 11, 12, 13, 14, 15, 4, 16, 17, 18]), (24, [0, 19, 20, 21, 20, 21, 20, 21, 0, 19, 22, 19, 21, 21, 21, 21, 21, 20, 21, 21, 23, 24, 21, 21, 0, 25]), (19, [26, 27, 28, 29, 0, 0, 30, 31, 32, 27, 33, 27, 29, 29, 29, 29, 29, 28, 29, 0, 34, 35, 36, 37, 38, 39]), (22, [40, 41, 42, 43, 42, 43, 0, 0, 44, 41, 45, 41, 43, 43, 43, 43, 43, 42, 43, 43, 46, 47, 0, 48, 49, 50]), (5, [51, 52, 53, 54, 53, 0, 0, 55, 56, 52, 57, 52, 54, 54, 54, 54, 54, 53, 54, 54, 58, 59, 0, 60, 61, 62])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(92674, 66983421), (34728786, 30282925), (33680194, 33428669), (33680130, 33428733), (9700093, 130050), (9702143, 126976), (34859858, 30151853), (34990930, 30020781), (35253074, 29758637), (34728770, 32380093), (35777346, 31331517), (42068738, 25040125), (50457346, 16651517), (33679874, 33428989), (21236394, 36959573), (125443, 33427708), (1182551, 30273704), (125443, 33428732), (2231127, 31322280), (1182551, 32370856), (63179434, 3405141), (42068962, 922637), (526858, 66319861), (8514275, 921612), (9571063, 913416), (34343754, 32765109), (33680226, 26088589), (34343690, 32765173), (8514275, 922636), (35392330, 31716533), (36440906, 30667957), (33680226, 30282893)]
private def lf_1 : List (Nat × Nat) := [(42732298, 24376565), (51120906, 15987957), (34343434, 32765429), (42068866, 8262717), (4459050, 62125525), (8514179, 8261692), (9571031, 5107752), (38013738, 28570837), (8514179, 8262716), (10619607, 6156328), (9571031, 7204904), (46402346, 20182229), (54790954, 11793621), (38013482, 28571093), (46263234, 4068413), (264746, 66319829), (12708547, 4067388), (9571031, 913448), (37874498, 29234365), (33819434, 32765141), (12708547, 4068412), (10619607, 1962024), (9571031, 3010600), (42208042, 24376533), (50596650, 15987925), (33819178, 32765397)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (26, [])
      decide (v < 26 ∧ (g v).length < 3) && (List.range 26).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 26) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 26, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 26, w ≠ v → w ∉ g v →
      (∀ u < 26, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (26, []) = entry at hc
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
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31134

theorem PEqualNP.Outside.L_lib_31134 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 17], [18, 19], [20, 21], [6, 22], [7, 8], [23, 24], [0, 25], [1, 2, 10], [1, 2], [2, 3, 12, 13], [2, 3, 13, 14], [2, 3, 14, 15], [2, 3, 15, 16], [2, 3, 16], [2, 3], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21], [5, 6], [6, 7], [0, 8, 24], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31134.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

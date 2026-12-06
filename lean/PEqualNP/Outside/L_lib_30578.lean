import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30578

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [13, 14], [4, 15], [10, 11, 19], [16, 17], [6, 7], [0, 7], [8, 18], [9, 10], [3, 19], [11, 12], [1, 12], [1, 2], [2, 4, 14], [2, 4], [4, 5], [5, 6, 17], [5, 6], [8, 9], [10, 11]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 3 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [9, 1, 10, 10, 3, 0, 0, 0, 11, 6, 10, 7, 10, 12, 13, 10, 14, 15, 8, 16]), (11, [17, 0, 18, 19, 20, 21, 22, 17, 17, 17, 2, 0, 0, 23, 24, 25, 26, 27, 28, 17]), (19, [29, 30, 31, 32, 33, 34, 35, 29, 29, 29, 0, 0, 36, 37, 38, 39, 40, 41, 42, 0]), (11, [17, 0, 18, 19, 4, 21, 22, 17, 17, 17, 5, 0, 0, 43, 44, 25, 26, 27, 28, 17]), (14, [45, 45, 0, 46, 0, 47, 48, 45, 45, 45, 45, 46, 45, 49, 0, 50, 51, 52, 53, 45]), (19, [29, 30, 31, 32, 33, 34, 35, 29, 29, 29, 0, 0, 36, 37, 38, 39, 40, 41, 42, 0]), (18, [54, 55, 56, 57, 58, 56, 59, 54, 0, 0, 56, 60, 56, 61, 62, 56, 63, 64, 0, 65]), (19, [29, 66, 67, 68, 69, 70, 35, 29, 29, 29, 0, 0, 71, 72, 73, 74, 75, 76, 42, 0]), (7, [77, 78, 79, 80, 81, 79, 82, 0, 0, 83, 79, 84, 79, 85, 86, 79, 87, 88, 0, 89])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(38181, 1010394), (601043, 37932), (862931, 38188), (609235, 46124), (601043, 54316), (666579, 103468), (601043, 169004), (562469, 486106), (527233, 259134), (79187, 821932), (604087, 2056), (592849, 62510), (79191, 789160), (527297, 259134), (601041, 54318), (609233, 46126), (79191, 821928), (592833, 193598), (658369, 128062), (789377, 259134), (525185, 261182), (598967, 3080), (590773, 3080), (3457, 524296), (590769, 3080), (525217, 3080), (525249, 261182), (603063, 3080), (598965, 3080), (607157, 3080), (557985, 3080), (590753, 3080)]
private def lf_1 : List (Nat × Nat) := [(656289, 3080), (787329, 261182), (87379, 830124), (79187, 838316), (546691, 198712), (595893, 26634), (70997, 813738), (554947, 198712), (554883, 198712), (70997, 846506), (620483, 133176), (686019, 67640), (817027, 198712), (262273, 785982), (336083, 564780), (600915, 300204), (562981, 485594), (327889, 589358), (262337, 785982), (338131, 562732), (336081, 581166), (344273, 572974), (327873, 720446), (393409, 654910), (862419, 38444), (598995, 39980), (77139, 819884), (77239, 524296), (590801, 64558), (77143, 787112), (77139, 823980), (598993, 56366)]
private def lf_2 : List (Nat × Nat) := [(607185, 48174), (77143, 819880), (590785, 195646), (656321, 130110), (129, 1048382), (73939, 827180), (600915, 38060), (825125, 223450), (65745, 851758), (193, 1048382), (600787, 300332), (75987, 825132), (73937, 843566), (82129, 835374), (65729, 982846), (131265, 917310), (600275, 300844)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30578

theorem PEqualNP.Outside.L_lib_30578 : let N : List (List ℕ) := [[7, 8], [13, 14], [4, 15], [10, 11, 19], [16, 17], [6, 7], [0, 7], [8, 18], [9, 10], [3, 19], [11, 12], [1, 12], [1, 2], [2, 4, 14], [2, 4], [4, 5], [5, 6, 17], [5, 6], [8, 9], [10, 11]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30578.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

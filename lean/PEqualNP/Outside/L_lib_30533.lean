import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30533

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 15], [7, 16], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 18], [8, 9], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 12 ∧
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
  a.testBit 3 && b.testBit 12 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [9, 1, 10, 0, 0, 11, 4, 12, 5, 13, 6, 14, 10, 0, 15, 16, 7, 17, 18, 8]), (19, [0, 0, 19, 20, 20, 20, 20, 20, 20, 20, 20, 2, 19, 19, 21, 22, 23, 20, 24, 0]), (1, [25, 0, 0, 0, 26, 27, 28, 29, 30, 31, 32, 3, 33, 34, 35, 36, 37, 38, 39, 40]), (0, [0, 41, 42, 43, 43, 43, 43, 43, 43, 43, 44, 0, 0, 45, 46, 47, 48, 43, 49, 50]), (4, [51, 52, 53, 54, 0, 0, 0, 55, 56, 57, 58, 59, 53, 53, 60, 61, 62, 63, 64, 65]), (16, [66, 67, 68, 69, 69, 69, 69, 0, 0, 70, 71, 72, 68, 68, 73, 74, 0, 75, 76, 77]), (8, [78, 79, 80, 81, 81, 81, 81, 81, 0, 0, 0, 82, 80, 80, 83, 84, 85, 81, 86, 87]), (6, [88, 89, 90, 91, 91, 92, 0, 0, 93, 94, 95, 96, 90, 90, 97, 98, 0, 99, 100, 101]), (10, [0, 102, 103, 104, 104, 104, 104, 104, 104, 105, 0, 106, 103, 103, 107, 108, 109, 104, 110, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(657402, 14341), (134139, 12292), (591194, 440997), (591226, 408197), (656890, 14853), (657402, 14340), (591194, 457381), (591226, 440965), (787962, 145925), (656890, 276997), (445099, 603476), (657400, 12294), (673784, 12294), (690168, 12294), (722936, 12294), (919544, 12294), (659452, 4099), (453293, 595282), (617820, 168611), (166589, 595266), (593276, 397955), (133885, 529666), (658940, 4611), (134141, 529410), (134141, 4098), (134141, 12290), (601436, 184995), (593276, 430723), (133885, 595202), (790012, 135683), (658940, 266755), (134141, 528386)]
private def lf_1 : List (Nat × Nat) := [(443051, 605524), (132093, 6146), (132089, 14342), (133113, 14342), (140281, 6146), (148473, 14342), (164857, 14342), (197625, 14342), (394233, 14342), (656377, 14342), (673770, 14357), (26, 999365), (150507, 12308), (24, 999367), (607594, 408213), (525594, 473797), (673258, 14869), (525338, 474053), (2074, 997317), (16408, 999367), (607594, 440981), (591130, 408261), (656666, 342725), (787738, 211653), (524314, 475077), (706474, 79957), (65658, 540421), (183211, 77908), (65656, 540423), (705962, 80469), (590970, 15109), (67706, 538373)]
private def lf_2 : List (Nat × Nat) := [(82040, 540423), (98424, 540423), (837034, 211541), (705962, 342613), (589946, 16133), (968362, 78165), (131578, 539653), (182955, 78164), (131576, 539655), (133626, 537605), (147960, 539655), (164344, 539655), (197112, 539655), (393720, 539655), (655866, 15365), (706474, 14421), (122, 999301), (183211, 12372), (88, 999303), (120, 999303), (525690, 473733), (705962, 14933), (525434, 473989), (2170, 997253), (16504, 999303), (32888, 999303), (656762, 342661), (787834, 211589), (524410, 475013), (133114, 538629), (445099, 79188), (132600, 538631)]
private def lf_3 : List (Nat × Nat) := [(133112, 538631), (135162, 536581), (149496, 538631), (165880, 538631), (198648, 538631), (395256, 538631)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30533

theorem PEqualNP.Outside.L_lib_30533 : let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 14], [5, 6], [6, 15], [7, 16], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [3, 4], [4, 5], [6, 7], [7, 8], [8, 9, 18], [8, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30533.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

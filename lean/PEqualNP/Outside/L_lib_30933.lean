import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30933

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [11, 12], [3, 4], [4, 5], [5, 6], [6, 14], [7, 15], [8, 16], [17, 18], [10, 19], [20, 21, 22], [2, 3, 12, 13], [2, 3, 13], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 18], [9, 10], [0, 10], [0, 1, 21], [0, 1], [0, 1, 21]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 16 && b.testBit 18 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 0, 6, 1, 7, 2, 8, 3, 9, 4, 10, 11, 12, 13, 5, 14, 15, 9, 9, 16, 17, 18]), (2, [19, 20, 0, 0, 0, 21, 22, 23, 24, 19, 20, 20, 20, 20, 25, 26, 27, 28, 20, 19, 20, 20, 20]), (4, [29, 30, 30, 30, 0, 0, 0, 31, 32, 29, 30, 30, 30, 30, 33, 34, 35, 36, 30, 29, 30, 30, 30]), (15, [37, 38, 38, 38, 38, 38, 38, 0, 0, 37, 38, 38, 38, 38, 38, 0, 39, 40, 38, 37, 38, 38, 38]), (19, [0, 41, 42, 43, 44, 45, 46, 47, 48, 48, 0, 49, 50, 51, 52, 53, 48, 48, 54, 0, 55, 56, 57]), (6, [58, 59, 59, 59, 59, 59, 0, 0, 60, 58, 59, 59, 59, 59, 59, 0, 61, 62, 59, 58, 59, 59, 59])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(606889, 7781718), (606881, 7781726), (590465, 7798142), (1248766, 786945), (608937, 7779670), (610985, 7777622), (615081, 7773526), (606849, 7781758), (590337, 7798270), (721409, 7667198), (2297342, 1835521), (1248766, 2884097), (1248766, 7078401), (1248762, 786949), (721905, 7617542), (606885, 7781722), (606897, 7781702), (590469, 7798138), (590577, 7748870), (606853, 7781754), (590577, 7781638), (590341, 7798266), (721413, 7667194), (1248746, 786965), (721857, 7617566), (590485, 7798122), (590529, 7748894), (606869, 7781738), (590529, 7781662), (590357, 7798250), (721429, 7667178), (1265066, 819797)]
private def lf_1 : List (Nat × Nat) := [(721665, 7666814), (623189, 7765418), (754261, 7634346), (723966, 7603201), (721916, 7603201), (721912, 7603201), (721904, 7603201), (721888, 7603201), (721856, 7603201), (721792, 7603201), (721664, 7603201), (723964, 7603201), (726012, 7603201), (730108, 7603201), (738176, 7603201), (754432, 7603201), (1246465, 786944), (1772542, 6554625), (2821118, 5506049), (4918270, 3408897), (1265066, 787029), (754433, 7634046), (623233, 7765374), (590421, 7765418), (721493, 7634346)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30933

theorem PEqualNP.Outside.L_lib_30933 : let N : List (List ℕ) := [[1, 2], [11, 12], [3, 4], [4, 5], [5, 6], [6, 14], [7, 15], [8, 16], [17, 18], [10, 19], [20, 21, 22], [2, 3, 12, 13], [2, 3, 13], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10, 18], [9, 10], [0, 10], [0, 1, 21], [0, 1], [0, 1, 21]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30933.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

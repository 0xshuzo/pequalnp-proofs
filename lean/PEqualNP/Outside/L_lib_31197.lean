import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31197

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 17], [0, 22], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [2, 18], [0, 19], [2, 20], [0, 21], [0, 2], [0, 23], [1, 24], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 16 ∧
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
  a.testBit 12 && b.testBit 16 && closed g a && closed g b &&
    (List.range 25).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(24, [0, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 6, 16, 17, 18, 19, 1, 2, 20, 21, 22, 6, 6, 0]), (1, [23, 0, 0, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 0, 38, 39, 40, 41, 42, 43, 44]), (17, [45, 46, 0, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 46, 0, 0, 3, 60, 61, 62, 63, 64]), (18, [0, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 66, 76, 77, 78, 65, 65, 0, 0, 4, 79, 80, 81, 82]), (19, [83, 84, 0, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 84, 84, 84, 0, 0, 5, 98, 99, 100]), (20, [0, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 102, 112, 113, 114, 101, 101, 101, 101, 0, 0, 115, 116, 117])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(29364228, 4132859), (29364252, 4128771), (29364244, 4128779), (29364324, 4128779), (29364292, 4128827), (29364612, 4128827), (29364484, 4129019), (29365764, 4129019), (29365252, 4129787), (29366276, 4129787), (29388804, 4132859), (29380612, 4132859), (405507, 29458436), (405507, 29425668), (29888516, 462843), (32509956, 462843), (31461380, 2035707), (29495300, 69627), (29495300, 69626), (29495300, 69618), (4125, 69602), (4125, 69570), (4125, 69506), (4125, 69378), (4125, 69122), (4125, 68610), (4125, 67586), (12290, 33490941), (4125, 122882), (4125, 114690), (4125, 98306), (4125, 65538)]
private def lf_1 : List (Nat × Nat) := [(29495300, 4001787), (29495300, 3739643), (29495300, 3215355), (29495300, 2166779), (4125, 29425666), (4125, 25231362), (4125, 16842754), (30150660, 200699), (4125, 196610), (30150660, 200698), (30150660, 200690), (4125, 200674), (4125, 200642), (4125, 200578), (4125, 200450), (4125, 200194), (4125, 199682), (4125, 198658), (143362, 33359869), (4125, 253954), (4125, 245762), (4125, 229378), (30150660, 3346427), (30150660, 2297851), (4125, 29556738), (4125, 25362434), (4125, 16973826), (4125, 458754), (29626372, 3870715), (29626396, 3866627), (29626388, 3866635), (4125, 462818)]
private def lf_2 : List (Nat × Nat) := [(4125, 462786), (4125, 462722), (4125, 462594), (4125, 462338), (4125, 461826), (4125, 460802), (4125, 516098), (4125, 507906), (4125, 491522), (31723524, 1773563), (4125, 29818882), (4125, 25624578), (4125, 17235970), (32772100, 724987), (4125, 983042), (32772100, 724986), (32772100, 724978), (4125, 987106), (4125, 987074), (4125, 987010), (4125, 986882), (4125, 986626), (4125, 986114), (4125, 985090), (667650, 32835581), (4125, 1040386), (4125, 1032194), (4125, 1015810), (4125, 30343170), (4125, 26148866), (4125, 17760258), (4125, 2031618)]
private def lf_3 : List (Nat × Nat) := [(30674948, 2822139), (30674972, 2818051), (30674964, 2818059), (4125, 2035682), (4125, 2035650), (4125, 2035586), (4125, 2035458), (4125, 2035202), (4125, 2034690), (4125, 2033666), (4125, 2088962), (4125, 2080770), (4125, 2064386), (4125, 31391746), (4125, 27197442), (4125, 18808834)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (v < 25 ∧ (g v).length < 3) && (List.range 25).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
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

end PEqualNP.Outside.L_lib_31197

theorem PEqualNP.Outside.L_lib_31197 : let N : List (List ℕ) := [[1, 3], [2, 17], [0, 22], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [2, 18], [0, 19], [2, 20], [0, 21], [0, 2], [0, 23], [1, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31197.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

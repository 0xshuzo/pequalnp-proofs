import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30322

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 15, 2, 0, 0, 0, 16, 3, 11, 17, 15, 15, 18]), (5, [0, 19, 20, 19, 20, 0, 0, 21, 22, 23, 19, 19, 20]), (11, [24, 25, 0, 0, 26, 27, 28, 29, 30, 31, 25, 0, 32]), (5, [0, 19, 33, 19, 33, 0, 0, 4, 34, 35, 19, 19, 33]), (11, [36, 25, 0, 0, 37, 38, 28, 5, 8, 31, 25, 0, 32]), (0, [0, 0, 39, 39, 39, 39, 39, 0, 40, 41, 6, 7, 39]), (1, [42, 0, 0, 43, 44, 45, 46, 47, 48, 49, 0, 50, 51]), (10, [52, 53, 0, 54, 55, 56, 57, 58, 59, 60, 0, 0, 61]), (0, [0, 0, 62, 63, 62, 62, 62, 0, 64, 65, 9, 10, 62]), (1, [42, 0, 0, 66, 44, 45, 46, 67, 48, 49, 0, 68, 51]), (10, [52, 53, 0, 69, 55, 56, 57, 70, 59, 60, 0, 0, 61]), (11, [71, 25, 0, 0, 72, 73, 28, 74, 12, 31, 25, 0, 32]), (6, [0, 0, 75, 76, 75, 77, 0, 78, 79, 80, 13, 14, 75]), (1, [81, 0, 0, 82, 83, 84, 85, 86, 87, 49, 0, 88, 89]), (10, [90, 53, 0, 91, 92, 93, 94, 95, 96, 60, 0, 0, 97])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(3082, 5109), (3146, 5045), (3594, 4597), (7242, 949), (3114, 5077), (3083, 4148), (3083, 5044), (3083, 4916), (3083, 4660), (3075, 12), (3074, 5117), (3123, 12), (3107, 12), (3138, 5053), (3202, 12), (3842, 12), (3586, 4605), (7234, 957), (3210, 4148), (3210, 4916), (3210, 4660), (3075, 5052), (3123, 908), (3107, 908), (3202, 4221), (3202, 4989), (3202, 4733), (3, 5052), (138, 7285), (51, 908), (35, 908), (66, 8125)]
private def lf_1 : List (Nat × Nat) := [(130, 7293), (770, 7293), (514, 7677), (2178, 5245), (4162, 4029), (1027, 5052), (1026, 7165), (1162, 6261), (1075, 908), (1059, 908), (1090, 7101), (1154, 6269), (1794, 6269), (1538, 6653), (5186, 3005), (3210, 4213), (3842, 4221), (3210, 4981), (3210, 4725), (138, 8053), (130, 8061), (2186, 5237), (1162, 7029), (1154, 7037), (3075, 780), (3123, 780), (3107, 780), (3202, 780), (3115, 4180), (3842, 4220), (3850, 4212), (3115, 5076)]
private def lf_2 : List (Nat × Nat) := [(3115, 4948), (3115, 4692), (3, 8060), (43, 8020), (51, 780), (35, 8028), (66, 5053), (130, 8060), (770, 7292), (2091, 5204), (4162, 957), (1027, 7036), (1067, 6996), (1075, 780), (1059, 7004), (1090, 5053), (1154, 7036), (1794, 6268), (5186, 957)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30322

theorem PEqualNP.Outside.L_lib_30322 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [5, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30322.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

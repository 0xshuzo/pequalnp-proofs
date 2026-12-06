import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30222

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 4 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [11, 1, 12, 2, 13, 0, 0, 14, 15, 16, 17, 10, 0, 18]), (6, [0, 0, 19, 20, 21, 20, 0, 22, 23, 24, 25, 20, 21, 26]), (1, [3, 0, 0, 0, 27, 6, 27, 28, 29, 30, 31, 7, 27, 8]), (11, [4, 32, 33, 34, 0, 0, 35, 36, 37, 38, 39, 0, 40, 5]), (13, [0, 41, 42, 43, 44, 44, 0, 45, 46, 47, 48, 43, 44, 0]), (5, [49, 50, 51, 52, 53, 0, 0, 54, 55, 56, 57, 52, 53, 0]), (11, [58, 32, 33, 34, 0, 0, 35, 36, 37, 38, 39, 0, 40, 59]), (3, [60, 61, 62, 0, 0, 63, 64, 65, 66, 67, 68, 0, 69, 70]), (11, [58, 32, 33, 34, 0, 0, 35, 36, 37, 38, 39, 0, 40, 9]), (5, [71, 50, 72, 73, 53, 0, 0, 54, 55, 56, 74, 73, 53, 0]), (3, [75, 76, 77, 0, 0, 78, 79, 80, 81, 82, 83, 0, 84, 85])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2154, 6037), (2154, 5140), (2154, 4112), (2154, 6036), (2154, 5908), (2154, 5652), (2154, 5136), (2154, 14229), (10411, 5204), (2152, 5142), (10411, 4176), (10539, 5844), (10411, 5972), (10411, 5716), (10411, 5200), (10344, 5142), (10413, 4178), (10541, 4818), (10413, 4946), (10413, 4690), (10413, 5202), (2058, 14325), (2060, 13299), (2056, 14327), (2122, 14261), (2186, 14197), (2314, 14069), (2570, 13813), (3080, 13299), (6152, 10231), (10282, 6101), (2187, 13364)]
private def lf_1 : List (Nat × Nat) := [(10280, 6103), (2187, 12336), (2315, 14004), (2187, 14132), (2187, 13876), (2187, 13360), (10314, 6069), (2090, 6101), (2092, 5075), (2088, 6103), (10379, 4144), (2218, 5973), (2346, 5845), (2602, 5589), (3112, 5075), (2189, 12402), (10381, 4210), (141, 14450), (10, 14325), (12, 15347), (8365, 6226), (74, 14261), (138, 14197), (266, 14069), (522, 13813), (1032, 15347), (4104, 12279), (8333, 6258), (2221, 12370), (2092, 13267), (2088, 14295), (3112, 13267)]
private def lf_2 : List (Nat × Nat) := [(139, 6160), (10, 16373), (12, 6160), (106, 6160), (74, 16309), (138, 16245), (266, 16117), (522, 15861), (1032, 6160), (4170, 10165), (8331, 6160)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30222

theorem PEqualNP.Outside.L_lib_30222 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30222.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

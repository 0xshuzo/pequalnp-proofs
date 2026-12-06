import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30602

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 13], [14, 15], [5, 6], [16, 17], [18, 19], [8, 20], [0, 21], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5, 15], [4, 5], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 13 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 9 && b.testBit 13 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 5, 0, 0, 6, 2, 7, 3, 8, 5, 9, 10, 0, 11, 12, 13, 14, 15, 16, 17, 4, 18]), (20, [0, 19, 20, 19, 21, 19, 21, 19, 0, 19, 22, 19, 23, 21, 19, 24, 19, 25, 26, 27, 0, 28]), (15, [29, 30, 31, 30, 0, 0, 32, 33, 34, 30, 35, 30, 36, 37, 38, 0, 39, 40, 41, 42, 43, 44]), (17, [45, 46, 47, 46, 48, 46, 0, 0, 49, 46, 50, 46, 51, 48, 46, 52, 53, 0, 54, 55, 56, 57]), (7, [58, 59, 60, 59, 61, 59, 61, 0, 0, 59, 62, 59, 63, 61, 59, 64, 59, 65, 66, 67, 0, 68])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4610, 4187645), (2366290, 1303725), (2366274, 1303741), (2104066, 2090237), (1131181, 2899282), (6658, 4187645), (1131181, 2898258), (2382674, 1287341), (2399058, 1270957), (2431810, 1238205), (2497346, 1172669), (2366210, 1828093), (2628354, 1565949), (2103810, 2090493), (1133226, 2893141), (6659, 2089212), (6659, 2089208), (6659, 2090236), (1137322, 2893141), (1165994, 2893141), (1264298, 2893141), (1395370, 2630997), (1657514, 2368853), (3230378, 795989), (2431970, 58381), (35338, 4138485), (334819, 57356), (2411338, 1254581), (2431842, 1107085), (2149130, 2041077), (334819, 58380), (55818, 4138485)]
private def lf_1 : List (Nat × Nat) := [(334819, 57352), (51722, 4138485), (2476874, 1189045), (2542410, 1123509), (2411274, 1778933), (2673418, 1516789), (2431970, 1106957), (2148874, 2041333), (2104194, 255037), (150058, 3941845), (7043, 254012), (7043, 254008), (2313002, 1844437), (7043, 255036), (219690, 3941845), (248362, 3941845), (215594, 3941845), (2575146, 1582293), (2837290, 1320149), (2104194, 1303613), (2312746, 1844693), (3152642, 1041661), (84650, 2893141), (1055235, 1040636), (1055235, 1040632), (1055235, 1041660), (88746, 2893141), (117418, 2893141), (215722, 2893141), (346794, 2630997), (608938, 2368853), (2181802, 795989)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30602

theorem PEqualNP.Outside.L_lib_30602 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [14, 15], [5, 6], [16, 17], [18, 19], [8, 20], [0, 21], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5, 15], [4, 5], [6, 7, 17], [6, 7], [7, 8, 19], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30602.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

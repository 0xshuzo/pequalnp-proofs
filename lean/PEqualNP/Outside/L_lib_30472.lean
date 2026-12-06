import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30472

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [4, 5], [5, 14], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 9 && b.testBit 11 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 13, 1, 13, 2, 0, 14, 15, 13, 13, 5, 6, 13, 13]), (1, [16, 0, 0, 0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]), (3, [28, 29, 30, 0, 0, 3, 31, 32, 33, 29, 34, 0, 4, 35, 36]), (14, [37, 38, 38, 38, 38, 0, 0, 39, 40, 38, 41, 42, 42, 38, 0]), (12, [43, 44, 44, 44, 0, 0, 45, 46, 47, 44, 48, 49, 0, 50, 51]), (3, [28, 29, 30, 0, 0, 52, 31, 32, 33, 29, 34, 0, 53, 35, 36]), (3, [28, 29, 30, 0, 0, 52, 31, 32, 33, 29, 34, 0, 7, 35, 36]), (1, [54, 0, 0, 0, 17, 55, 19, 56, 57, 22, 23, 58, 8, 26, 27]), (11, [59, 60, 61, 62, 0, 63, 64, 65, 66, 9, 67, 0, 0, 68, 69]), (14, [37, 38, 38, 38, 38, 0, 0, 39, 40, 38, 41, 70, 10, 38, 0]), (10, [71, 72, 72, 0, 0, 73, 74, 75, 76, 72, 0, 77, 77, 11, 12]), (4, [78, 79, 79, 79, 0, 0, 80, 81, 82, 79, 83, 84, 85, 0, 86]), (12, [87, 88, 89, 90, 0, 0, 91, 92, 93, 88, 94, 49, 0, 95, 96])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(26196, 6315), (26580, 6187), (26452, 6315), (515, 30840), (25170, 7597), (547, 30808), (578, 32189), (642, 30840), (770, 30840), (514, 32253), (26194, 6573), (25180, 6307), (4643, 26712), (25154, 7613), (16962, 15805), (527, 30832), (522, 32245), (526, 30832), (586, 32181), (654, 30832), (782, 30832), (1550, 30832), (25162, 7605), (16970, 15797), (25119, 6240), (25118, 6240), (25246, 6240), (25374, 6240), (26142, 6240), (559, 30736), (4623, 26736), (4622, 26736)]
private def lf_1 : List (Nat × Nat) := [(4682, 28085), (4750, 26736), (4878, 26736), (5646, 26736), (575, 6144), (29258, 3509), (21066, 11701), (559, 30800), (4655, 26704), (515, 30832), (547, 30800), (642, 30832), (770, 30832), (5037, 26706), (4722, 3469), (1973, 2058), (4659, 3084), (1591, 2056), (29266, 3501), (1973, 2122), (4659, 3468), (4659, 3340), (4659, 3080), (1973, 26698), (1973, 18506), (4655, 26640), (1543, 30832), (1542, 30832), (1575, 30800), (1606, 30736), (1670, 30832), (1798, 30832)]
private def lf_2 : List (Nat × Nat) := [(25178, 7589), (543, 6240), (542, 6240), (9767, 6224), (670, 6240), (798, 6240), (1566, 6240), (4655, 2064), (9767, 6160), (9767, 22608), (634, 23941), (4610, 28157), (571, 23620), (1591, 6152), (575, 6208), (571, 24004), (571, 23876), (575, 23616), (575, 30784), (575, 22592)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 5 (extend g_0 6 11) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 7 (extend g_s1 3 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 527) (b := 30832) sub' (by decide)
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact good_sound (a := 526) (b := 30832) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 559) (b := 30800) sub' (by decide)
  · exact good_sound (a := 586) (b := 32181) sub' (by decide)
  · exact good_sound (a := 654) (b := 30832) sub' (by decide)
  · exact good_sound (a := 782) (b := 30832) sub' (by decide)
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact good_sound (a := 1550) (b := 30832) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 7 _ sub' cert_3
  · exact good_sound (a := 25162) (b := 7605) sub' (by decide)
  · exact good_sound (a := 16970) (b := 15797) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26196) (b := 6315) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 26196) (b := 6315) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 26580) (b := 6187) sub' (by decide)
  · exact good_sound (a := 26452) (b := 6315) sub' (by decide)
  · exact good_sound (a := 26196) (b := 6315) sub' (by decide)
  · exact good_sound (a := 26196) (b := 6315) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 26196) (b := 6315) sub' (by decide)
  · exact good_sound (a := 26196) (b := 6315) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30472

theorem PEqualNP.Outside.L_lib_30472 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [4, 5], [5, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30472.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

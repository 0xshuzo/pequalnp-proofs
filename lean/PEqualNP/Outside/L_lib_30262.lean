import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30262

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 17, 4, 18, 6, 0, 0, 19, 20, 21, 7, 22, 23, 16, 0, 24]), (1, [2, 0, 0, 0, 25, 3, 26, 27, 28, 29, 30, 31, 32, 33, 26, 26]), (15, [0, 0, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 38, 0]), (12, [46, 47, 46, 47, 0, 0, 47, 48, 49, 50, 46, 47, 0, 51, 47, 47]), (1, [52, 0, 0, 0, 53, 5, 52, 52, 52, 52, 54, 55, 56, 57, 52, 52]), (12, [58, 58, 46, 58, 0, 0, 58, 58, 58, 58, 46, 58, 0, 59, 58, 58]), (12, [60, 60, 60, 60, 0, 0, 60, 60, 60, 60, 60, 60, 0, 61, 60, 60]), (2, [62, 63, 0, 0, 64, 8, 63, 62, 62, 62, 0, 65, 66, 67, 62, 63]), (12, [68, 68, 68, 68, 0, 0, 68, 68, 68, 68, 9, 68, 0, 69, 68, 68]), (1, [70, 0, 0, 0, 71, 46, 46, 72, 73, 74, 10, 75, 76, 77, 70, 46]), (9, [78, 0, 0, 79, 80, 11, 81, 78, 78, 0, 79, 79, 79, 82, 78, 81]), (10, [83, 84, 83, 0, 0, 85, 12, 83, 83, 83, 0, 86, 87, 15, 83, 88]), (13, [89, 13, 89, 89, 89, 0, 0, 89, 89, 89, 90, 89, 89, 0, 89, 14]), (15, [0, 0, 91, 92, 93, 94, 94, 95, 96, 97, 98, 99, 100, 101, 102, 0]), (6, [0, 103, 104, 105, 106, 107, 0, 108, 109, 110, 111, 112, 113, 114, 115, 0]), (4, [116, 117, 116, 118, 0, 0, 117, 116, 116, 116, 116, 119, 120, 0, 116, 117]), (4, [121, 121, 121, 121, 0, 0, 121, 121, 121, 121, 121, 121, 121, 0, 121, 121])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2090, 59349), (2088, 59351), (2218, 59221), (2346, 59093), (2602, 58837), (2080, 63455), (4128, 61407), (34858, 26581), (2477, 57426), (2477, 49218), (2349, 49858), (2733, 49474), (2477, 49730), (2477, 58450), (4525, 59474), (2477, 61522), (2477, 57410), (163, 64604), (163, 63576), (163, 57424), (32864, 17283), (163, 49216), (291, 65244), (163, 65372), (163, 65116), (163, 64600), (163, 63568), (163, 61520), (163, 57408), (32866, 24461), (1461, 55370), (1333, 56010)]
private def lf_1 : List (Nat × Nat) := [(1717, 55626), (1461, 55882), (1461, 63562), (2092, 50115), (2092, 58323), (2092, 59347), (4140, 60371), (2092, 62419), (2092, 58307), (1076, 56267), (1076, 64459), (48, 57295), (48, 65487), (34922, 17285), (1072, 50119), (3112, 58327), (5160, 60375), (3112, 62423), (1072, 58311), (1072, 56271), (1072, 64463), (1072, 50115), (32882, 24461), (32994, 24333), (33122, 24205), (33378, 23949), (34914, 22413), (3112, 62419), (41058, 24461), (32870, 17281), (32870, 24457), (3112, 58321)]
private def lf_2 : List (Nat × Nat) := [(1072, 50113), (1072, 58305), (34922, 18309), (1058, 64477), (1056, 64479), (3104, 62431), (34922, 22405), (33826, 31709), (33890, 31645), (34922, 26517), (32868, 32667), (34920, 26519), (32880, 24463), (32864, 32671), (33504, 32031), (33124, 32411), (33376, 32159), (33888, 31647), (34912, 30623), (36960, 28575), (41056, 24463), (1072, 49216), (1122, 64413), (100, 65435), (2152, 59287), (112, 24463), (96, 65439), (736, 64799), (356, 65179), (608, 64927), (1120, 64415), (2144, 63391)]
private def lf_3 : List (Nat × Nat) := [(4192, 61343), (8288, 24463), (1072, 16448), (34922, 18325), (9248, 56287), (42082, 23453), (36970, 20373), (34922, 22421), (8224, 57311)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_0 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_0 5 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 5 10

private def g_s2 : Graph := extend g_s1 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 9 (extend g_s2 12 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_3
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1072) (b := 64463) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)
  · exact good_sound (a := 1072) (b := 56271) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34922) (b := 17285) sub' (by decide)
  · exact good_sound (a := 1072) (b := 50119) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3112) (b := 58327) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1072) (b := 50119) sub' (by decide)
  · exact good_sound (a := 34922) (b := 17285) sub' (by decide)
  · exact good_sound (a := 34922) (b := 17285) sub' (by decide)
  · exact good_sound (a := 34922) (b := 17285) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5160) (b := 60375) sub' (by decide)
  · exact good_sound (a := 3112) (b := 62423) sub' (by decide)
  · exact good_sound (a := 1072) (b := 58311) sub' (by decide)
  · exact good_sound (a := 34922) (b := 17285) sub' (by decide)
  · exact good_sound (a := 1072) (b := 50119) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 16 (extend g_0 5 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 2090) (b := 59349) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 2088) (b := 59351) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2218) (b := 59221) sub' (by decide)
  · exact good_sound (a := 2346) (b := 59093) sub' (by decide)
  · exact good_sound (a := 2602) (b := 58837) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2080) (b := 63455) sub' (by decide)
  · exact good_sound (a := 4128) (b := 61407) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact good_sound (a := 34858) (b := 26581) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30262

theorem PEqualNP.Outside.L_lib_30262 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30262.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

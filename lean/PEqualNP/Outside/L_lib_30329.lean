import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30329

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 5], [5, 12], [6, 14], [0, 15], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [5, 13], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 6 ∧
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
  a.testBit 5 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 40, 2, 0, 0, 0, 40, 11, 13, 40, 18, 28, 41, 42, 39, 40]), (14, [0, 43, 44, 45, 46, 47, 0, 48, 49, 50, 51, 52, 53, 54, 0, 55]), (8, [56, 0, 0, 57, 58, 56, 3, 56, 0, 59, 60, 61, 62, 63, 56, 6]), (14, [0, 64, 65, 45, 46, 47, 0, 4, 5, 50, 66, 67, 53, 54, 0, 68]), (0, [0, 0, 69, 70, 71, 72, 73, 0, 74, 75, 76, 77, 78, 79, 72, 73]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 86, 87, 88, 89, 80, 84]), (6, [0, 90, 91, 92, 93, 7, 0, 94, 95, 96, 97, 98, 99, 100, 10, 0]), (14, [0, 64, 65, 45, 46, 47, 0, 8, 9, 50, 66, 67, 53, 54, 0, 55]), (0, [0, 0, 69, 70, 71, 72, 73, 0, 74, 75, 76, 77, 78, 79, 72, 73]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 86, 87, 88, 89, 80, 84]), (5, [101, 102, 103, 104, 105, 0, 0, 106, 107, 108, 109, 110, 111, 112, 0, 113]), (14, [0, 43, 44, 45, 46, 47, 0, 12, 49, 50, 51, 52, 53, 54, 0, 55]), (0, [0, 0, 114, 70, 115, 116, 73, 0, 117, 75, 118, 119, 120, 121, 116, 73]), (7, [122, 0, 123, 82, 124, 122, 14, 0, 0, 85, 125, 126, 127, 128, 122, 16]), (14, [0, 129, 130, 45, 46, 47, 0, 15, 84, 50, 131, 132, 53, 54, 0, 133]), (0, [0, 0, 134, 70, 135, 136, 73, 0, 137, 75, 138, 139, 140, 141, 136, 73]), (14, [0, 129, 130, 45, 46, 47, 0, 17, 84, 50, 131, 132, 53, 54, 0, 55]), (0, [0, 0, 134, 70, 135, 136, 73, 0, 137, 75, 138, 139, 140, 141, 136, 73]), (8, [56, 0, 0, 57, 58, 56, 19, 56, 0, 59, 22, 61, 62, 63, 56, 23]), (14, [0, 64, 65, 45, 46, 47, 0, 20, 21, 50, 66, 67, 53, 54, 0, 68]), (0, [0, 0, 69, 70, 71, 72, 73, 0, 74, 75, 142, 77, 78, 79, 72, 73]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 143, 87, 88, 89, 80, 84]), (2, [144, 145, 0, 0, 146, 144, 145, 144, 144, 145, 0, 147, 148, 149, 144, 145]), (6, [0, 90, 91, 150, 93, 24, 0, 94, 95, 96, 97, 98, 99, 100, 27, 0]), (14, [0, 64, 65, 45, 46, 47, 0, 25, 26, 50, 66, 67, 53, 54, 0, 55]), (0, [0, 0, 69, 70, 71, 72, 73, 0, 74, 75, 142, 77, 78, 79, 72, 73]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 143, 87, 88, 89, 80, 84]), (5, [101, 102, 103, 104, 105, 0, 0, 106, 107, 108, 109, 110, 111, 112, 0, 113]), (8, [56, 0, 0, 57, 58, 56, 29, 56, 0, 59, 32, 33, 62, 63, 56, 34]), (14, [0, 64, 65, 45, 46, 47, 0, 30, 31, 50, 66, 67, 53, 54, 0, 68]), (0, [0, 0, 69, 70, 71, 72, 73, 0, 74, 75, 142, 151, 78, 79, 72, 73]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 143, 152, 88, 89, 80, 84])]
private def br_1 : List (Nat × List Nat) := [(2, [153, 145, 0, 0, 154, 153, 145, 153, 153, 145, 0, 155, 156, 157, 153, 145]), (10, [158, 159, 158, 0, 160, 158, 159, 158, 158, 159, 0, 0, 161, 162, 158, 159]), (6, [0, 90, 91, 163, 93, 35, 0, 94, 95, 96, 97, 98, 99, 100, 38, 0]), (14, [0, 64, 65, 45, 46, 47, 0, 36, 37, 50, 66, 67, 53, 54, 0, 55]), (0, [0, 0, 69, 70, 71, 72, 73, 0, 74, 75, 142, 151, 78, 79, 72, 73]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 143, 152, 88, 89, 80, 84]), (5, [101, 102, 103, 104, 105, 0, 0, 106, 107, 108, 109, 110, 111, 112, 0, 113]), (5, [164, 165, 166, 167, 105, 0, 0, 168, 169, 170, 171, 172, 111, 112, 0, 173])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(19893, 33354), (19893, 45642), (19893, 41546), (16938, 48597), (19508, 33739), (16424, 49111), (16432, 36815), (16416, 49119), (19892, 33355), (19764, 33483), (16936, 48599), (19504, 33743), (18480, 34767), (20512, 36815), (24608, 36815), (49706, 15829), (16801, 48734), (16809, 48726), (16817, 36430), (17321, 48214), (19889, 33358), (18865, 34382), (20897, 36430), (24993, 36430), (16430, 33217), (16428, 33217), (17448, 33217), (18472, 33217), (49198, 449), (17066, 48213), (16425, 48726), (16433, 36430)]
private def lf_1 : List (Nat × Nat) := [(16417, 48734), (16558, 32833), (16558, 33089), (16937, 48214), (19505, 33358), (18481, 34382), (20513, 36430), (24609, 36430), (16545, 48734), (17194, 48341), (16553, 48726), (16561, 36430), (16686, 32961), (17065, 48214), (19633, 33358), (18609, 34382), (20641, 36430), (24737, 36430), (49569, 15966), (16939, 15444), (49569, 15452), (16431, 12368), (16939, 15828), (16939, 15700), (49569, 15964), (16431, 15440), (16431, 14416), (16431, 12352), (16431, 8256), (47, 16448), (46, 49601), (44, 49601)]
private def lf_2 : List (Nat × Nat) := [(40, 65495), (48, 53199), (174, 16448), (302, 16448), (552, 64983), (1064, 49601), (2088, 49601), (4128, 53199), (8224, 53199), (32815, 16448), (19509, 33738), (16433, 36814), (16417, 49118), (19765, 33482), (19505, 33742), (18481, 34766), (20513, 36814), (24609, 36814), (16545, 48990), (19637, 33610), (16561, 36686), (19633, 33614), (18609, 34638), (20641, 36686), (24737, 36686), (16430, 32961), (16428, 32961), (17448, 32961), (18472, 32961), (49198, 193), (19509, 33610), (16433, 36686)]
private def lf_3 : List (Nat × Nat) := [(16417, 48990), (17066, 48469), (19505, 33614), (18481, 34638), (20513, 36686), (24609, 36686), (16558, 48209), (16686, 48337), (16805, 48730), (17833, 33350), (16821, 36426), (18869, 34378), (20901, 36426), (24997, 36426), (49569, 15448), (16558, 47185), (16686, 47313), (16805, 47706), (16821, 35402), (17833, 47702), (20901, 35402), (24997, 35402), (17829, 47706), (18857, 34374), (17845, 35402), (21925, 35402), (26021, 35402), (49569, 14424), (3509, 49738), (554, 48597), (3124, 50123), (40, 49111)]
private def lf_4 : List (Nat × Nat) := [(3508, 49739), (3380, 49867), (552, 48599), (3120, 50127), (2096, 51151), (33322, 15829)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 40 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 40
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
private theorem cert_0 : check 2 1 (extend g_0 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 2 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 11 (extend g_0 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 13 (extend g_0 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 18 (extend g_0 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 28 (extend g_0 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 39 (extend g_0 3 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 19893) (b := 33354) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19893) (b := 33354) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_2
  · exact sound deg 4 13 _ sub' cert_3
  · exact good_sound (a := 19893) (b := 33354) sub' (by decide)
  · exact sound deg 5 18 _ sub' cert_4
  · exact sound deg 5 28 _ sub' cert_5
  · exact good_sound (a := 19893) (b := 45642) sub' (by decide)
  · exact good_sound (a := 19893) (b := 41546) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_6
  · exact good_sound (a := 19893) (b := 33354) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30329

theorem PEqualNP.Outside.L_lib_30329 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 12], [6, 14], [0, 15], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [5, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30329.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

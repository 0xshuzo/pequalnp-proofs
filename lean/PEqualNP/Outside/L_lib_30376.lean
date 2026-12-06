import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30376

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 5 ∧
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
  a.testBit 4 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [31, 1, 0, 32, 0, 0, 12, 17, 33, 34, 35, 36, 22, 23, 37, 38]), (11, [0, 39, 0, 2, 7, 39, 39, 39, 39, 39, 39, 0, 40, 41, 42, 43]), (15, [0, 0, 44, 45, 46, 44, 44, 44, 3, 4, 47, 48, 44, 44, 44, 0]), (1, [49, 0, 0, 50, 51, 52, 52, 53, 0, 54, 55, 56, 57, 58, 59, 60]), (8, [61, 62, 0, 63, 62, 64, 64, 65, 0, 0, 5, 66, 67, 68, 69, 70]), (9, [0, 71, 72, 73, 74, 72, 72, 72, 71, 0, 0, 6, 72, 72, 72, 72]), (10, [75, 76, 0, 77, 76, 78, 78, 79, 76, 78, 0, 0, 80, 81, 82, 83]), (15, [0, 0, 44, 45, 46, 44, 44, 44, 8, 9, 47, 48, 44, 44, 44, 0]), (1, [49, 0, 0, 50, 51, 52, 52, 53, 0, 54, 84, 85, 57, 58, 59, 60]), (8, [61, 62, 0, 63, 62, 64, 64, 65, 0, 0, 10, 86, 67, 68, 69, 70]), (9, [0, 71, 87, 73, 74, 87, 87, 87, 71, 0, 0, 11, 87, 87, 87, 87]), (10, [75, 76, 0, 77, 76, 78, 78, 79, 76, 78, 0, 0, 80, 81, 82, 83]), (7, [88, 0, 0, 89, 90, 91, 91, 0, 92, 93, 94, 95, 13, 14, 96, 97]), (2, [0, 98, 0, 99, 100, 98, 101, 102, 98, 98, 103, 104, 0, 105, 106, 107]), (12, [0, 108, 109, 110, 109, 108, 111, 112, 108, 108, 113, 114, 0, 0, 15, 115]), (13, [116, 0, 117, 118, 117, 119, 119, 119, 120, 121, 122, 123, 124, 0, 0, 16]), (14, [0, 125, 126, 127, 126, 128, 128, 128, 125, 125, 129, 130, 131, 128, 0, 0]), (7, [132, 0, 0, 133, 134, 91, 91, 0, 135, 136, 137, 138, 18, 19, 139, 140]), (2, [0, 141, 0, 99, 100, 142, 101, 102, 141, 141, 103, 104, 0, 143, 144, 145]), (12, [0, 146, 109, 110, 109, 147, 111, 112, 146, 146, 113, 114, 0, 0, 20, 148]), (13, [149, 0, 117, 118, 117, 119, 119, 119, 150, 151, 122, 123, 124, 0, 0, 21]), (14, [0, 152, 126, 127, 126, 128, 128, 128, 152, 152, 129, 130, 131, 128, 0, 0]), (2, [0, 153, 0, 154, 155, 153, 101, 102, 153, 153, 156, 157, 0, 158, 159, 160]), (12, [0, 161, 162, 163, 162, 164, 111, 112, 161, 161, 165, 166, 0, 0, 24, 167]), (2, [0, 168, 0, 154, 155, 169, 101, 102, 168, 168, 156, 157, 0, 25, 28, 170]), (11, [0, 39, 0, 26, 27, 39, 39, 39, 39, 39, 39, 0, 40, 41, 42, 43]), (15, [0, 0, 46, 45, 46, 171, 172, 173, 174, 175, 176, 177, 46, 46, 46, 0]), (15, [0, 0, 46, 45, 46, 171, 172, 173, 178, 179, 176, 177, 46, 46, 46, 0]), (11, [0, 39, 0, 29, 30, 39, 39, 39, 39, 39, 39, 0, 40, 41, 42, 43]), (15, [0, 0, 46, 45, 46, 171, 172, 173, 174, 175, 176, 177, 46, 46, 46, 0]), (15, [0, 0, 46, 45, 46, 171, 172, 173, 178, 179, 176, 177, 46, 46, 46, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(25, 65510), (24, 65511), (793, 61670), (537, 61926), (3097, 61926), (2073, 63462), (16409, 16358), (32793, 16358), (29, 4066), (29, 65506), (29, 61410), (29, 53218), (29, 36834), (787, 61668), (61468, 4067), (61460, 4075), (787, 64740), (787, 63716), (19, 65508), (26, 65508), (18, 65508), (29, 226), (146, 65380), (531, 61924), (3091, 61924), (2067, 63460), (29, 61666), (29, 57570), (29, 49378), (29, 32994), (275, 65252), (274, 65252)]
private def lf_1 : List (Nat × Nat) := [(282, 65252), (29, 482), (402, 65124), (2323, 63204), (29, 61922), (29, 57826), (29, 49634), (29, 33250), (29, 994), (3347, 62180), (61980, 3555), (61972, 3563), (1299, 64228), (1298, 64228), (1306, 64228), (29, 2018), (1426, 64100), (29, 63458), (29, 59362), (29, 51170), (29, 34786), (3090, 61924), (2066, 63460), (2322, 63204), (3346, 62180), (217, 65318), (216, 65319), (208, 65327), (23, 224), (985, 61478), (729, 61734), (3289, 61734)]
private def lf_2 : List (Nat × Nat) := [(2265, 63270), (16601, 16166), (32985, 16166), (4313, 3878), (28, 65507), (20, 65515), (84, 3883), (148, 3883), (1044, 62443), (2068, 62443), (4313, 61222), (4313, 53030), (4313, 36646), (24793, 7974), (4116, 61419), (4124, 61411), (4180, 3883), (4244, 3883), (5140, 58347), (6164, 58347), (24793, 40742), (8409, 57126), (12308, 4075), (12316, 4067), (23, 8416), (9177, 53286), (8921, 53542), (13332, 1003), (14356, 1003), (23, 12512), (41177, 24358), (20500, 45035)]
private def lf_3 : List (Nat × Nat) := [(28700, 4067), (23, 24800), (29716, 1003), (30740, 1003), (23, 28896), (153, 65382), (152, 65383), (144, 65391), (921, 61542), (665, 61798), (3225, 61798), (2201, 63334), (16537, 16230), (32921, 16230), (4249, 3942), (915, 100), (4249, 61286), (4249, 53094), (4249, 36710), (24729, 8038), (915, 4196), (24729, 40806), (8345, 57190), (9113, 53350), (8857, 53606), (41113, 24422), (4121, 4070), (28, 4067), (20, 4075), (1044, 1003), (2068, 1003), (4121, 61414)]
private def lf_4 : List (Nat × Nat) := [(4121, 53222), (4121, 36838), (24601, 8166), (4116, 4075), (4124, 4067), (8979, 4324), (5140, 1003), (6164, 1003), (24601, 40934), (24601, 4070), (8979, 228), (24601, 36838), (8979, 53476), (61524, 3883), (61588, 3883), (61208, 4327), (60952, 4583), (62484, 1003), (63508, 1003), (61200, 4335), (60944, 4591)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 31 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 31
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
private theorem cert_0 : check 6 1 (extend g_0 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 12 (extend g_0 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 17 (extend g_0 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 22 (extend g_0 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 23 (extend g_0 4 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 25) (b := 65510) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 24) (b := 65511) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 12 _ sub' cert_1
  · exact sound deg 5 17 _ sub' cert_2
  · exact good_sound (a := 793) (b := 61670) sub' (by decide)
  · exact good_sound (a := 537) (b := 61926) sub' (by decide)
  · exact good_sound (a := 3097) (b := 61926) sub' (by decide)
  · exact good_sound (a := 2073) (b := 63462) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_3
  · exact sound deg 5 23 _ sub' cert_4
  · exact good_sound (a := 16409) (b := 16358) sub' (by decide)
  · exact good_sound (a := 32793) (b := 16358) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30376

theorem PEqualNP.Outside.L_lib_30376 : let N : List (List ℕ) := [[1, 3], [2, 8], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30376.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

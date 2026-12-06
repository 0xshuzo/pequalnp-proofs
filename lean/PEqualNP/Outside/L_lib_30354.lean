import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30354

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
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
  a.testBit 4 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [45, 0, 0, 45, 1, 45, 6, 45, 0, 45, 45, 11, 45, 36, 45]), (12, [2, 46, 47, 48, 0, 0, 49, 3, 4, 48, 48, 47, 0, 50, 5]), (14, [0, 51, 52, 53, 54, 54, 0, 55, 56, 53, 53, 57, 53, 58, 0]), (0, [0, 0, 59, 60, 61, 61, 61, 0, 62, 60, 60, 63, 60, 64, 65]), (7, [66, 0, 67, 68, 66, 66, 66, 0, 0, 68, 68, 69, 68, 70, 71]), (5, [72, 73, 74, 75, 76, 0, 0, 77, 78, 75, 75, 79, 75, 80, 0]), (12, [7, 46, 47, 48, 0, 0, 81, 8, 9, 48, 48, 47, 0, 82, 10]), (14, [0, 83, 84, 53, 85, 85, 0, 86, 87, 53, 53, 88, 53, 89, 0]), (0, [0, 0, 59, 60, 61, 61, 61, 0, 62, 60, 60, 63, 60, 64, 65]), (6, [0, 0, 90, 91, 92, 92, 0, 93, 91, 91, 91, 94, 91, 95, 96]), (5, [97, 98, 74, 75, 76, 0, 0, 99, 100, 75, 75, 79, 75, 80, 0]), (7, [68, 0, 12, 68, 18, 68, 22, 0, 0, 68, 68, 26, 68, 32, 68]), (12, [13, 101, 102, 48, 0, 0, 103, 14, 67, 48, 48, 15, 0, 104, 17]), (14, [0, 105, 52, 53, 54, 54, 0, 106, 107, 53, 53, 57, 53, 58, 0]), (0, [0, 0, 59, 60, 61, 61, 61, 0, 108, 60, 60, 63, 60, 64, 65]), (2, [109, 109, 0, 0, 109, 109, 109, 110, 111, 112, 112, 0, 16, 113, 114]), (3, [115, 116, 117, 0, 0, 118, 119, 120, 121, 122, 122, 123, 0, 124, 125]), (5, [126, 127, 74, 75, 76, 0, 0, 128, 129, 75, 75, 79, 75, 80, 0]), (12, [19, 130, 131, 131, 0, 0, 132, 20, 66, 131, 131, 131, 0, 133, 21]), (14, [0, 134, 52, 135, 54, 54, 0, 136, 107, 135, 135, 57, 135, 58, 0]), (0, [0, 0, 59, 60, 61, 61, 61, 0, 108, 60, 60, 63, 60, 64, 65]), (5, [137, 138, 74, 139, 76, 0, 0, 140, 129, 139, 139, 79, 139, 80, 0]), (12, [23, 130, 131, 131, 0, 0, 141, 24, 66, 131, 131, 131, 0, 142, 25]), (14, [0, 143, 84, 135, 85, 85, 0, 144, 145, 135, 135, 88, 135, 89, 0]), (0, [0, 0, 59, 60, 61, 61, 61, 0, 108, 60, 60, 63, 60, 64, 65]), (5, [146, 147, 74, 139, 76, 0, 0, 148, 129, 139, 139, 79, 139, 80, 0]), (12, [27, 149, 150, 48, 0, 0, 151, 28, 69, 48, 48, 29, 0, 152, 31]), (14, [0, 153, 52, 53, 54, 54, 0, 154, 107, 53, 53, 57, 53, 58, 0]), (0, [0, 0, 59, 60, 61, 61, 61, 0, 108, 60, 60, 63, 60, 64, 65]), (2, [109, 109, 0, 0, 109, 109, 109, 110, 111, 155, 155, 0, 30, 113, 114]), (3, [115, 156, 157, 0, 0, 118, 158, 120, 121, 122, 122, 123, 0, 159, 125]), (5, [160, 161, 74, 75, 76, 0, 0, 162, 129, 75, 75, 79, 75, 80, 0])]
private def br_1 : List (Nat × List Nat) := [(12, [33, 163, 164, 48, 0, 0, 165, 34, 70, 48, 48, 164, 0, 142, 35]), (14, [0, 166, 167, 135, 168, 168, 0, 169, 170, 135, 135, 171, 135, 58, 0]), (0, [0, 0, 59, 60, 61, 61, 61, 0, 108, 60, 60, 63, 60, 64, 65]), (5, [172, 173, 174, 139, 175, 0, 0, 176, 177, 139, 139, 178, 139, 80, 0]), (4, [179, 180, 181, 37, 0, 0, 182, 183, 184, 38, 43, 185, 44, 0, 186]), (11, [187, 188, 189, 0, 0, 187, 187, 187, 187, 189, 189, 0, 190, 187, 187]), (12, [39, 191, 192, 48, 0, 0, 193, 40, 41, 48, 48, 192, 0, 82, 42]), (14, [0, 194, 167, 53, 168, 168, 0, 195, 196, 53, 53, 171, 53, 58, 0]), (0, [0, 0, 59, 60, 61, 61, 61, 0, 197, 60, 60, 63, 60, 64, 65]), (6, [0, 0, 90, 198, 92, 92, 0, 199, 198, 198, 198, 94, 198, 95, 96]), (5, [200, 201, 174, 75, 175, 0, 0, 202, 203, 75, 75, 178, 75, 80, 0]), (11, [204, 205, 206, 0, 0, 204, 207, 204, 204, 206, 206, 0, 208, 204, 204]), (3, [209, 210, 211, 0, 0, 209, 209, 209, 209, 211, 211, 211, 0, 209, 209])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(10326, 22441), (497, 7694), (497, 7692), (2167, 5640), (16817, 7758), (16817, 15950), (8657, 24110), (18484, 6027), (10327, 22056), (16432, 8079), (16816, 7695), (16688, 7823), (18480, 6031), (24624, 8079), (2165, 6026), (10326, 22057), (113, 8078), (369, 7822), (2161, 6030), (8305, 8078), (16497, 8078), (241, 7950), (2293, 5898), (10326, 22185), (2289, 5902), (8433, 7950), (16625, 7950), (433, 24142), (8657, 7726), (2100, 22475), (10327, 5672), (48, 24527)]
private def lf_1 : List (Nat × Nat) := [(432, 24143), (304, 24271), (2096, 22479), (8240, 24527), (18869, 5706), (18869, 13898), (18486, 6089), (18484, 6091), (16432, 8143), (18868, 5643), (18740, 5771), (18480, 6095), (24624, 8143), (2164, 5898), (18487, 5960), (112, 7950), (18487, 6088), (2160, 5902), (8304, 7950), (16496, 7950), (2485, 22090), (2102, 22473), (2484, 22091), (2356, 22219), (2293, 5642), (2545, 5644), (18613, 5706), (18613, 13898), (10453, 22058), (18612, 5643), (18736, 5775), (2417, 5774)]
private def lf_2 : List (Nat × Nat) := [(119, 7688), (247, 7688), (375, 7688), (2545, 1540), (8311, 7688), (16503, 7688), (4214, 3977), (2293, 1546), (2545, 1548), (12374, 20393), (18613, 1610), (4215, 3976), (4215, 3848), (2167, 1544), (4215, 3592), (18613, 9802), (4214, 20361), (2229, 22090), (10453, 5674), (2228, 22091), (2352, 22223), (241, 7694), (241, 7692), (16561, 7758), (16561, 15950), (8401, 24110), (8401, 24108), (16560, 7695), (177, 24142), (8401, 7726), (8401, 7724), (176, 24143)]
private def lf_3 : List (Nat × Nat) := [(18865, 5710), (18865, 13902), (18486, 5833), (18864, 5647), (18736, 5839), (2481, 22094), (2102, 22217), (2480, 22095), (2289, 5646), (2289, 5644), (18609, 5710), (18609, 13902), (10449, 22062), (18608, 5647), (2289, 1540), (2289, 1550), (2289, 1548), (18609, 1614), (18609, 9806), (2225, 22094), (10449, 5678), (2224, 22095), (8433, 7694), (8433, 7692), (24753, 7758), (18486, 14025), (18484, 14283), (16432, 16335), (24752, 7695), (18736, 14031), (18480, 14287), (8369, 24142)]
private def lf_4 : List (Nat × Nat) := [(2102, 30409), (2100, 30667), (48, 32719), (8368, 24143), (2352, 30415), (2096, 30671), (2453, 22122), (2070, 30697), (2068, 30699), (2134, 30633), (2452, 22123), (2324, 22251), (2064, 30703), (18837, 5738), (24, 28647), (24, 3590), (24, 3588), (24, 32743), (8689, 7694), (8689, 7692), (25009, 7758), (18486, 14281), (25008, 7695), (24880, 7823), (8561, 7822), (18487, 14152), (18487, 14280), (8625, 24142), (2102, 30665), (8624, 24143), (8496, 24271), (1048, 27623)]
private def lf_5 : List (Nat × Nat) := [(8689, 3590), (8689, 3588), (25009, 3654), (1048, 31719), (4112, 28655), (4112, 3598), (4112, 3596)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 45 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 45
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
private theorem cert_0 : check 3 1 (extend g_0 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 6 (extend g_0 8 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 12 (extend g_s1 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 18 (extend g_s1 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 22 (extend g_s1 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 26 (extend g_s1 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 32 (extend g_s1 7 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10326) (b := 22185) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 12 _ sub' cert_2
  · exact good_sound (a := 10326) (b := 22185) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_3
  · exact good_sound (a := 10326) (b := 22185) sub' (by decide)
  · exact sound deg 3 22 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10326) (b := 22185) sub' (by decide)
  · exact good_sound (a := 10326) (b := 22185) sub' (by decide)
  · exact sound deg 4 26 _ sub' cert_5
  · exact good_sound (a := 10326) (b := 22185) sub' (by decide)
  · exact sound deg 3 32 _ sub' cert_6
  · exact good_sound (a := 10326) (b := 22185) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 36 (extend g_0 8 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_1
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)
  · exact sound deg 4 36 _ sub' cert_7
  · exact good_sound (a := 10326) (b := 22441) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30354

theorem PEqualNP.Outside.L_lib_30354 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30354.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

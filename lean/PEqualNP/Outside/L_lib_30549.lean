import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30549

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 9], [2, 11], [4, 12], [1, 10], [5, 13], [6, 14], [7, 15], [8, 16], [0, 9], [3, 10], [1, 11], [2, 12], [4, 13], [5, 14], [6, 15], [7, 16], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 17).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 17) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 17) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 17 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 3 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 1, 8, 0, 14, 19, 23, 26, 28, 0, 29, 30, 31, 32, 33, 34, 35]), (10, [2, 0, 36, 37, 38, 39, 40, 41, 42, 43, 0, 0, 3, 4, 5, 6, 7]), (16, [0, 44, 44, 45, 44, 44, 44, 44, 0, 46, 45, 45, 45, 45, 45, 45, 0]), (11, [47, 47, 0, 48, 49, 50, 51, 52, 53, 54, 48, 0, 0, 55, 56, 57, 58]), (12, [59, 59, 59, 60, 0, 61, 62, 63, 64, 65, 60, 60, 0, 0, 66, 67, 68]), (13, [69, 69, 69, 70, 69, 0, 71, 72, 73, 74, 70, 70, 70, 0, 0, 75, 76]), (14, [77, 77, 77, 78, 77, 77, 0, 79, 80, 81, 78, 78, 78, 78, 0, 0, 82]), (15, [83, 83, 83, 84, 83, 83, 83, 0, 85, 86, 84, 84, 84, 84, 84, 0, 0]), (11, [9, 87, 0, 87, 88, 89, 90, 91, 92, 93, 87, 0, 0, 10, 11, 12, 13]), (16, [0, 94, 95, 94, 95, 95, 95, 95, 0, 96, 94, 94, 94, 94, 94, 94, 0]), (12, [97, 98, 97, 98, 0, 99, 100, 101, 102, 103, 98, 98, 0, 0, 104, 105, 106]), (13, [107, 108, 107, 108, 107, 0, 109, 110, 111, 112, 108, 108, 108, 0, 0, 113, 114]), (14, [115, 116, 115, 116, 115, 115, 0, 117, 118, 119, 116, 116, 116, 116, 0, 0, 120]), (15, [121, 122, 121, 122, 121, 121, 121, 0, 123, 124, 122, 122, 122, 122, 122, 0, 0]), (12, [15, 125, 125, 125, 0, 126, 127, 128, 129, 130, 125, 125, 0, 0, 16, 17, 18]), (16, [0, 131, 131, 131, 132, 132, 132, 132, 0, 133, 131, 131, 131, 131, 131, 131, 0]), (13, [134, 135, 135, 135, 134, 0, 136, 137, 138, 139, 135, 135, 135, 0, 0, 140, 141]), (14, [142, 143, 143, 143, 142, 142, 0, 144, 145, 146, 143, 143, 143, 143, 0, 0, 147]), (15, [148, 149, 149, 149, 148, 148, 148, 0, 150, 151, 149, 149, 149, 149, 149, 0, 0]), (13, [20, 152, 152, 152, 152, 0, 153, 154, 155, 156, 152, 152, 152, 0, 0, 21, 22]), (16, [0, 157, 157, 157, 157, 158, 158, 158, 0, 159, 157, 157, 157, 157, 157, 157, 0]), (14, [160, 161, 161, 161, 161, 160, 0, 162, 163, 164, 161, 161, 161, 161, 0, 0, 165]), (15, [166, 167, 167, 167, 167, 166, 166, 0, 168, 169, 167, 167, 167, 167, 167, 0, 0]), (14, [24, 170, 170, 170, 170, 170, 0, 171, 172, 173, 170, 170, 170, 170, 0, 0, 25]), (16, [0, 174, 174, 174, 174, 174, 175, 175, 0, 176, 174, 174, 174, 174, 174, 174, 0]), (15, [177, 178, 178, 178, 178, 178, 177, 0, 179, 180, 178, 178, 178, 178, 178, 0, 0]), (15, [27, 181, 181, 181, 181, 181, 181, 0, 182, 183, 181, 181, 181, 181, 181, 0, 0]), (16, [0, 184, 184, 184, 184, 184, 184, 185, 0, 186, 184, 184, 184, 184, 184, 184, 0]), (16, [0, 187, 187, 187, 187, 187, 187, 187, 0, 188, 187, 187, 187, 187, 187, 187, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(130049, 1022), (129025, 2046), (126977, 4094), (122881, 8190), (114689, 16382), (98305, 32766), (65537, 65534), (129027, 2044), (503, 1032), (126983, 2040), (122903, 2024), (114743, 1992), (98423, 1928), (65783, 1800), (503, 1544), (1537, 129278), (503, 130056), (503, 130568), (2051, 129016), (503, 3080), (126983, 4088), (122903, 4072), (114743, 4040), (98423, 3976), (65783, 3848), (503, 3592), (124931, 6136), (116739, 14328), (100355, 30712), (67587, 63480), (4103, 124904), (503, 7176)]
private def lf_1 : List (Nat × Nat) := [(122903, 8168), (114743, 8136), (98423, 8072), (65783, 7944), (503, 7688), (118791, 10216), (102407, 26600), (69639, 59368), (8215, 116680), (503, 15368), (114743, 16328), (98423, 16264), (65783, 16136), (503, 15880), (106519, 18376), (73751, 51144), (16439, 100232), (503, 31752), (98423, 32648), (65783, 32520), (503, 32264), (81975, 34696), (32887, 67336), (503, 64520), (65783, 65288), (503, 65032), (501, 3082), (126981, 4090), (122901, 4074), (114741, 4042), (98421, 3978), (65781, 3850)]
private def lf_2 : List (Nat × Nat) := [(501, 3594), (501, 130058), (3585, 127230), (501, 130570), (4101, 126954), (501, 7178), (122901, 8170), (114741, 8138), (98421, 8074), (65781, 7946), (501, 7690), (118789, 12266), (102405, 28650), (69637, 61418), (8213, 118730), (501, 15370), (114741, 16330), (98421, 16266), (65781, 16138), (501, 15882), (106517, 20426), (73749, 53194), (16437, 102282), (501, 31754), (98421, 32650), (65781, 32522), (501, 32266), (81973, 36746), (32885, 69386), (501, 64522), (65781, 65290), (501, 65034)]
private def lf_3 : List (Nat × Nat) := [(497, 7182), (122897, 8174), (114737, 8142), (98417, 8078), (65777, 7950), (497, 7694), (497, 130062), (7681, 123134), (497, 130574), (8209, 122830), (497, 15374), (114737, 16334), (98417, 16270), (65777, 16142), (497, 15886), (106513, 24526), (73745, 57294), (16433, 106382), (497, 31758), (98417, 32654), (65777, 32526), (497, 32270), (81969, 40846), (32881, 73486), (497, 64526), (65777, 65294), (497, 65038), (481, 15390), (114721, 16350), (98401, 16286), (65761, 16158), (481, 15902)]
private def lf_4 : List (Nat × Nat) := [(481, 130078), (15873, 114942), (481, 130590), (16417, 114590), (481, 31774), (98401, 32670), (65761, 32542), (481, 32286), (81953, 49054), (32865, 81694), (481, 64542), (65761, 65310), (481, 65054), (449, 31806), (98369, 32702), (65729, 32574), (449, 32318), (449, 130110), (32257, 98558), (449, 130622), (32833, 98110), (449, 64574), (65729, 65342), (449, 65086), (385, 64638), (65665, 65406), (385, 65150), (385, 130174), (65025, 65790), (385, 130686), (257, 130302), (257, 130814)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 29 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 29
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 17) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 17, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 17, w ≠ v → w ∉ g v →
      (∀ u < 17, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (17, []) = entry at hc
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
private theorem cert_0 : check 3 1 (extend g_0 0 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 8 (extend g_0 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 14 (extend g_0 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 19 (extend g_0 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 23 (extend g_0 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 26 (extend g_0 0 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 28 (extend g_0 0 8) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 17, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 3 1 _ sub' cert_0
  · exact sound deg 3 8 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact sound deg 3 14 _ sub' cert_2
  · exact sound deg 3 19 _ sub' cert_3
  · exact sound deg 3 23 _ sub' cert_4
  · exact sound deg 3 26 _ sub' cert_5
  · exact sound deg 2 28 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact good_sound (a := 130049) (b := 1022) sub' (by decide)
  · exact good_sound (a := 129025) (b := 2046) sub' (by decide)
  · exact good_sound (a := 126977) (b := 4094) sub' (by decide)
  · exact good_sound (a := 122881) (b := 8190) sub' (by decide)
  · exact good_sound (a := 114689) (b := 16382) sub' (by decide)
  · exact good_sound (a := 98305) (b := 32766) sub' (by decide)
  · exact good_sound (a := 65537) (b := 65534) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30549

theorem PEqualNP.Outside.L_lib_30549 : let N : List (List ℕ) := [[3, 9], [2, 11], [4, 12], [1, 10], [5, 13], [6, 14], [7, 15], [8, 16], [0, 9], [3, 10], [1, 11], [2, 12], [4, 13], [5, 14], [6, 15], [7, 16], [0, 8]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30549.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

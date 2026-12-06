import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30412

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 12], [5, 13], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [5, 14], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 10 ∧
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
  a.testBit 6 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [33, 0, 0, 33, 1, 33, 14, 33, 33, 0, 33, 33, 33, 17, 26, 30]), (5, [0, 34, 35, 36, 2, 0, 0, 6, 7, 37, 36, 36, 36, 8, 11, 38]), (2, [39, 39, 0, 0, 0, 3, 39, 40, 41, 42, 43, 43, 5, 44, 45, 46]), (1, [47, 0, 0, 48, 49, 4, 47, 50, 51, 52, 0, 53, 54, 55, 56, 57]), (14, [58, 59, 60, 60, 60, 0, 0, 61, 62, 63, 60, 60, 60, 60, 0, 64]), (12, [65, 65, 65, 66, 0, 0, 65, 67, 68, 69, 66, 66, 0, 70, 71, 72]), (0, [0, 0, 73, 74, 75, 74, 76, 0, 77, 78, 74, 74, 74, 79, 80, 81]), (7, [82, 0, 83, 84, 85, 84, 82, 0, 0, 86, 84, 84, 84, 87, 88, 89]), (2, [39, 39, 0, 0, 0, 9, 39, 40, 41, 42, 43, 43, 10, 90, 45, 46]), (4, [91, 91, 91, 92, 0, 0, 91, 93, 94, 95, 92, 92, 92, 0, 96, 97]), (12, [65, 65, 65, 66, 0, 0, 65, 67, 68, 69, 66, 66, 0, 98, 71, 72]), (2, [39, 39, 0, 0, 0, 12, 39, 40, 41, 42, 43, 43, 13, 90, 99, 46]), (13, [100, 100, 100, 101, 101, 0, 100, 102, 103, 104, 101, 101, 101, 0, 0, 105]), (12, [65, 65, 65, 66, 0, 0, 65, 67, 68, 69, 66, 66, 0, 98, 106, 72]), (5, [0, 107, 108, 36, 108, 0, 0, 15, 16, 37, 36, 36, 36, 108, 108, 109]), (0, [0, 0, 73, 74, 75, 74, 76, 0, 110, 111, 74, 74, 74, 79, 80, 81]), (7, [82, 0, 83, 84, 85, 84, 82, 0, 0, 112, 84, 84, 84, 87, 88, 89]), (4, [18, 113, 114, 114, 0, 0, 115, 19, 21, 23, 114, 114, 114, 0, 116, 117]), (5, [0, 118, 119, 120, 119, 0, 0, 121, 122, 123, 120, 120, 120, 91, 124, 125]), (5, [0, 118, 119, 126, 119, 0, 0, 20, 127, 128, 126, 126, 126, 129, 130, 125]), (0, [0, 0, 73, 131, 75, 132, 76, 0, 77, 78, 133, 134, 135, 136, 80, 81]), (1, [137, 0, 0, 138, 49, 139, 137, 140, 22, 141, 0, 142, 143, 144, 145, 146]), (7, [147, 0, 148, 149, 148, 150, 147, 0, 0, 151, 152, 153, 154, 155, 156, 157]), (1, [158, 0, 0, 159, 160, 161, 158, 162, 24, 163, 0, 164, 165, 166, 167, 168]), (2, [169, 170, 0, 0, 0, 171, 169, 169, 169, 25, 172, 172, 173, 174, 175, 176]), (8, [177, 177, 0, 178, 179, 180, 177, 181, 0, 0, 182, 183, 184, 185, 186, 187]), (5, [0, 34, 188, 36, 188, 0, 0, 27, 28, 37, 36, 36, 36, 188, 29, 38]), (0, [0, 0, 73, 74, 75, 74, 76, 0, 77, 189, 74, 74, 74, 79, 80, 81]), (7, [82, 0, 83, 84, 85, 84, 82, 0, 0, 190, 84, 84, 84, 87, 88, 89]), (13, [100, 100, 100, 191, 100, 0, 100, 192, 193, 194, 191, 191, 191, 0, 0, 105]), (5, [0, 34, 195, 36, 195, 0, 0, 31, 32, 196, 36, 36, 36, 195, 195, 38]), (0, [0, 0, 197, 74, 198, 74, 199, 0, 77, 200, 74, 74, 74, 201, 202, 81])]
private def br_1 : List (Nat × List Nat) := [(7, [203, 0, 204, 84, 205, 84, 203, 0, 0, 206, 84, 84, 84, 207, 208, 89])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(57430, 8105), (25045, 7210), (25553, 7212), (24663, 7208), (25045, 7722), (25045, 39978), (71, 31800), (199, 31800), (327, 31800), (583, 31800), (1009, 3076), (24647, 7224), (16455, 15416), (32839, 31800), (67, 31804), (57434, 4005), (57426, 8109), (195, 31804), (835, 31804), (579, 31804), (59482, 1957), (61522, 4005), (24643, 7228), (16451, 15420), (32835, 31804), (32866, 32669), (485, 31770), (99, 31772), (99, 32668), (99, 32540), (99, 32284), (485, 64538)]
private def lf_1 : List (Nat × Nat) := [(4167, 27704), (119, 7176), (4295, 27704), (4423, 27704), (4679, 27704), (28743, 3128), (20551, 11320), (36935, 27704), (24661, 8106), (57430, 7209), (24657, 8110), (65, 32702), (24917, 7338), (25173, 7338), (24641, 8126), (16449, 16318), (32833, 32702), (193, 32574), (24789, 7978), (57430, 7337), (24785, 7982), (25297, 7468), (24769, 7998), (16577, 16190), (32961, 32574), (57414, 8121), (87, 31784), (103, 7192), (103, 8088), (103, 7960), (103, 7704), (16471, 15400)]
private def lf_2 : List (Nat × Nat) := [(32855, 31784), (61510, 4025), (49222, 16313), (8279, 23592), (103, 15384), (103, 16280), (103, 16152), (103, 15896), (41047, 23592), (53318, 12217), (961, 31806), (961, 31804), (961, 64574), (833, 31934), (577, 32190), (705, 32060), (9185, 7198), (9185, 7196), (32854, 32681), (49238, 16297), (9185, 39966), (469, 7210), (25537, 7228), (87, 7208), (87, 32680), (87, 32552), (87, 32296), (87, 23592), (469, 39978), (215, 7208), (215, 32552), (215, 32296)]
private def lf_3 : List (Nat × Nat) := [(215, 31784), (215, 23592), (4201, 3990), (97, 8094), (32982, 7209), (6249, 1942), (4193, 3998), (8289, 8094), (67, 7964), (4203, 3860), (99, 7964), (195, 7964), (579, 7452), (6251, 1812), (4195, 3868), (8291, 7964), (16451, 7964), (32835, 7964), (193, 7966), (33602, 31933), (4329, 3862), (225, 7966), (8929, 7452), (33110, 7337), (6377, 1814), (4321, 3870), (8417, 7966), (16577, 7966), (32961, 7966), (67, 7708), (4203, 3604), (33362, 7597)]
private def lf_4 : List (Nat × Nat) := [(99, 7708), (195, 7708), (33346, 32189), (6251, 1556), (4195, 3612), (8291, 7708), (16451, 7708), (32835, 7708), (453, 7706), (9185, 3078), (485, 7706), (835, 3076), (4581, 3610), (8677, 7706), (16837, 7706), (33221, 7706), (323, 7708), (379, 3588), (371, 3588), (355, 7708), (451, 7708), (33350, 32185), (2427, 1540), (4451, 3612), (8547, 7708), (16707, 7708), (33091, 7708), (17345, 15420), (16961, 15806), (17089, 15676), (17345, 15388), (8407, 23592)]
private def lf_5 : List (Nat × Nat) := [(8535, 23592), (8791, 23592), (33729, 31804), (25045, 40490), (24661, 40874), (24657, 40878), (65, 65470), (33345, 32190), (24641, 40894), (16449, 49086), (193, 65342), (24789, 40746), (24785, 40750), (33473, 32060), (24769, 40766), (16577, 48958)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 33 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 33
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
private theorem cert_0 : check 5 1 (extend g_0 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 14 (extend g_0 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 17 (extend g_0 9 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 26 (extend g_0 9 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 30 (extend g_0 9 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 57430) (b := 8105) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 57430) (b := 8105) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 57430) (b := 8105) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_1
  · exact good_sound (a := 57430) (b := 8105) sub' (by decide)
  · exact good_sound (a := 57430) (b := 8105) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 57430) (b := 8105) sub' (by decide)
  · exact good_sound (a := 57430) (b := 8105) sub' (by decide)
  · exact good_sound (a := 57430) (b := 8105) sub' (by decide)
  · exact sound deg 5 17 _ sub' cert_2
  · exact sound deg 3 26 _ sub' cert_3
  · exact sound deg 3 30 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30412

theorem PEqualNP.Outside.L_lib_30412 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 12], [5, 13], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [4, 5], [5, 14], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30412.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

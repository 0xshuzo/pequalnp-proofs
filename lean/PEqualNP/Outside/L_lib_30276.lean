import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30276

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [6, 13], [0, 14], [1, 8], [1, 2], [2, 3], [3, 4], [4, 12], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 13 ∧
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
  a.testBit 9 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [37, 1, 37, 0, 0, 38, 12, 37, 37, 13, 0, 39, 40, 37, 18]), (4, [41, 2, 41, 42, 0, 0, 0, 41, 41, 42, 41, 43, 44, 41, 9]), (8, [45, 0, 0, 46, 47, 48, 45, 45, 0, 3, 8, 49, 50, 45, 45]), (5, [51, 52, 4, 53, 53, 0, 0, 54, 55, 53, 6, 56, 57, 0, 58]), (14, [0, 0, 5, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 62, 0]), (1, [69, 0, 0, 70, 71, 72, 69, 69, 69, 0, 73, 74, 75, 69, 69]), (2, [76, 77, 0, 0, 78, 79, 76, 76, 76, 7, 0, 80, 81, 76, 76]), (1, [82, 0, 0, 83, 83, 83, 82, 82, 82, 0, 83, 83, 83, 82, 82]), (2, [76, 84, 0, 0, 85, 79, 86, 76, 76, 87, 0, 80, 81, 76, 88]), (8, [89, 0, 0, 46, 47, 90, 91, 89, 0, 10, 11, 92, 93, 89, 94]), (6, [0, 95, 95, 96, 97, 98, 0, 99, 100, 101, 95, 102, 103, 104, 0]), (2, [105, 84, 0, 0, 106, 107, 86, 105, 105, 87, 0, 108, 109, 105, 88]), (4, [41, 110, 41, 42, 0, 0, 0, 41, 41, 42, 41, 43, 44, 41, 111]), (1, [112, 0, 0, 113, 114, 115, 112, 112, 112, 0, 14, 116, 117, 112, 112]), (5, [118, 52, 119, 119, 15, 0, 0, 120, 121, 119, 17, 119, 119, 0, 58]), (2, [122, 123, 0, 0, 16, 107, 123, 124, 125, 83, 0, 108, 109, 123, 123]), (12, [126, 127, 128, 128, 0, 0, 127, 129, 130, 128, 127, 128, 0, 127, 127]), (2, [122, 77, 0, 0, 78, 107, 77, 124, 125, 83, 0, 108, 109, 77, 77]), (4, [41, 110, 41, 42, 0, 0, 0, 41, 41, 42, 41, 43, 44, 41, 19]), (8, [89, 0, 0, 131, 132, 90, 91, 89, 0, 20, 25, 92, 93, 89, 26]), (5, [51, 133, 21, 53, 53, 0, 0, 54, 55, 53, 23, 56, 57, 0, 58]), (6, [0, 134, 22, 135, 136, 98, 0, 137, 138, 139, 140, 102, 103, 141, 0]), (1, [69, 0, 0, 142, 71, 143, 69, 69, 69, 0, 73, 144, 145, 69, 69]), (2, [77, 77, 0, 0, 78, 107, 77, 77, 77, 24, 0, 108, 109, 77, 77]), (1, [82, 0, 0, 83, 83, 83, 82, 82, 82, 0, 83, 83, 83, 82, 82]), (2, [105, 84, 0, 0, 106, 107, 86, 105, 105, 87, 0, 108, 109, 105, 88]), (2, [105, 146, 0, 0, 27, 107, 147, 105, 105, 148, 0, 108, 109, 105, 32]), (6, [0, 149, 150, 150, 150, 151, 0, 28, 30, 150, 152, 153, 154, 104, 0]), (0, [0, 0, 155, 156, 157, 158, 159, 0, 160, 29, 161, 162, 163, 164, 165]), (1, [166, 0, 0, 167, 168, 169, 170, 170, 170, 0, 171, 172, 173, 166, 174]), (5, [175, 176, 177, 177, 177, 0, 0, 178, 31, 177, 179, 180, 181, 0, 58]), (14, [0, 0, 182, 183, 184, 183, 185, 186, 183, 183, 187, 183, 183, 185, 0])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 149, 150, 150, 150, 151, 0, 33, 35, 150, 152, 153, 154, 104, 0]), (0, [0, 0, 155, 188, 157, 158, 159, 0, 160, 34, 161, 162, 163, 164, 165]), (1, [166, 0, 0, 189, 168, 169, 170, 170, 170, 0, 171, 172, 173, 166, 174]), (5, [175, 176, 177, 177, 177, 0, 0, 178, 36, 177, 179, 180, 181, 0, 58]), (14, [0, 0, 182, 183, 184, 183, 185, 186, 183, 183, 187, 183, 183, 185, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(17018, 9605), (16986, 9637), (16986, 15781), (16986, 13733), (23146, 9621), (536, 26055), (2584, 26055), (4632, 26055), (542, 25025), (1542, 31225), (1542, 25073), (542, 25057), (542, 31201), (542, 29153), (953, 25670), (6698, 26069), (568, 26055), (952, 25671), (824, 25799), (2616, 26055), (4664, 26055), (23082, 9685), (1542, 30840), (6700, 24656), (542, 24672), (542, 24640), (17400, 9223), (17272, 9351), (17016, 9607), (6700, 25680), (542, 30816), (542, 28768)]
private def lf_1 : List (Nat × Nat) := [(572, 25027), (18004, 14763), (6700, 25043), (16988, 8611), (572, 26051), (16988, 14755), (16988, 12707), (538, 25029), (1592, 25031), (7720, 25047), (538, 25061), (538, 31205), (538, 29157), (516, 25027), (516, 32251), (518, 32249), (534, 32233), (16966, 15801), (516, 32249), (16902, 15865), (17022, 8577), (16990, 8609), (16926, 8641), (16990, 14753), (16990, 12705), (1542, 25025), (17305, 9286), (1542, 14456), (1542, 8304), (16926, 8288), (1016, 9223), (888, 9351)]
private def lf_2 : List (Nat × Nat) := [(600, 9607), (16926, 14432), (16926, 12384), (16926, 8256), (17018, 8581), (16982, 15785), (16986, 8613), (16986, 14757), (16986, 12709), (538, 26053), (16922, 9669), (1540, 25027), (1540, 31227), (1540, 25075), (1540, 25059), (1540, 31219), (1540, 29171), (7085, 25682), (6700, 26067), (7084, 25683), (6956, 25811), (901, 31866), (568, 25031), (900, 31867), (772, 31995), (7053, 25714), (564, 32203), (6668, 26099), (7052, 25715), (6924, 25843), (18006, 14761), (17926, 8689)]
private def lf_3 : List (Nat × Nat) := [(570, 26053), (634, 25989), (17942, 14440), (6700, 8272), (1016, 25607), (888, 25735), (600, 25991), (6700, 9296), (572, 8256), (1620, 14763), (604, 8611), (604, 14755), (604, 12707), (518, 25025), (16922, 8645), (516, 25025), (638, 24961), (604, 24961), (636, 24961), (1660, 24961), (2684, 24961), (4732, 24961), (762, 25605), (726, 14377), (6894, 24593), (734, 8225), (16926, 8257), (766, 24833), (766, 25601), (734, 14369), (734, 12321), (766, 8193)]
private def lf_4 : List (Nat × Nat) := [(766, 24577), (1020, 8195), (980, 14379), (7148, 24595), (988, 8227), (16925, 8642), (1020, 25603), (988, 14371), (988, 12323), (1020, 24579), (6699, 9556), (574, 25025), (572, 25025), (6826, 9556), (1596, 25025), (2620, 25025), (4668, 25025), (826, 25668), (23336, 9431), (6956, 24656), (828, 24640), (23464, 9303), (828, 25664), (1750, 14377), (2004, 14379)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 37 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 37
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
private theorem cert_0 : check 6 1 (extend g_0 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 12 (extend g_0 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 13 (extend g_0 10 9) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 19 (extend g_s1 4 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23146) (b := 9621) sub' (by decide)
  · exact good_sound (a := 538) (b := 26053) sub' (by decide)
  · exact good_sound (a := 23146) (b := 9621) sub' (by decide)
  · exact good_sound (a := 536) (b := 26055) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 23146) (b := 9621) sub' (by decide)
  · exact good_sound (a := 23146) (b := 9621) sub' (by decide)
  · exact good_sound (a := 536) (b := 26055) sub' (by decide)
  · exact good_sound (a := 23146) (b := 9621) sub' (by decide)
  · exact good_sound (a := 2584) (b := 26055) sub' (by decide)
  · exact good_sound (a := 4632) (b := 26055) sub' (by decide)
  · exact good_sound (a := 23146) (b := 9621) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_3

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17018) (b := 9605) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 17018) (b := 9605) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16986) (b := 9637) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_1
  · exact good_sound (a := 17018) (b := 9605) sub' (by decide)
  · exact good_sound (a := 17018) (b := 9605) sub' (by decide)
  · exact sound deg 5 13 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 16986) (b := 15781) sub' (by decide)
  · exact good_sound (a := 16986) (b := 13733) sub' (by decide)
  · exact good_sound (a := 17018) (b := 9605) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30276

theorem PEqualNP.Outside.L_lib_30276 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [6, 13], [0, 14], [1, 8], [1, 2], [2, 3], [3, 4], [4, 12], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30276.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

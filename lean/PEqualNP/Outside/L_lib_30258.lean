import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30258

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 13], [3, 13], [4, 11], [5, 15], [0, 14], [1, 7], [2, 8], [1, 2], [3, 10], [3, 4], [4, 5], [0, 5], [3, 9], [0, 1], [5, 12]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 15 ∧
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
  a.testBit 13 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [50, 1, 0, 0, 51, 30, 50, 50, 50, 52, 53, 31, 50, 0, 32, 50]), (11, [54, 2, 54, 55, 0, 0, 54, 54, 54, 56, 57, 0, 54, 55, 16, 54]), (3, [58, 3, 58, 0, 0, 8, 58, 58, 58, 59, 60, 0, 58, 61, 13, 58]), (8, [62, 0, 0, 4, 63, 62, 62, 62, 0, 64, 65, 66, 62, 5, 62, 62]), (4, [67, 68, 69, 70, 0, 0, 71, 72, 73, 74, 75, 76, 77, 70, 78, 0]), (4, [67, 68, 6, 70, 0, 0, 71, 72, 73, 74, 75, 76, 77, 70, 78, 0]), (14, [0, 0, 7, 79, 80, 81, 82, 83, 84, 85, 86, 87, 81, 79, 0, 81]), (1, [88, 0, 0, 89, 90, 88, 88, 88, 88, 91, 92, 93, 88, 0, 88, 88]), (8, [94, 0, 0, 9, 95, 96, 94, 94, 0, 97, 98, 99, 94, 10, 96, 94]), (4, [67, 68, 69, 70, 0, 0, 71, 72, 73, 74, 75, 76, 77, 70, 78, 0]), (4, [67, 68, 11, 70, 0, 0, 71, 72, 73, 74, 75, 76, 77, 70, 78, 0]), (14, [0, 0, 12, 79, 79, 100, 82, 83, 84, 101, 102, 103, 100, 79, 0, 100]), (1, [88, 0, 0, 89, 104, 88, 88, 88, 88, 105, 106, 93, 88, 0, 88, 88]), (8, [94, 0, 0, 14, 107, 96, 94, 94, 0, 108, 109, 110, 94, 15, 96, 94]), (4, [67, 68, 69, 70, 0, 0, 71, 72, 73, 74, 75, 76, 77, 70, 78, 0]), (5, [0, 111, 111, 112, 112, 0, 113, 114, 115, 116, 117, 118, 119, 112, 0, 119]), (3, [58, 17, 58, 0, 0, 20, 58, 58, 58, 59, 60, 0, 58, 61, 25, 58]), (8, [62, 0, 0, 18, 63, 62, 62, 62, 0, 64, 65, 66, 62, 19, 62, 62]), (4, [67, 68, 69, 70, 0, 0, 71, 72, 73, 74, 75, 76, 77, 70, 78, 0]), (5, [0, 120, 120, 112, 121, 0, 113, 114, 115, 122, 123, 124, 125, 112, 0, 125]), (5, [0, 126, 21, 127, 112, 0, 22, 23, 128, 116, 117, 118, 129, 127, 0, 129]), (8, [130, 0, 0, 120, 131, 132, 130, 130, 0, 133, 134, 135, 130, 120, 136, 130]), (0, [0, 0, 137, 138, 139, 140, 0, 141, 142, 143, 144, 145, 146, 138, 147, 146]), (6, [148, 0, 149, 150, 151, 152, 0, 0, 24, 153, 154, 155, 148, 150, 156, 148]), (8, [157, 0, 0, 114, 114, 114, 157, 114, 0, 158, 159, 160, 157, 114, 161, 157]), (5, [0, 126, 26, 112, 112, 0, 27, 28, 128, 116, 117, 118, 129, 112, 0, 129]), (8, [130, 0, 0, 120, 162, 132, 130, 130, 0, 163, 164, 135, 130, 120, 136, 130]), (0, [0, 0, 137, 138, 165, 140, 0, 141, 142, 166, 167, 145, 146, 138, 147, 146]), (6, [148, 0, 149, 150, 168, 152, 0, 0, 29, 169, 170, 155, 148, 150, 156, 148]), (8, [157, 0, 0, 114, 114, 114, 157, 114, 0, 158, 159, 160, 157, 114, 161, 157]), (11, [54, 171, 54, 55, 0, 0, 54, 54, 172, 56, 57, 0, 54, 55, 173, 54]), (3, [58, 174, 58, 0, 0, 175, 58, 58, 176, 177, 178, 0, 58, 179, 180, 58])]
private def br_1 : List (Nat × List Nat) := [(11, [54, 171, 54, 55, 0, 0, 54, 54, 172, 56, 57, 0, 54, 55, 33, 54]), (3, [58, 181, 58, 0, 0, 34, 58, 58, 182, 59, 60, 0, 58, 61, 42, 58]), (5, [0, 183, 35, 184, 185, 0, 37, 39, 186, 187, 188, 189, 129, 184, 0, 129]), (1, [190, 0, 0, 191, 192, 36, 190, 190, 190, 193, 194, 195, 190, 0, 196, 190]), (4, [197, 198, 88, 70, 0, 0, 199, 200, 201, 74, 75, 76, 202, 70, 78, 0]), (0, [0, 0, 203, 204, 139, 140, 0, 205, 206, 143, 144, 145, 146, 38, 147, 146]), (1, [207, 0, 0, 208, 209, 210, 210, 210, 211, 212, 213, 214, 207, 0, 215, 207]), (8, [94, 0, 0, 216, 216, 216, 217, 216, 0, 218, 219, 220, 94, 216, 40, 94]), (4, [221, 198, 222, 70, 0, 0, 223, 41, 201, 74, 75, 76, 224, 70, 78, 0]), (14, [0, 0, 225, 226, 227, 228, 229, 227, 230, 227, 227, 231, 228, 227, 0, 228]), (5, [0, 183, 43, 185, 185, 0, 45, 47, 186, 187, 188, 189, 129, 185, 0, 129]), (1, [190, 0, 0, 191, 232, 44, 190, 190, 190, 233, 234, 195, 190, 0, 196, 190]), (4, [197, 198, 88, 70, 0, 0, 199, 200, 201, 74, 75, 76, 202, 70, 78, 0]), (0, [0, 0, 203, 204, 165, 140, 0, 205, 206, 166, 167, 145, 146, 46, 147, 146]), (1, [207, 0, 0, 208, 235, 210, 210, 210, 211, 236, 237, 214, 207, 0, 215, 207]), (8, [94, 0, 0, 216, 216, 216, 217, 216, 0, 218, 219, 220, 94, 216, 48, 94]), (4, [221, 198, 222, 70, 0, 0, 223, 49, 201, 74, 75, 76, 224, 70, 78, 0]), (14, [0, 0, 225, 226, 227, 228, 229, 227, 230, 227, 227, 231, 228, 227, 0, 228])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(24634, 37317), (26666, 37333), (26666, 38869), (26666, 38357), (26162, 39373), (10248, 53735), (10760, 53735), (11272, 53735), (26162, 37325), (8712, 53735), (9224, 53735), (8200, 53735), (8202, 53729), (8202, 53745), (8202, 55281), (8202, 54769), (8202, 55793), (8665, 53286), (9746, 55789), (9748, 55785), (8216, 53735), (8664, 53287), (8600, 53351), (8472, 53479), (8728, 53735), (9240, 53735), (10264, 53735), (12761, 49190), (26130, 39405), (24632, 37319), (8202, 53296), (8202, 53280)]
private def lf_1 : List (Nat × Nat) := [(25080, 36871), (25016, 36935), (24888, 37063), (8202, 54832), (8202, 54320), (8202, 55344), (8220, 53731), (9748, 55787), (26668, 37331), (26668, 38867), (26668, 38355), (8220, 55779), (24634, 37313), (24618, 37329), (10250, 53729), (24618, 38865), (24618, 38353), (24618, 39377), (8220, 53280), (25144, 37319), (25656, 37319), (8220, 55328), (24620, 37331), (24620, 38867), (24620, 38355), (10250, 53745), (10250, 55281), (10250, 54769), (24586, 39409), (25033, 36902), (8248, 37319), (8696, 36871)]
private def lf_2 : List (Nat × Nat) := [(8632, 36935), (8504, 37063), (8760, 37319), (9272, 37319), (10296, 37319), (10250, 36896), (27081, 36902), (8202, 36912), (8202, 38448), (8202, 37936), (8202, 38960), (8202, 36896), (9778, 55757), (8232, 37319), (10034, 55501), (26634, 36896), (8252, 37313), (8236, 37329), (26634, 37345), (8236, 38865), (8236, 38353), (8252, 55745), (8252, 53697), (9842, 55309), (26633, 37350), (8298, 36881), (26634, 36897), (9842, 55693), (9842, 55565), (8298, 38417), (8298, 37905), (8314, 55297)]
private def lf_3 : List (Nat × Nat) := [(8314, 36865), (8314, 53249), (8380, 36929), (10162, 55373), (26697, 37286), (8364, 36945), (26634, 36961), (8364, 38481), (8364, 37969), (8380, 55361), (8380, 53313), (8380, 37185), (9144, 36935), (9656, 36935), (8380, 55617), (8380, 53569), (10284, 37329), (10284, 38865), (10284, 38353), (10346, 36881), (10346, 38417), (10346, 37905), (10412, 36945), (10412, 38481), (10412, 37969), (10250, 53733), (10506, 53477), (26634, 37349), (8202, 55797), (24618, 39381), (8458, 55541), (8712, 55799)]
private def lf_4 : List (Nat × Nat) := [(9224, 55799), (8200, 55799), (24586, 39413), (8202, 53733), (8458, 53477), (8250, 53701), (8232, 53703), (8248, 53703), (8506, 53445), (8760, 53703), (9272, 53703), (10296, 53703), (8252, 37315), (9780, 55755), (8236, 37331), (8236, 38867), (8236, 38355), (8252, 55747), (8252, 53699), (8413, 53282), (8218, 53733), (8412, 53283), (8348, 53347), (8474, 53477), (12509, 49186), (8314, 53253), (9842, 55305), (8314, 53637), (8314, 53509), (8444, 36867), (9972, 55307), (8428, 36883)]
private def lf_5 : List (Nat × Nat) := [(26633, 37346), (8444, 37123), (8428, 38419), (8428, 37907), (8444, 55299), (8444, 53251), (8632, 53319), (8696, 53255), (9144, 53319), (9656, 53319), (10680, 53319), (9747, 39340), (8220, 53729), (9810, 39340), (13843, 35244), (8602, 53284), (9876, 55336), (26512, 39023), (8348, 53280), (26576, 38959), (8348, 53536), (8348, 55328), (10284, 37331), (10284, 38867), (10284, 38355), (10476, 36883), (10476, 38419), (10476, 37907)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 50 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 50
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

private def g_s1 : Graph := extend g_0 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 16 (extend g_s1 11 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 10248) (b := 53735) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 10760) (b := 53735) sub' (by decide)
  · exact good_sound (a := 11272) (b := 53735) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 10248) (b := 53735) sub' (by decide)
  · exact sound deg 5 16 _ sub' cert_1
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 30 (extend g_0 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 31 (extend g_0 2 11) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 2 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 33 (extend g_s2 11 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 10250) (b := 53733) sub' (by decide)
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 10248) (b := 53735) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 10506) (b := 53477) sub' (by decide)
  · exact good_sound (a := 10760) (b := 53735) sub' (by decide)
  · exact good_sound (a := 11272) (b := 53735) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)
  · exact good_sound (a := 10248) (b := 53735) sub' (by decide)
  · exact sound deg 6 33 _ sub' cert_4
  · exact good_sound (a := 26162) (b := 39373) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24634) (b := 37317) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 26666) (b := 37333) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_2
  · exact good_sound (a := 24634) (b := 37317) sub' (by decide)
  · exact good_sound (a := 24634) (b := 37317) sub' (by decide)
  · exact good_sound (a := 24634) (b := 37317) sub' (by decide)
  · exact good_sound (a := 26666) (b := 38869) sub' (by decide)
  · exact good_sound (a := 26666) (b := 38357) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_3
  · exact good_sound (a := 24634) (b := 37317) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 24634) (b := 37317) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30258

theorem PEqualNP.Outside.L_lib_30258 : let N : List (List ℕ) := [[1, 6], [2, 13], [3, 13], [4, 11], [5, 15], [0, 14], [1, 7], [2, 8], [1, 2], [3, 10], [3, 4], [4, 5], [0, 5], [3, 9], [0, 1], [5, 12]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30258.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

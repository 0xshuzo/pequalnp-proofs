import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30536

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 7], [7, 8], [8, 9], [17, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [9, 10, 18], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 16 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 16 && b.testBit 18 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 16 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [1, 16, 2, 16, 0, 0, 17, 4, 18, 5, 16, 19, 20, 16, 16, 0, 21, 22, 16, 15]), (19, [0, 23, 24, 25, 26, 27, 27, 27, 27, 27, 0, 28, 29, 30, 31, 32, 27, 27, 33, 0]), (12, [34, 0, 0, 35, 36, 34, 34, 34, 34, 34, 3, 37, 0, 38, 39, 40, 34, 34, 41, 34]), (19, [0, 42, 43, 44, 26, 27, 27, 27, 27, 27, 0, 45, 46, 47, 48, 49, 27, 27, 50, 0]), (5, [51, 52, 53, 52, 54, 0, 0, 0, 55, 56, 52, 57, 58, 59, 60, 52, 61, 62, 52, 63]), (5, [64, 52, 65, 52, 66, 0, 0, 0, 55, 6, 52, 67, 68, 69, 70, 52, 71, 72, 52, 73]), (7, [74, 75, 76, 75, 77, 78, 79, 0, 0, 0, 75, 80, 81, 82, 83, 75, 78, 7, 75, 84]), (2, [85, 8, 0, 0, 0, 86, 87, 88, 89, 85, 10, 85, 85, 90, 91, 92, 13, 14, 85, 85]), (12, [93, 0, 0, 94, 95, 93, 93, 93, 93, 93, 9, 96, 0, 97, 98, 99, 93, 93, 100, 93]), (19, [0, 101, 43, 102, 103, 104, 104, 104, 104, 104, 0, 105, 106, 101, 107, 108, 104, 104, 50, 0]), (8, [109, 110, 111, 112, 113, 114, 114, 115, 0, 116, 11, 117, 118, 119, 120, 121, 114, 0, 0, 122]), (12, [123, 0, 0, 124, 95, 93, 93, 93, 93, 123, 12, 123, 0, 125, 126, 127, 93, 128, 123, 123]), (19, [0, 129, 130, 131, 103, 104, 104, 104, 104, 132, 0, 133, 134, 135, 136, 137, 104, 138, 132, 0]), (4, [139, 140, 139, 140, 0, 0, 141, 142, 143, 139, 140, 144, 145, 140, 140, 140, 0, 146, 140, 139]), (8, [109, 147, 111, 148, 149, 150, 150, 151, 0, 116, 152, 153, 154, 119, 120, 155, 150, 0, 0, 122]), (9, [156, 157, 158, 159, 160, 161, 161, 161, 162, 0, 0, 163, 164, 165, 166, 167, 161, 162, 168, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(723957, 320522), (592565, 451914), (592629, 451850), (726005, 322570), (723957, 324618), (238922, 793269), (592629, 451594), (200021, 844458), (721908, 326667), (208215, 819880), (721904, 326671), (721888, 326671), (723956, 324619), (726004, 322571), (730100, 318475), (738292, 310283), (208215, 819872), (208375, 786944), (725985, 320526), (206166, 826025), (728049, 320526), (728033, 320526), (214358, 834217), (206166, 842409), (206166, 826017), (206326, 793089), (730102, 269313), (721908, 269313), (721912, 269313), (732150, 267265), (200021, 848554), (730100, 269313)]
private def lf_1 : List (Nat × Nat) := [(738292, 269313), (754656, 269313), (202209, 786944), (67637, 976778), (723925, 320554), (65588, 982923), (65584, 982927), (592597, 451882), (592437, 451978), (67636, 980875), (69684, 978827), (73780, 974731), (81972, 966539), (65568, 982927), (723509, 320906), (591925, 452490), (67637, 845322), (65588, 851467), (65584, 851471), (67636, 849419), (69684, 847371), (73780, 843275), (81972, 835083), (65568, 851471), (592597, 451626), (591925, 321034), (67829, 845322), (723797, 320682), (65780, 851467), (65776, 851471), (65696, 851471), (65760, 851471)]
private def lf_2 : List (Nat × Nat) := [(67828, 849419), (69876, 847371), (73972, 843275), (82164, 835083), (592117, 321034), (206330, 793093), (206298, 793125), (206010, 793413), (206202, 793221), (206074, 793349), (214522, 801285), (206330, 809477), (206330, 825861), (725985, 287750), (728057, 287750), (728049, 287750), (728033, 287750), (736249, 279558), (744441, 271366), (760801, 287750), (206310, 793089), (730086, 269313), (721912, 293895), (721904, 293895), (721888, 293895), (732134, 267265), (200181, 848394), (738278, 269313), (754656, 293895), (68085, 845322), (74234, 794117), (66036, 851467)]
private def lf_3 : List (Nat × Nat) := [(66040, 818695), (66032, 851471), (65888, 851471), (66016, 851471), (592725, 451754), (76282, 792069), (78330, 790021), (74228, 843275), (82420, 835083), (98784, 818695), (592373, 321034), (75238, 793089), (75238, 825865), (83430, 834057), (75238, 842249), (75238, 825857), (75238, 924161), (71137, 844302), (71137, 819724), (71137, 819720), (71137, 786944), (71137, 846350), (69093, 848394), (71137, 844300), (71137, 836108), (71137, 819712), (71137, 918016), (239082, 793109), (723941, 320538), (592549, 451930), (238954, 793237), (592613, 451866)]
private def lf_4 : List (Nat × Nat) := [(725989, 322586), (723941, 324634), (592613, 451610), (74234, 925189), (66040, 949767), (66032, 982543), (65888, 982543), (66016, 982543), (75258, 924165), (76282, 923141), (78330, 921093), (98784, 949767), (199669, 844810), (200021, 320170), (197620, 850955), (208215, 295592), (197616, 850959), (66272, 850959), (197600, 850959), (199668, 848907), (201716, 846859), (205812, 842763), (214004, 834571), (208215, 295584), (208375, 262656)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 15 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 15 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 4 (extend g_0 15 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 15 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 6 (extend g_s1 5 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67637) (b := 845322) sub' (by decide)
  · exact good_sound (a := 723925) (b := 320554) sub' (by decide)
  · exact good_sound (a := 65588) (b := 851467) sub' (by decide)
  · exact good_sound (a := 723925) (b := 320554) sub' (by decide)
  · exact good_sound (a := 65584) (b := 851471) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 592597) (b := 451882) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_3
  · exact good_sound (a := 723925) (b := 320554) sub' (by decide)
  · exact good_sound (a := 67636) (b := 849419) sub' (by decide)
  · exact good_sound (a := 69684) (b := 847371) sub' (by decide)
  · exact good_sound (a := 73780) (b := 843275) sub' (by decide)
  · exact good_sound (a := 81972) (b := 835083) sub' (by decide)
  · exact good_sound (a := 723925) (b := 320554) sub' (by decide)
  · exact good_sound (a := 65568) (b := 851471) sub' (by decide)
  · exact good_sound (a := 592597) (b := 451626) sub' (by decide)
  · exact good_sound (a := 723925) (b := 320554) sub' (by decide)
  · exact good_sound (a := 591925) (b := 321034) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 15 (extend g_0 15 19) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 723957) (b := 320522) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 723957) (b := 320522) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 592565) (b := 451914) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_2
  · exact good_sound (a := 592629) (b := 451850) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 723957) (b := 320522) sub' (by decide)
  · exact good_sound (a := 726005) (b := 322570) sub' (by decide)
  · exact good_sound (a := 723957) (b := 324618) sub' (by decide)
  · exact good_sound (a := 723957) (b := 320522) sub' (by decide)
  · exact good_sound (a := 723957) (b := 320522) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 238922) (b := 793269) sub' (by decide)
  · exact good_sound (a := 592629) (b := 451594) sub' (by decide)
  · exact good_sound (a := 723957) (b := 320522) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30536

theorem PEqualNP.Outside.L_lib_30536 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 7], [7, 8], [8, 9], [17, 18], [10, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [9, 10, 18], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30536.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30437

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [17, 18], [7, 8], [8, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 18], [6, 7], [8, 9], [0, 10, 21], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 13 && b.testBit 21 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [11, 0, 0, 12, 1, 13, 2, 14, 3, 15, 4, 11, 0, 16, 9, 17, 10, 18, 19, 20, 21, 11]), (14, [22, 23, 24, 0, 0, 25, 26, 27, 28, 29, 30, 31, 22, 24, 0, 32, 33, 34, 35, 36, 37, 38]), (16, [39, 40, 41, 41, 41, 0, 0, 42, 43, 44, 45, 46, 39, 41, 47, 48, 0, 49, 50, 51, 52, 53]), (6, [54, 55, 56, 56, 56, 56, 0, 0, 0, 57, 58, 59, 54, 56, 60, 61, 62, 56, 63, 64, 65, 66]), (6, [67, 68, 69, 69, 69, 69, 0, 0, 0, 57, 5, 70, 71, 69, 72, 73, 74, 69, 75, 64, 76, 67]), (8, [77, 78, 79, 79, 79, 79, 79, 80, 0, 0, 0, 81, 82, 79, 83, 84, 85, 79, 86, 87, 6, 77]), (9, [7, 88, 89, 89, 89, 89, 89, 89, 89, 0, 90, 91, 92, 89, 93, 94, 95, 89, 96, 97, 0, 0]), (1, [8, 0, 0, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 0, 108, 109, 110, 111, 112, 113, 114, 105]), (10, [0, 0, 115, 115, 115, 115, 115, 116, 116, 117, 0, 118, 119, 115, 120, 121, 122, 115, 123, 124, 125, 126]), (2, [127, 128, 0, 0, 129, 130, 131, 132, 133, 134, 135, 136, 127, 137, 0, 138, 139, 140, 141, 142, 143, 144]), (4, [145, 146, 147, 147, 0, 0, 148, 149, 150, 151, 152, 153, 145, 147, 154, 155, 0, 156, 157, 158, 159, 160])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1189886, 2103297), (91478, 4102825), (75102, 4070049), (140670, 3676801), (140798, 3152385), (1749673, 2180438), (75102, 4102817), (271742, 3807873), (140670, 3938945), (140798, 3676673), (140798, 3151873), (1189882, 2119685), (24582, 4136945), (24580, 4136945), (75098, 4086437), (25926, 4135601), (140666, 3693189), (25862, 4135665), (140794, 3168773), (25606, 4135921), (26628, 4134897), (75098, 4119205), (91462, 4070065), (156998, 4004529), (288070, 3873457), (140794, 3693061), (1074182, 3087345), (1192953, 2114566), (1222634, 2185237), (73758, 3678145), (73756, 3678145), (173418, 3758741)]
private def lf_1 : List (Nat × Nat) := [(75038, 3676865), (173546, 3234325), (74782, 3677121), (75804, 3676097), (90140, 3678145), (106524, 3678145), (304490, 3889813), (173418, 4020885), (173546, 3758613), (1123358, 2628545), (1225705, 2180118), (1222570, 2185301), (139390, 3153665), (139388, 3153665), (959914, 2181717), (140414, 3152641), (141436, 3151617), (155772, 3153665), (172156, 3153665), (204924, 3153665), (401532, 3153665), (435626, 2706005), (1188990, 2104065), (1225641, 2180182), (2009002, 2181205), (139390, 2104321), (139388, 2104321), (141436, 2102273), (2009002, 2185301), (155772, 2104321), (172156, 2104321), (204924, 2104321)]
private def lf_2 : List (Nat × Nat) := [(401532, 2104321), (959914, 3229781), (2008746, 2181461), (139774, 2104321), (139644, 2104321), (139772, 2104321), (141820, 2102273), (962986, 2182229), (156156, 2104321), (172540, 2104321), (205308, 2104321), (401916, 2104321), (664060, 2104321), (140286, 2104321), (140284, 2104321), (960170, 3230037), (142332, 2102273), (963498, 2182229), (156668, 2104321), (173052, 2104321), (205820, 2104321), (402428, 2104321), (664572, 2104321), (1145173, 2786986), (175021, 2163794), (1124701, 3016354), (142269, 2098242), (1190269, 2623106), (666365, 3147010), (1190397, 2098690), (142333, 2098178), (144381, 2100226)]
private def lf_3 : List (Nat × Nat) := [(142333, 2102274), (175021, 2180178), (1124701, 3049122), (142269, 2163778), (1321341, 2754178), (1190269, 2885250), (1190397, 2622978), (142333, 3146754), (140412, 2103299), (140796, 2103299), (1189884, 2103299), (1191932, 2101251), (142333, 2102272), (1206268, 2103299), (1222652, 2103299), (1255420, 2103299), (1452028, 2103299), (1714172, 2103299), (142333, 3146752), (142333, 2098176), (1189882, 2103301), (8198, 4186105), (75094, 4119209), (75098, 4070053), (9542, 4184761), (140666, 3676805), (9478, 4184825), (140794, 3152389), (9222, 4185081), (10244, 4184057), (8196, 4186105), (75098, 4102821)]
private def lf_4 : List (Nat × Nat) := [(75078, 4119225), (140614, 4053689), (271686, 3922617), (140794, 3676677), (1057798, 3136505), (1211385, 2098182), (1222634, 2119701), (8222, 4136929), (8220, 4136929), (9566, 4135585), (173418, 3693205), (9502, 4135649), (173546, 3168789), (9246, 4135905), (10268, 4134881), (24604, 4136929), (40988, 4136929), (140638, 4004513), (271710, 3873441), (173546, 3693077), (1057822, 3087329), (1293289, 2114582)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 4 (extend g_0 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 9 (extend g_0 12 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 10 (extend g_0 12 16) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 22, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1189886) (b := 2103297) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 91478) (b := 4102825) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 75102) (b := 4070049) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 140670) (b := 3676801) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact good_sound (a := 140798) (b := 3152385) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_3
  · exact good_sound (a := 1189886) (b := 2103297) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1749673) (b := 2180438) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_4
  · exact good_sound (a := 75102) (b := 4102817) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_5
  · exact good_sound (a := 271742) (b := 3807873) sub' (by decide)
  · exact good_sound (a := 140670) (b := 3938945) sub' (by decide)
  · exact good_sound (a := 140798) (b := 3676673) sub' (by decide)
  · exact good_sound (a := 140798) (b := 3151873) sub' (by decide)
  · exact good_sound (a := 1189886) (b := 2103297) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30437

theorem PEqualNP.Outside.L_lib_30437 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [17, 18], [7, 8], [8, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 18], [6, 7], [8, 9], [0, 10, 21], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30437.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

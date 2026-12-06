import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31242

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 21], [0, 27], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [1, 2], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 20 ∧ q 0 = 26 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 34).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 34) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 34, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 34) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 34 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 34 ∧ st.testBit v = true}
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
  a.testBit 20 && b.testBit 26 && closed g a && closed g b &&
    (List.range 34).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 34, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 20 < 34) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 26 < 34) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(33, [0, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 1, 2, 26, 27, 28, 7, 7, 7, 7, 7, 7, 7, 0]), (1, [29, 0, 0, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 0, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]), (21, [60, 61, 0, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 61, 0, 0, 3, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88]), (22, [0, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 89, 89, 0, 0, 4, 108, 90, 109, 110, 111, 112, 113, 114, 115]), (23, [116, 117, 0, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 117, 117, 135, 0, 0, 5, 136, 137, 138, 139, 140, 141, 142, 143]), (24, [0, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 144, 144, 144, 163, 0, 0, 6, 164, 165, 166, 167, 168, 169, 170]), (25, [171, 172, 0, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 172, 172, 172, 172, 190, 0, 0, 191, 192, 193, 194, 195, 196, 197])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(7340035, 17112760324), (7340035, 17113284604), (7340035, 17113284596), (7340035, 17113284580), (7340035, 17113284548), (7340035, 17113284484), (7340035, 17113284356), (7340035, 17113284100), (7340035, 17113283588), (7340035, 17113282564), (7340035, 17113280516), (7340035, 17113276420), (7340035, 17113268228), (7340035, 17113251844), (7340035, 17113219076), (7340035, 17113153540), (7340035, 17113022468), (17047224324, 132382715), (17046700036, 133169147), (7340035, 17171480580), (7340035, 17163091972), (7340035, 17146314756), (1048579, 17177772036), (1048586, 17177772036), (1048626, 17177772036), (1048610, 17177772061), (1048770, 17177772061), (1048706, 17177772157), (1049346, 17177772157), (1049090, 17177772541), (1051650, 17177772541), (1050626, 17177774077)]
private def lf_1 : List (Nat × Nat) := [(1060866, 17177774077), (1056770, 17177780221), (1097730, 17177780221), (1081346, 17177804797), (1245186, 17177804797), (1179650, 17177903101), (1835010, 17177903101), (1572866, 17178296317), (1048578, 17178296317), (5242883, 17114857476), (26214403, 17114857476), (17825795, 17127440388), (17048797188, 101711867), (17048797188, 68157435), (403701762, 67633149), (269484034, 201850877), (1611661314, 201850877), (1074790402, 1007157245), (6443499522, 1007157245), (4296015874, 4228382717), (8590983170, 4228382717), (3145731, 17175674884), (3145730, 17176199165), (3145738, 17175674884), (3145778, 17175674884), (3145762, 17175674909), (3145922, 17175674909), (3145858, 17175675005), (3146498, 17175675005), (3146242, 17175675389), (3148802, 17175675389), (3147778, 17175676925)]
private def lf_2 : List (Nat × Nat) := [(3158018, 17175676925), (3153922, 17175683069), (3194882, 17175683069), (3178498, 17175707645), (3342338, 17175707645), (3276802, 17175805949), (3932162, 17175805949), (3670018, 17176199165), (19922947, 17125343236), (17059282948, 103809019), (17059282948, 70254587), (405798914, 67633149), (271581186, 201850877), (1613758466, 201850877), (1076887554, 1007157245), (6445596674, 1007157245), (4298113026, 4228382717), (8593080322, 4228382717), (7340034, 17113284605), (28311555, 17116954628), (28311555, 17117478908), (28311555, 17117478900), (7340066, 17112760349), (7340226, 17112760349), (7340162, 17112760445), (7340802, 17112760445), (7340546, 17112760829), (7343106, 17112760829), (7342082, 17112762365), (7352322, 17112762365), (7348226, 17112768509), (7389186, 17112768509)]
private def lf_3 : List (Nat × Nat) := [(7372802, 17112793085), (7536642, 17112793085), (7471106, 17112891389), (8126466, 17112891389), (7864322, 17113284605), (28311555, 17150509060), (409993218, 67633149), (275775490, 201850877), (1617952770, 201850877), (1081081858, 1007157245), (6449790978, 1007157245), (4302307330, 4228382717), (8597274626, 4228382717), (11534339, 17167286276), (11534338, 17167810557), (11534346, 17167286276), (11534386, 17167286276), (15728674, 17112760349), (15728834, 17112760349), (15728770, 17112760445), (15729410, 17112760445), (15729154, 17112760829), (15731714, 17112760829), (15730690, 17112762365), (15740930, 17112762365), (15736834, 17112768509), (15777794, 17112768509), (15761410, 17112793085), (15925250, 17112793085), (15859714, 17112891389), (16515074, 17112891389), (16252930, 17113284605)]
private def lf_4 : List (Nat × Nat) := [(15728642, 17113284605), (17101225988, 78643195), (418381826, 67633149), (284164098, 201850877), (1626341378, 201850877), (1089470466, 1007157245), (6458179586, 1007157245), (4310695938, 4228382717), (8605663234, 4228382717), (24117250, 17113284605), (17067671556, 112197627), (17067671580, 111149059), (17067671572, 111149067), (32505890, 17112760349), (32506050, 17112760349), (32505986, 17112760445), (32506626, 17112760445), (32506370, 17112760829), (32508930, 17112760829), (32507906, 17112762365), (32518146, 17112762365), (32514050, 17112768509), (32555010, 17112768509), (32538626, 17112793085), (32702466, 17112793085), (32636930, 17112891389), (33292290, 17112891389), (33030146, 17113284605), (32505858, 17113284605), (435159042, 67633149), (300941314, 201850877), (1643118594, 201850877)]
private def lf_5 : List (Nat × Nat) := [(1106247682, 1007157245), (6474956802, 1007157245), (4327473154, 4228382717), (8622440450, 4228382717), (45088771, 17133731844), (49283074, 17113284605), (45088778, 17133731844), (45088818, 17133731844), (66060322, 17112760349), (66060482, 17112760349), (66060418, 17112760445), (66061058, 17112760445), (66060802, 17112760829), (66063362, 17112760829), (66062338, 17112762365), (66072578, 17112762365), (66068482, 17112768509), (66109442, 17112768509), (66093058, 17112793085), (66256898, 17112793085), (66191362, 17112891389), (66846722, 17112891389), (66584578, 17113284605), (66060290, 17113284605), (468713474, 67633149), (334495746, 201850877), (1676673026, 201850877), (1139802114, 1007157245), (6508511234, 1007157245), (4361027586, 4228382717), (8655994882, 4228382717)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (34, [])
      decide (v < 34 ∧ (g v).length < 3) && (List.range 34).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 34) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 34, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 34, w ≠ v → w ∉ g v →
      (∀ u < 34, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 34, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (34, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 33 21) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 33 22) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 34, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 33 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7340035) (b := 17112760324) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113284604) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113284596) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113284580) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113284548) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113284484) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113284356) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113284100) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113283588) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113282564) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113280516) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113276420) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113268228) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113251844) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113219076) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113153540) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17113022468) sub' (by decide)
  · exact good_sound (a := 17047224324) (b := 132382715) sub' (by decide)
  · exact good_sound (a := 17046700036) (b := 133169147) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact sound deg 6 2 _ sub' cert_1
  · exact good_sound (a := 7340035) (b := 17171480580) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17163091972) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17146314756) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17112760324) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17112760324) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17112760324) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17112760324) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17112760324) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17112760324) sub' (by decide)
  · exact good_sound (a := 7340035) (b := 17112760324) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 34, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_31242

theorem PEqualNP.Outside.L_lib_31242 : let N : List (List ℕ) := [[1, 3], [2, 21], [0, 27], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [1, 2], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 1]]
∀ M : List (List ℕ), M.length = 34 →
  (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 20 ∧ q 0 = 26 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31242.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

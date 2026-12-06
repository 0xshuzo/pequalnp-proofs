import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30296

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 10], [4, 11], [7, 14], [3, 5], [3, 13], [1, 8], [0, 1], [2, 9], [1, 2], [2, 4], [4, 12], [4, 5], [3, 7], [0, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 6 ∧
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
  a.testBit 3 && b.testBit 6 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [47, 1, 48, 0, 2, 48, 48, 0, 48, 48, 27, 48, 48, 0, 49]), (7, [0, 0, 50, 51, 52, 50, 50, 0, 50, 50, 53, 50, 50, 50, 54]), (7, [0, 0, 50, 51, 3, 50, 50, 0, 50, 50, 14, 50, 50, 50, 54]), (5, [55, 56, 56, 0, 4, 0, 56, 9, 56, 56, 56, 56, 56, 0, 57]), (10, [58, 59, 0, 60, 0, 5, 59, 60, 59, 59, 0, 7, 8, 61, 62]), (0, [0, 0, 63, 64, 65, 6, 0, 64, 66, 67, 68, 69, 70, 71, 72]), (4, [73, 74, 74, 0, 0, 0, 74, 75, 74, 74, 74, 74, 74, 76, 77]), (12, [78, 79, 79, 80, 0, 0, 79, 80, 79, 79, 79, 79, 0, 81, 82]), (12, [78, 79, 79, 83, 0, 0, 79, 83, 79, 79, 79, 79, 0, 84, 82]), (10, [58, 59, 0, 60, 0, 10, 59, 60, 59, 59, 0, 12, 13, 85, 62]), (0, [0, 0, 63, 64, 65, 11, 0, 64, 66, 67, 68, 69, 70, 86, 72]), (4, [73, 74, 74, 0, 0, 0, 74, 75, 74, 74, 74, 74, 74, 76, 77]), (12, [78, 79, 79, 80, 0, 0, 79, 80, 79, 79, 79, 79, 0, 87, 82]), (12, [78, 79, 79, 83, 0, 0, 79, 83, 79, 79, 79, 79, 0, 88, 82]), (5, [89, 90, 91, 0, 15, 0, 91, 19, 91, 91, 23, 91, 91, 0, 92]), (1, [93, 0, 0, 94, 95, 16, 96, 94, 96, 97, 0, 17, 18, 98, 99]), (12, [100, 101, 102, 103, 0, 0, 102, 103, 102, 102, 104, 102, 0, 105, 106]), (2, [107, 108, 0, 109, 0, 110, 111, 109, 111, 111, 112, 0, 113, 114, 115]), (11, [116, 117, 118, 119, 0, 120, 118, 119, 118, 118, 121, 0, 0, 122, 123]), (1, [93, 0, 0, 94, 95, 20, 96, 94, 96, 97, 0, 21, 22, 124, 99]), (12, [100, 101, 102, 103, 0, 0, 102, 103, 102, 102, 104, 102, 0, 125, 106]), (2, [107, 108, 0, 109, 0, 110, 111, 109, 111, 111, 112, 0, 113, 126, 115]), (11, [116, 117, 118, 119, 0, 120, 118, 119, 118, 118, 121, 0, 0, 127, 123]), (1, [128, 0, 0, 129, 130, 24, 96, 129, 96, 131, 0, 25, 26, 132, 133]), (12, [100, 101, 102, 103, 0, 0, 102, 103, 102, 102, 104, 102, 0, 125, 106]), (2, [107, 108, 0, 109, 0, 134, 111, 109, 111, 111, 112, 0, 135, 126, 115]), (11, [116, 117, 118, 119, 0, 136, 118, 119, 118, 118, 121, 0, 0, 127, 123]), (7, [0, 0, 50, 51, 52, 50, 50, 0, 50, 50, 28, 50, 50, 50, 54]), (5, [89, 90, 91, 0, 29, 0, 91, 33, 91, 91, 40, 91, 91, 0, 92]), (1, [128, 0, 0, 129, 137, 30, 96, 129, 96, 131, 0, 31, 32, 98, 133]), (12, [100, 101, 102, 138, 0, 0, 102, 138, 102, 102, 104, 102, 0, 139, 106]), (2, [107, 108, 0, 140, 0, 141, 111, 140, 111, 111, 112, 0, 142, 143, 115])]
private def br_1 : List (Nat × List Nat) := [(11, [116, 117, 118, 144, 0, 145, 118, 144, 118, 118, 121, 0, 0, 146, 123]), (1, [128, 0, 0, 129, 137, 34, 96, 129, 96, 131, 0, 36, 38, 124, 133]), (0, [0, 0, 147, 64, 148, 35, 0, 64, 149, 150, 68, 151, 152, 86, 72]), (4, [153, 74, 74, 0, 0, 0, 74, 75, 74, 74, 74, 74, 74, 76, 154]), (2, [107, 108, 0, 37, 0, 141, 111, 155, 111, 111, 112, 0, 142, 143, 115]), (4, [156, 157, 158, 0, 0, 0, 158, 159, 158, 158, 160, 157, 157, 161, 162]), (11, [116, 117, 118, 39, 0, 145, 118, 163, 118, 118, 121, 0, 0, 146, 123]), (4, [164, 165, 166, 0, 0, 0, 166, 167, 166, 166, 168, 166, 165, 169, 170]), (1, [128, 0, 0, 129, 137, 41, 96, 129, 96, 131, 0, 43, 45, 132, 133]), (0, [0, 0, 147, 64, 148, 42, 0, 64, 149, 150, 68, 151, 152, 71, 72]), (4, [153, 74, 74, 0, 0, 0, 74, 75, 74, 74, 74, 74, 74, 76, 154]), (2, [107, 108, 0, 44, 0, 141, 111, 155, 111, 111, 112, 0, 142, 143, 115]), (4, [156, 157, 158, 0, 0, 0, 158, 159, 158, 158, 160, 157, 157, 161, 162]), (11, [116, 117, 118, 46, 0, 145, 118, 163, 118, 118, 121, 0, 0, 146, 123]), (4, [164, 165, 166, 0, 0, 0, 166, 167, 166, 166, 168, 166, 165, 169, 170])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(1178, 15205), (1179, 15204), (1178, 31589), (17435, 15332), (136, 16246), (152, 16230), (1176, 15206), (16520, 16246), (152, 8039), (152, 8038), (152, 24423), (152, 1859), (152, 1858), (1163, 15220), (9355, 7028), (152, 18243), (16413, 10210), (137, 16246), (16409, 16358), (16669, 9442), (16925, 9442), (17433, 15334), (18457, 10210), (20505, 10210), (8329, 8054), (16521, 16246), (1194, 6997), (169, 8022), (16425, 8150), (169, 16214), (1194, 23381), (152, 8007)]
private def lf_1 : List (Nat × Nat) := [(152, 8006), (7307, 9076), (15499, 884), (152, 24391), (5259, 11124), (13451, 2932), (25611, 7156), (24585, 8182), (31755, 1012), (29707, 3060), (1178, 7013), (1176, 7014), (1179, 7012), (1178, 23397), (139, 15220), (138, 15220), (16411, 16356), (1176, 834), (651, 14708), (8331, 7028), (16523, 15220), (170, 6981), (1176, 6982), (171, 6980), (7308, 9074), (171, 8004), (15500, 882), (170, 23365), (1178, 837), (1176, 838), (1164, 15218), (18459, 10212)]
private def lf_2 : List (Nat × Nat) := [(1179, 836), (2203, 1860), (18459, 14308), (9356, 7026), (1178, 17221), (1178, 2885), (1176, 2886), (1179, 2884), (3212, 13170), (20507, 12260), (4251, 3908), (11404, 4978), (1178, 19269), (24587, 8180), (16427, 16324), (18459, 10180), (20507, 12228), (139, 16244), (138, 16244), (155, 8036), (651, 15732), (8331, 8052), (16523, 16244), (2203, 1892), (2203, 5988), (4251, 3940), (155, 16228), (7308, 882), (171, 16196), (1164, 7026), (2203, 10084), (2203, 14180)]
private def lf_3 : List (Nat × Nat) := [(2203, 10052), (3212, 4978), (4251, 12132), (4251, 12100), (16413, 9186), (153, 16230), (16669, 8418), (16925, 8418), (18457, 9186), (20505, 9186), (170, 6997), (170, 23381), (18459, 1988), (6314, 853), (1164, 6994), (6315, 852), (22571, 2004), (6315, 1876), (6315, 10068), (6314, 17237), (20507, 4036), (4266, 2901), (3212, 4946), (4267, 2900), (20523, 4052), (4267, 3924), (4267, 12116), (4266, 19285)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 47 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 47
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
private theorem cert_0 : check 2 1 (extend g_0 13 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 13 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_s1 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 14 (extend g_s1 7 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17435) (b := 15332) sub' (by decide)
  · exact good_sound (a := 136) (b := 16246) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_1
  · exact good_sound (a := 17435) (b := 15332) sub' (by decide)
  · exact good_sound (a := 17435) (b := 15332) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17435) (b := 15332) sub' (by decide)
  · exact good_sound (a := 17435) (b := 15332) sub' (by decide)
  · exact sound deg 4 14 _ sub' cert_2
  · exact good_sound (a := 17435) (b := 15332) sub' (by decide)
  · exact good_sound (a := 17435) (b := 15332) sub' (by decide)
  · exact good_sound (a := 17435) (b := 15332) sub' (by decide)
  · exact good_sound (a := 16520) (b := 16246) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 27 (extend g_0 13 10) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1178) (b := 15205) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 1179) (b := 15204) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 1179) (b := 15204) sub' (by decide)
  · exact good_sound (a := 1179) (b := 15204) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1179) (b := 15204) sub' (by decide)
  · exact good_sound (a := 1179) (b := 15204) sub' (by decide)
  · exact sound deg 6 27 _ sub' cert_3
  · exact good_sound (a := 1179) (b := 15204) sub' (by decide)
  · exact good_sound (a := 1179) (b := 15204) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1178) (b := 31589) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30296

theorem PEqualNP.Outside.L_lib_30296 : let N : List (List ℕ) := [[1, 6], [2, 10], [4, 11], [7, 14], [3, 5], [3, 13], [1, 8], [0, 1], [2, 9], [1, 2], [2, 4], [4, 12], [4, 5], [3, 7], [0, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30296.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30518

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 7], [7, 8], [8, 19], [20, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [8, 9], [9, 10, 21], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 14 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 14 && b.testBit 18 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [1, 13, 2, 13, 0, 0, 13, 9, 13, 10, 13, 14, 15, 13, 16, 17, 18, 0, 13, 11, 13, 13, 12, 13]), (22, [0, 19, 20, 21, 22, 23, 23, 23, 23, 23, 0, 24, 25, 26, 20, 20, 27, 21, 23, 23, 23, 23, 0, 28]), (12, [29, 0, 0, 30, 31, 29, 29, 29, 29, 29, 29, 29, 0, 3, 30, 32, 33, 30, 29, 29, 29, 29, 29, 29]), (22, [0, 34, 4, 21, 35, 36, 36, 36, 36, 36, 0, 37, 38, 39, 21, 40, 41, 21, 36, 36, 36, 36, 0, 42]), (1, [43, 0, 44, 5, 45, 43, 43, 43, 43, 43, 43, 43, 43, 0, 0, 46, 47, 8, 43, 43, 43, 43, 43, 43]), (14, [48, 49, 0, 0, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 0, 60, 61, 62, 6, 63, 64, 65, 66, 67]), (16, [68, 69, 70, 0, 0, 71, 72, 73, 74, 75, 76, 77, 78, 79, 70, 80, 0, 81, 7, 82, 83, 84, 85, 86]), (4, [87, 88, 89, 90, 0, 0, 91, 92, 93, 94, 95, 96, 97, 98, 89, 89, 99, 100, 0, 101, 102, 103, 104, 105]), (3, [106, 107, 108, 0, 0, 109, 107, 110, 107, 111, 107, 112, 113, 114, 115, 108, 116, 0, 107, 117, 118, 119, 120, 107]), (5, [121, 122, 123, 124, 125, 0, 0, 0, 126, 127, 128, 129, 130, 131, 123, 123, 132, 124, 133, 134, 135, 136, 137, 138]), (19, [139, 140, 141, 142, 143, 144, 144, 144, 0, 0, 145, 146, 147, 148, 141, 141, 149, 142, 144, 0, 150, 151, 152, 153]), (7, [154, 155, 156, 157, 158, 159, 159, 0, 0, 160, 161, 162, 163, 164, 156, 156, 165, 157, 159, 0, 166, 167, 168, 169]), (9, [170, 171, 172, 173, 174, 175, 175, 175, 175, 0, 0, 176, 177, 178, 172, 172, 179, 173, 175, 175, 175, 175, 0, 180])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4770485, 11937098), (4772533, 11939146), (4770485, 11941194), (147464, 16629751), (4803253, 11969866), (4770485, 12002634), (4866730, 11902293), (4768436, 11943243), (4866728, 11910487), (182285, 8127472), (182285, 8127456), (4770484, 11941195), (4772532, 11939147), (149515, 8233972), (182285, 8193008), (13255338, 3513685), (180236, 16523233), (4870825, 11904342), (180236, 16523249), (213004, 16556017), (180236, 16588785), (4866730, 11910485), (180236, 8127472), (180236, 8127456), (4868778, 11908437), (4870826, 11898197), (4874920, 11902293), (213004, 8160240), (180236, 8193008), (13255338, 3521877), (180236, 16523235), (4881065, 11896150)]
private def lf_1 : List (Nat × Nat) := [(180236, 16523251), (213004, 16556019), (180236, 16588787), (18435, 8356860), (16386, 16760829), (4750001, 12027214), (4749985, 12027230), (1068355, 5210812), (4749953, 12027262), (1068291, 5210876), (4225537, 12551678), (19459, 8356860), (18434, 16758781), (20482, 16748541), (24576, 16752639), (4782769, 11994446), (4815537, 11961678), (4881057, 11797850), (4749825, 12027390), (5274113, 11503102), (6322689, 10454526), (4225025, 12552190), (8404994, 8372221), (116741, 16656378), (114694, 16662521), (81924, 16662523), (4833956, 11943259), (9553222, 5126841), (4833924, 11943291), (9553158, 5126905), (4309508, 12467707), (8504326, 8272889)]
private def lf_2 : List (Nat × Nat) := [(116740, 16660475), (118788, 16658427), (122884, 16654331), (114692, 16662523), (245764, 16531451), (4833796, 11943419), (5358084, 11419131), (6406660, 10370555), (4308996, 12468219), (8503302, 8273913), (51221, 16656362), (49174, 16662505), (49172, 16662507), (16408, 16629735), (9487702, 5126825), (4768404, 11943275), (9487638, 5126889), (4243988, 12467691), (8438806, 8272873), (51220, 16660459), (53268, 16658411), (57364, 16654315), (114708, 16662507), (147480, 16629735), (4768276, 11943403), (5292564, 11419115), (6341140, 10370539), (4243476, 12468203), (8437782, 8273897), (51213, 16648178), (4768436, 11812171), (49164, 16654323)]
private def lf_3 : List (Nat × Nat) := [(4768428, 11935059), (4768396, 11935091), (4243980, 12459507), (51212, 16652275), (53260, 16650227), (57356, 16654323), (16392, 16760823), (114700, 16654323), (4768268, 11935219), (5292556, 11410931), (6341132, 10362355), (4243468, 12460019), (51253, 16656330), (147498, 16621525), (49204, 16662475), (147496, 16629719), (1232781, 262192), (9585962, 5085909), (4246069, 12461514), (8537130, 8231893), (51252, 16660427), (53300, 16658379), (155688, 16621525), (1232781, 327728), (1232781, 262176), (4770357, 11937226), (5294645, 11412938), (6343221, 10364362), (4245557, 12462026), (8536106, 8232917), (575669, 16131914), (671914, 16097109)]
private def lf_4 : List (Nat × Nat) := [(573620, 16138059), (671912, 16105303), (183821, 786672), (183821, 786656), (9061546, 7707477), (575668, 16136011), (577716, 16133963), (680104, 16097109), (183821, 852208), (10110122, 6658901), (11158698, 5610325), (4769973, 11937610), (9060522, 7708501), (51381, 16656202), (147626, 16097109), (49332, 16662347), (147624, 16105303), (1756941, 262384), (1756941, 262368), (4246197, 12461386), (8537258, 7707477), (51380, 16660299), (53428, 16658251), (155816, 16097109), (1756941, 327920), (5294773, 11412810), (6343349, 10364234), (4245685, 12461898), (8536234, 7708501), (576181, 16131402), (672426, 11902293), (574132, 16137547)]
private def lf_5 : List (Nat × Nat) := [(672424, 11910487), (4376589, 3933168), (4376589, 3933152), (576180, 16135499), (578228, 16133451), (680616, 11902293), (4376589, 3998704), (9061034, 3513685)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 17 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 17 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 12 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4870825) (b := 11904342) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523249) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 4870825) (b := 11904342) sub' (by decide)
  · exact good_sound (a := 213004) (b := 16556017) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16588785) sub' (by decide)
  · exact good_sound (a := 4870825) (b := 11904342) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)
  · exact good_sound (a := 180236) (b := 16523233) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_0 17 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 10 (extend g_0 17 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 11 (extend g_0 17 19) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 12 (extend g_0 17 22) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_3
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact good_sound (a := 4772533) (b := 11939146) sub' (by decide)
  · exact good_sound (a := 4770485) (b := 11941194) sub' (by decide)
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact good_sound (a := 147464) (b := 16629751) sub' (by decide)
  · exact good_sound (a := 4803253) (b := 11969866) sub' (by decide)
  · exact good_sound (a := 4770485) (b := 12002634) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_4
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_5
  · exact good_sound (a := 4770485) (b := 11937098) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30518

theorem PEqualNP.Outside.L_lib_30518 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 7], [7, 8], [8, 19], [20, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [8, 9], [9, 10, 21], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30518.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

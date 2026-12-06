import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30552

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [18, 19], [7, 20], [8, 9], [21, 22], [0, 10], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [6, 7, 19], [6, 7], [7, 8], [9, 10, 22], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 15 ∧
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
  a.testBit 7 && b.testBit 15 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(16, [1, 21, 6, 22, 0, 0, 23, 11, 24, 12, 25, 26, 27, 28, 29, 30, 0, 31, 32, 33, 34, 35, 36, 37]), (9, [0, 38, 39, 40, 41, 42, 43, 44, 45, 0, 0, 46, 47, 48, 49, 2, 50, 51, 52, 53, 54, 45, 55, 56]), (7, [57, 57, 58, 58, 59, 60, 61, 0, 0, 0, 62, 57, 63, 64, 65, 3, 66, 67, 68, 69, 70, 71, 72, 73]), (19, [4, 74, 75, 76, 77, 77, 0, 0, 78, 79, 80, 81, 82, 83, 84, 77, 85, 77, 77, 0, 86, 87, 88, 89]), (14, [5, 90, 0, 0, 91, 92, 93, 90, 90, 90, 90, 94, 95, 96, 0, 97, 98, 99, 100, 101, 102, 90, 103, 90]), (23, [0, 0, 104, 105, 106, 107, 108, 109, 109, 109, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 109, 120, 0]), (12, [121, 0, 0, 122, 123, 124, 125, 121, 121, 121, 126, 127, 0, 128, 129, 7, 130, 131, 132, 133, 134, 121, 135, 136]), (9, [0, 137, 138, 138, 139, 140, 141, 44, 142, 0, 0, 143, 144, 145, 146, 8, 138, 147, 148, 149, 150, 142, 151, 152]), (7, [57, 153, 154, 154, 155, 60, 156, 0, 0, 0, 62, 157, 158, 159, 160, 9, 154, 161, 68, 69, 162, 71, 72, 73]), (14, [163, 163, 0, 0, 164, 165, 166, 163, 163, 163, 167, 163, 168, 169, 0, 97, 10, 170, 171, 172, 173, 163, 174, 175]), (19, [176, 74, 177, 76, 77, 77, 0, 0, 78, 79, 80, 178, 179, 83, 84, 77, 85, 77, 77, 0, 86, 87, 88, 89]), (19, [180, 74, 75, 76, 77, 77, 0, 0, 78, 181, 80, 81, 82, 83, 84, 77, 85, 77, 77, 0, 86, 87, 88, 89]), (7, [182, 183, 184, 185, 186, 60, 187, 0, 0, 0, 188, 189, 190, 191, 192, 13, 193, 194, 68, 69, 195, 196, 197, 198]), (19, [180, 74, 75, 76, 77, 77, 0, 0, 78, 14, 80, 81, 82, 83, 84, 77, 85, 77, 77, 0, 86, 87, 88, 89]), (14, [15, 199, 0, 0, 200, 201, 202, 199, 199, 18, 199, 203, 204, 205, 0, 97, 206, 207, 208, 209, 210, 199, 211, 199]), (23, [0, 0, 212, 213, 214, 215, 216, 217, 217, 16, 217, 218, 219, 220, 221, 114, 222, 223, 224, 225, 226, 217, 227, 0]), (22, [228, 229, 230, 231, 232, 233, 234, 235, 235, 0, 0, 236, 237, 238, 228, 239, 240, 241, 242, 243, 244, 245, 0, 17]), (10, [0, 246, 247, 248, 249, 250, 251, 252, 252, 253, 0, 254, 255, 256, 257, 253, 258, 259, 260, 261, 262, 252, 263, 0]), (23, [0, 0, 212, 213, 214, 215, 216, 217, 217, 19, 217, 218, 219, 220, 221, 114, 222, 223, 224, 225, 226, 217, 227, 0]), (22, [264, 229, 230, 231, 232, 233, 234, 235, 235, 0, 0, 236, 237, 238, 265, 239, 240, 241, 242, 243, 244, 245, 0, 20]), (10, [0, 266, 247, 248, 249, 250, 251, 252, 252, 267, 0, 254, 255, 256, 257, 267, 258, 259, 260, 261, 262, 252, 263, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2362293, 122890), (2370487, 98312), (264885, 15852874), (264885, 14804234), (2362293, 8512522), (2364341, 124938), (2362293, 126986), (2378679, 106504), (2370487, 114696), (2370487, 98304), (264885, 15983946), (527029, 16115018), (264885, 16377162), (264885, 15852810), (4459445, 10609674), (2362293, 12706826), (2362293, 8511498), (336554, 15899989), (2360244, 129035), (328360, 15924567), (2360240, 129039), (2360224, 129039), (2098112, 129039), (640, 16776575), (2098048, 129039), (2362292, 126987), (2364340, 124939), (2368436, 120843), (2376628, 112651), (328352, 15924575), (2229184, 129039), (2360192, 129039)]
private def lf_1 : List (Nat × Nat) := [(2622336, 129039), (3146624, 129039), (6292352, 129039), (8725162, 7511381), (75919, 8291184), (67725, 8291184), (262320, 129039), (262304, 15990623), (192, 129039), (76943, 8291184), (77967, 8291184), (75917, 8291184), (84109, 8291184), (75915, 8291184), (131264, 129039), (262272, 16514943), (524416, 16252799), (1048704, 129039), (2174095, 6194032), (4271247, 4096880), (8464527, 8291184), (2231253, 909354), (2173835, 950324), (2239447, 884776), (2173839, 950320), (133845, 15590698), (2174351, 950832), (2231253, 9298986), (2175883, 952372), (2173835, 954420), (2247639, 892968), (2239447, 901160)]
private def lf_2 : List (Nat × Nat) := [(2239447, 884768), (133845, 16639274), (4328405, 11396138), (2231253, 13493290), (2231253, 9297962), (10504066, 1022013), (10774450, 104461), (10774434, 104461), (10512322, 1022013), (10514306, 1019965), (10516354, 1017917), (10512258, 1022013), (68237, 16704882), (10708946, 825389), (10643394, 890941), (10774402, 759869), (11036546, 104461), (11560834, 1022013), (14706562, 1022013), (10684380, 849955), (10684376, 849955), (10749872, 129039), (10749856, 129039), (10487744, 1046591), (10487680, 1046591), (10686428, 847907), (10688476, 845859), (10692572, 841763), (10766260, 112651), (19075, 16745840), (10684368, 849967), (10618816, 915519)]
private def lf_3 : List (Nat × Nat) := [(10749824, 784447), (11011968, 129039), (11536256, 1046591), (14681984, 1046591), (2102145, 98316), (334505, 15918422), (2366385, 98316), (2366369, 98316), (2104257, 98316), (2105217, 98316), (2104193, 98316), (342697, 15910230), (350889, 15902038), (334497, 15918430), (2235329, 98316), (2366337, 98316), (2628481, 98316), (3152769, 98316), (6298497, 98316), (10492801, 98316), (74382, 16686449), (66188, 16686449), (2360240, 98316), (2360224, 98316), (2098112, 98316), (2098048, 98316), (76430, 16684401), (340650, 15895893), (74380, 16686449), (82572, 16686449), (2229184, 98316), (2360192, 98316)]
private def lf_4 : List (Nat × Nat) := [(2622336, 98316), (3146624, 98316), (6292352, 98316), (8462990, 8297841), (73870, 16686961), (65676, 16686961), (262320, 98316), (192, 98316), (75918, 16684913), (77966, 8291184), (73868, 16686961), (82060, 16686961), (131264, 98316), (1048704, 98316), (2116483, 98316), (2386867, 98316), (2386851, 98316), (2124739, 98316), (2125699, 98316), (2128771, 98316), (2124675, 98316), (2255811, 98316), (2386819, 98316), (2648963, 98316), (3173251, 98316), (6318979, 98316), (10513283, 98316), (10561422, 956465), (2321363, 819244), (2323411, 821292), (2173839, 954416), (10561418, 956469)]
private def lf_5 : List (Nat × Nat) := [(10560906, 956981), (264373, 8513034), (336042, 15900501), (262324, 8519179), (327848, 15925079), (262320, 8519183), (192, 8519183), (8725674, 7510869), (338090, 15898453), (340138, 15896405), (270516, 8510987), (278708, 8502795), (327840, 15925087), (131264, 8519183), (1048704, 8519183), (10822826, 5413717), (12919978, 3316565), (8724650, 7511893), (10503554, 1022525), (10773938, 104973), (10773922, 104973), (10511810, 1022525), (10513794, 1020477), (10515842, 1018429), (10511746, 1022525), (10708434, 825901), (10642882, 891453), (10773890, 760381), (11036034, 104973), (11560322, 1022525), (14706050, 1022525), (10683868, 850467)]
private def lf_6 : List (Nat × Nat) := [(10683864, 850467), (10749360, 129551), (10749344, 129551), (10487232, 1047103), (10487168, 1047103), (10685916, 848419), (10687964, 846371), (10692060, 842275), (10765748, 113163), (10683856, 850479), (10618304, 916031), (10749312, 784959), (11011456, 129551), (11535744, 1047103), (14681472, 1047103), (6310275, 9406000), (6496734, 9209376), (6488540, 9240099), (6488536, 9240099), (6554032, 8519183), (6554016, 8519183), (6291904, 9436735), (4194688, 9436735), (6498782, 9209376), (6500830, 9209376), (6496732, 9231907), (19075, 8356208), (6488528, 9240111), (6422976, 9305663), (6553984, 9174591), (6816128, 8519183), (7340416, 9436735)]
private def lf_7 : List (Nat × Nat) := [(6291840, 9436735), (14944693, 124426), (2295260, 850467), (2295256, 850467), (2360752, 129551), (2360736, 129551), (2098624, 1047103), (2098560, 1047103), (14698883, 1017392), (2297308, 848419), (2299356, 846371), (2303452, 842275), (2377140, 113163), (2295248, 850479), (2229696, 916031), (2360704, 784959), (2622848, 129551), (3147136, 1047103), (6292864, 1047103), (6498783, 9209376), (6504924, 9209376), (14879197, 845346), (14887391, 820768)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 21 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 21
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
private theorem cert_0 : check 6 1 (extend g_0 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_0 16 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 11 (extend g_0 16 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 16 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 13 (extend g_s1 7 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 264373) (b := 8513034) sub' (by decide)
  · exact good_sound (a := 336042) (b := 15900501) sub' (by decide)
  · exact good_sound (a := 262324) (b := 8519179) sub' (by decide)
  · exact good_sound (a := 327848) (b := 15925079) sub' (by decide)
  · exact good_sound (a := 262320) (b := 8519183) sub' (by decide)
  · exact good_sound (a := 262304) (b := 15990623) sub' (by decide)
  · exact good_sound (a := 192) (b := 8519183) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8725674) (b := 7510869) sub' (by decide)
  · exact good_sound (a := 338090) (b := 15898453) sub' (by decide)
  · exact good_sound (a := 340138) (b := 15896405) sub' (by decide)
  · exact good_sound (a := 270516) (b := 8510987) sub' (by decide)
  · exact good_sound (a := 278708) (b := 8502795) sub' (by decide)
  · exact sound deg 6 13 _ sub' cert_3
  · exact good_sound (a := 327840) (b := 15925087) sub' (by decide)
  · exact good_sound (a := 131264) (b := 8519183) sub' (by decide)
  · exact good_sound (a := 262272) (b := 16514943) sub' (by decide)
  · exact good_sound (a := 524416) (b := 16252799) sub' (by decide)
  · exact good_sound (a := 1048704) (b := 8519183) sub' (by decide)
  · exact good_sound (a := 10822826) (b := 5413717) sub' (by decide)
  · exact good_sound (a := 12919978) (b := 3316565) sub' (by decide)
  · exact good_sound (a := 8724650) (b := 7511893) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 2362293) (b := 122890) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 2370487) (b := 98312) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 264885) (b := 15852874) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_2
  · exact good_sound (a := 264885) (b := 14804234) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2362293) (b := 8512522) sub' (by decide)
  · exact good_sound (a := 2364341) (b := 124938) sub' (by decide)
  · exact good_sound (a := 2362293) (b := 126986) sub' (by decide)
  · exact good_sound (a := 2378679) (b := 106504) sub' (by decide)
  · exact good_sound (a := 2370487) (b := 114696) sub' (by decide)
  · exact good_sound (a := 2370487) (b := 98304) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 264885) (b := 15983946) sub' (by decide)
  · exact good_sound (a := 527029) (b := 16115018) sub' (by decide)
  · exact good_sound (a := 264885) (b := 16377162) sub' (by decide)
  · exact good_sound (a := 264885) (b := 15852810) sub' (by decide)
  · exact good_sound (a := 4459445) (b := 10609674) sub' (by decide)
  · exact good_sound (a := 2362293) (b := 12706826) sub' (by decide)
  · exact good_sound (a := 2362293) (b := 8511498) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30552

theorem PEqualNP.Outside.L_lib_30552 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [18, 19], [7, 20], [8, 9], [21, 22], [0, 10], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [6, 7, 19], [6, 7], [7, 8], [9, 10, 22], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30552.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

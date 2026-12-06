import Mathlib

namespace PEqualNP.Outside.L_lib_29303

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [15, 16], [7, 8], [8, 17], [0, 18], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 16], [6, 7], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 7 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 7 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(10, [77, 0, 0, 277, 79, 80, 81, 77, 82, 83, 0, 278, 279, 86, 87, 88, 89, 77, 90]), (8, [0, 247, 2, 249, 249, 249, 249, 272, 0, 251, 273, 253, 274, 255, 275, 249, 257, 276, 0]), (11, [259, 260, 0, 0, 261, 262, 263, 260, 260, 264, 265, 0, 266, 267, 268, 269, 270, 271, 260]), (8, [0, 247, 248, 249, 249, 249, 249, 250, 0, 251, 252, 253, 254, 255, 256, 249, 257, 258, 0]), (4, [236, 237, 236, 238, 0, 0, 239, 236, 240, 241, 236, 242, 236, 243, 0, 244, 245, 236, 246]), (2, [64, 229, 0, 0, 230, 67, 231, 64, 232, 70, 64, 233, 0, 72, 234, 74, 75, 64, 235]), (14, [218, 219, 220, 221, 221, 0, 0, 110, 222, 223, 224, 225, 226, 227, 0, 117, 118, 110, 228]), (10, [77, 0, 0, 210, 211, 80, 212, 77, 213, 83, 0, 214, 215, 86, 216, 88, 89, 77, 217]), (1, [204, 0, 0, 195, 195, 195, 195, 205, 195, 197, 206, 0, 207, 200, 208, 195, 202, 209, 205]), (1, [10, 0, 0, 195, 195, 195, 195, 196, 195, 197, 198, 0, 199, 200, 201, 195, 202, 203, 196]), (18, [0, 0, 183, 184, 185, 184, 186, 187, 187, 188, 189, 183, 183, 190, 191, 192, 193, 194, 0]), (10, [77, 0, 0, 180, 79, 80, 81, 77, 82, 83, 0, 181, 182, 86, 87, 88, 89, 77, 90]), (2, [64, 174, 0, 0, 175, 67, 93, 64, 176, 70, 64, 177, 0, 72, 178, 74, 75, 64, 179]), (11, [152, 152, 0, 0, 153, 154, 14, 152, 152, 152, 166, 0, 167, 168, 169, 170, 171, 172, 173]), (16, [155, 156, 157, 158, 158, 158, 0, 0, 135, 159, 160, 161, 162, 163, 164, 158, 0, 165, 143]), (1, [144, 0, 0, 144, 144, 144, 144, 145, 145, 144, 146, 0, 147, 148, 149, 144, 150, 151, 145]), (16, [30, 133, 44, 134, 134, 134, 0, 0, 135, 136, 137, 138, 139, 140, 141, 134, 0, 142, 143]), (11, [120, 121, 0, 0, 122, 123, 124, 121, 121, 125, 126, 0, 127, 128, 129, 130, 131, 132, 121]), (14, [110, 111, 110, 112, 112, 0, 0, 110, 113, 114, 110, 115, 110, 116, 0, 117, 118, 110, 119]), (8, [0, 98, 99, 100, 100, 100, 100, 101, 0, 102, 103, 104, 105, 106, 107, 100, 108, 109, 0]), (2, [64, 91, 0, 0, 92, 67, 93, 64, 94, 70, 64, 95, 0, 72, 96, 74, 75, 64, 97]), (10, [77, 0, 0, 78, 79, 80, 81, 77, 82, 83, 0, 84, 85, 86, 87, 88, 89, 77, 90]), (2, [64, 65, 0, 0, 66, 67, 68, 64, 69, 70, 64, 71, 0, 72, 73, 74, 75, 64, 76]), (18, [0, 0, 59, 60, 43, 60, 44, 45, 45, 61, 62, 34, 48, 63, 50, 51, 39, 53, 0]), (18, [0, 0, 54, 55, 43, 28, 44, 45, 45, 56, 57, 34, 48, 36, 50, 51, 58, 53, 0]), (18, [0, 0, 41, 42, 43, 28, 44, 45, 45, 46, 47, 34, 48, 49, 50, 51, 52, 53, 0]), (18, [0, 0, 27, 28, 29, 28, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0])]]

def leaves : List (List (Nat × Nat)) := [
  [(109099, 283092), (295288, 135815), (107055, 278992), (98879, 262592), (98879, 262528), (109611, 283604), (109099, 284116), (297336, 135815), (107055, 283088), (303480, 135815), (98879, 278976), (66111, 295296), (360824, 135815), (98879, 393600), (278876, 199843), (278872, 199843), (106540, 278992), (98364, 262592), (98364, 262528), (279388, 199843), (279900, 199331), (106540, 283088), (287064, 199843), (98364, 278976), (65596, 295296), (344408, 167075), (98364, 393600), (278876, 208035), (278872, 208035), (279388, 208035), (279900, 207523), (344408, 175267)],
  [(295292, 199811), (295288, 199811), (295804, 199811), (296316, 199299), (303480, 199811), (297338, 132229), (102456, 903), (110632, 148693), (280922, 197797), (102456, 132293), (102456, 1413), (297338, 131717), (102456, 2951), (280922, 205989), (102456, 148677), (330106, 164997), (297338, 197765), (102456, 394373), (295294, 132225), (34681, 135302), (172140, 17809), (278878, 197793), (278814, 132289), (163964, 1409), (295294, 132737), (36729, 135302), (172140, 21905), (278878, 205985), (163964, 17793), (328062, 164993), (295294, 197761), (163964, 263553)],
  [(168056, 903), (176232, 17813), (280858, 132293), (168056, 1413), (168056, 2951), (168056, 17797), (168056, 263557), (43370, 414869), (240171, 20948), (33144, 135815), (229951, 384), (43882, 414869), (240171, 21972), (43368, 414869), (238127, 20944), (279071, 74144), (229951, 16832), (279071, 65920), (279071, 131456), (305514, 152725), (18458, 136389), (16408, 136389), (280858, 136389), (18970, 136389), (18456, 136389), (24600, 136389), (338282, 185493), (305514, 218261), (280602, 136389), (295288, 134275), (33405, 264578), (41581, 280978)],
  [(16989, 330146), (278808, 134339), (33917, 265090), (33405, 265602), (33405, 268674), (16989, 338338), (33405, 280962), (66173, 297346), (33405, 330114), (33405, 395650), (98366, 262592), (98360, 262592), (370986, 152789), (98878, 262592), (99390, 262592), (100408, 262592), (102456, 262592), (106552, 262592), (114744, 262592), (229951, 262592), (370730, 152789), (33403, 268676), (33405, 262530), (33405, 263554), (33405, 266626), (16989, 336290), (33405, 278914), (33405, 328066), (33405, 393602), (32892, 2947), (41068, 19347), (16476, 68515)],
  [(98877, 264642), (108586, 152789), (98364, 3011), (98360, 3011), (98876, 3523), (99388, 3011), (108584, 152789), (102456, 3011), (106552, 3011), (114744, 3011), (229949, 264642), (32892, 3971), (32892, 7043), (16476, 76707), (32892, 19331), (65660, 35715), (32892, 68483), (32892, 134019), (32892, 265091), (36984, 903), (45160, 17813), (36984, 1413), (36984, 2951), (36984, 17797), (36984, 394373), (165497, 266630), (167545, 266630), (163964, 5505), (98875, 268676), (295288, 138373), (107051, 278992), (98875, 262592)],
  [(98875, 262528), (99387, 269188), (98875, 269700), (303480, 138373), (98875, 278976), (66107, 295296), (360824, 138373), (98875, 393600), (295290, 138373), (98877, 262530), (295802, 138373), (98877, 263554), (107053, 283090), (303482, 138373), (98877, 278978), (360826, 138373), (98877, 393602), (98364, 1411), (98364, 262530), (98364, 263554), (106540, 283090), (98364, 278978), (98364, 393602), (34681, 137348), (237612, 17873), (229436, 1473), (229436, 1409), (241193, 283094), (237612, 21969), (229436, 17857), (229436, 263553), (16927, 131264)],
  [(16414, 131264), (16412, 131264), (16408, 131264), (17183, 131264), (16926, 131264), (17438, 131264), (18456, 131264), (20504, 131264), (24600, 131264), (279071, 131264), (233528, 903), (241704, 17877), (233528, 1477), (233528, 1413), (233528, 2951), (233528, 17861), (233528, 263557), (305514, 136341), (2074, 54181), (24, 54183), (264538, 218277), (264474, 152773), (2586, 152773), (2072, 152773), (8216, 152773), (297306, 218277), (305514, 201877), (264218, 152773), (35194, 398469), (109099, 20948), (33144, 397959), (98879, 384)],
  [(35706, 398469), (109099, 21972), (35192, 398469), (107055, 20944), (41336, 398469), (98879, 16832), (98680, 398469), (98879, 131456), (33148, 134275), (98364, 264578), (106540, 281042), (16732, 199843), (98364, 264642), (98364, 265090), (98364, 265602), (98364, 268674), (16732, 208035), (98364, 281026), (65596, 297346), (33148, 199811), (98364, 395650), (98364, 384), (36218, 397957), (106540, 20944), (98364, 16832), (98364, 131456), (34681, 397446), (36729, 397446), (163964, 267649)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 27 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 27
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 26 (extend g_s1 16 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 16 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 25 (extend g_s2 11 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 24 (extend g_s2 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 23 (extend g_s2 11 16) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 98364) (b := 3459) sub' (by decide)
  · exact good_sound (a := 98364) (b := 264578) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 106540) (b := 281042) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_1
  · exact good_sound (a := 98364) (b := 264642) sub' (by decide)
  · exact good_sound (a := 98364) (b := 264578) sub' (by decide)
  · exact good_sound (a := 98364) (b := 264578) sub' (by decide)
  · exact good_sound (a := 98364) (b := 265090) sub' (by decide)
  · exact good_sound (a := 98364) (b := 265602) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 98364) (b := 268674) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_2
  · exact good_sound (a := 98364) (b := 281026) sub' (by decide)
  · exact good_sound (a := 65596) (b := 297346) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_3
  · exact good_sound (a := 98364) (b := 395650) sub' (by decide)
  · exact good_sound (a := 98364) (b := 264578) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 22 (extend g_s1 16 12) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 16 17

private def g_s4 : Graph := extend g_s3 18 17

private def g_s5 : Graph := extend g_s4 14 8

private def g_s6 : Graph := extend g_s5 6 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 21 (extend g_s6 17 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 20 (extend g_s6 17 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 174186) (b := 21909) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_5
  · exact good_sound (a := 172136) (b := 21909) sub' (by decide)
  · exact good_sound (a := 163960) (b := 4999) sub' (by decide)
  · exact good_sound (a := 17247) (b := 196768) sub' (by decide)
  · exact good_sound (a := 17183) (b := 131264) sub' (by decide)
  · exact good_sound (a := 33663) (b := 131200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 174698) (b := 21909) sub' (by decide)
  · exact good_sound (a := 175210) (b := 21397) sub' (by decide)
  · exact good_sound (a := 174184) (b := 21909) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_6
  · exact good_sound (a := 17247) (b := 204960) sub' (by decide)
  · exact good_sound (a := 180344) (b := 4999) sub' (by decide)
  · exact good_sound (a := 66431) (b := 163968) sub' (by decide)
  · exact good_sound (a := 33663) (b := 196736) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 33663) (b := 393344) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33407) (b := 393600) sub' (by decide)
  · exact good_sound (a := 32894) (b := 393600) sub' (by decide)
  · exact good_sound (a := 32892) (b := 393600) sub' (by decide)
  · exact good_sound (a := 32888) (b := 4999) sub' (by decide)
  · exact good_sound (a := 32888) (b := 4999) sub' (by decide)
  · exact good_sound (a := 32888) (b := 4999) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33406) (b := 393600) sub' (by decide)
  · exact good_sound (a := 33918) (b := 393600) sub' (by decide)
  · exact good_sound (a := 34936) (b := 393600) sub' (by decide)
  · exact good_sound (a := 36984) (b := 393600) sub' (by decide)
  · exact good_sound (a := 41080) (b := 393600) sub' (by decide)
  · exact good_sound (a := 49272) (b := 393600) sub' (by decide)
  · exact good_sound (a := 32888) (b := 4999) sub' (by decide)
  · exact good_sound (a := 98424) (b := 393600) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 305258) (b := 21909) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 19 (extend g_s4 14 18) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16927) (b := 393600) sub' (by decide)
  · exact good_sound (a := 16414) (b := 393600) sub' (by decide)
  · exact good_sound (a := 16412) (b := 393600) sub' (by decide)
  · exact good_sound (a := 16408) (b := 393600) sub' (by decide)
  · exact good_sound (a := 16408) (b := 393600) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 16926) (b := 393600) sub' (by decide)
  · exact good_sound (a := 17438) (b := 393600) sub' (by decide)
  · exact good_sound (a := 18456) (b := 393600) sub' (by decide)
  · exact good_sound (a := 20504) (b := 393600) sub' (by decide)
  · exact good_sound (a := 24600) (b := 393600) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 338282) (b := 185493) sub' (by decide)
  · exact good_sound (a := 305514) (b := 218261) sub' (by decide)
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_7

private theorem node_3 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 240171) (b := 283092) sub' (by decide)
  · exact good_sound (a := 295288) (b := 135815) sub' (by decide)
  · exact good_sound (a := 238127) (b := 278992) sub' (by decide)
  · exact good_sound (a := 295288) (b := 135815) sub' (by decide)
  · exact good_sound (a := 229951) (b := 262592) sub' (by decide)
  · exact good_sound (a := 229951) (b := 262528) sub' (by decide)
  · exact good_sound (a := 229951) (b := 262528) sub' (by decide)
  · exact good_sound (a := 240683) (b := 283604) sub' (by decide)
  · exact good_sound (a := 240171) (b := 284116) sub' (by decide)
  · exact good_sound (a := 297336) (b := 135815) sub' (by decide)
  · exact good_sound (a := 238127) (b := 283088) sub' (by decide)
  · exact good_sound (a := 303480) (b := 135815) sub' (by decide)
  · exact good_sound (a := 229951) (b := 278976) sub' (by decide)
  · exact good_sound (a := 197183) (b := 295296) sub' (by decide)
  · exact good_sound (a := 360824) (b := 135815) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 26 _ sub' cert_0
  · exact good_sound (a := 108586) (b := 152789) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 106536) (b := 152789) sub' (by decide)
  · exact good_sound (a := 98360) (b := 4999) sub' (by decide)
  · exact good_sound (a := 106536) (b := 152789) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 370986) (b := 152789) sub' (by decide)
  · exact good_sound (a := 109098) (b := 152789) sub' (by decide)
  · exact good_sound (a := 109610) (b := 152277) sub' (by decide)
  · exact good_sound (a := 108584) (b := 152789) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_4
  · exact good_sound (a := 106536) (b := 152789) sub' (by decide)
  · exact good_sound (a := 114744) (b := 4999) sub' (by decide)
  · exact good_sound (a := 106536) (b := 152789) sub' (by decide)
  · exact absurd rfl hne
  · exact node_3 deg sub'
  · exact good_sound (a := 370730) (b := 152789) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 18 (extend g_0 12 6) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_0 12 8

private def g_s8 : Graph := extend g_s7 14 8

private def g_s9 : Graph := extend g_s8 6 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 17 (extend g_s9 18 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 16 (extend g_s9 18 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 15 (extend g_s9 18 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35451) (b := 266628) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_9
  · exact good_sound (a := 41583) (b := 278928) sub' (by decide)
  · exact good_sound (a := 16991) (b := 328096) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_10
  · exact good_sound (a := 33407) (b := 262528) sub' (by decide)
  · exact good_sound (a := 33407) (b := 262528) sub' (by decide)
  · exact good_sound (a := 35963) (b := 267140) sub' (by decide)
  · exact good_sound (a := 35451) (b := 267652) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_11
  · exact good_sound (a := 33407) (b := 266624) sub' (by decide)
  · exact good_sound (a := 16991) (b := 336288) sub' (by decide)
  · exact good_sound (a := 33407) (b := 278912) sub' (by decide)
  · exact good_sound (a := 66175) (b := 295296) sub' (by decide)
  · exact good_sound (a := 33407) (b := 328064) sub' (by decide)
  · exact good_sound (a := 33407) (b := 393600) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 13 (extend g_s8 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 12 (extend g_s8 6 12) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s8 6 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 11 (extend g_s10 17 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 20 (extend g_s10 17 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 166010) (b := 5509) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_14
  · exact good_sound (a := 163960) (b := 5509) sub' (by decide)
  · exact good_sound (a := 163960) (b := 5509) sub' (by decide)
  · exact good_sound (a := 17247) (b := 196768) sub' (by decide)
  · exact good_sound (a := 17183) (b := 131264) sub' (by decide)
  · exact good_sound (a := 33663) (b := 131200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 166522) (b := 5509) sub' (by decide)
  · exact good_sound (a := 167034) (b := 4997) sub' (by decide)
  · exact good_sound (a := 166008) (b := 5509) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_15
  · exact good_sound (a := 17247) (b := 204960) sub' (by decide)
  · exact good_sound (a := 180344) (b := 5509) sub' (by decide)
  · exact good_sound (a := 66431) (b := 163968) sub' (by decide)
  · exact good_sound (a := 33663) (b := 196736) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 428154) (b := 5509) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_9 deg sub'
  · exact good_sound (a := 34938) (b := 4997) sub' (by decide)
  · exact sound deg 3 13 _ sub' cert_12
  · exact good_sound (a := 32888) (b := 4999) sub' (by decide)
  · exact good_sound (a := 32888) (b := 4999) sub' (by decide)
  · exact good_sound (a := 32888) (b := 4999) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35450) (b := 5509) sub' (by decide)
  · exact good_sound (a := 35962) (b := 4997) sub' (by decide)
  · exact good_sound (a := 34936) (b := 5509) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_13
  · exact good_sound (a := 41080) (b := 5509) sub' (by decide)
  · exact good_sound (a := 49272) (b := 5509) sub' (by decide)
  · exact good_sound (a := 32888) (b := 4999) sub' (by decide)
  · exact good_sound (a := 98424) (b := 5509) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 297082) (b := 5509) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact good_sound (a := 18458) (b := 5509) sub' (by decide)
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact good_sound (a := 16408) (b := 5509) sub' (by decide)
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 18970) (b := 5509) sub' (by decide)
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact good_sound (a := 18456) (b := 5509) sub' (by decide)
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact good_sound (a := 24600) (b := 5509) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 338282) (b := 185493) sub' (by decide)
  · exact good_sound (a := 305514) (b := 218261) sub' (by decide)
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact good_sound (a := 280602) (b := 5509) sub' (by decide)

private def g_s11 : Graph := extend g_0 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 9 (extend g_s11 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 8 (extend g_s11 16 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 22 (extend g_s11 16 12) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 16 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 7 (extend g_s12 17 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 6 (extend g_s12 17 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 5 (extend g_s12 17 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 239658) (b := 21973) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_19
  · exact good_sound (a := 229432) (b := 7557) sub' (by decide)
  · exact good_sound (a := 229432) (b := 7557) sub' (by decide)
  · exact good_sound (a := 17247) (b := 196768) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_20
  · exact good_sound (a := 33663) (b := 131200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 240170) (b := 21973) sub' (by decide)
  · exact good_sound (a := 240682) (b := 21461) sub' (by decide)
  · exact good_sound (a := 239656) (b := 21973) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_21
  · exact good_sound (a := 17247) (b := 204960) sub' (by decide)
  · exact good_sound (a := 245816) (b := 7557) sub' (by decide)
  · exact good_sound (a := 66431) (b := 163968) sub' (by decide)
  · exact good_sound (a := 33663) (b := 196736) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 501802) (b := 21973) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 9 _ sub' cert_16
  · exact good_sound (a := 108586) (b := 152789) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_17
  · exact good_sound (a := 98360) (b := 138373) sub' (by decide)
  · exact good_sound (a := 98360) (b := 138373) sub' (by decide)
  · exact good_sound (a := 98360) (b := 138373) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 370986) (b := 152789) sub' (by decide)
  · exact good_sound (a := 109098) (b := 152789) sub' (by decide)
  · exact good_sound (a := 109610) (b := 152277) sub' (by decide)
  · exact good_sound (a := 108584) (b := 152789) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_18
  · exact good_sound (a := 106552) (b := 138373) sub' (by decide)
  · exact good_sound (a := 114744) (b := 138373) sub' (by decide)
  · exact good_sound (a := 98360) (b := 138373) sub' (by decide)
  · exact absurd rfl hne
  · exact node_12 deg sub'
  · exact good_sound (a := 370730) (b := 152789) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 4 (extend g_0 12 14) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_0 12 18

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 3 (extend g_s13 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 1 (extend g_s13 16 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 22 (extend g_s13 16 12) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 16 17

private def g_s15 : Graph := extend g_s14 8 17

private def g_s16 : Graph := extend g_s15 6 17

private def g_s17 : Graph := extend g_s16 7 3

private def g_s18 : Graph := extend g_s17 14 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 0 (extend g_s18 17 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 20 (extend g_s18 17 12) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 166010) (b := 267653) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_26
  · exact good_sound (a := 163960) (b := 267653) sub' (by decide)
  · exact good_sound (a := 163960) (b := 267653) sub' (by decide)
  · exact good_sound (a := 17247) (b := 196768) sub' (by decide)
  · exact good_sound (a := 17183) (b := 131264) sub' (by decide)
  · exact good_sound (a := 33663) (b := 131200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 166522) (b := 267653) sub' (by decide)
  · exact good_sound (a := 167034) (b := 267141) sub' (by decide)
  · exact good_sound (a := 166008) (b := 267653) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_27
  · exact good_sound (a := 17247) (b := 204960) sub' (by decide)
  · exact good_sound (a := 180344) (b := 267653) sub' (by decide)
  · exact good_sound (a := 66431) (b := 163968) sub' (by decide)
  · exact good_sound (a := 33663) (b := 196736) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 436330) (b := 21909) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16927) (b := 131456) sub' (by decide)
  · exact good_sound (a := 16414) (b := 131456) sub' (by decide)
  · exact good_sound (a := 16412) (b := 131456) sub' (by decide)
  · exact good_sound (a := 16408) (b := 131456) sub' (by decide)
  · exact good_sound (a := 16408) (b := 131456) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 16926) (b := 131456) sub' (by decide)
  · exact good_sound (a := 17438) (b := 131456) sub' (by decide)
  · exact good_sound (a := 18456) (b := 131456) sub' (by decide)
  · exact good_sound (a := 20504) (b := 131456) sub' (by decide)
  · exact good_sound (a := 24600) (b := 131456) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 338282) (b := 185493) sub' (by decide)
  · exact good_sound (a := 305514) (b := 218261) sub' (by decide)
  · exact good_sound (a := 305514) (b := 152725) sub' (by decide)
  · exact good_sound (a := 279071) (b := 131456) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164216) (b := 267397) sub' (by decide)
  · exact good_sound (a := 164216) (b := 266374) sub' (by decide)
  · exact good_sound (a := 164216) (b := 266374) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 238127) (b := 16592) sub' (by decide)
  · exact good_sound (a := 17247) (b := 65696) sub' (by decide)
  · exact good_sound (a := 229951) (b := 192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 240683) (b := 21204) sub' (by decide)
  · exact good_sound (a := 240171) (b := 21716) sub' (by decide)
  · exact good_sound (a := 237864) (b := 22740) sub' (by decide)
  · exact good_sound (a := 238127) (b := 20688) sub' (by decide)
  · exact good_sound (a := 17247) (b := 73888) sub' (by decide)
  · exact good_sound (a := 229951) (b := 16576) sub' (by decide)
  · exact good_sound (a := 66431) (b := 32896) sub' (by decide)
  · exact good_sound (a := 33663) (b := 65664) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 164216) (b := 267397) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33407) (b := 131456) sub' (by decide)
  · exact good_sound (a := 32894) (b := 131456) sub' (by decide)
  · exact good_sound (a := 32892) (b := 131456) sub' (by decide)
  · exact good_sound (a := 32888) (b := 267143) sub' (by decide)
  · exact good_sound (a := 32888) (b := 267143) sub' (by decide)
  · exact good_sound (a := 32888) (b := 267143) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33406) (b := 131456) sub' (by decide)
  · exact good_sound (a := 33918) (b := 131456) sub' (by decide)
  · exact good_sound (a := 34936) (b := 131456) sub' (by decide)
  · exact good_sound (a := 36984) (b := 131456) sub' (by decide)
  · exact good_sound (a := 41080) (b := 131456) sub' (by decide)
  · exact good_sound (a := 49272) (b := 131456) sub' (by decide)
  · exact good_sound (a := 32888) (b := 267143) sub' (by decide)
  · exact good_sound (a := 98424) (b := 131456) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 295551) (b := 131456) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 35194) (b := 398469) sub' (by decide)
  · exact good_sound (a := 240171) (b := 20948) sub' (by decide)
  · exact good_sound (a := 33144) (b := 397959) sub' (by decide)
  · exact good_sound (a := 33144) (b := 397959) sub' (by decide)
  · exact good_sound (a := 33144) (b := 397959) sub' (by decide)
  · exact good_sound (a := 33144) (b := 397959) sub' (by decide)
  · exact good_sound (a := 229951) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35706) (b := 398469) sub' (by decide)
  · exact good_sound (a := 240171) (b := 21972) sub' (by decide)
  · exact good_sound (a := 35192) (b := 398469) sub' (by decide)
  · exact good_sound (a := 238127) (b := 20944) sub' (by decide)
  · exact good_sound (a := 41336) (b := 398469) sub' (by decide)
  · exact good_sound (a := 229951) (b := 16832) sub' (by decide)
  · exact good_sound (a := 33144) (b := 397959) sub' (by decide)
  · exact good_sound (a := 98680) (b := 398469) sub' (by decide)
  · exact node_15 deg sub'
  · exact absurd (by decide) hn

private theorem node_13 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 3 _ sub' cert_23
  · exact good_sound (a := 100410) (b := 398469) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_24
  · exact good_sound (a := 98360) (b := 398469) sub' (by decide)
  · exact good_sound (a := 98360) (b := 398469) sub' (by decide)
  · exact good_sound (a := 98360) (b := 398469) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 370986) (b := 152789) sub' (by decide)
  · exact good_sound (a := 100922) (b := 398469) sub' (by decide)
  · exact good_sound (a := 101434) (b := 397957) sub' (by decide)
  · exact good_sound (a := 100408) (b := 398469) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_25
  · exact good_sound (a := 106552) (b := 398469) sub' (by decide)
  · exact good_sound (a := 114744) (b := 398469) sub' (by decide)
  · exact good_sound (a := 98360) (b := 398469) sub' (by decide)
  · exact absurd rfl hne
  · exact node_14 deg sub'
  · exact good_sound (a := 370730) (b := 152789) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 297338) (b := 136325) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 297338) (b := 136325) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 280922) (b := 201893) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_8
  · exact good_sound (a := 297338) (b := 136325) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 297338) (b := 135813) sub' (by decide)
  · exact good_sound (a := 297338) (b := 136325) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 280922) (b := 210085) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_22
  · exact good_sound (a := 330106) (b := 169093) sub' (by decide)
  · exact good_sound (a := 297338) (b := 201861) sub' (by decide)
  · exact good_sound (a := 297338) (b := 136325) sub' (by decide)
  · exact node_13 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29303

theorem PEqualNP.Outside.L_lib_29303 :
  let N : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [15, 16], [7, 8], [8, 17], [0, 18], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 16], [6, 7], [0, 8], [0, 1]]
  ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29303.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

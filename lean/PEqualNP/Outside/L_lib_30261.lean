import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30261

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 10 ∧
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
  a.testBit 2 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 59, 25, 59, 60, 61, 62, 59, 63, 64, 59, 40, 59]), (2, [65, 2, 0, 0, 3, 66, 6, 67, 68, 69, 0, 70, 71, 7, 72, 20]), (9, [73, 0, 0, 73, 73, 73, 73, 73, 73, 0, 73, 73, 73, 73, 73, 73]), (12, [4, 74, 75, 75, 0, 0, 76, 77, 78, 79, 80, 81, 0, 82, 5, 83]), (14, [0, 84, 85, 85, 86, 85, 0, 87, 88, 89, 86, 85, 90, 86, 0, 91]), (5, [92, 93, 94, 94, 95, 0, 0, 96, 97, 98, 95, 94, 99, 95, 0, 100]), (14, [0, 101, 85, 85, 102, 85, 0, 87, 88, 89, 102, 85, 90, 102, 0, 103]), (14, [0, 104, 85, 85, 105, 85, 0, 87, 88, 89, 105, 85, 90, 8, 0, 106]), (4, [107, 107, 9, 108, 0, 0, 109, 107, 107, 107, 110, 111, 112, 0, 19, 113]), (10, [114, 114, 10, 0, 0, 115, 116, 114, 114, 114, 0, 117, 118, 115, 115, 119]), (5, [11, 120, 94, 94, 121, 0, 0, 96, 97, 98, 121, 94, 99, 15, 0, 122]), (12, [86, 123, 75, 75, 0, 0, 124, 77, 78, 79, 125, 81, 0, 12, 126, 127]), (15, [0, 0, 128, 128, 129, 13, 129, 130, 131, 132, 129, 128, 133, 129, 134, 0]), (13, [135, 135, 136, 137, 138, 0, 0, 135, 135, 135, 138, 137, 139, 0, 140, 14]), (6, [0, 141, 142, 142, 143, 142, 0, 144, 145, 146, 143, 142, 147, 143, 148, 0]), (12, [86, 123, 75, 75, 0, 0, 124, 77, 78, 79, 149, 81, 0, 16, 95, 127]), (13, [150, 17, 136, 137, 151, 0, 0, 152, 153, 154, 151, 137, 155, 0, 156, 18]), (15, [0, 0, 135, 135, 157, 135, 135, 158, 159, 160, 157, 135, 161, 157, 162, 0]), (6, [0, 141, 142, 142, 163, 142, 0, 144, 145, 146, 163, 142, 164, 163, 165, 0]), (5, [166, 120, 167, 167, 121, 0, 0, 168, 169, 170, 121, 167, 171, 172, 0, 122]), (6, [0, 173, 21, 174, 163, 174, 0, 175, 176, 177, 163, 178, 179, 163, 174, 0]), (9, [180, 0, 0, 180, 180, 180, 180, 180, 180, 0, 180, 180, 180, 180, 180, 22]), (13, [142, 142, 23, 181, 182, 0, 0, 142, 142, 142, 182, 183, 184, 0, 185, 142]), (14, [0, 186, 85, 85, 187, 85, 0, 87, 88, 89, 187, 85, 90, 187, 0, 24]), (15, [0, 0, 188, 189, 157, 189, 157, 190, 191, 192, 157, 189, 193, 157, 189, 0]), (2, [65, 26, 0, 0, 27, 66, 28, 67, 68, 69, 0, 70, 71, 30, 72, 34]), (9, [73, 0, 0, 73, 73, 73, 73, 73, 73, 0, 73, 73, 73, 73, 73, 73]), (12, [194, 74, 75, 75, 0, 0, 76, 77, 78, 79, 80, 81, 0, 82, 195, 83]), (14, [0, 101, 29, 102, 102, 102, 0, 196, 197, 198, 102, 102, 102, 102, 0, 103]), (9, [199, 0, 0, 200, 199, 200, 199, 199, 199, 0, 199, 201, 202, 199, 200, 199]), (12, [194, 203, 75, 75, 0, 0, 204, 77, 78, 79, 205, 81, 0, 31, 195, 206]), (13, [207, 32, 136, 137, 151, 0, 0, 152, 153, 154, 151, 137, 155, 0, 208, 33])]
private def br_1 : List (Nat × List Nat) := [(15, [0, 0, 128, 128, 157, 209, 157, 130, 131, 132, 157, 128, 193, 157, 209, 0]), (6, [0, 210, 211, 211, 163, 212, 0, 213, 214, 215, 163, 211, 179, 163, 212, 0]), (6, [0, 173, 35, 174, 163, 174, 0, 175, 176, 177, 163, 178, 179, 163, 174, 0]), (9, [180, 0, 0, 180, 180, 180, 180, 180, 180, 0, 180, 180, 180, 180, 180, 36]), (12, [194, 216, 75, 75, 0, 0, 217, 77, 78, 79, 218, 81, 0, 219, 195, 37]), (13, [220, 221, 38, 181, 182, 0, 0, 220, 220, 220, 182, 183, 222, 0, 223, 220]), (14, [0, 186, 199, 199, 127, 199, 0, 224, 225, 226, 127, 199, 227, 127, 0, 39]), (15, [0, 0, 188, 228, 157, 229, 157, 190, 191, 192, 157, 228, 193, 157, 230, 0]), (2, [65, 41, 0, 0, 42, 66, 44, 67, 68, 69, 0, 70, 71, 45, 72, 52]), (9, [73, 0, 0, 73, 73, 73, 73, 73, 73, 0, 73, 73, 73, 73, 73, 73]), (12, [194, 74, 75, 75, 0, 0, 76, 77, 78, 79, 80, 81, 0, 82, 43, 83]), (5, [231, 93, 167, 167, 95, 0, 0, 168, 169, 170, 95, 167, 171, 95, 0, 100]), (5, [231, 232, 167, 167, 233, 0, 0, 168, 169, 170, 233, 167, 171, 233, 0, 234]), (5, [231, 120, 167, 167, 121, 0, 0, 168, 169, 170, 121, 167, 171, 46, 0, 122]), (4, [172, 172, 47, 235, 0, 0, 172, 172, 172, 172, 236, 237, 238, 0, 172, 172]), (10, [239, 239, 48, 0, 0, 115, 239, 239, 239, 239, 0, 117, 118, 115, 239, 239]), (12, [194, 240, 75, 75, 0, 0, 241, 77, 78, 79, 149, 81, 0, 49, 95, 242]), (13, [207, 50, 136, 137, 151, 0, 0, 152, 153, 154, 151, 137, 155, 0, 243, 51]), (15, [0, 0, 244, 244, 157, 244, 244, 245, 246, 247, 157, 244, 248, 157, 209, 0]), (6, [0, 210, 185, 185, 163, 185, 0, 249, 250, 251, 163, 185, 252, 163, 212, 0]), (5, [231, 253, 167, 167, 254, 0, 0, 168, 169, 170, 254, 167, 171, 254, 0, 53]), (6, [0, 255, 54, 174, 163, 174, 0, 256, 257, 258, 163, 178, 179, 163, 259, 0]), (9, [260, 0, 0, 180, 260, 180, 260, 260, 260, 0, 260, 261, 262, 260, 263, 55]), (12, [194, 216, 75, 75, 0, 0, 217, 77, 78, 79, 218, 81, 0, 219, 264, 56]), (13, [185, 185, 57, 181, 182, 0, 0, 185, 185, 185, 182, 183, 265, 0, 185, 185]), (14, [0, 186, 199, 199, 127, 199, 0, 224, 225, 226, 127, 199, 227, 127, 0, 58]), (15, [0, 0, 188, 266, 157, 266, 157, 190, 191, 192, 157, 266, 193, 157, 267, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(18605, 42066), (18733, 42706), (18605, 42834), (18605, 42578), (20653, 44114), (18605, 46162), (133, 64634), (16549, 48218), (132, 65403), (260, 65275), (516, 65019), (18597, 46170), (20645, 44122), (16517, 48250), (6, 65529), (245, 7178), (4108, 59379), (16565, 40010), (6284, 59251), (6412, 59123), (6668, 58867), (245, 7176), (6156, 59379), (16565, 48202), (245, 39946), (8405, 23594), (18476, 42963), (6285, 25648), (18604, 42835), (18732, 42707), (18988, 42451), (22572, 42963)]
private def lf_1 : List (Nat × Nat) := [(8405, 56362), (181, 56394), (8405, 7210), (2092, 42963), (22669, 9264), (2220, 42835), (2348, 42707), (2604, 42451), (6188, 42963), (8405, 39978), (197, 31802), (197, 31800), (197, 64570), (8389, 23610), (8389, 23608), (8389, 56378), (26668, 1939), (24612, 7192), (26668, 34771), (2285, 1040), (4333, 3088), (2285, 5136), (26668, 34707), (2076, 1923), (2076, 59363), (2076, 34755), (4124, 61411), (2076, 63459), (2076, 34691), (8389, 7226), (8389, 7224), (8389, 39994)]
private def lf_2 : List (Nat × Nat) := [(6158, 25648), (6349, 25648), (24612, 7176), (8357, 56394), (38926, 25648), (47180, 18355), (2221, 42064), (47308, 18227), (47436, 18099), (47692, 17843), (2221, 46160), (2221, 58448), (34924, 10131), (8196, 57339), (14348, 51187), (2221, 9232), (2221, 13328), (2221, 25616), (41093, 23674), (2156, 42899), (2221, 9296), (2284, 42771), (2412, 42643), (2668, 42387), (2221, 13392), (2221, 25680), (8228, 7176), (8325, 56442), (2285, 9232), (14476, 51059), (14604, 50931), (14860, 50675)]
private def lf_3 : List (Nat × Nat) := [(2285, 13328), (2285, 25616), (18605, 42064), (35052, 10003), (35180, 9875), (35436, 9619), (39020, 10131), (51308, 10131), (18605, 9296), (6252, 42899), (18540, 42899), (8357, 56410), (2092, 59347), (2220, 59219), (2348, 59091), (2604, 58835), (6188, 59347), (10284, 51155), (32901, 31866), (32774, 31864), (33029, 32506), (32901, 32634), (32901, 32378), (20653, 11344), (18605, 13392), (32774, 32761), (32774, 15384), (2156, 9232), (4204, 11280), (2156, 13328), (2156, 59283), (18478, 42961)]
private def lf_4 : List (Nat × Nat) := [(32774, 31800), (32772, 32763), (51244, 10195), (18733, 42704), (18605, 42832), (18605, 42576), (18605, 46160), (6285, 58482), (22669, 42098), (325, 32442), (197, 32570), (197, 32314), (18476, 42961), (32838, 32697), (20524, 45009), (18476, 47057), (8421, 7178), (24741, 40010), (8421, 7176), (8421, 39946), (14477, 50290), (30861, 33906), (14350, 50288), (47245, 17522), (14412, 18355), (47118, 17520), (14540, 18227), (14668, 18099), (14924, 17843), (6158, 59377), (6220, 59315), (32774, 7176)]
private def lf_5 : List (Nat × Nat) := [(14412, 51123), (2156, 42897), (32901, 15386), (2156, 46993), (2156, 59281), (18604, 42833), (18732, 42705), (39053, 26162), (22572, 42961), (38924, 26611), (49188, 16347), (55308, 10227), (2221, 58450), (197, 15418), (197, 15416), (197, 48186), (8228, 7192), (10284, 1040), (12332, 3088), (10284, 5136), (2076, 51139), (6158, 9264), (6349, 9264), (38926, 9264), (24709, 40058), (34924, 26515), (35052, 26387), (35180, 26259), (35436, 26003), (39020, 26515), (2284, 59155), (2412, 59027)]
private def lf_6 : List (Nat × Nat) := [(2668, 58771), (6252, 59283), (32901, 15418), (32774, 15416), (34989, 25682), (35117, 26322), (34989, 26450), (34989, 26194), (34862, 25680), (34862, 10193), (36910, 12241), (34862, 14289), (34862, 26577), (22604, 42929), (2156, 63379), (34860, 26579), (49156, 16379)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 59 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 59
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

private def g_s1 : Graph := extend g_0 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 3 (extend g_s1 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_s1 2 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 13

private def g_s3 : Graph := extend g_s2 14 13

private def g_s4 : Graph := extend g_s3 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 10 (extend g_s4 10 2) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2076) (b := 1923) sub' (by decide)
  · exact good_sound (a := 2076) (b := 1923) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2076) (b := 59363) sub' (by decide)
  · exact good_sound (a := 2076) (b := 34755) sub' (by decide)
  · exact good_sound (a := 2076) (b := 1923) sub' (by decide)
  · exact good_sound (a := 2076) (b := 1923) sub' (by decide)
  · exact good_sound (a := 2076) (b := 1923) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4124) (b := 61411) sub' (by decide)
  · exact good_sound (a := 2076) (b := 63459) sub' (by decide)
  · exact good_sound (a := 2076) (b := 59363) sub' (by decide)
  · exact good_sound (a := 2076) (b := 59363) sub' (by decide)
  · exact good_sound (a := 2076) (b := 34691) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 19 (extend g_s3 4 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26668) (b := 1939) sub' (by decide)
  · exact good_sound (a := 26668) (b := 1939) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 24612) (b := 7192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 26668) (b := 34771) sub' (by decide)
  · exact good_sound (a := 26668) (b := 1939) sub' (by decide)
  · exact good_sound (a := 26668) (b := 1939) sub' (by decide)
  · exact good_sound (a := 26668) (b := 1939) sub' (by decide)
  · exact good_sound (a := 2285) (b := 1040) sub' (by decide)
  · exact good_sound (a := 4333) (b := 3088) sub' (by decide)
  · exact good_sound (a := 2285) (b := 5136) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 19 _ sub' cert_4
  · exact good_sound (a := 26668) (b := 34707) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8389) (b := 23610) sub' (by decide)
  · exact good_sound (a := 18476) (b := 42963) sub' (by decide)
  · exact good_sound (a := 18476) (b := 42963) sub' (by decide)
  · exact good_sound (a := 8389) (b := 23608) sub' (by decide)
  · exact good_sound (a := 18476) (b := 42963) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18604) (b := 42835) sub' (by decide)
  · exact good_sound (a := 18732) (b := 42707) sub' (by decide)
  · exact good_sound (a := 18988) (b := 42451) sub' (by decide)
  · exact good_sound (a := 8389) (b := 23608) sub' (by decide)
  · exact good_sound (a := 18476) (b := 42963) sub' (by decide)
  · exact good_sound (a := 22572) (b := 42963) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 8389) (b := 56378) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 20 (extend g_s1 2 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 64634) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 3 _ sub' cert_1
  · exact good_sound (a := 16549) (b := 48218) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact good_sound (a := 132) (b := 65403) sub' (by decide)
  · exact good_sound (a := 260) (b := 65275) sub' (by decide)
  · exact good_sound (a := 516) (b := 65019) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18597) (b := 46170) sub' (by decide)
  · exact good_sound (a := 20645) (b := 44122) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 16517) (b := 48250) sub' (by decide)
  · exact sound deg 6 20 _ sub' cert_5

private def g_s5 : Graph := extend g_0 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 26 (extend g_s5 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 27 (extend g_s5 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 28 (extend g_s5 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 30 (extend g_s5 2 13) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 2 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 35 (extend g_s6 6 2) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 32901) (b := 31866) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_10
  · exact good_sound (a := 32774) (b := 31864) sub' (by decide)
  · exact good_sound (a := 18605) (b := 9296) sub' (by decide)
  · exact good_sound (a := 32774) (b := 31864) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 33029) (b := 32506) sub' (by decide)
  · exact good_sound (a := 32901) (b := 32634) sub' (by decide)
  · exact good_sound (a := 32901) (b := 32378) sub' (by decide)
  · exact good_sound (a := 18605) (b := 9296) sub' (by decide)
  · exact good_sound (a := 20653) (b := 11344) sub' (by decide)
  · exact good_sound (a := 18605) (b := 13392) sub' (by decide)
  · exact good_sound (a := 18605) (b := 9296) sub' (by decide)
  · exact good_sound (a := 32774) (b := 31864) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 64634) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_6
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 27 _ sub' cert_7
  · exact good_sound (a := 16549) (b := 48218) sub' (by decide)
  · exact sound deg 3 28 _ sub' cert_8
  · exact good_sound (a := 132) (b := 65403) sub' (by decide)
  · exact good_sound (a := 260) (b := 65275) sub' (by decide)
  · exact good_sound (a := 516) (b := 65019) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18597) (b := 46170) sub' (by decide)
  · exact good_sound (a := 20645) (b := 44122) sub' (by decide)
  · exact sound deg 4 30 _ sub' cert_9
  · exact good_sound (a := 16517) (b := 48250) sub' (by decide)
  · exact node_6 deg sub'

private def g_s7 : Graph := extend g_0 1 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 41 (extend g_s7 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 42 (extend g_s7 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 44 (extend g_s7 2 6) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 46 (extend g_s8 5 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2221) (b := 58450) sub' (by decide)
  · exact good_sound (a := 8389) (b := 7226) sub' (by decide)
  · exact good_sound (a := 2092) (b := 59347) sub' (by decide)
  · exact good_sound (a := 2092) (b := 59347) sub' (by decide)
  · exact good_sound (a := 8389) (b := 7224) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2220) (b := 59219) sub' (by decide)
  · exact good_sound (a := 2348) (b := 59091) sub' (by decide)
  · exact good_sound (a := 2604) (b := 58835) sub' (by decide)
  · exact good_sound (a := 8389) (b := 7224) sub' (by decide)
  · exact good_sound (a := 2092) (b := 59347) sub' (by decide)
  · exact good_sound (a := 6188) (b := 59347) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact good_sound (a := 8389) (b := 39994) sub' (by decide)

private def g_s9 : Graph := extend g_s7 2 15

private def g_s10 : Graph := extend g_s9 5 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 54 (extend g_s10 6 2) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 34989) (b := 25682) sub' (by decide)
  · exact sound deg 6 54 _ sub' cert_15
  · exact good_sound (a := 32774) (b := 31864) sub' (by decide)
  · exact good_sound (a := 18605) (b := 9296) sub' (by decide)
  · exact good_sound (a := 32774) (b := 31864) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35117) (b := 26322) sub' (by decide)
  · exact good_sound (a := 34989) (b := 26450) sub' (by decide)
  · exact good_sound (a := 34989) (b := 26194) sub' (by decide)
  · exact good_sound (a := 18605) (b := 9296) sub' (by decide)
  · exact good_sound (a := 20653) (b := 11344) sub' (by decide)
  · exact good_sound (a := 18605) (b := 13392) sub' (by decide)
  · exact good_sound (a := 18605) (b := 9296) sub' (by decide)
  · exact good_sound (a := 34862) (b := 25680) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2221) (b := 58450) sub' (by decide)
  · exact good_sound (a := 32901) (b := 15418) sub' (by decide)
  · exact good_sound (a := 2092) (b := 59347) sub' (by decide)
  · exact good_sound (a := 2092) (b := 59347) sub' (by decide)
  · exact good_sound (a := 32774) (b := 15416) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2220) (b := 59219) sub' (by decide)
  · exact good_sound (a := 2348) (b := 59091) sub' (by decide)
  · exact good_sound (a := 2604) (b := 58835) sub' (by decide)
  · exact good_sound (a := 32774) (b := 15416) sub' (by decide)
  · exact good_sound (a := 2092) (b := 59347) sub' (by decide)
  · exact good_sound (a := 6188) (b := 59347) sub' (by decide)
  · exact good_sound (a := 32774) (b := 15416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_10 deg sub'

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 64634) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 42 _ sub' cert_12
  · exact good_sound (a := 16549) (b := 48218) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_13
  · exact good_sound (a := 132) (b := 65403) sub' (by decide)
  · exact good_sound (a := 260) (b := 65275) sub' (by decide)
  · exact good_sound (a := 516) (b := 65019) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18597) (b := 46170) sub' (by decide)
  · exact good_sound (a := 20645) (b := 44122) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 16517) (b := 48250) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18605) (b := 42066) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 18605) (b := 42066) sub' (by decide)
  · exact good_sound (a := 18733) (b := 42706) sub' (by decide)
  · exact good_sound (a := 18605) (b := 42834) sub' (by decide)
  · exact good_sound (a := 18605) (b := 42578) sub' (by decide)
  · exact good_sound (a := 18605) (b := 42066) sub' (by decide)
  · exact good_sound (a := 20653) (b := 44114) sub' (by decide)
  · exact good_sound (a := 18605) (b := 46162) sub' (by decide)
  · exact good_sound (a := 18605) (b := 42066) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 18605) (b := 42066) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30261

theorem PEqualNP.Outside.L_lib_30261 : let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30261.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

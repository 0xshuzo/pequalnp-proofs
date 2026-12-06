import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30434

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [6, 7], [7, 19], [8, 20], [9, 21], [22, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 23], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 6 ∧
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
  a.testBit 3 && b.testBit 6 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 38, 2, 39, 3, 0, 0, 0, 40, 25, 41, 42, 43, 44, 45, 26, 39, 46, 47, 48, 37, 49, 50, 51]), (23, [0, 52, 53, 54, 55, 54, 56, 56, 56, 56, 0, 57, 58, 59, 60, 61, 54, 62, 63, 56, 56, 56, 56, 0]), (12, [64, 0, 0, 65, 66, 65, 64, 64, 64, 64, 64, 64, 0, 67, 68, 69, 65, 70, 71, 64, 64, 64, 64, 64]), (12, [72, 0, 0, 65, 4, 65, 72, 72, 72, 72, 72, 72, 0, 67, 68, 17, 65, 73, 74, 72, 72, 72, 72, 72]), (23, [0, 52, 75, 54, 5, 54, 76, 76, 76, 76, 0, 77, 78, 79, 80, 81, 54, 82, 83, 76, 76, 76, 76, 0]), (20, [84, 85, 86, 87, 6, 87, 88, 88, 0, 0, 89, 90, 91, 92, 93, 94, 87, 95, 96, 88, 0, 97, 98, 99]), (7, [100, 101, 102, 103, 7, 103, 104, 0, 0, 12, 105, 106, 107, 108, 109, 110, 103, 111, 112, 104, 0, 113, 114, 115]), (14, [116, 116, 0, 0, 117, 8, 116, 116, 116, 116, 116, 116, 116, 116, 0, 118, 11, 119, 120, 116, 116, 116, 116, 116]), (15, [121, 121, 121, 0, 0, 9, 121, 121, 121, 121, 121, 121, 121, 121, 121, 0, 10, 122, 123, 121, 121, 121, 121, 121]), (18, [124, 125, 126, 127, 127, 0, 0, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 0, 139, 140, 141, 142, 143]), (16, [144, 144, 144, 145, 0, 0, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 0, 146, 147, 144, 144, 144, 144, 144]), (16, [148, 148, 149, 145, 0, 0, 148, 148, 148, 148, 148, 148, 148, 148, 148, 150, 0, 151, 152, 148, 148, 148, 148, 148]), (14, [116, 116, 0, 0, 153, 13, 116, 116, 116, 116, 116, 116, 116, 116, 0, 154, 16, 119, 120, 116, 116, 116, 116, 116]), (15, [121, 121, 121, 0, 0, 14, 121, 121, 121, 121, 121, 121, 121, 121, 121, 0, 15, 122, 123, 121, 121, 121, 121, 121]), (18, [124, 125, 126, 127, 127, 0, 0, 155, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 0, 139, 140, 141, 142, 143]), (16, [144, 144, 144, 145, 0, 0, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 0, 146, 147, 144, 144, 144, 144, 144]), (16, [148, 148, 149, 145, 0, 0, 148, 148, 148, 148, 148, 148, 148, 148, 148, 150, 0, 151, 152, 148, 148, 148, 148, 148]), (2, [156, 156, 0, 0, 157, 18, 156, 156, 156, 156, 156, 156, 156, 156, 156, 0, 20, 158, 159, 156, 156, 156, 156, 156]), (18, [160, 161, 19, 162, 162, 0, 0, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 0, 174, 175, 176, 177, 178]), (14, [116, 116, 0, 0, 117, 126, 116, 116, 116, 116, 116, 116, 116, 116, 0, 118, 179, 180, 120, 116, 116, 116, 116, 116]), (3, [181, 182, 183, 0, 0, 184, 21, 185, 186, 187, 188, 189, 190, 191, 192, 193, 0, 194, 195, 196, 197, 198, 199, 200]), (16, [201, 201, 201, 145, 0, 0, 201, 201, 201, 201, 201, 201, 201, 201, 201, 22, 0, 202, 203, 201, 201, 201, 201, 201]), (14, [116, 116, 0, 0, 204, 204, 116, 116, 116, 116, 116, 116, 116, 116, 0, 118, 23, 119, 120, 116, 116, 116, 116, 116]), (15, [144, 144, 144, 0, 0, 24, 144, 144, 144, 144, 144, 144, 144, 144, 144, 0, 144, 146, 147, 144, 144, 144, 144, 144]), (18, [205, 206, 207, 208, 208, 0, 0, 209, 210, 211, 212, 213, 214, 215, 216, 217, 137, 218, 0, 219, 220, 221, 222, 223]), (20, [224, 85, 225, 87, 226, 87, 227, 227, 0, 0, 228, 229, 230, 92, 93, 231, 87, 232, 233, 227, 0, 234, 235, 99]), (12, [236, 0, 0, 65, 237, 65, 236, 236, 236, 236, 236, 236, 0, 67, 68, 27, 65, 238, 239, 236, 236, 236, 236, 236]), (23, [0, 52, 240, 54, 241, 54, 242, 242, 242, 242, 0, 243, 78, 79, 80, 28, 54, 244, 245, 242, 242, 242, 242, 0]), (20, [246, 85, 247, 87, 248, 87, 249, 249, 0, 0, 250, 251, 252, 92, 93, 29, 87, 253, 254, 249, 0, 255, 256, 99]), (2, [257, 257, 0, 0, 258, 30, 257, 257, 257, 257, 257, 257, 257, 257, 257, 0, 32, 259, 260, 257, 257, 257, 257, 257]), (18, [160, 161, 31, 162, 162, 0, 0, 261, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 0, 174, 262, 176, 177, 263]), (14, [264, 264, 0, 0, 265, 126, 264, 264, 264, 264, 264, 264, 264, 264, 0, 118, 179, 180, 266, 264, 264, 264, 264, 264])]
private def br_1 : List (Nat × List Nat) := [(3, [267, 182, 183, 0, 0, 268, 33, 269, 270, 271, 272, 189, 273, 191, 192, 193, 0, 274, 275, 276, 277, 278, 279, 280]), (16, [281, 281, 281, 145, 0, 0, 281, 281, 281, 281, 281, 281, 281, 281, 281, 34, 0, 282, 283, 281, 281, 281, 281, 281]), (14, [264, 264, 0, 0, 204, 284, 264, 264, 264, 264, 264, 264, 264, 264, 0, 118, 35, 285, 266, 264, 264, 264, 264, 264]), (18, [286, 287, 179, 288, 288, 0, 0, 289, 290, 291, 292, 293, 294, 295, 296, 217, 36, 297, 0, 298, 299, 300, 301, 302]), (15, [303, 304, 303, 0, 0, 137, 304, 303, 304, 303, 304, 305, 306, 304, 304, 0, 304, 307, 308, 304, 303, 304, 309, 310]), (7, [311, 101, 312, 103, 313, 103, 314, 0, 0, 315, 316, 317, 318, 108, 109, 319, 103, 320, 321, 314, 0, 322, 323, 115])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(73770, 16687061), (65576, 16711639), (2172202, 14588629), (74794, 16686037), (75818, 16685013), (77866, 16682965), (73768, 16703447), (81960, 16695255), (196648, 16580567), (327720, 16449495), (2696490, 14064341), (2171946, 14588885), (4269098, 12491733), (8463402, 8297429), (13705898, 3054933), (75819, 16679892), (9503400, 3079511), (67629, 16647120), (133181, 16253888), (77867, 16681940), (75819, 16683988), (84011, 16688084), (75819, 16696276), (67629, 16679888), (264253, 16384960), (133181, 16516032), (131132, 16261057), (5313193, 3073366), (65580, 16654289), (5323433, 3065174), (5331625, 3056982), (65580, 16687057)]
private def lf_1 : List (Nat × Nat) := [(262204, 16392129), (131132, 16523201), (131128, 16261057), (262200, 16392129), (131128, 16523201), (13697708, 3022161), (131128, 16253888), (13699756, 3020113), (13709994, 3050837), (13705896, 3071319), (13714088, 3063127), (13730472, 3022161), (262200, 16384960), (131128, 16516032), (1116333, 15598416), (1122474, 15638357), (1114284, 15605585), (1114280, 15662935), (131128, 1573056), (1117357, 15598416), (1116332, 15603537), (1118380, 15598416), (1122472, 15654743), (1130664, 15646551), (1147048, 15605585), (262200, 1704128), (131128, 1835200), (3214509, 13501264), (5310637, 11404112), (9512106, 7248725), (67757, 15598416), (73898, 15638357)]
private def lf_2 : List (Nat × Nat) := [(65708, 15605585), (65704, 15662935), (131128, 524480), (68781, 15598416), (67756, 15603537), (69804, 15598416), (73896, 15654743), (82088, 15646551), (98472, 15605585), (262200, 655552), (131128, 786624), (2165933, 13501264), (4262061, 11404112), (8463530, 7248725), (131128, 16285635), (5311149, 3040594), (5311149, 3073362), (262200, 16416707), (131128, 16547779), (131128, 16318407), (262200, 16449479), (131128, 16580551), (397337, 16312294), (401434, 16293861), (393244, 16285667), (262168, 16318439), (393368, 15269735), (2499866, 14195429), (8782360, 3735015), (402458, 16292837), (395292, 16283619), (397336, 16314343)]
private def lf_3 : List (Nat × Nat) := [(401432, 16310247), (409624, 16302055), (426008, 16285667), (458776, 16318439), (393240, 16318439), (3024154, 13671141), (1441816, 15269863), (2499610, 14195685), (12976152, 3735015), (8781848, 7929831), (131128, 16383943), (65544, 16711671), (262200, 16515015), (131128, 16646087), (131128, 16351171), (65548, 16654321), (98312, 16654321), (262200, 16482243), (131128, 16613315), (4262573, 3040594), (4262573, 3073362), (1441944, 15269735), (131128, 16285639), (5348009, 3040598), (262200, 16416711), (131128, 16547783), (432153, 16279526), (401434, 16261093), (262168, 16285671), (5675673, 2647398), (2499866, 14162661), (4626969, 3696102)]
private def lf_4 : List (Nat × Nat) := [(402458, 16260069), (403482, 16259045), (430104, 16281575), (401432, 16277479), (409624, 16269287), (426008, 16285671), (458776, 16285671), (393240, 16285671), (3024154, 13638373), (5675545, 2647526), (2499610, 14162917), (4626457, 12085222), (8820761, 7890918), (393244, 16351203), (262172, 16416739), (38921, 16738294), (8202, 16752629), (12, 16687089), (5282473, 3106134), (5282441, 3106166), (2106634, 14654197), (4233737, 4154870), (9226, 16751605), (2060, 16685041), (36872, 16740343), (8200, 16769015), (16392, 16760823), (32776, 16744439), (5413545, 2975062), (5544617, 2843990), (2630922, 14129909), (5282313, 3106294)]
private def lf_5 : List (Nat × Nat) := [(2106378, 14654453), (4233225, 12543990), (8427529, 8349686), (131128, 16351175), (262200, 16482247), (131128, 16613319), (98312, 16678899), (395293, 16377826), (401434, 16359397), (393244, 16383971), (262168, 16383975), (5638813, 2745698), (2499866, 14260965), (4590109, 3794402), (402458, 16358373), (395292, 16381923), (397340, 16379875), (401432, 16375783), (409624, 16367591), (426008, 16351207), (393240, 16383975), (3024154, 13736677), (5638685, 2745826), (2499610, 14261221), (4589597, 12183522), (8783901, 7989218), (4269610, 2005205), (4270635, 1999060), (4262445, 1966288), (4327997, 1573056), (1123498, 15637333), (1124522, 15636309)]
private def lf_6 : List (Nat × Nat) := [(1126570, 15634261), (4262445, 1999056), (4459069, 1704128), (4327997, 1835200), (3220650, 13540181), (5317802, 11443029), (163896, 16261057), (98344, 16654289), (294968, 16392129), (163896, 16523201), (13697708, 3054929), (98344, 16647120), (163896, 16253888), (13699756, 3052881), (294968, 16384960), (163896, 16516032), (1116333, 15631184), (1114284, 15638353), (98344, 1966288), (163896, 1573056), (1117357, 15631184), (1116332, 15636305), (1118380, 15631184), (294968, 1704128), (163896, 1835200), (3214509, 13534032), (5310637, 11436880), (163896, 16285639), (98344, 16678871), (294968, 16416711), (163896, 16547783), (1474712, 15236967)]
private def lf_7 : List (Nat × Nat) := [(1474584, 15237095), (8814616, 7897063), (163896, 16285635), (98344, 16678867), (163896, 16547779), (2061, 16679920), (32808, 16744407), (1081480, 15695735), (4197133, 1999088), (4196877, 1999088), (3085, 16679920), (4108, 16679920), (163880, 16613335), (294952, 16482263), (4721421, 1474800), (1081352, 15695863), (6294029, 1999088), (4196365, 12485616), (8421384, 8355831), (163896, 16351175), (294968, 16482247), (163896, 16613319), (98312, 16285667), (294968, 16416707), (395293, 16345058), (401434, 16326629), (262168, 16351207), (1474712, 15302503), (2499866, 14228197), (4590109, 3761634), (402458, 16325605), (395292, 16349155)]
private def lf_8 : List (Nat × Nat) := [(397340, 16347107), (401432, 16343015), (409624, 16334823), (393240, 16351207), (3024154, 13703909), (1474584, 15302631), (2499610, 14228453), (4589597, 12150754), (8814616, 7962599), (458776, 16318407), (5376701, 2745666), (5378749, 2747714), (5376701, 2749762), (327704, 16449511), (5376701, 3007810), (9571005, 6939970), (5376701, 11134274), (5318442, 956629), (5319467, 950484), (5311277, 917712), (5376829, 524480), (3220778, 13540053), (74922, 15637333), (75946, 15636309), (77994, 15634261), (5311277, 950480), (5507901, 655552), (5376829, 786624), (2172074, 13540181), (4269226, 11443029)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 38 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 38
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
private theorem cert_0 : check 2 1 (extend g_0 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 5 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 5 4

private def g_s2 : Graph := extend g_s1 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 5 (extend g_s2 23 4) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 23 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13705898) (b := 3054933) sub' (by decide)
  · exact good_sound (a := 13697708) (b := 3022161) sub' (by decide)
  · exact good_sound (a := 9503400) (b := 3079511) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_2
  · exact good_sound (a := 9503400) (b := 3079511) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16253888) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13699756) (b := 3020113) sub' (by decide)
  · exact good_sound (a := 13709994) (b := 3050837) sub' (by decide)
  · exact good_sound (a := 13705896) (b := 3071319) sub' (by decide)
  · exact good_sound (a := 13714088) (b := 3063127) sub' (by decide)
  · exact good_sound (a := 13730472) (b := 3022161) sub' (by decide)
  · exact good_sound (a := 9503400) (b := 3079511) sub' (by decide)
  · exact good_sound (a := 262200) (b := 16384960) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16516032) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16253888) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_s1 12 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 18 (extend g_s3 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 20 (extend g_s3 2 16) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5348009) (b := 3040598) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_3
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 20 _ sub' cert_4
  · exact good_sound (a := 262200) (b := 16416711) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16547783) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16285639) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5313193) (b := 3073366) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 5313193) (b := 3073366) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5323433) (b := 3065174) sub' (by decide)
  · exact good_sound (a := 5331625) (b := 3056982) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 5313193) (b := 3073366) sub' (by decide)
  · exact good_sound (a := 262200) (b := 16392129) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16523201) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 131128) (b := 16261057) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 25 (extend g_0 5 9) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 5 15

private def g_s5 : Graph := extend g_s4 12 15

private def g_s6 : Graph := extend g_s5 23 15

private def g_s7 : Graph := extend g_s6 20 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 30 (extend g_s7 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 32 (extend g_s7 2 16) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 98344) (b := 16678871) sub' (by decide)
  · exact sound deg 3 30 _ sub' cert_6
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 32 _ sub' cert_7
  · exact good_sound (a := 294968) (b := 16416711) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16547783) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16285639) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1116333) (b := 15631184) sub' (by decide)
  · exact good_sound (a := 1122474) (b := 15638357) sub' (by decide)
  · exact good_sound (a := 1114284) (b := 15638353) sub' (by decide)
  · exact good_sound (a := 1114280) (b := 15662935) sub' (by decide)
  · exact good_sound (a := 98344) (b := 1966288) sub' (by decide)
  · exact good_sound (a := 1114280) (b := 15662935) sub' (by decide)
  · exact good_sound (a := 163896) (b := 1573056) sub' (by decide)
  · exact good_sound (a := 163896) (b := 1573056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1117357) (b := 15631184) sub' (by decide)
  · exact good_sound (a := 1116332) (b := 15636305) sub' (by decide)
  · exact good_sound (a := 1118380) (b := 15631184) sub' (by decide)
  · exact good_sound (a := 1122472) (b := 15654743) sub' (by decide)
  · exact good_sound (a := 1130664) (b := 15646551) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 1114280) (b := 15662935) sub' (by decide)
  · exact good_sound (a := 294968) (b := 1704128) sub' (by decide)
  · exact good_sound (a := 163896) (b := 1835200) sub' (by decide)
  · exact good_sound (a := 163896) (b := 1573056) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3214509) (b := 13534032) sub' (by decide)
  · exact good_sound (a := 5310637) (b := 11436880) sub' (by decide)
  · exact good_sound (a := 9512106) (b := 7248725) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 23 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13705898) (b := 3054933) sub' (by decide)
  · exact good_sound (a := 13697708) (b := 3054929) sub' (by decide)
  · exact good_sound (a := 9503400) (b := 3079511) sub' (by decide)
  · exact good_sound (a := 98344) (b := 16647120) sub' (by decide)
  · exact good_sound (a := 9503400) (b := 3079511) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16253888) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13699756) (b := 3052881) sub' (by decide)
  · exact good_sound (a := 13709994) (b := 3050837) sub' (by decide)
  · exact good_sound (a := 13705896) (b := 3071319) sub' (by decide)
  · exact good_sound (a := 13714088) (b := 3063127) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 9503400) (b := 3079511) sub' (by decide)
  · exact good_sound (a := 294968) (b := 16384960) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16516032) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16253888) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16253888) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5313193) (b := 3073366) sub' (by decide)
  · exact good_sound (a := 98344) (b := 16654289) sub' (by decide)
  · exact good_sound (a := 5313193) (b := 3073366) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5323433) (b := 3065174) sub' (by decide)
  · exact good_sound (a := 5331625) (b := 3056982) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 5313193) (b := 3073366) sub' (by decide)
  · exact good_sound (a := 294968) (b := 16392129) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16523201) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 163896) (b := 16261057) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 37 (extend g_0 5 20) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 73770) (b := 16687061) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 65576) (b := 16711639) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2172202) (b := 14588629) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_5
  · exact good_sound (a := 74794) (b := 16686037) sub' (by decide)
  · exact good_sound (a := 75818) (b := 16685013) sub' (by decide)
  · exact good_sound (a := 77866) (b := 16682965) sub' (by decide)
  · exact good_sound (a := 73768) (b := 16703447) sub' (by decide)
  · exact good_sound (a := 81960) (b := 16695255) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 65576) (b := 16711639) sub' (by decide)
  · exact good_sound (a := 196648) (b := 16580567) sub' (by decide)
  · exact good_sound (a := 327720) (b := 16449495) sub' (by decide)
  · exact good_sound (a := 2696490) (b := 14064341) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_8
  · exact good_sound (a := 2171946) (b := 14588885) sub' (by decide)
  · exact good_sound (a := 4269098) (b := 12491733) sub' (by decide)
  · exact good_sound (a := 8463402) (b := 8297429) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30434

theorem PEqualNP.Outside.L_lib_30434 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [6, 7], [7, 19], [8, 20], [9, 21], [22, 23], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [7, 8], [8, 9], [9, 10], [0, 10, 23], [0, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30434.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

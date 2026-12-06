import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30634

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 7], [7, 8], [8, 19], [20, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [8, 9], [9, 10, 21], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 18 ∧ q 0 = 21 ∧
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
  a.testBit 18 && b.testBit 21 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 18 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [1, 21, 2, 21, 0, 0, 22, 4, 23, 5, 21, 24, 25, 21, 21, 26, 27, 0, 28, 19, 29, 21, 20, 21]), (22, [0, 30, 31, 32, 33, 34, 34, 34, 34, 34, 0, 35, 36, 37, 38, 39, 40, 41, 34, 42, 34, 43, 0, 44]), (22, [0, 30, 3, 32, 33, 34, 34, 34, 34, 34, 0, 45, 46, 47, 48, 39, 40, 41, 34, 42, 34, 43, 0, 44]), (12, [49, 0, 0, 50, 51, 49, 49, 49, 49, 49, 52, 53, 0, 54, 55, 56, 57, 58, 49, 59, 49, 52, 49, 52]), (5, [60, 61, 62, 61, 63, 0, 0, 0, 64, 65, 61, 66, 67, 68, 69, 70, 71, 61, 72, 73, 74, 61, 75, 61]), (19, [76, 77, 78, 77, 79, 80, 80, 80, 0, 0, 77, 81, 82, 83, 84, 85, 86, 77, 80, 0, 6, 77, 87, 77]), (7, [88, 89, 90, 89, 91, 92, 93, 0, 0, 7, 89, 94, 95, 96, 97, 98, 99, 89, 92, 0, 13, 89, 100, 89]), (5, [101, 61, 102, 61, 103, 0, 0, 0, 104, 8, 61, 105, 106, 107, 108, 109, 110, 61, 111, 112, 113, 61, 114, 61]), (22, [0, 115, 9, 116, 10, 117, 118, 119, 120, 43, 0, 121, 122, 123, 124, 125, 126, 127, 11, 128, 12, 43, 0, 129]), (12, [52, 0, 0, 130, 131, 132, 132, 132, 132, 133, 52, 52, 0, 134, 135, 136, 137, 138, 132, 139, 132, 52, 133, 52]), (16, [140, 140, 140, 0, 0, 141, 142, 143, 144, 145, 140, 140, 140, 140, 140, 140, 0, 146, 147, 148, 149, 140, 145, 140]), (4, [150, 150, 150, 150, 0, 0, 151, 152, 153, 154, 150, 150, 150, 150, 150, 150, 150, 150, 0, 155, 156, 150, 154, 150]), (8, [157, 158, 159, 160, 161, 162, 162, 163, 0, 164, 165, 166, 167, 168, 169, 170, 171, 172, 162, 173, 0, 0, 174, 175]), (5, [101, 61, 102, 61, 103, 0, 0, 0, 64, 14, 61, 105, 106, 107, 108, 109, 110, 61, 111, 176, 177, 61, 114, 61]), (22, [0, 115, 15, 116, 16, 117, 118, 119, 120, 43, 0, 121, 122, 123, 124, 125, 126, 127, 17, 128, 18, 43, 0, 129]), (12, [52, 0, 0, 130, 131, 132, 132, 132, 132, 133, 52, 52, 0, 134, 135, 136, 137, 138, 132, 139, 132, 52, 133, 52]), (16, [140, 140, 140, 0, 0, 141, 178, 143, 179, 145, 140, 140, 140, 140, 140, 140, 0, 146, 147, 148, 180, 140, 145, 140]), (4, [150, 150, 150, 150, 0, 0, 181, 152, 182, 154, 150, 150, 150, 150, 150, 150, 150, 150, 0, 155, 183, 150, 154, 150]), (8, [157, 158, 159, 160, 161, 162, 162, 163, 0, 164, 165, 166, 167, 168, 169, 170, 171, 172, 162, 173, 0, 0, 174, 175]), (7, [184, 89, 185, 89, 186, 187, 188, 0, 0, 189, 89, 190, 191, 192, 193, 194, 195, 89, 187, 0, 196, 89, 197, 89]), (9, [198, 199, 200, 201, 202, 203, 203, 203, 203, 0, 0, 204, 205, 206, 207, 208, 209, 210, 203, 211, 203, 212, 0, 213])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(5540853, 10642442), (5016245, 11691338), (5016309, 11691274), (5542901, 10644490), (5540853, 10646538), (5573621, 10675210), (5540853, 10707978), (9839946, 6920885), (5016309, 11691018), (1346901, 6972074), (5538804, 10648587), (1355095, 6947496), (5506032, 10746895), (5506016, 10746895), (5540852, 10646539), (5542900, 10644491), (5546996, 10640395), (5555188, 10632203), (5538800, 10714127), (5571568, 10681359), (1355095, 6947488), (6030304, 10746895), (1355255, 6291968), (1346901, 15360682), (1348949, 6974122), (1346901, 6976170), (1363287, 6955688), (1355095, 6963880), (5510113, 10740750), (9741654, 6953641), (5512177, 10740750), (5538804, 10492929)]
private def lf_1 : List (Nat × Nat) := [(5512161, 10740750), (9749846, 6961833), (9741654, 6970025), (5544945, 10707982), (5577713, 10675214), (9741654, 6953633), (6036449, 10740750), (297013, 16410506), (5540821, 10642474), (294964, 16416651), (262192, 16514959), (5016277, 11691306), (4491829, 12215690), (297012, 16414603), (299060, 16412555), (303156, 16408459), (311348, 16400267), (294960, 16482191), (327728, 16449423), (262176, 16514959), (5016117, 11691402), (5540405, 11167114), (4491317, 12216202), (821493, 14837258), (5540693, 11166890), (819444, 14843403), (786672, 14941711), (786656, 14941711), (821492, 14841355), (823540, 14839307), (827636, 14835211), (835828, 14827019)]
private def lf_2 : List (Nat × Nat) := [(819440, 14908943), (852208, 14876175), (5015797, 10642954), (297205, 14837258), (5540693, 10642602), (295156, 14843403), (262384, 14941711), (262304, 14941711), (262368, 14941711), (297204, 14841355), (299252, 14839307), (303348, 14835211), (311540, 14827019), (295152, 14908943), (327920, 14876175), (4491509, 10642954), (297013, 14837258), (294964, 14843403), (262192, 14941711), (4491989, 11691306), (297012, 14841355), (299060, 14839307), (303156, 14835211), (311348, 14827019), (294960, 14908943), (327728, 14876175), (262176, 14941711), (4491989, 12215594), (4491989, 11691050), (4491317, 10642954), (1347061, 6447626), (1355255, 6423048)]
private def lf_3 : List (Nat × Nat) := [(1355223, 6292000), (1879223, 6292288), (1355127, 6816384), (1879287, 6292224), (1349109, 6449674), (1347061, 6451722), (1363447, 6431240), (1355255, 6439432), (1388023, 6455816), (1355255, 6488584), (1355255, 6423040), (1355255, 6816256), (1347061, 14836234), (9741814, 6429193), (1318385, 6521356), (1316321, 6521356), (9741814, 6298113), (9750006, 6437385), (9741814, 6445577), (1351153, 6488588), (1383921, 6455820), (9741814, 6429185), (1842657, 6521356), (5506032, 10615815), (9709018, 6396453), (4457136, 11664711), (9708922, 6920837), (4457200, 11664647), (9709050, 6396421), (9709050, 6527493), (1387975, 6292016), (9709050, 6920709)]
private def lf_4 : List (Nat × Nat) := [(4457200, 11664391), (5506016, 10746911), (4457120, 11795807), (9839978, 6920853), (4457184, 11795743), (9840106, 6396437), (9840106, 6920725), (4457184, 11795487), (305655, 7340544), (303606, 7340544), (295412, 15891979), (262648, 7340544), (262640, 15990287), (262496, 15990287), (262624, 15990287), (4492117, 12215466), (306679, 7340544), (305654, 7340544), (307702, 7340544), (303604, 15883787), (311796, 15875595), (295408, 15957519), (328176, 15924751), (393696, 7340544), (786912, 15990287), (4491765, 10642954), (8694263, 7340544), (5540565, 11167018), (5016277, 11691050), (4981424, 11664711), (4981488, 11664647), (4981488, 11664391)]
private def lf_5 : List (Nat × Nat) := [(4981408, 11795807), (4981472, 11795743), (4981472, 11795487), (297205, 16410378), (295156, 16416523), (262384, 16514831), (262304, 16514831), (262368, 16514831), (4492021, 12215562), (297204, 16414475), (299252, 16412427), (303348, 16408331), (311540, 16400139), (295152, 16482063), (327920, 16449295), (5540597, 11166986), (4491509, 12216074), (1346549, 14836746), (1346901, 2777770), (1344500, 14842891), (1355095, 2753192), (1311728, 14941199), (1311712, 14941199), (1346548, 14840843), (1348596, 14838795), (1352692, 14834699), (1360884, 14826507), (1344496, 14908431), (1377264, 14875663), (1355095, 2753184), (1836000, 14941199), (1355255, 2097664)]
private def lf_6 : List (Nat × Nat) := [(1346901, 11166378)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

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
private theorem cert_0 : check 2 1 (extend g_0 17 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 17 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 4 (extend g_0 17 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 5 (extend g_0 17 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 19 (extend g_0 17 19) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 20 (extend g_0 17 22) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 5540853) (b := 10642442) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 5540853) (b := 10642442) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5016245) (b := 11691338) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_2
  · exact good_sound (a := 5016309) (b := 11691274) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_3
  · exact good_sound (a := 5540853) (b := 10642442) sub' (by decide)
  · exact good_sound (a := 5542901) (b := 10644490) sub' (by decide)
  · exact good_sound (a := 5540853) (b := 10646538) sub' (by decide)
  · exact good_sound (a := 5540853) (b := 10642442) sub' (by decide)
  · exact good_sound (a := 5540853) (b := 10642442) sub' (by decide)
  · exact good_sound (a := 5573621) (b := 10675210) sub' (by decide)
  · exact good_sound (a := 5540853) (b := 10707978) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9839946) (b := 6920885) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_4
  · exact good_sound (a := 5016309) (b := 11691018) sub' (by decide)
  · exact good_sound (a := 5540853) (b := 10642442) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_5
  · exact good_sound (a := 5540853) (b := 10642442) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30634

theorem PEqualNP.Outside.L_lib_30634 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 18], [6, 7], [7, 8], [8, 19], [20, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6], [8, 9], [9, 10, 21], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30634.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

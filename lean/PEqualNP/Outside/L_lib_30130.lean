import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30130_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 14).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 14) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 14 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have hv := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    rw [v.property.2] at hv
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨w, hw, hb, ht⟩ := hv
    exact ⟨⟨w, hb, ht⟩, sub v.val v.property.1 w hw⟩
  let seq : ℕ → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => Classical.choose (step v))
  refine ⟨fun i => (seq i).val, rfl, ?_, fun i => (seq i).property⟩
  intro i
  exact Classical.choose_spec (step (seq i))

def good (g : Graph) (a b : ℕ) : Bool :=
  a.testBit 3 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(10, [65,65,0,0,66,67,68,69,70,71,0,72,73,65]), (6, [0,0,0,74,74,74,0,75,76,77,78,79,80,81]), (2, [87,87,0,0,88,89,90,91,92,93,94,0,95,87]), (5, [63,64,1,82,82,0,0,83,84,85,86,2,96,0]), (5, [63,97,98,82,82,0,0,83,84,85,86,99,96,0]), (10, [65,65,0,0,66,103,68,69,70,71,0,72,73,65]), (2, [87,87,0,0,88,89,90,91,92,93,94,0,95,87]), (5, [102,64,5,82,82,0,0,104,105,106,86,6,96,0]), (5, [108,109,110,111,111,0,0,112,113,114,115,87,116,0]), (5, [117,109,110,82,82,0,0,118,119,120,86,88,96,0]), (5, [123,109,110,124,124,0,0,125,126,127,86,94,128,0]), (2, [107,8,0,0,9,89,121,107,107,122,10,0,129,107]), (9, [62,0,0,3,4,100,101,62,62,0,7,11,130,62]), (10, [65,65,0,0,134,135,68,69,70,71,0,72,73,65]), (6, [0,0,13,74,74,74,0,75,76,77,78,136,80,137]), (2, [87,87,0,0,138,139,90,91,92,93,94,0,95,87]), (5, [63,133,14,82,82,0,0,83,84,85,86,15,96,0]), (5, [63,140,141,82,82,0,0,83,84,85,86,142,96,0]), (10, [65,65,0,0,134,145,68,69,70,71,0,72,73,65]), (2, [87,87,0,0,138,139,90,91,92,93,94,0,95,87]), (5, [102,133,18,82,82,0,0,104,105,106,86,19,96,0]), (5, [108,147,148,111,111,0,0,112,113,114,115,87,116,0]), (5, [117,147,148,82,82,0,0,149,150,151,86,138,96,0]), (5, [123,147,148,124,124,0,0,125,126,127,86,94,128,0]), (2, [146,21,0,0,22,139,152,146,146,153,23,0,154,146]), (9, [132,0,0,16,17,143,144,132,132,0,20,24,155,132]), (4, [61,12,61,131,0,0,25,61,61,156,157,61,0,61]), (12, [60,26,60,158,158,0,0,60,60,159,160,60,0,60]), (12, [60,162,60,163,163,0,0,60,60,164,165,60,0,60]), (1, [168,0,0,169,169,170,171,172,173,174,0,175,176,168]), (2, [87,87,0,0,88,89,90,91,92,93,94,0,95,87]), (5, [167,64,29,177,177,0,0,178,179,180,181,30,182,0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br1 : List (ℕ × List ℕ) := [(5, [167,97,98,177,177,0,0,178,179,180,181,99,182,0]), (1, [168,0,0,169,169,170,171,172,173,174,0,175,176,168]), (2, [87,87,0,0,88,89,90,91,92,93,94,0,95,87]), (5, [183,64,33,177,177,0,0,184,185,186,181,34,182,0]), (5, [188,109,65,177,177,0,0,189,190,191,181,192,182,0]), (5, [193,109,66,177,177,0,0,194,195,196,181,197,182,0]), (10, [187,36,0,0,37,198,199,187,187,187,0,187,200,187]), (9, [62,0,0,31,32,100,101,62,62,0,35,38,130,62]), (1, [168,0,0,170,170,170,171,172,173,174,0,202,176,168]), (2, [87,87,0,0,138,139,90,91,92,93,94,0,95,87]), (5, [167,133,40,177,177,0,0,178,179,180,203,41,182,0]), (5, [167,140,141,177,177,0,0,178,179,180,203,142,182,0]), (1, [168,0,0,170,170,170,171,172,173,174,0,202,176,168]), (2, [87,87,0,0,138,139,90,91,92,93,94,0,95,87]), (5, [183,133,44,177,177,0,0,204,205,206,203,45,182,0]), (5, [188,147,65,177,177,0,0,189,190,191,203,192,182,0]), (5, [193,147,134,177,177,0,0,208,209,210,203,211,182,0]), (10, [207,47,0,0,48,212,213,207,207,207,0,207,214,207]), (9, [132,0,0,42,43,143,144,132,132,0,46,49,155,132]), (2, [221,221,0,0,222,223,224,225,226,227,228,0,229,221]), (1, [215,0,0,170,170,216,217,218,219,220,0,51,230,215]), (4, [61,39,61,201,0,0,50,61,61,156,52,61,0,61]), (2, [146,236,0,0,237,238,239,146,146,153,228,0,240,146]), (1, [232,0,0,170,170,170,170,233,234,235,0,54,241,232]), (12, [60,53,60,231,231,0,0,60,60,159,55,60,0,60]), (4, [61,242,61,243,0,0,244,61,61,245,246,61,0,61]), (11, [59,27,59,0,0,161,28,59,59,166,56,0,57,59])]

def branches : List (List (ℕ × List ℕ)) := [br0, br1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(1146, 10629), (1130, 14741), (1130, 10645), (30, 9089), (953, 10310), (1066, 14805), (60, 9219), (44, 9235), (4188, 9251), (60, 9283), (60, 9347), (60, 9987), (60, 9731), (60, 11267), (60, 13315), (120, 10247), (1016, 10247), (888, 10247), (632, 10247), (1144, 10247), (44, 14416), (4216, 10247), (30, 8256), (56, 10247), (952, 10247), (824, 10247), (568, 10247), (1080, 10247), (2104, 8199), (2088, 8215), (1050, 8613), (2104, 8263)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(2104, 8327), (2104, 8455), (2104, 8711), (2104, 9223), (2104, 12295), (4152, 10247), (46, 13265), (44, 13265), (2088, 13265), (30, 9121), (30, 9153), (1977, 10310), (30, 10145), (1976, 10247), (1848, 10247), (1592, 10247), (1050, 8581), (3001, 8262), (46, 15313), (44, 15313), (56, 8199), (3000, 8199), (2872, 8199), (2616, 8199), (1080, 8199), (4152, 8199), (2985, 8278), (2984, 8215), (2856, 8215), (2600, 8215), (1050, 8645), (1050, 9093)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(3001, 9286), (56, 9223), (3000, 9223), (2872, 9223), (2616, 9223), (4152, 9223), (1050, 12709), (30, 13217), (24, 10247), (126, 9089), (1066, 10709), (44, 9299), (92, 9251), (44, 10320), (60, 8256), (2088, 8279), (1114, 8613), (46, 9169), (44, 9169), (2088, 9169), (94, 9121), (4126, 9153), (94, 10145), (1146, 8581), (46, 11217), (44, 11217), (2984, 8279), (2856, 8279), (2600, 8279), (5146, 8645), (1146, 9093), (1114, 12709)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(94, 13217), (1130, 11157), (1048, 10247), (4120, 10247), (1130, 15253), (5144, 10247), (5210, 10661), (5146, 10693), (4120, 10311), (5658, 10693), (5144, 10311), (1146, 11141), (953, 11334), (60, 8195), (26, 11653), (122, 11653), (60, 8259), (60, 8323), (60, 8963), (60, 8707), (44, 10259), (60, 12291), (56, 11271), (952, 11271), (824, 11271), (568, 11271), (1064, 10263), (4152, 11271), (1961, 10326), (1960, 10263), (1832, 10263), (1576, 10263)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(30, 12161), (445, 9282), (444, 9219), (316, 9219), (572, 9219), (2104, 9219), (429, 9298), (428, 9235), (300, 9235), (556, 9235), (2088, 9235), (30, 12193), (30, 12225), (30, 16289), (24, 11271), (44, 10323), (1064, 10327), (1960, 10327), (1832, 10327), (1576, 10327), (126, 12161), (428, 9299), (300, 9299), (556, 9299), (2088, 9299), (94, 12193), (4126, 12225), (94, 16289), (1048, 8195), (1048, 8227), (1048, 8259), (1048, 8323)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(1048, 8963), (1048, 8707), (1048, 8199), (2154, 9621), (1048, 8231), (1048, 8263), (1048, 8327), (1048, 8455), (1048, 8711), (2170, 9605), (1048, 12295), (1048, 12291), (4120, 11271), (5144, 8195), (5144, 8323), (5144, 8963), (634, 11653), (5144, 8199), (2154, 13717), (5210, 8613), (5144, 8263), (2170, 13701), (4218, 11653), (1050, 14757), (24, 14375), (1114, 14757), (1562, 14757), (1048, 14375)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 59 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (br.1 < 14 ∧ (g br.1).length < 3) &&
        (List.range 14).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 59
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra h
    have hsub : (m v).toFinset ⊆ (g v).toFinset := by
      intro z hz
      by_cases hzg : z ∈ g v
      · exact List.mem_toFinset.mpr hzg
      · exact (h ⟨z, List.mem_toFinset.mp hz, hzg⟩).elim
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le (l := g v)
    have h3 := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst he
    dsimp only [extend] at hz
    simp only [↓reduceIte, List.mem_cons] at hz
    rcases hz with rfl | hzg
    · exact hw
    · exact sub u hu z hzg
  · dsimp only [extend] at hz
    simp only [he, ↓reduceIte] at hz
    exact sub u hu z hz

theorem check_sound (m : Graph)
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 14, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  intro d
  induction d with
  | zero => intro _ _ _ h; simp [check] at h
  | succ d ih =>
    intro idx g sub hc
    unfold check at hc
    split at hc
    · dsimp only at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hv, hl⟩, hall⟩
      refine step_branch deg _ hv g hl sub ?_
      intro w hw_lt hw_ne hw_not sub'
      have hw := hall w (List.mem_range.mpr hw_lt)
      rcases hw with (rfl | ⟨u, hu, heq⟩) | hc'
      · exact absurd rfl hw_ne
      · exact absurd (heq ▸ hu) hw_not
      · exact ih _ (extend g _ w) sub' hc'
    · exact good_sound sub hc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem hcert : check 9 58 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30130_aux

theorem PEqualNP.Outside.L_lib_30130 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30130_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 9 58 PEqualNP.Outside.L_lib_30130_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30130_aux.hcert

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29994_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 2], [10, 11], [3, 4], [4, 11], [5, 6], [6, 13], [7, 9], [8, 9], [0, 15], [0, 10], [2, 11], [12, 13], [4, 13], [8, 14], [6, 8], [1, 9]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 16).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 16) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 16 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 8 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(0, [0,0,0,41,42,43,44,45,46,47,48,49,50,51,52,53]), (0, [0,0,0,41,61,43,62,45,46,63,64,49,50,51,52,65]), (3, [67,68,68,0,0,69,70,71,67,72,68,0,73,74,75,76]), (0, [0,0,0,41,2,43,62,45,46,63,64,49,50,51,52,65]), (13, [59,60,1,66,3,60,77,78,0,79,60,60,60,0,0,80]), (5, [55,56,55,55,55,0,0,57,55,58,56,56,56,0,4,81]), (7, [90,91,92,93,92,94,92,0,0,0,91,91,91,91,91,95]), (14, [85,86,87,88,87,89,0,6,0,96,86,86,86,86,0,97]), (3, [67,98,67,0,0,69,99,100,67,101,102,0,103,74,104,105]), (0, [0,0,0,111,112,43,113,45,46,114,64,115,116,51,52,117]), (3, [67,68,68,0,0,69,70,71,67,72,68,0,118,74,75,76]), (0, [0,0,0,111,10,43,113,45,46,114,64,115,116,51,52,117]), (0, [0,0,0,120,121,122,123,45,124,125,126,127,128,129,130,131]), (3, [132,68,68,0,0,133,70,71,132,72,68,0,134,135,75,76]), (0, [0,0,0,120,13,122,123,45,124,125,136,127,128,129,130,131]), (3, [132,68,68,0,0,133,137,137,132,72,68,0,138,135,139,76]), (13, [145,62,62,62,62,62,146,146,0,147,62,148,149,0,0,150]), (5, [140,141,141,141,141,0,0,57,140,142,141,143,144,0,16,151]), (0, [0,0,0,120,15,122,17,45,124,125,136,127,128,129,130,131]), (7, [119,91,12,93,14,94,18,0,0,0,91,91,91,91,91,95]), (14, [110,86,9,88,11,89,0,19,0,96,86,86,86,86,0,97]), (1, [84,0,7,8,106,107,108,109,20,152,0,0,153,154,155,156]), (12, [39,40,0,54,0,5,82,83,21,157,40,40,0,0,158,159]), (9, [0,22,160,161,162,163,164,165,166,0,0,167,168,169,170,166]), (7, [185,186,187,186,187,186,186,0,0,0,186,186,186,188,189,190]), (9, [0,191,192,193,194,195,196,197,198,0,0,199,200,201,202,198]), (4, [181,182,181,183,0,0,0,184,181,24,25,203,204,205,206,207]), (0, [0,0,0,41,180,43,62,45,46,63,26,49,50,51,52,65]), (13, [59,66,27,66,73,66,208,209,0,210,66,66,66,0,0,211]), (5, [176,177,176,177,176,0,0,178,176,179,177,177,177,0,28,212]), (12, [103,54,103,54,0,29,213,214,103,215,54,54,0,0,216,217]), (3, [67,172,67,0,0,69,173,174,67,175,172,0,30,74,218,219])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br1 : List (ℕ × List ℕ) := [(7, [227,91,228,93,229,94,229,0,0,0,91,91,91,91,91,95]), (14, [224,86,225,88,226,89,0,32,0,96,86,86,86,86,0,97]), (7, [237,94,238,239,240,94,240,0,0,0,94,94,94,94,94,241]), (14, [233,89,234,235,236,89,0,34,0,242,89,89,89,89,0,243]), (5, [55,56,55,55,55,0,0,57,55,58,56,56,56,0,35,81]), (12, [232,40,232,54,0,36,82,83,232,157,40,40,0,0,158,159]), (10, [23,171,0,31,220,221,222,223,33,230,0,0,231,37,244,245])]

def branches : List (List (ℕ × List ℕ)) := [br0, br1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(6147, 34684), (7170, 509), (1782, 14601), (7182, 497), (1758, 8481), (7182, 449), (1662, 385), (1790, 257), (7182, 769), (6158, 1281), (1790, 14593), (1790, 12545), (1790, 8449), (1790, 16641), (7182, 33537), (7178, 501), (32450, 317), (7202, 477), (32322, 445), (7714, 477), (14371, 34652), (15394, 477), (15406, 465), (9278, 449), (9278, 769), (6898, 1281), (9278, 33537), (15402, 469), (7922, 269), (1038, 497), (7890, 8493), (1742, 8497)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(1678, 8497), (1550, 497), (11986, 20781), (7922, 8461), (18126, 8497), (33806, 497), (16066, 16701), (16002, 16701), (15906, 477), (48162, 477), (39970, 477), (7874, 8509), (7810, 8509), (3, 34684), (24639, 40704), (31746, 509), (24638, 40704), (31754, 501), (31778, 477), (255, 40704), (31874, 893), (254, 40704), (31882, 885), (31906, 861), (64642, 893), (32258, 509), (64514, 509), (10, 501), (714, 8501), (7794, 397), (522, 501), (6898, 1293)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(28354, 4365), (7922, 16653), (32778, 501), (754, 6413), (738, 6413), (706, 8509), (642, 8509), (30723, 34684), (1782, 6409), (31758, 497), (25662, 449), (25662, 769), (1790, 6401), (1790, 4353), (25662, 33537), (27698, 4365), (30851, 34684), (1270, 6409), (31886, 881), (1246, 8481), (25790, 833), (1278, 257), (1278, 769), (6390, 1281), (1278, 6401), (1278, 4353), (1278, 8449), (1278, 16641), (1278, 33537), (7410, 269), (7378, 8493), (27858, 4365)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(7410, 8461), (6386, 1281), (1230, 8497), (27842, 4365), (17614, 8497), (31938, 317), (1086, 449), (1598, 449), (7230, 449), (5182, 449), (14339, 34684), (15554, 16701), (9790, 449), (11326, 449), (13374, 449), (42046, 449), (33854, 449), (514, 509), (4850, 10509), (25282, 6413), (17090, 8509), (32770, 509), (7682, 509), (24258, 8509), (39938, 509), (1027, 33660), (1027, 33656), (1027, 33648), (1027, 33632), (1027, 33600), (1027, 33664), (1027, 33536)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(1027, 39792), (1027, 37744), (1027, 41728), (1027, 49920), (1026, 509), (1034, 501), (1738, 8501), (1674, 8501), (1546, 501), (32458, 309), (7210, 469), (32330, 437), (7722, 469), (15374, 497), (7914, 277), (10262, 5609), (7906, 285), (7786, 405), (6371, 34588), (7402, 789), (10454, 21801), (31978, 789), (23786, 789), (40170, 789), (6882, 1309), (10966, 21801), (1046, 39784), (15374, 33648), (1054, 33632), (1054, 33600), (1054, 33664), (1054, 33536)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(1054, 39776), (1054, 37728), (1054, 41728), (1054, 49920), (5866, 10517), (28362, 4373), (7914, 8469), (7914, 16661), (43030, 5609), (16074, 16693), (16010, 16693), (15914, 469), (48170, 469), (39978, 469), (7882, 8501), (7818, 8501), (7690, 501), (24266, 8501), (39946, 501), (18122, 8501), (33802, 501), (1778, 14605), (1762, 14605), (1730, 8509), (1666, 8509), (30771, 34560), (30774, 34560), (30770, 34560), (6387, 34560), (6390, 34560), (6386, 34560), (1538, 509)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf6 : List (ℕ × ℕ) := [(5874, 10509), (26306, 6413), (30755, 34652), (22582, 42752), (31786, 469), (22578, 42752), (30883, 34652), (6390, 42752), (31914, 853), (6386, 42752), (64674, 861), (32290, 477), (64546, 477), (18114, 8509), (33794, 509)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5, lf6]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 39 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 39
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 16, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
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
theorem hcert : check 11 38 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29994_aux

theorem PEqualNP.Outside.L_lib_29994 : (let N : List (List ℕ) := [[1, 2], [10, 11], [3, 4], [4, 11], [5, 6], [6, 13], [7, 9], [8, 9], [0, 15], [0, 10], [2, 11], [12, 13], [4, 13], [8, 14], [6, 8], [1, 9]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29994_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 11 38 PEqualNP.Outside.L_lib_29994_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29994_aux.hcert

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30061_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 11], [0, 13], [1, 8], [2, 9], [1, 2], [4, 5], [6, 12], [0, 6], [0, 14], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 15).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 15) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 15 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(9, [59,0,0,60,61,61,62,59,59,0,63,64,59,65,66]), (6, [0,0,67,68,69,69,0,70,71,72,73,74,75,0,76]), (9, [77,0,0,78,79,79,80,77,77,0,81,82,77,83,84]), (13, [0,2,85,86,87,87,87,88,89,90,91,92,93,0,0]), (11, [50,51,52,53,54,54,0,55,56,57,58,0,0,1,3]), (14, [0,0,42,43,44,44,44,45,46,47,48,49,4,44,0]), (11, [103,104,105,106,107,107,0,108,109,110,111,0,0,112,113]), (1, [114,0,0,0,115,116,115,117,118,119,120,121,114,115,115]), (11, [124,104,125,106,126,126,0,127,128,129,111,0,0,130,131]), (11, [124,104,136,106,137,137,0,138,139,129,111,0,0,140,141]), (11, [124,104,142,106,143,143,0,144,145,129,111,0,0,140,146]), (10, [123,123,123,123,0,0,8,132,133,134,0,135,123,9,10]), (11, [155,104,156,106,157,157,0,158,159,129,160,0,0,112,113]), (11, [155,104,163,106,164,164,0,165,166,129,167,0,0,112,113]), (11, [155,104,168,106,169,169,0,170,171,129,172,0,0,112,113]), (3, [152,153,152,0,0,154,12,152,152,161,0,162,152,13,14]), (1, [147,0,0,0,115,148,115,149,150,151,15,173,147,115,115]), (5, [174,175,176,177,178,0,0,179,180,181,182,0,183,184,185]), (11, [50,51,52,106,107,107,0,55,56,57,111,0,0,112,113]), (14, [0,0,42,7,122,11,122,45,46,47,16,17,18,122,0]), (4, [95,96,97,98,0,0,0,99,100,101,102,6,19,186,187]), (11, [197,198,199,200,201,201,0,202,203,204,205,0,0,75,206]), (6, [0,191,67,192,193,193,0,70,71,194,195,196,21,0,207]), (1, [114,0,0,0,253,254,255,117,118,119,256,121,114,257,255]), (10, [123,123,123,123,0,0,259,132,133,134,0,135,123,260,259]), (3, [153,153,153,0,0,264,265,266,267,268,0,269,153,270,265]), (14, [0,0,252,23,258,24,76,261,262,263,25,183,76,258,0]), (1, [114,0,0,0,115,116,271,117,118,119,120,121,114,257,255]), (10, [123,123,123,123,0,0,130,132,133,134,0,135,123,260,259]), (3, [153,153,153,0,0,272,273,266,267,268,0,269,153,270,265]), (14, [0,0,252,27,122,28,76,261,262,263,29,274,76,122,0]), (5, [243,244,245,246,247,0,0,248,249,250,251,0,26,30,275])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br1 : List (ℕ × List ℕ) := [(0, [0,0,277,278,279,279,279,0,280,281,282,283,284,285,286]), (7, [287,0,288,289,290,290,290,0,0,291,292,293,287,294,295]), (12, [0,240,241,242,31,276,0,32,33,296,297,298,0,299,300]), (9, [234,0,0,235,236,236,62,234,234,0,237,238,234,239,34]), (4, [229,230,97,231,0,0,0,99,100,101,232,233,35,301,302]), (6, [0,223,67,224,225,225,0,70,71,226,227,228,75,0,36]), (11, [214,215,216,217,218,218,0,219,220,221,222,0,0,37,93]), (13, [0,208,85,209,210,210,210,88,89,211,212,213,38,0,0]), (2, [41,5,0,0,0,94,20,41,41,188,189,190,41,22,39])]

def branches : List (List (ℕ × List ℕ)) := [br0, br1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(24698, 4485), (24660, 7211), (24696, 4103), (24688, 4103), (25044, 7211), (24916, 7211), (25172, 7211), (25712, 4103), (26736, 4103), (2103, 28736), (2102, 28736), (2100, 28736), (2104, 4103), (2096, 4103), (2230, 28736), (2356, 28736), (2614, 28736), (3120, 4103), (118, 4993), (11193, 4166), (11185, 4166), (26678, 5057), (12209, 4166), (118, 7041), (118, 13185), (118, 21377), (84, 7211), (120, 4103), (112, 4103), (468, 7211), (340, 7211), (596, 7211)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(1136, 4103), (2160, 4103), (10295, 4160), (10295, 20544), (8310, 4993), (19385, 12358), (19377, 12358), (18486, 5057), (20401, 12358), (8310, 7041), (18486, 13185), (8310, 21377), (8276, 7211), (8312, 4103), (8304, 4103), (8660, 7211), (8532, 7211), (8788, 7211), (9328, 4103), (10352, 4103), (18487, 12352), (24666, 6565), (405, 29802), (26, 4549), (20, 5227), (24, 4167), (404, 5227), (276, 5227), (532, 5227), (1040, 4167), (2453, 29802), (2106, 4549)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(2068, 5227), (2104, 4167), (2096, 4167), (2452, 5227), (2324, 5227), (2580, 5227), (3120, 4167), (26682, 4549), (18490, 4549), (24696, 4099), (24658, 7597), (24664, 6179), (24696, 4227), (24696, 4867), (24696, 4611), (24664, 7203), (24696, 6147), (24656, 7215), (24688, 5135), (2485, 29770), (2100, 5195), (2096, 5199), (2484, 5195), (2356, 5195), (2618, 4549), (26672, 5199), (18480, 5199), (24688, 5263), (24688, 5391), (24688, 5647), (24688, 7183), (2100, 13323)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(2096, 13327), (2484, 13323), (2356, 13323), (26672, 4167), (18480, 13327), (2100, 21515), (2096, 21519), (2484, 21515), (2356, 21515), (18480, 4167), (25712, 4099), (25680, 6179), (25712, 4227), (25712, 4867), (25712, 4611), (25714, 4493), (25712, 4111), (25682, 6573), (2485, 28746), (2100, 4171), (2096, 4175), (2484, 4171), (2356, 4171), (3120, 4175), (25714, 5005), (25714, 6541), (2100, 12299), (2096, 12303), (2484, 12299), (2356, 12299), (3120, 12303), (2100, 20491)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(2096, 20495), (2484, 20491), (2356, 20491), (3120, 20495), (25712, 6147), (55, 30784), (58, 4549), (52, 30784), (56, 4167), (48, 4167), (182, 30784), (308, 30784), (570, 4549), (1072, 4167), (26704, 5167), (24634, 4549), (16442, 4549), (24602, 4549), (16410, 4549), (24698, 4997), (24666, 7589), (24698, 6533), (122, 12677), (120, 12295), (112, 12295), (634, 12677), (1136, 12295), (2160, 12295), (2103, 4160), (2102, 4160), (2100, 4160), (2104, 12295)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(2096, 12295), (2230, 4160), (2356, 4160), (2614, 4160), (3120, 12295), (18487, 4160), (16506, 12677), (8314, 20869), (8312, 20487), (8304, 20487), (8826, 20869), (9328, 20487), (10352, 20487), (2103, 12352), (2102, 12352), (2100, 12352), (2104, 20487), (2096, 20487), (2230, 12352), (2356, 12352), (2614, 12352), (3120, 20487), (122, 20869), (120, 20487), (112, 20487), (634, 20869), (1136, 20487), (2160, 20487), (23, 12352), (26, 20869), (24, 20487), (1040, 20487)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf6 : List (ℕ × ℕ) := [(10645, 21610), (24694, 4993), (11193, 20550), (11185, 20550), (12209, 20550), (24694, 7041), (16502, 13185), (17361, 7214), (17361, 7212), (87, 7208), (55, 12352), (58, 20869), (52, 21377), (56, 20487), (48, 20487), (182, 12352), (308, 12352), (570, 20869), (1072, 20487), (10299, 20548), (24658, 5549), (24664, 4131), (10677, 20546), (24664, 5155), (16504, 12291), (24656, 5167), (10677, 21578), (16496, 13327), (10295, 21440), (10295, 21312), (10295, 21056), (25680, 4143)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf7 : List (ℕ × ℕ) := [(10677, 20554), (25712, 4239), (25712, 4367), (25712, 4623), (25712, 6159), (17520, 12303), (26680, 4163), (25680, 6191), (27696, 4175), (8247, 22592), (16439, 12352), (87, 6176), (85, 7338), (121, 20614), (113, 20614), (17233, 7342), (16977, 7342), (1137, 20614), (24694, 6145), (24694, 4097), (16502, 12289), (16465, 7342), (24694, 4225), (213, 7978), (249, 20742), (241, 20742), (17105, 7468), (1265, 20742), (24694, 6273), (16502, 12417), (16593, 7468), (469, 7722)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf8 : List (ℕ × ℕ) := [(87, 7200), (119, 6144), (119, 12288), (469, 23594), (8597, 21610), (16407, 12352)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5, lf6, lf7, lf8]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 41 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (br.1 < 15 ∧ (g br.1).length < 3) &&
        (List.range 15).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 41
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 15, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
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
theorem hcert : check 12 40 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30061_aux

theorem PEqualNP.Outside.L_lib_30061 : (let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 11], [0, 13], [1, 8], [2, 9], [1, 2], [4, 5], [6, 12], [0, 6], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30061_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 12 40 PEqualNP.Outside.L_lib_30061_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30061_aux.hcert

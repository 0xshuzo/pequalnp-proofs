import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30931_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 11], [2, 12], [13, 14], [4, 15], [16, 17], [6, 19], [7, 8], [8, 20], [9, 21], [22, 23], [24, 25], [1, 2], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17, 18], [5, 6, 18], [5, 6], [6, 7], [8, 9], [9, 10], [0, 10, 23], [0, 10], [0, 1, 25], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 26).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 26) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 26) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 26 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 26 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 14 && closed g a && closed g b &&
    (List.range 26).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(23, [0,14,15,16,17,16,17,17,17,17,0,18,19,15,17,16,17,20,21,16,22,23,17,0,24,25]), (2, [31,32,0,33,34,35,36,37,38,39,40,41,42,0,0,43,44,45,46,47,48,49,50,51,52,53]), (11, [27,0,0,28,27,28,27,27,27,27,29,0,30,1,27,28,27,54,55,28,56,57,27,58,59,60]), (5, [76,77,78,79,80,0,0,81,82,83,84,85,86,78,80,79,80,87,88,0,89,90,91,92,93,94]), (15, [62,63,64,64,0,0,65,66,67,68,69,70,71,64,72,0,73,74,75,3,95,96,97,98,99,100]), (20, [102,103,104,105,106,105,106,106,0,0,107,108,109,104,106,105,106,110,111,105,0,112,113,114,115,116]), (0, [0,0,118,119,120,119,120,120,120,120,121,0,122,118,120,119,120,123,124,119,125,126,120,127,128,129]), (3, [148,149,150,0,0,151,152,153,154,155,156,157,158,159,160,0,161,162,163,164,165,166,167,168,169,170]), (12, [143,144,0,0,144,145,144,143,144,143,144,146,0,147,144,7,144,171,172,173,174,144,175,176,144,177]), (5, [76,77,78,79,181,0,0,81,82,83,84,85,86,182,181,79,181,183,184,0,89,90,91,92,93,94]), (15, [133,134,135,135,0,0,136,137,138,139,140,141,142,8,72,0,178,179,180,9,185,186,187,188,189,190]), (2, [131,132,0,10,191,192,193,194,195,196,197,41,198,0,0,199,200,201,202,203,204,205,206,207,208,209]), (7, [213,214,215,216,217,216,217,0,0,218,219,220,221,215,217,216,217,222,223,216,0,224,225,226,227,228]), (19, [0,26,2,61,4,61,0,0,101,5,117,6,130,11,61,61,210,211,212,0,12,229,230,231,232,233])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(18951509, 14209706), (12657620, 577579), (18949463, 14205608), (565295, 12665808), (12659668, 577579), (18949463, 14209704), (565295, 12796880), (565295, 12927952), (565295, 13714384), (565295, 14762960), (35728725, 30986922), (18951509, 47764138), (4271061, 577578), (565292, 4279249), (18949462, 5819049), (565292, 21057489), (18949462, 5823145), (2053, 21059578), (6, 4287481), (557100, 4287441), (18941270, 5827241), (524324, 4281307), (18875718, 5860025), (5245573, 18961786), (18875654, 5335801), (4196869, 18961914), (16778246, 4287481), (2052, 4281339), (4100, 4287481), (557092, 4281307), (589860, 4346843), (655396, 4281307)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(786468, 4281307), (524292, 4281339), (5245445, 18961914), (18875398, 4287481), (4196357, 25253882), (8390661, 21059578), (16779269, 37836794), (33556485, 21059578), (565292, 4410321), (565292, 4541393), (565292, 5327825), (565292, 6376401), (565292, 12667857), (565292, 21056465), (565292, 37833681), (4269015, 573480), (40975, 606256), (40974, 606256), (40972, 606256), (4236239, 606256), (4236175, 606256), (4236047, 606256), (4235791, 606256), (16819215, 606256), (43020, 606256), (45068, 606256), (4269047, 49160), (4301775, 671792), (4367311, 606256), (4498383, 606256), (75829, 21551050), (4271061, 53290)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(73780, 4772811), (4269015, 49192), (4760527, 81968), (5319349, 19453258), (5319381, 18928938), (4270645, 19453386), (4271061, 16831530), (75828, 4772811), (4269015, 53288), (4760527, 213040), (4760527, 344112), (5319221, 19453386), (4271061, 18928682), (8465365, 21025834), (4271061, 25220138), (4271061, 16830506), (4271061, 33607722), (5284623, 606256), (6332943, 606256), (4235279, 606256), (8429583, 606256), (16818191, 606256), (33595407, 606256), (5319381, 19453226), (1124565, 21550634), (4270933, 1626282), (1122516, 4772395), (4268887, 1622184), (4760111, 1130704), (4270933, 18404522), (1124564, 4772395), (4268887, 1626280)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(4760111, 1261776), (4760111, 1392848), (4270933, 20501674), (8465237, 22598826), (4270933, 26793130), (4270933, 18403498), (4270933, 35180714), (4271061, 17355818), (4269013, 579626), (18949462, 5817001), (567340, 4277201), (567340, 21055441), (18949462, 5821097), (567340, 4408273), (567340, 4539345), (567340, 5325777), (567340, 6374353), (567340, 12665809), (567340, 21054417), (567340, 37831633), (4269015, 577576), (7, 614456), (6, 614456), (32783, 614448), (32782, 614448), (32780, 614448), (4228047, 614448), (4227983, 614448), (4227855, 614448), (4227599, 614448), (16811023, 614448), (34828, 614448)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(36876, 614448), (565292, 4281299), (5802669, 18961746), (40972, 4281331), (565292, 4283347), (5802669, 18969938), (15, 614448), (14, 614448), (12, 4314099), (5769901, 18994514), (4195279, 614448), (4195215, 614448), (4195087, 614448), (4194831, 614448), (16778255, 614448), (2060, 4314099), (4108, 614448), (8204, 4314099), (4269047, 16392), (5835437, 19060050), (5900973, 18994514), (6032045, 18994514), (5769869, 18994546), (5243663, 614448), (6291983, 614448), (4194319, 614448), (8388623, 614448), (16777231, 614448), (33554447, 614448), (5802669, 19092818), (5802669, 19223890), (40972, 4805619)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(565292, 5329875), (9996973, 23156050), (5802669, 27350354), (5802669, 52516178), (4293583, 679984), (4359119, 614448), (4490191, 614448), (4752335, 81968), (4752335, 90160), (4752335, 213040), (4752335, 344112), (5276431, 614448), (6324751, 614448), (4227087, 614448), (8421391, 614448), (16809999, 614448), (33587215, 614448), (4260823, 581672), (5769893, 18961754), (4195271, 614456), (4195207, 614456), (4195079, 614456), (4194823, 614456), (16778247, 614456), (4100, 614456), (5802661, 18961754), (5835429, 19027290), (5900965, 18961754), (6032037, 18961754), (5769861, 18961786), (5243655, 614456), (6291975, 614456)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf6 : List (ℕ × ℕ) := [(4194311, 614456), (8388615, 614456), (16777223, 614456), (33554439, 614456), (4334551, 639016), (4269015, 704552), (4269015, 835624), (75989, 22599466), (4270933, 577706), (73940, 5821227), (4268887, 573608), (5808943, 82128), (4270805, 20501802), (4270933, 17355946), (75988, 5821227), (4268887, 577704), (5808943, 213200), (5808943, 344272), (4270933, 19453098), (8465237, 21550250), (4270933, 25744554), (4270933, 17354922), (4270933, 34132138), (4271061, 19452970), (8465365, 21550122), (4271061, 25744426), (4271061, 17354794), (4271061, 34132010)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5, lf6]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (26, [])
      decide (br.1 < 26 ∧ (g br.1).length < 3) &&
        (List.range 26).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 14
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 26) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 26, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 26, w ≠ v → w ∉ g v →
      (∀ u < 26, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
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
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 26, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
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
theorem hcert : check 7 13 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30931_aux

theorem PEqualNP.Outside.L_lib_30931 : (let N : List (List ℕ) := [[1, 11], [2, 12], [13, 14], [4, 15], [16, 17], [6, 19], [7, 8], [8, 20], [9, 21], [22, 23], [24, 25], [1, 2], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17, 18], [5, 6, 18], [5, 6], [6, 7], [8, 9], [9, 10], [0, 10, 23], [0, 10], [0, 1, 25], [0, 1]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30931_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 7 13 PEqualNP.Outside.L_lib_30931_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30931_aux.hcert

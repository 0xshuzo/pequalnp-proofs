import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30949_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 11], [12, 13], [14, 15], [18, 19], [20, 21], [6, 7], [7, 23], [8, 9], [24, 25], [26, 27], [30, 31], [1, 2], [2, 3, 13], [2, 3], [3, 4, 15, 16], [3, 4, 16, 17], [3, 4, 17], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [7, 8], [9, 10, 25], [9, 10], [0, 10, 27, 28], [0, 10, 28, 29], [0, 10, 29], [0, 10], [0, 1, 31], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 32).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 32) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 32) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 32 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 32 ∧ st.testBit v = true}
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
  a.testBit 13 && b.testBit 30 && closed g a && closed g b &&
    (List.range 32).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 30 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 30 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(29, [0,6,7,6,7,6,7,7,7,7,0,8,6,7,7,9,10,11,12,13,7,14,15,16,7,17,7,7,7,0,6,18]), (11, [20,0,0,21,22,23,24,25,26,27,28,0,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,20,47]), (17, [48,49,50,0,0,51,52,53,54,55,56,57,49,50,50,50,50,0,58,59,60,61,62,63,64,65,66,67,68,69,49,70]), (7, [72,73,74,73,74,73,74,0,0,0,75,76,73,74,74,77,78,79,80,81,74,82,83,84,85,86,87,88,89,90,73,91]), (0, [0,0,93,94,95,96,97,98,99,100,101,0,102,93,93,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119]), (5, [0,19,1,19,2,0,0,0,71,3,92,4,19,120,121,122,123,124,19,125,126,127,128,129,130,131,132,133,134,135,19,136])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(2173726037, 2080641706), (1024484308, 1074008107), (1024486356, 1074008107), (1024517076, 1074008107), (1024549844, 1074008107), (1024615380, 1074008107), (1024746452, 1074270251), (1025008596, 1074008107), (1026581460, 1074008107), (1028678612, 1074008107), (1032872916, 1074008107), (1058038740, 1074008107), (3154387626, 1099976021), (84962261, 1074008106), (1335356, 1073743873), (2173723990, 1141115561), (286764, 1158679505), (2173986142, 1140853409), (1335356, 1157630913), (1335356, 1157630849), (1335356, 1157630721), (1335356, 1140853249), (1335356, 1073744897), (2173723990, 1141119657), (67381929, 1099978070), (2173740374, 1141131945), (286764, 1158712273), (286764, 1158745041), (2173723990, 1141246633), (548908, 1158941649), (286764, 1159203793), (2383932, 1158679489)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(2173986142, 1142950561), (2173986142, 1145047713), (1335356, 1166019457), (1335356, 1157630465), (1335356, 1174407681), (1335356, 1140852737), (1335356, 1207961601), (1335356, 1342179329), (1335356, 1610614785), (1335356, 3221227521), (256005, 1075056698), (1318968, 1073991687), (253956, 1075056699), (67365541, 1100223834), (84143045, 1075056698), (84142981, 1075056698), (84142853, 1075056698), (67365381, 1075056698), (2147740677, 1075056698), (256004, 1075056699), (67627685, 1100485978), (67889829, 1100223834), (68414117, 1101272410), (69462693, 1100223834), (71559845, 1100223834), (92531589, 1075056698), (84142597, 1075056698), (100919813, 1075056698), (67364869, 1075056698), (134473733, 1075056698), (268691461, 1075056698), (537126917, 1075056698)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(2147739653, 1075056698), (68184789, 1090786602), (1075413, 1141118506), (93350741, 1074008234), (1073364, 1141117483), (93350741, 1074009258), (1075412, 1141117483), (1106132, 1141117483), (1138900, 1141117483), (1204436, 1141117483), (1335508, 1141379627), (1597652, 1141117483), (3170516, 1141117483), (5267668, 1141117483), (9461972, 1141117483), (110127957, 1090786474), (93350741, 1107563690), (68184277, 1208227370), (135293141, 1141118506), (269510869, 1141118506), (537946325, 1141118506), (2148559061, 1141118506), (84962261, 1074009130), (84960213, 1074010154), (2173723990, 1141113513), (288812, 1158677457), (2173986142, 1140851361), (1337404, 1157628865), (1337404, 1157628801), (1337404, 1157628673), (2165597694, 1140851201), (1337404, 1073742849)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(2173723990, 1141117609), (288812, 1158710225), (288812, 1158742993), (2173723990, 1141244585), (550956, 1158939601), (288812, 1159201745), (2385980, 1158677441), (2173986142, 1142948513), (2173986142, 1145045665), (1337404, 1166017409), (2182374910, 1157628417), (2165597694, 1174405633), (2299815934, 1140850689), (2232707070, 1207959553), (2232707070, 1342177281), (2232707070, 1610612737), (2232707070, 1073741825), (1337404, 3221225473), (270376, 1158697943), (84978645, 1074024490), (84962261, 1074040874), (84962261, 1074073642), (84962261, 1074139178), (84962261, 1074532394), (86010837, 1075056682), (84962261, 1076105258), (84962261, 1078202410), (68184789, 1099175210), (101739477, 1090786346), (84962261, 1107563562), (152071125, 1141117994), (84962261, 1208226858)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(84962261, 1342444586), (84962261, 1610880042), (84962261, 3221491754)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (32, [])
      decide (br.1 < 32 ∧ (g br.1).length < 3) &&
        (List.range 32).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 6
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 32) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 32, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 32, w ≠ v → w ∉ g v →
      (∀ u < 32, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 30 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 30 ∧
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 32, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 30 ∧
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
theorem hcert : check 4 5 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30949_aux

theorem PEqualNP.Outside.L_lib_30949 : (let N : List (List ℕ) := [[1, 11], [12, 13], [14, 15], [18, 19], [20, 21], [6, 7], [7, 23], [8, 9], [24, 25], [26, 27], [30, 31], [1, 2], [2, 3, 13], [2, 3], [3, 4, 15, 16], [3, 4, 16, 17], [3, 4, 17], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [7, 8], [9, 10, 25], [9, 10], [0, 10, 27, 28], [0, 10, 28, 29], [0, 10, 29], [0, 10], [0, 1, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 30 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30949_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 4 5 PEqualNP.Outside.L_lib_30949_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30949_aux.hcert

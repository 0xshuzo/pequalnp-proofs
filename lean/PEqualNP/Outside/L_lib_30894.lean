import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30894_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[9, 10], [11, 12], [16, 17], [19, 20], [21, 22], [6, 27], [7, 28], [29, 30], [0, 34], [1, 2, 10], [1, 2], [2, 12, 13], [3, 13, 14], [2, 14, 15], [2, 3, 15], [2, 3], [3, 17, 18], [3, 4, 18], [3, 4], [4, 5, 20], [4, 5], [5, 22, 23], [6, 23, 24], [5, 24, 25], [6, 25, 26], [5, 6, 26], [5, 6], [6, 7], [7, 8], [8, 30, 31], [0, 31, 32], [8, 32, 33], [0, 8, 33], [0, 8], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 35).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 35) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 35, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 35) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 35 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 35 ∧ st.testBit v = true}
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
  a.testBit 23 && b.testBit 27 && closed g a && closed g b &&
    (List.range 35).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 35, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 23 < 35) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 27 < 35) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(34, [0,0,7,8,9,10,11,11,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,11,30,11,31,32,33,34,0]), (15, [36,36,0,0,37,38,36,36,36,36,39,36,36,36,36,0,40,41,42,43,44,45,46,47,48,49,50,36,51,36,52,53,54,55,56]), (28, [59,60,61,62,63,64,65,0,0,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,65,0,84,85,86,87,88,89]), (6, [106,107,108,109,110,111,0,0,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,0,132,133,134,135,136,137]), (8, [0,143,144,145,146,147,148,148,0,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,148,167,148,168,169,170,171,0]), (26, [6,0,35,1,57,0,0,58,2,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,104,104,0,105,3,138,139,140,141,142,4])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(128123413, 17851488746), (17475764564, 1745361579), (128124950, 17851482600), (17475567952, 1745423023), (128518174, 17850958304), (128518174, 17850958272), (17475765076, 1745362091), (17475765588, 1745361579), (128143382, 17851525608), (128124950, 17851486696), (128124950, 17851507176), (128124950, 17851498984), (128124950, 17851515368), (128059414, 17851548136), (128256022, 17851613672), (128124950, 17851744744), (129042462, 17851482592), (128518174, 17852006880), (130615326, 17853055456), (128518174, 17855152576), (17456693600, 1869154975), (111740958, 17867735488), (94963742, 17884512704), (17540579648, 1747520191), (128518174, 18119393728), (128518174, 21072183744), (128518174, 19998441920), (128518174, 22145925568), (128518174, 26440892864), (128122900, 671620075), (128450584, 671153091), (17475631442, 1745420973)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(128450584, 671153123), (128450584, 671154115), (17475959122, 1745486509), (17475762514, 1745420973), (17475893586, 1745420973), (128974872, 671677411), (128450584, 672201699), (130547736, 673250275), (128450584, 675347395), (17456757090, 1869152925), (111673368, 687930307), (94896152, 704707523), (17540643138, 1747518141), (128450584, 939588547), (128450584, 1744894915), (128450584, 2818636739), (128450584, 4966120387), (128450584, 9261087683), (128450584, 17851022275), (127926288, 671681519), (1738736277, 17583053162), (295895637, 17851488682), (128123669, 403183722), (295895124, 671620011), (128125719, 403177576), (295698512, 671681455), (128518943, 402653280), (128518943, 402653248), (128124181, 403184234), (128123669, 403184746), (128144151, 403220584), (128125719, 403181672)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(128125719, 403202152), (128125719, 403193960), (128125719, 403210344), (128060183, 403243112), (128256791, 403308648), (128125719, 403439720), (129043231, 403177568), (128518943, 403701856), (130616095, 404750432), (128518943, 406847552), (276824160, 795413407), (111741727, 419430464), (94964511, 436207680), (360710208, 673778623), (11570184789, 22683326890), (1369637461, 17851488682), (6738346581, 17851488682), (4590862933, 17851488682), (8885830229, 17851488682), (128123669, 17583052906), (128123412, 671620587), (128123924, 671620075), (128124948, 671618027), (128143380, 671656939), (128131092, 671620075), (128139284, 671620075), (128155668, 671620075), (128122896, 671620075), (128057360, 671681519), (128188432, 671681519), (128450576, 672205807), (128974864, 671681519)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(127926272, 675875807), (130023424, 673778687), (125829120, 673778687), (17457224042, 1868759701), (27460181, 17851488682), (933430165, 134748266), (27459668, 671620011), (933432215, 134742120), (27263056, 671681455), (933825439, 134217824), (2007171733, 17314617706), (933430677, 134748778), (933430165, 134749290), (933450647, 134785128), (933432215, 134746216), (933432215, 134766696), (933432215, 134758504), (933432215, 134774888), (933366679, 134807656), (933563287, 134873192), (933432215, 135004264), (934349727, 134742112), (933825439, 135266400), (935922591, 136314976), (933825439, 138412096), (8388704, 1063848863), (917048223, 150995008), (900271007, 167772224), (92274752, 673778623), (933825439, 134217792), (1470300821, 17851488618), (11670848149, 22683326826)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(2007171733, 19462101354), (2007171733, 21609585002), (2007171733, 25904552298), (933430165, 17314617450), (11402412565, 22683326954), (1201865237, 17851488746), (6570574357, 17851488746), (4423090709, 17851488746), (8718058005, 17851488746), (17307992597, 671619562), (295895380, 1745361579), (17307994647, 671613416), (295698768, 1745423023), (17308387871, 671089120), (17308387871, 671089088), (17307993109, 671620074), (17307992597, 671620586), (17308013079, 671656424), (17307994647, 671617512), (17307994647, 671637992), (17307994647, 671629800), (17307994647, 671646184), (17307929111, 671678952), (17308125719, 671744488), (17307994647, 671875560), (17308912159, 671613408), (17308387871, 672137696), (17310485023, 673186272), (17308387871, 675283392), (276824416, 19049024159), (17291610655, 687866304), (17274833439, 704643520)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(360710464, 1747520191), (17308387871, 939524544), (17308387871, 3892314560), (17308387871, 2818572736), (17308387871, 4966056384), (17308387871, 9261023680)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (35, [])
      decide (br.1 < 35 ∧ (g br.1).length < 3) &&
        (List.range 35).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 6
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 35) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 35, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 35, w ≠ v → w ∉ g v →
      (∀ u < 35, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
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
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 35, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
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

end PEqualNP.Outside.L_lib_30894_aux

theorem PEqualNP.Outside.L_lib_30894 : (let N : List (List ℕ) := [[9, 10], [11, 12], [16, 17], [19, 20], [21, 22], [6, 27], [7, 28], [29, 30], [0, 34], [1, 2, 10], [1, 2], [2, 12, 13], [3, 13, 14], [2, 14, 15], [2, 3, 15], [2, 3], [3, 17, 18], [3, 4, 18], [3, 4], [4, 5, 20], [4, 5], [5, 22, 23], [6, 23, 24], [5, 24, 25], [6, 25, 26], [5, 6, 26], [5, 6], [6, 7], [7, 8], [8, 30, 31], [0, 31, 32], [8, 32, 33], [0, 8, 33], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 35 →
  (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30894_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 4 5 PEqualNP.Outside.L_lib_30894_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30894_aux.hcert

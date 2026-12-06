import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30818_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 9], [10, 11, 12, 13], [3, 14], [15, 16], [5, 17], [6, 18], [7, 19], [20, 21, 22, 23, 25], [0, 24], [1, 2], [2, 3, 11, 12, 13], [2, 3, 12, 13], [2, 3, 13], [2, 3], [3, 4], [4, 5, 16], [4, 5], [5, 6], [6, 7], [7, 8], [0, 8, 21, 22, 23, 25], [0, 8, 22, 23], [0, 8, 23], [0, 8], [0, 1], [0, 8, 22, 23]]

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
  a.testBit 1 && b.testBit 13 && closed g a && closed g b &&
    (List.range 26).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(24, [0,0,8,9,8,9,8,9,8,10,11,12,13,8,8,14,15,8,16,8,17,18,19,20,0,21]), (4, [36,37,38,37,0,0,39,40,41,42,43,44,45,38,38,46,47,0,48,49,50,51,52,53,54,55]), (14, [23,24,25,0,0,26,27,28,29,30,31,32,33,25,0,34,35,1,56,57,58,59,60,61,62,63]), (19, [65,66,67,66,67,66,67,0,0,68,69,70,71,67,67,72,73,67,74,0,75,76,77,78,79,80]), (6, [88,89,90,89,90,89,0,0,91,92,93,94,95,90,90,96,97,90,98,0,99,100,101,102,103,104]), (8, [0,109,110,109,110,109,110,109,0,111,112,113,114,110,110,115,116,110,117,110,118,119,120,121,0,122]), (17, [7,0,22,2,22,0,0,64,3,81,82,83,84,22,22,85,86,0,87,4,105,106,107,108,5,123])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(17860074, 156181), (1344683, 17457492), (148502, 17867240), (1344683, 17458004), (1345707, 17458516), (1344683, 17459540), (1344683, 17461588), (1377451, 17490260), (1344683, 17523028), (148502, 18129384), (2393259, 18506068), (1344683, 19554644), (1344683, 21651796), (1344683, 25846100), (1344683, 51011924), (1082603, 155668), (17860090, 25093), (17414, 172056), (1082619, 24580), (164890, 1073893), (164890, 1073861), (17335674, 1073797), (164890, 25349), (1082619, 25092), (1083643, 25604), (1082619, 26628), (1082619, 28676), (197658, 1106661), (164890, 1139429), (17860074, 25109), (33818, 1204965), (1082603, 24596)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(17335642, 1467045), (17335658, 1073813), (16811290, 1204965), (1082603, 25108), (1083627, 25620), (1082603, 26644), (1082603, 28692), (1115371, 57364), (1082603, 90132), (17335658, 1335957), (17335578, 1204965), (18908650, 1073685), (17860074, 2122261), (17860074, 4219413), (17860074, 8413717), (16811034, 1204965), (17860074, 33579541), (164890, 1336005), (164890, 1598085), (18908666, 1073669), (17860090, 2122245), (17860090, 4219397), (17860090, 8413701), (164890, 16802309), (17860090, 33579525), (17335658, 1204885), (18122154, 680533), (558186, 156437), (1344683, 680020), (1344683, 680532), (1345707, 681044), (1344683, 682068)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(1344683, 684116), (1377451, 712788), (1344683, 745556), (820330, 156437), (19170730, 1729109), (18122154, 2777685), (18122154, 4874837), (18122154, 9069141), (17335402, 156437), (18122154, 34234965), (1082603, 156180), (1083627, 156692), (1082603, 157716), (1082603, 159764), (1115371, 188436), (1082603, 221204), (17335658, 1467029), (18122154, 156245), (33898, 1729173), (1344683, 155732), (16811370, 1729173), (1344683, 156244), (1345707, 156756), (1344683, 157780), (1344683, 159828), (1377451, 188500), (1344683, 221268), (296042, 1729173), (19170730, 1204821), (18122154, 2253397), (18122154, 4350549), (18122154, 8544853)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(16811114, 1729173), (18122154, 33710677), (18908650, 1204757), (17860074, 2253333), (17860074, 4350485), (17860074, 8544789), (1082858, 16933397), (1344683, 680276), (1344683, 680788), (1345707, 681300), (1344683, 682324), (1344683, 684372), (1377451, 713044), (1344683, 745812), (1345002, 16933397), (2393259, 1728852), (1344683, 2777428), (1344683, 4874580), (1344683, 9068884), (1344683, 34234708), (17860074, 33710613)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (26, [])
      decide (br.1 < 26 ∧ (g br.1).length < 3) &&
        (List.range 26).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 7
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 26) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 26, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 26, w ≠ v → w ∉ g v →
      (∀ u < 26, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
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
theorem hcert : check 5 6 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30818_aux

theorem PEqualNP.Outside.L_lib_30818 : (let N : List (List ℕ) := [[1, 9], [10, 11, 12, 13], [3, 14], [15, 16], [5, 17], [6, 18], [7, 19], [20, 21, 22, 23, 25], [0, 24], [1, 2], [2, 3, 11, 12, 13], [2, 3, 12, 13], [2, 3, 13], [2, 3], [3, 4], [4, 5, 16], [4, 5], [5, 6], [6, 7], [7, 8], [0, 8, 21, 22, 23, 25], [0, 8, 22, 23], [0, 8, 23], [0, 8], [0, 1], [0, 8, 22, 23]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30818_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 5 6 PEqualNP.Outside.L_lib_30818_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30818_aux.hcert

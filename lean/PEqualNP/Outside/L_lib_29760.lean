import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29760_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6], [0, 1]]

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
  a.testBit 2 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(13, [0,23,24,25,24,26,0,27,28,29,26,30,31,0,32]), (14, [0,0,35,36,35,37,37,38,39,40,37,41,42,43,0]), (3, [55,56,57,0,0,58,59,60,61,62,0,63,64,65,66]), (3, [70,56,71,0,0,72,59,73,74,75,0,63,76,77,66]), (1, [54,0,0,0,2,54,54,54,67,68,54,69,3,78,79]), (9, [52,0,0,53,4,52,80,52,52,0,52,81,82,52,83]), (2, [45,46,0,0,0,47,48,49,50,51,5,84,85,86,87]), (9, [52,0,0,53,100,52,100,52,52,0,52,101,82,52,102]), (3, [91,92,93,0,0,94,95,96,97,98,0,99,7,103,104]), (6, [0,106,107,108,107,109,0,110,111,112,109,113,114,115,0]), (12, [34,1,44,6,44,0,0,88,89,90,8,44,0,105,9]), (14, [0,0,35,36,122,37,37,38,39,40,37,41,123,43,0]), (1, [54,0,0,0,124,54,54,54,67,68,54,69,125,78,79]), (6, [0,106,107,108,127,109,0,110,111,112,109,113,128,115,0]), (12, [34,11,44,12,94,0,0,88,89,90,94,94,0,126,13]), (1, [135,0,0,0,136,135,136,135,137,138,135,139,140,135,136]), (12, [143,43,144,144,144,0,0,145,146,147,148,144,0,105,149]), (14, [0,0,35,15,141,141,141,38,39,40,141,141,142,16,0]), (3, [119,120,121,0,0,14,129,130,131,132,0,133,134,17,150]), (2, [45,116,0,0,0,117,118,49,50,51,18,151,152,153,154]), (13, [0,23,10,25,19,26,0,155,156,157,26,30,31,0,32]), (5, [165,166,167,168,167,0,0,169,170,171,172,173,174,0,175]), (10, [0,33,20,158,0,0,159,160,161,162,0,163,164,21,176])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(2261, 9258), (10292, 1163), (2261, 9256), (2269, 9248), (10420, 1291), (10548, 1163), (10804, 1163), (4317, 11296), (2269, 13344), (2261, 25642), (2293, 1034), (6293, 17514), (18516, 9387), (6166, 17512), (6174, 17504), (18644, 9515), (18772, 9387), (19028, 9387), (4126, 19552), (22612, 9387), (6174, 25696), (6164, 1259), (133, 19578), (6, 7192), (229, 7192), (197, 7192), (132, 3451), (260, 3323), (516, 3323), (18526, 10145), (18518, 10153), (6172, 1251)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(141, 19570), (14, 4081), (12, 3315), (8236, 3283), (16462, 12209), (140, 3443), (268, 3315), (524, 3315), (10284, 5331), (4108, 3315), (8204, 3315), (16398, 4081), (6172, 1507), (6172, 1763), (4124, 3299), (141, 23666), (12, 7411), (8236, 7379), (140, 7539), (268, 7411), (524, 7411), (4108, 4081), (8204, 7411), (6172, 9443), (6172, 17635), (6172, 2017), (4124, 4065), (18526, 14241), (6172, 18401), (2277, 5144), (12324, 3291), (8196, 3323)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(16517, 7192), (6292, 1387), (6420, 1259), (6676, 1259), (141, 7184), (14, 7184), (12, 7184), (237, 7184), (205, 7184), (140, 7184), (268, 7184), (524, 7184), (2285, 5136), (12332, 4049), (20574, 12193), (12332, 20433), (8204, 7184), (16525, 7184), (14356, 1259), (22677, 1130), (2132, 9387), (22677, 1128), (22685, 1120), (2260, 9515), (2388, 9387), (2644, 9387), (20637, 3168), (6228, 9387), (22685, 9312), (6, 11312), (8357, 19546), (197, 11312)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(141, 11312), (14, 11312), (12, 11312), (8365, 19536), (8365, 23632), (8365, 19538), (8365, 23634), (237, 15376), (8365, 3152), (8365, 7248), (205, 11312), (140, 11312), (268, 11312), (524, 11312), (2253, 13360), (4301, 11312), (18524, 9379), (8333, 19570), (18524, 9635), (18524, 9891), (20572, 11427), (18524, 13475), (8333, 19568), (8333, 23664), (6301, 25696), (6172, 25696), (6300, 25696), (6428, 25696), (6684, 25696), (8333, 7184), (30740, 1259), (16525, 11312)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(10405, 21594), (12453, 19546), (8325, 19578), (16517, 11312), (2389, 9386), (2261, 9514), (2261, 9770), (2293, 1032), (10421, 17482), (2421, 1162), (2293, 1290), (2293, 1546), (12469, 19530), (10421, 21578), (2229, 25674), (2261, 1066), (2100, 9355), (2261, 1064), (2389, 1194), (2261, 1322), (2261, 1578), (2269, 1056), (4317, 3104), (2269, 5152), (2261, 17450), (2293, 17418)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 23 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (br.1 < 15 ∧ (g br.1).length < 3) &&
        (List.range 15).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 23
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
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
theorem hcert : check 9 22 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29760_aux

theorem PEqualNP.Outside.L_lib_29760 : (let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29760_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 9 22 PEqualNP.Outside.L_lib_29760_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29760_aux.hcert

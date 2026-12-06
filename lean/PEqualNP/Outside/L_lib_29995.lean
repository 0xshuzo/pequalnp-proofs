import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29995_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 4], [2, 10], [0, 14], [1, 2], [1, 5], [2, 7], [1, 15], [1, 8], [2, 9], [1, 3], [2, 11], [0, 12], [2, 13], [0, 2], [0, 6], [0, 1]]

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
  a.testBit 3 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(0, [0,0,33,34,0,35,36,37,38,39,40,41,42,43,44,36]), (1, [51,0,0,52,53,54,55,56,57,58,0,59,60,61,62,63]), (12, [80,81,0,81,82,83,84,85,86,87,81,81,0,0,88,89]), (11, [0,72,73,72,74,75,76,77,78,79,72,0,0,2,90,91]), (10, [64,65,0,65,66,67,68,69,70,71,0,0,3,92,93,94]), (1, [105,0,0,52,106,107,55,56,57,58,0,108,109,110,62,63]), (12, [119,81,0,81,120,121,122,85,86,87,123,122,0,0,124,122]), (11, [0,72,114,72,115,116,117,77,78,79,118,0,0,6,125,117]), (10, [111,65,0,65,112,113,68,69,70,71,0,0,7,126,93,94]), (15, [0,0,97,98,99,100,101,102,103,104,5,8,127,128,129,0]), (14, [0,0,45,45,46,47,0,48,49,50,1,4,95,96,0,9]), (9, [140,0,141,0,140,140,140,140,140,0,142,143,144,145,146,140]), (8, [138,139,0,11,138,138,138,138,0,0,147,148,149,150,151,138]), (7, [135,0,136,137,135,135,135,0,0,12,152,153,154,155,156,135]), (5, [133,134,0,134,133,0,133,0,13,157,158,159,160,161,162,133]), (4, [130,0,131,132,0,0,130,14,163,164,165,166,167,168,169,130]), (1, [51,0,0,52,53,54,55,56,57,58,0,59,60,61,62,63]), (12, [80,81,0,81,82,83,84,85,86,87,81,81,0,0,88,89]), (11, [0,72,73,72,74,75,76,77,78,79,72,0,0,17,90,91]), (10, [64,65,0,65,66,67,68,69,70,71,0,0,18,92,93,94]), (1, [105,0,0,52,106,107,55,56,57,58,0,108,109,110,62,63]), (12, [119,81,0,81,120,121,122,85,86,87,123,122,0,0,124,122]), (11, [0,72,114,72,115,116,117,77,78,79,118,0,0,21,125,117]), (10, [111,65,0,65,112,113,68,69,70,71,0,0,22,126,93,94]), (15, [0,0,97,98,99,100,101,102,103,104,20,23,127,128,129,0]), (14, [0,15,45,45,46,47,0,48,49,50,16,19,95,96,0,24]), (13, [0,32,0,32,10,25,170,171,172,173,32,32,32,0,174,175]), (2, [0,183,0,184,185,186,183,187,188,189,190,191,192,193,0,194]), (3, [29,0,0,0,30,31,26,176,177,178,179,180,181,182,27,195])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(953, 16454), (952, 71), (936, 71), (15370, 32885), (15386, 32837), (13, 15442), (15386, 32869), (16398, 32833), (15386, 33221), (15386, 33093), (525, 15442), (16398, 35905), (16398, 34881), (16398, 45121), (16398, 41025), (15386, 49217), (16396, 3139), (16444, 3139), (16428, 3139), (16780, 3139), (16652, 3139), (16908, 3139), (17420, 67), (10, 32885), (17420, 82), (17420, 226), (61, 66), (138, 32885), (778, 32885), (522, 32885), (17420, 2115), (17420, 12355)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(17420, 8259), (61, 16450), (61, 32834), (22540, 1091), (1034, 32885), (22540, 1106), (22540, 1250), (61, 1090), (1162, 32885), (1802, 32885), (1546, 32885), (3082, 32885), (18444, 13379), (18492, 13379), (18476, 13379), (61, 3138), (3210, 32885), (3850, 32885), (3594, 32885), (26636, 5187), (7178, 32885), (26636, 5202), (26636, 5346), (61, 7234), (7306, 32885), (7946, 32885), (7690, 32885), (23562, 32885), (61, 40002), (19466, 32885), (61, 35906), (22540, 9283)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(61, 17474), (61, 33858), (20492, 3139), (24588, 3139), (3083, 49220), (49164, 3139), (3083, 49268), (3083, 49252), (15, 32832), (3083, 49604), (3083, 49476), (49676, 3139), (11, 50244), (26, 50244), (170, 50244), (2059, 50244), (12299, 50244), (8203, 50244), (1035, 55364), (1050, 55364), (1194, 55364), (13323, 51268), (13323, 51316), (13323, 51300), (15, 34880), (15, 35904), (5131, 59460), (5146, 59460), (5290, 59460), (15, 38976), (15, 40000), (15, 55360)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(15, 51264), (9227, 55364), (3083, 53316), (3083, 57412), (15, 49216), (16398, 32849), (15530, 32853), (29, 15586), (16398, 32881), (15402, 33237), (16398, 33009), (16170, 32981), (157, 16226), (16398, 33265), (669, 15714), (16398, 33777), (15658, 33493), (16398, 36849), (16398, 35825), (16398, 46065), (16398, 41969), (15658, 49873), (16398, 36337), (16398, 35313), (16398, 45553), (16398, 41457), (669, 32098), (16398, 36081), (16398, 35057), (16398, 45297), (16398, 41201), (16170, 49361)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(15914, 33237), (16398, 35953), (16398, 34929), (16398, 45169), (16398, 41073), (31786, 33237), (15530, 33109), (541, 15586), (16398, 35921), (16398, 34897), (16398, 45137), (16398, 41041), (15530, 49233), (61, 15426), (15498, 32885), (16138, 32885), (15882, 32885), (61, 31810), (61, 48194), (904, 71), (776, 71), (520, 71), (4025, 16454), (3001, 16454), (13241, 16454), (9145, 16454), (17337, 70), (12, 3139), (60, 3139), (44, 3139), (396, 3139), (268, 3139)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(524, 3139), (17337, 1094), (17337, 6214), (4108, 3139), (8204, 3139), (17337, 32838), (33721, 16454)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 29 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 29
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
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
theorem hcert : check 10 28 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29995_aux

theorem PEqualNP.Outside.L_lib_29995 : (let N : List (List ℕ) := [[1, 4], [2, 10], [0, 14], [1, 2], [1, 5], [2, 7], [1, 15], [1, 8], [2, 9], [1, 3], [2, 11], [0, 12], [2, 13], [0, 2], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29995_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 10 28 PEqualNP.Outside.L_lib_29995_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29995_aux.hcert

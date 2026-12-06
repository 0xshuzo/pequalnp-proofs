import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30072_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 13], [5, 6], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [0, 14], [4, 5], [0, 1]]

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
  a.testBit 8 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(5, [0,18,19,19,19,0,0,20,19,21,22,23,18,24,18]), (13, [26,27,28,28,0,0,29,30,28,31,32,33,27,0,27]), (0, [0,0,35,35,35,35,36,0,35,37,38,39,40,41,42]), (9, [54,0,0,55,56,57,58,59,60,0,61,62,59,63,59]), (2, [70,71,0,0,72,73,74,75,76,77,0,78,79,80,81]), (10, [82,83,84,0,85,86,87,88,84,89,0,0,90,91,92]), (9, [65,0,0,66,67,68,69,65,60,0,4,5,65,93,94]), (4, [97,98,99,98,0,0,0,100,99,101,99,99,98,102,103]), (2, [70,71,0,0,72,73,74,75,76,77,0,110,79,80,81]), (6, [0,111,112,112,112,112,0,113,112,114,115,116,0,117,118]), (6, [0,119,120,120,120,120,0,113,120,114,121,122,0,123,124]), (9, [54,0,0,106,107,57,108,109,60,0,8,9,10,125,126]), (11, [64,6,95,0,0,96,7,104,95,105,95,0,11,127,128]), (9, [54,0,0,55,129,57,130,59,60,0,131,132,133,63,133]), (14, [0,0,49,50,51,52,53,3,12,13,134,135,136,137,0]), (7, [43,0,44,45,46,47,48,0,0,14,138,139,43,140,141]), (3, [146,147,148,0,0,149,150,151,148,152,153,154,147,0,147]), (1, [0,0,0,0,25,1,34,2,15,142,143,144,145,16,145])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(3541, 28714), (316, 4099), (444, 4099), (828, 4099), (1340, 4099), (2364, 4099), (8508, 4099), (8621, 20562), (8589, 20578), (3509, 28682), (8460, 4131), (3509, 28746), (8588, 4131), (8972, 4131), (9484, 4131), (10508, 4131), (445, 20546), (317, 20610), (381, 20610), (829, 20610), (1341, 20610), (2365, 20610), (898, 4097), (8509, 20610), (898, 20481), (770, 4225), (770, 4285), (770, 4281), (770, 4273), (770, 4257), (770, 4289), (770, 20604)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(770, 20600), (8495, 20560), (770, 20576), (319, 20544), (897, 20606), (9129, 23638), (8495, 21200), (929, 20574), (319, 21184), (319, 21120), (768, 4159), (8495, 24272), (8495, 23248), (9121, 20574), (3461, 20602), (3334, 4737), (3334, 4793), (3334, 4785), (3334, 4769), (3334, 4801), (389, 20602), (262, 5817), (10153, 20566), (421, 20570), (1977, 20550), (388, 4155), (260, 4155), (772, 4155), (2310, 5817), (1977, 20486), (8613, 20570), (16644, 4155)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(1413, 20602), (1286, 6841), (1284, 4155), (11177, 21590), (1445, 20570), (3001, 21574), (1412, 4155), (1796, 4155), (3001, 21510), (9637, 20570), (17668, 4155), (3334, 12977), (3334, 21121), (3332, 4155), (3493, 20570), (3477, 28778), (3525, 20506), (3348, 12331), (3476, 12331), (3860, 12331), (3525, 28698), (19732, 12331), (3460, 4155), (3844, 4155), (953, 23558), (945, 23558), (961, 23558), (896, 4159), (1977, 22534), (382, 6785), (380, 6785), (3540, 12331)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(3924, 12331), (1404, 6785), (3412, 12331), (8572, 6785), (16764, 6785), (382, 4737), (380, 4737), (1404, 4737), (2428, 4737), (8572, 4737), (16764, 4737), (9137, 23558), (17152, 4159), (11685, 20570), (19716, 4155), (8495, 21072), (319, 21056), (8495, 24144), (8495, 23120), (319, 20992), (8495, 23632), (8495, 22608), (319, 20480), (770, 28784), (770, 5305), (770, 6329), (770, 12465), (770, 20609), (445, 20994), (8621, 23634), (8621, 22610), (445, 20482)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(397, 28786), (3509, 20490), (268, 12339), (429, 28754), (3509, 20554), (396, 12339), (780, 12339), (1292, 12339), (2316, 12339)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 18 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (br.1 < 15 ∧ (g br.1).length < 3) &&
        (List.range 15).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 18
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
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
theorem hcert : check 8 17 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30072_aux

theorem PEqualNP.Outside.L_lib_30072 : (let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 13], [5, 6], [0, 6], [0, 12], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [0, 14], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30072_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 8 17 PEqualNP.Outside.L_lib_30072_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30072_aux.hcert

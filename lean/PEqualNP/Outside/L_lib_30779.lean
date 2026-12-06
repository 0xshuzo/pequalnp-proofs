import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30779_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 2], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 16], [11, 12], [0, 12], [0, 1], [2, 3], [3, 4, 15], [3, 4], [10, 11]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 17).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 17) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 17) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 17 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 17 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 17).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(11, [0,20,21,22,21,21,21,21,21,21,21,0,0,23,21,24,25]), (5, [29,30,31,32,31,0,0,0,33,34,35,36,37,38,31,39,40]), (7, [42,43,44,45,44,44,44,0,0,0,46,47,48,49,44,50,51]), (16, [53,54,55,56,55,55,55,55,55,55,0,0,57,58,55,59,0]), (9, [63,64,65,66,65,65,65,65,65,0,0,67,68,69,65,70,0]), (3, [0,26,27,0,0,0,28,1,41,2,52,3,60,61,27,62,4]), (11, [0,72,73,74,73,74,73,73,73,73,73,0,0,75,73,76,77]), (7, [81,82,83,84,83,84,83,0,0,0,85,86,87,88,83,89,90]), (16, [92,93,94,95,94,95,94,94,94,94,0,0,96,97,94,98,0]), (9, [102,103,104,105,104,105,104,104,104,0,0,106,107,108,104,109,0]), (5, [6,78,79,79,79,0,0,0,80,7,91,8,99,100,79,101,9]), (11, [0,111,112,113,112,113,112,113,112,112,112,0,0,114,112,115,116]), (16, [120,121,122,123,122,123,122,123,122,122,0,0,124,125,122,126,0]), (9, [130,131,132,133,132,133,132,133,132,0,0,134,135,136,132,137,0]), (7, [11,117,118,118,118,118,118,0,0,0,119,12,127,128,118,129,13]), (16, [141,141,142,141,142,141,142,141,142,141,0,0,143,141,144,145,0]), (11, [0,139,140,140,140,140,140,140,140,140,15,0,0,146,140,147,140]), (11, [0,149,150,150,150,150,150,150,150,150,150,0,0,151,150,152,153]), (0, [0,0,0,19,5,71,10,110,14,138,16,148,17,154,155,156,157])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(68265, 21846), (5457, 84654), (8203, 20468), (5457, 84652), (5457, 92844), (8203, 53236), (8203, 86004), (4081, 16398), (4081, 16396), (68273, 21838), (49, 24462), (4049, 16430), (12171, 16436), (4049, 16428), (68305, 21806), (68145, 21902), (68561, 21550), (2097, 22414), (4049, 20526), (4049, 24620), (12171, 49204), (67633, 22414), (68337, 21774), (241, 24078), (3921, 16558), (11787, 16628), (3921, 16556), (68433, 21678), (2289, 22030), (3921, 20654), (3921, 24748), (11787, 49396)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(67825, 22030), (68593, 21518), (66545, 22542), (3409, 82606), (10251, 82932), (3409, 82604), (3409, 86702), (3409, 90796), (10251, 115700), (4081, 20494), (4081, 24588), (4081, 49164), (1009, 89102), (3409, 17070), (76811, 17396), (3409, 17068), (3057, 87054), (3409, 21166), (3409, 25260), (76811, 50164), (68257, 21854), (5441, 84670), (8235, 20436), (5441, 84668), (5441, 92860), (8235, 53204), (8235, 85972), (4033, 16446), (4033, 16444), (68289, 21822), (193, 24126), (3905, 16574)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(11819, 16596), (3905, 16572), (68417, 21694), (2241, 22078), (3905, 20670), (3905, 24764), (11819, 49364), (67777, 22078), (68545, 21566), (66497, 22590), (3393, 82622), (10283, 82900), (3393, 82620), (3393, 86718), (3393, 90812), (10283, 115668), (4033, 20542), (4033, 24636), (4033, 49212), (961, 89150), (3393, 17086), (76843, 17364), (3393, 17084), (3009, 87102), (3393, 21182), (3393, 25276), (76843, 50132), (68225, 21886), (5377, 84734), (8363, 20308), (5377, 84732), (5377, 92924)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(8363, 53076), (8363, 85844), (3841, 16638), (3841, 16636), (68353, 21758), (66305, 22782), (3329, 82686), (10411, 82772), (3329, 82684), (3329, 86782), (3329, 90876), (10411, 115540), (3841, 20734), (3841, 24828), (3841, 49404), (769, 89342), (3329, 17150), (76971, 17236), (3329, 17148), (2817, 87294), (3329, 21246), (3329, 25340), (76971, 50004), (68097, 22014), (5121, 84990), (5121, 84988), (74411, 19796), (3073, 82940), (78507, 19796), (90795, 36180), (107179, 19796), (5121, 93180)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(5121, 117756), (2049, 22526), (4097, 20478), (4097, 20476), (4097, 28668), (4097, 53244), (4097, 86012), (76457, 21846), (84649, 38230), (101033, 21846), (67585, 22526)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 19 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (br.1 < 17 ∧ (g br.1).length < 3) &&
        (List.range 17).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 19
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 17) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 17, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 17, w ≠ v → w ∉ g v →
      (∀ u < 17, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 17, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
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
theorem hcert : check 5 18 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30779_aux

theorem PEqualNP.Outside.L_lib_30779 : (let N : List (List ℕ) := [[1, 2], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 16], [11, 12], [0, 12], [0, 1], [2, 3], [3, 4, 15], [3, 4], [10, 11]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30779_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 5 18 PEqualNP.Outside.L_lib_30779_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30779_aux.hcert

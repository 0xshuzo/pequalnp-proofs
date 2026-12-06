import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29745_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[4, 5], [5, 6], [9, 10, 11], [0, 4], [1, 5], [6, 12], [7, 8], [8, 13], [14, 15], [3, 4, 10, 11], [3, 4, 11], [3, 4], [6, 7], [2, 8], [2, 3, 15], [2, 3]]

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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(5, [27,28,29,29,27,0,0,30,31,32,33,34,0,35,36,37]), (5, [27,28,39,40,27,0,0,30,30,32,33,34,0,41,42,43]), (5, [47,28,48,49,47,0,0,50,51,52,53,54,0,55,56,57]), (5, [58,28,59,35,58,0,0,60,61,62,63,64,0,35,65,66]), (3, [0,26,0,0,0,38,26,1,26,44,45,46,2,3,26,67]), (1, [4,0,68,69,70,0,0,71,72,73,74,75,76,77,78,79]), (15, [82,83,0,0,84,85,83,82,83,86,87,88,82,89,83,0]), (5, [95,28,96,97,95,0,0,98,99,100,101,102,0,103,104,105]), (6, [5,80,81,6,90,91,0,0,0,92,93,94,7,106,107,108]), (4, [17,0,18,19,0,0,20,21,22,23,24,25,8,109,110,111]), (5, [120,121,122,49,123,0,0,124,51,125,126,127,0,128,129,130]), (0, [0,9,112,113,0,0,114,115,116,117,118,119,10,131,132,133]), (13, [134,135,0,136,137,134,135,135,0,138,139,140,134,0,141,142]), (11, [144,145,145,0,0,144,145,145,145,145,145,0,144,146,145,147]), (7, [152,153,154,155,156,152,153,0,0,157,158,159,152,0,160,161]), (12, [16,11,12,143,13,16,0,0,148,149,150,151,0,14,162,163])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(4129, 17374), (17, 4130), (533, 4130), (25, 4130), (17365, 4130), (17301, 4130), (17173, 4130), (529, 4130), (1041, 4130), (2065, 4130), (12981, 16714), (49, 17358), (4177, 34), (4177, 558), (4177, 17326), (4177, 17198), (561, 17870), (1073, 17358), (2097, 17358), (4177, 8750), (4177, 16942), (4177, 33326), (12949, 16746), (565, 16842), (4177, 16810), (8757, 16842), (16949, 33226), (33333, 16842), (13493, 17226), (12981, 17738), (12981, 18762), (49, 21454)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(565, 20938), (41, 17366), (8885, 20810), (16681, 8918), (561, 21966), (1073, 21454), (2097, 21454), (8757, 20938), (16949, 37322), (33333, 20938), (49, 25550), (565, 25034), (4177, 25518), (4177, 25390), (561, 26062), (1073, 25550), (2097, 25550), (16949, 41418), (33333, 25034), (12981, 49482), (97, 542), (97, 26), (97, 18), (97, 17310), (97, 17182), (97, 538), (97, 1050), (97, 2074), (113, 4098), (97, 8734), (97, 16926), (97, 33310)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(21429, 66), (20905, 598), (53665, 90), (12981, 49474), (12973, 49490), (12949, 49506), (13485, 50002), (12973, 50514), (12973, 51538), (61857, 90), (21421, 82), (21397, 98), (21933, 594), (21421, 1106), (21421, 2130), (49, 4162), (565, 4162), (57, 4162), (17333, 4162), (17205, 4162), (561, 4162), (1073, 4162), (2097, 4162), (8757, 4162), (16949, 4162), (33333, 4162), (20905, 8790), (37289, 16982), (20905, 33366), (8725, 4130), (16917, 4130), (33301, 4130)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(525, 4130), (9, 17398), (17357, 4130), (17293, 4130), (16649, 8950), (521, 17910), (1033, 17398), (2057, 17398), (33, 17374), (21453, 34), (20937, 566), (21453, 50), (20809, 8886), (21965, 562), (21453, 1074), (21453, 2098), (20937, 8758), (37321, 16950), (20937, 33334), (8717, 4130), (16393, 33782), (33293, 4130), (12449, 17246), (4661, 8386), (12457, 17238), (4653, 8402), (5165, 8914), (4653, 9426), (4653, 10450), (28841, 33622), (45225, 17238), (4137, 17366)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(16037, 16730), (4145, 20422), (4145, 28614), (4145, 53190), (20777, 8918), (4649, 17878), (5161, 17366), (6185, 17366), (4257, 17246), (12853, 194), (28969, 726), (4265, 17238), (12845, 210), (4777, 17750), (5289, 17238), (6313, 17238), (20649, 33622), (37033, 17238), (20521, 33750), (36905, 17366)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 16
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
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
theorem hcert : check 9 15 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29745_aux

theorem PEqualNP.Outside.L_lib_29745 : (let N : List (List ℕ) := [[4, 5], [5, 6], [9, 10, 11], [0, 4], [1, 5], [6, 12], [7, 8], [8, 13], [14, 15], [3, 4, 10, 11], [3, 4, 11], [3, 4], [6, 7], [2, 8], [2, 3, 15], [2, 3]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29745_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 9 15 PEqualNP.Outside.L_lib_29745_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29745_aux.hcert

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29719_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [6, 14], [0, 6], [0, 1]]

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
  a.testBit 6 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(8, [34,0,0,35,36,35,34,34,0,37,35,35,38,35,35,39]), (9, [45,45,0,46,47,48,45,49,50,0,0,51,52,53,54,55]), (12, [43,44,1,56,56,0,0,57,58,59,56,60,0,61,62,63]), (5, [74,75,76,77,78,0,0,79,80,81,77,77,82,0,83,84]), (13, [85,86,87,88,89,88,0,90,91,92,88,88,93,0,0,94]), (11, [68,68,68,69,0,0,68,70,71,72,69,0,73,3,4,95]), (5, [97,75,76,77,98,0,0,99,100,81,77,77,101,0,102,84]), (13, [103,86,87,88,104,88,0,105,106,92,88,88,107,0,0,94]), (2, [42,42,0,0,0,2,42,64,65,66,67,5,96,6,7,108]), (9, [45,45,0,46,112,48,45,49,50,0,0,51,52,53,54,55]), (12, [110,111,9,56,56,0,0,113,58,59,56,60,0,61,62,114]), (5, [116,117,118,77,78,0,0,119,80,81,77,77,82,0,83,120]), (13, [121,122,123,88,89,88,0,124,91,92,88,88,93,0,0,125]), (11, [68,68,68,69,0,0,68,70,71,72,69,0,73,11,12,95]), (5, [126,117,118,77,98,0,0,127,100,81,77,77,101,0,102,120]), (13, [128,122,123,88,104,88,0,129,106,92,88,88,107,0,0,125]), (2, [42,42,0,0,0,10,42,64,65,66,115,13,96,14,15,108]), (7, [41,0,8,109,16,109,41,0,0,130,109,109,131,109,109,132]), (8, [34,0,0,35,17,35,34,34,0,37,35,35,38,35,35,39]), (0, [0,0,133,134,135,134,136,0,137,138,134,134,139,134,134,140]), (7, [141,0,142,109,143,109,141,0,0,130,109,109,144,109,109,145]), (4, [149,149,149,150,0,0,149,151,152,153,150,154,0,155,156,157]), (5, [74,165,76,77,78,0,0,79,80,81,77,77,82,0,166,167]), (12, [168,169,170,171,172,0,0,173,174,175,171,171,0,176,171,177]), (11, [161,161,161,69,0,0,161,162,163,72,69,0,164,22,23,178]), (5, [97,165,76,77,98,0,0,99,100,81,77,77,101,0,180,167]), (12, [181,182,183,184,184,0,0,185,186,187,184,188,0,189,183,190]), (2, [148,148,0,0,0,21,148,158,159,160,67,24,179,25,26,191]), (5, [194,165,195,77,195,0,0,196,197,81,77,77,198,0,199,167]), (13, [200,201,202,88,202,88,0,203,204,92,88,88,205,0,0,206]), (4, [149,149,149,192,0,0,149,151,152,153,192,193,0,28,29,157]), (8, [147,0,0,35,27,35,147,147,0,37,35,35,30,35,35,207])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br1 : List (ℕ × List ℕ) := [(14, [0,33,0,40,18,40,0,19,20,146,40,40,31,40,0,208])]

def branches : List (List (ℕ × List ℕ)) := [br0, br1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(4565, 28202), (449, 25660), (36950, 28073), (4561, 27692), (36950, 28585), (4545, 25660), (33217, 25660), (4183, 27688), (193, 25660), (71, 25656), (32870, 5529), (229, 5658), (579, 25660), (2667, 5140), (37458, 27821), (611, 5148), (707, 25660), (835, 25660), (2659, 5148), (4675, 25660), (8771, 5148), (16963, 5148), (33347, 25660), (103, 5144), (103, 5528), (103, 5400), (103, 5656), (103, 7192), (103, 29720), (103, 21528), (229, 38426), (199, 25656)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(327, 25656), (583, 25656), (497, 1028), (2119, 25656), (119, 3080), (2247, 25656), (2375, 25656), (119, 3592), (6215, 25656), (43078, 1465), (4309, 3626), (4561, 3116), (4183, 3112), (10311, 1080), (10311, 1464), (10311, 1336), (4183, 3624), (10311, 5176), (10311, 17464), (4309, 36394), (51270, 9657), (4309, 11818), (4561, 11308), (4183, 11304), (18503, 9272), (18503, 9656), (18503, 9528), (4183, 11816), (18503, 13368), (4309, 44586), (34887, 25656), (4167, 25656)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(41030, 1465), (8263, 1080), (8263, 1464), (8263, 1336), (8263, 5176), (8263, 17464), (49222, 9657), (16455, 9272), (16455, 9656), (16455, 9528), (16455, 13368), (32839, 25656), (36950, 27817), (32870, 5273), (485, 5658), (37458, 28077), (103, 5272), (485, 38426), (241, 1028), (43078, 1209), (4305, 3118), (4305, 3116), (10311, 1208), (4305, 35886), (51270, 9401), (4305, 11310), (4305, 11308), (18503, 9400), (4305, 44078), (41030, 1209), (8263, 1208), (49222, 9401)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(16455, 9400), (36950, 28329), (4289, 25660), (32961, 25660), (4181, 28330), (36950, 27689), (4177, 27822), (65, 25790), (4437, 28330), (36950, 28201), (4161, 25790), (32833, 25790), (193, 25916), (4309, 28458), (4305, 27948), (4289, 25916), (32961, 25916), (4183, 28200), (449, 29756), (71, 29752), (87, 31784), (103, 1048), (215, 31784), (343, 31784), (599, 31784), (103, 3096), (32870, 26009), (32870, 17817), (32855, 31784), (199, 29752), (327, 29752), (583, 29752)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(2119, 29752), (2247, 29752), (2375, 29752), (38982, 26041), (4565, 3626), (10311, 21560), (4565, 36394), (34918, 5529), (501, 24074), (497, 23564), (119, 23560), (2151, 5144), (2151, 5528), (2151, 5400), (119, 24072), (119, 31752), (501, 56842), (34887, 29752), (36934, 26041), (8263, 21560), (49222, 5529), (16837, 5658), (497, 21508), (16455, 5144), (16455, 5528), (16455, 5400), (16455, 5656), (16455, 7192), (497, 29700), (16837, 38426), (32839, 29752), (4545, 1052)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(4545, 3100), (41046, 7593), (4545, 1084), (8279, 7592), (8279, 7464), (8279, 7208), (8279, 23592), (49238, 15785), (4565, 11818), (4545, 9276), (16471, 15784), (16471, 15656), (16471, 15400), (4565, 44586), (33217, 29756), (4565, 60970)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 33 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 33
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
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
theorem hcert : check 8 32 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29719_aux

theorem PEqualNP.Outside.L_lib_29719 : (let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [6, 13], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6], [6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29719_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 8 32 PEqualNP.Outside.L_lib_29719_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29719_aux.hcert

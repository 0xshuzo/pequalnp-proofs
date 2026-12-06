import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29799_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [0, 6], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 14).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 14) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 14 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(11, [44,44,45,44,0,0,46,44,47,44,48,0,45,49]), (3, [52,52,53,0,0,54,55,52,56,52,57,0,53,58]), (13, [0,0,62,63,62,64,62,65,66,67,68,69,62,0]), (6, [0,74,75,76,75,77,0,78,79,80,81,82,75,0]), (5, [61,2,61,61,61,0,0,61,70,71,72,73,0,3]), (6, [0,88,89,90,89,91,0,92,93,94,95,96,89,0]), (6, [0,74,75,97,75,91,0,78,79,80,81,98,75,0]), (5, [61,5,61,61,61,0,0,61,70,71,72,73,0,6]), (4, [60,4,83,60,0,0,0,60,84,85,86,87,83,7]), (11, [44,44,59,44,0,0,46,44,47,44,48,0,8,49]), (10, [42,42,0,0,43,0,50,42,51,42,0,1,9,99]), (4, [106,107,83,108,0,0,0,106,84,109,110,111,112,113]), (3, [121,121,121,0,0,122,123,121,124,121,125,0,126,127]), (4, [106,117,83,118,0,0,0,106,84,119,120,12,112,128]), (6, [0,139,140,141,142,77,0,143,144,145,146,147,142,0]), (5, [134,134,134,134,135,0,0,134,136,134,137,138,0,14]), (13, [0,0,132,133,15,64,148,149,150,151,152,69,148,0]), (10, [130,130,0,0,131,16,153,130,154,130,0,155,131,156]), (13, [0,0,167,168,134,64,134,169,170,171,172,173,134,0]), (6, [0,177,140,97,142,77,0,143,178,145,179,147,142,0]), (5, [166,18,166,166,135,0,0,166,174,175,72,176,0,19]), (10, [165,165,0,0,20,180,181,165,182,165,0,183,60,184]), (8, [158,0,0,159,159,160,161,158,0,162,163,164,21,185]), (5, [193,193,193,193,135,0,0,193,194,193,195,196,0,142]), (6, [0,190,191,192,23,91,0,197,198,199,200,201,202,0]), (4, [129,17,157,22,0,0,0,129,186,187,188,122,189,24]), (6, [0,208,75,209,210,77,0,78,79,80,81,82,210,0]), (5, [138,138,138,138,205,0,0,138,206,138,207,138,0,26]), (13, [0,0,132,204,27,64,148,149,150,211,212,69,148,0]), (13, [0,0,62,213,138,64,138,65,214,67,215,69,138,0]), (6, [0,219,75,220,210,77,0,78,221,80,222,82,210,0]), (5, [176,29,176,176,205,0,0,176,216,217,218,176,0,30])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br1 : List (ℕ × List ℕ) := [(10, [165,165,0,0,31,180,181,165,182,165,0,183,60,184]), (8, [158,0,0,159,159,160,161,158,0,162,163,164,32,185]), (5, [196,196,196,196,205,0,0,196,225,196,226,196,0,210]), (6, [0,223,191,224,34,91,0,197,198,227,200,201,202,0]), (4, [203,28,83,33,0,0,0,203,84,85,86,126,112,35]), (3, [121,121,121,0,0,25,123,121,124,121,125,0,36,127]), (2, [105,105,0,0,0,11,114,105,115,105,116,13,37,228]), (11, [101,101,101,101,0,0,102,101,103,101,104,0,38,229]), (12, [0,41,10,100,39,230,0,231,232,233,234,235,0,236])]

def branches : List (List (ℕ × List ℕ)) := [br0, br1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(213, 6698), (1667, 4156), (1747, 6188), (2699, 4148), (1763, 6156), (2763, 4148), (2955, 4148), (3723, 4148), (10891, 4148), (1731, 4156), (1923, 4156), (651, 4148), (3827, 4108), (3795, 4140), (715, 4148), (907, 4148), (1675, 4148), (8843, 4148), (2189, 13890), (157, 13890), (189, 13890), (2731, 12372), (663, 14408), (671, 12384), (2859, 12500), (2731, 12628), (3243, 12884), (2731, 13396), (671, 14400), (445, 13890), (701, 13378), (1205, 14922)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(2237, 13890), (8381, 5698), (10923, 4180), (663, 6216), (671, 4192), (11051, 4308), (10923, 4436), (11435, 4692), (10923, 5204), (671, 6208), (2795, 4116), (2795, 4372), (3307, 4628), (2795, 5140), (2205, 13890), (8349, 5698), (2731, 4180), (695, 6216), (8863, 4192), (2859, 4308), (2731, 4436), (3243, 4692), (2731, 5204), (703, 6208), (8887, 6216), (8895, 6208), (9859, 4156), (727, 6184), (2703, 4144), (2767, 4144), (2959, 4144), (3727, 4144)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(647, 4144), (149, 14922), (229, 4634), (743, 4120), (1255, 4632), (743, 5144), (743, 6160), (2799, 4112), (229, 12826), (711, 4144), (903, 4144), (1671, 4144), (2277, 4634), (2791, 4120), (3303, 4632), (2791, 5144), (655, 4144), (751, 6160), (719, 4144), (911, 4144), (1679, 4144), (2197, 12874), (8847, 4144), (2277, 12826), (149, 12906), (1667, 4144), (237, 5650), (667, 12356), (663, 12392), (687, 12368), (181, 14922), (943, 12368)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(1711, 12368), (2735, 12368), (8373, 6730), (8875, 4180), (9891, 4184), (8879, 4176), (9003, 4308), (8875, 4436), (9387, 4692), (8875, 5204), (8879, 6224), (671, 12352), (795, 12484), (667, 12612), (1175, 12904), (671, 13408), (1731, 4144), (1923, 4144), (237, 7698), (9859, 4144), (747, 4116), (385, 4120), (409, 12870), (481, 4120), (449, 4120), (921, 13382), (1433, 12870), (2529, 4120), (1667, 4120), (173, 13906), (683, 12372), (695, 14408)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(811, 12500), (687, 12624), (1195, 12884), (687, 13392), (687, 14416), (429, 13906), (685, 13394), (2221, 13906), (8365, 5714), (8879, 4432), (8879, 5200), (1763, 4120), (1731, 4120), (1923, 4120), (3811, 4120), (9859, 4120), (8577, 4120), (747, 4372), (1259, 4628), (747, 5140), (751, 4112), (8341, 4714), (8859, 4164), (8855, 4200), (687, 4176), (943, 4176), (1711, 4176), (2735, 4176), (8987, 4292), (8859, 4420), (9367, 4712), (8859, 5188)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(8863, 6208), (8863, 4160), (149, 12874), (663, 12360), (181, 12874), (2991, 12368), (3759, 12368), (8373, 4682), (663, 4168), (10927, 4176), (1175, 12872), (667, 13380), (695, 12360), (2735, 12624), (2735, 13392), (2477, 13906), (2733, 13394), (1205, 12874), (10413, 5714), (8887, 4168), (10927, 4432), (10927, 5200), (8341, 4682), (8855, 4168), (2991, 4176), (3759, 4176), (9367, 4680), (8839, 4144), (10895, 4144), (735, 4128), (341, 6826), (213, 6954)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf6 : List (ℕ × ℕ) := [(1239, 6696), (727, 7208), (735, 6176), (213, 14890)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5, lf6]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 41 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (br.1 < 14 ∧ (g br.1).length < 3) &&
        (List.range 14).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 41
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 14, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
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
theorem hcert : check 11 40 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29799_aux

theorem PEqualNP.Outside.L_lib_29799 : (let N : List (List ℕ) := [[7, 8], [9, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29799_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 11 40 PEqualNP.Outside.L_lib_29799_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29799_aux.hcert

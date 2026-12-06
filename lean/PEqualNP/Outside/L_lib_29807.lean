import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29807_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 13], [8, 9], [0, 7], [4, 5], [5, 6], [6, 7], [2, 7], [11, 12], [3, 9, 10], [3, 4, 10], [3, 4], [0, 1, 12], [0, 1], [1, 3]]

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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 14).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(12, [0,0,36,36,37,36,38,36,39,40,41,36,0,42]), (6, [35,0,0,35,35,35,0,0,43,44,45,46,47,35]), (5, [34,1,48,48,34,0,0,0,49,50,51,52,53,54]), (10, [33,33,2,0,0,55,56,57,33,33,0,58,59,60]), (10, [33,33,61,0,0,55,56,57,33,33,0,58,59,60]), (4, [32,32,3,4,0,0,0,62,32,32,63,64,65,66]), (6, [73,73,0,73,73,74,0,0,73,75,76,77,78,79]), (12, [0,0,71,72,37,6,38,71,80,81,82,71,0,83]), (12, [0,0,73,36,85,73,38,73,39,40,41,73,0,42]), (10, [86,86,34,0,0,87,88,89,86,86,0,90,91,92]), (6, [74,8,0,74,9,74,0,0,93,94,45,95,78,74]), (5, [70,7,84,48,10,0,0,0,49,50,51,96,97,54]), (4, [69,69,11,69,0,0,0,98,69,99,100,101,102,103]), (5, [104,105,84,48,106,0,0,0,49,107,108,109,110,54]), (3, [68,68,12,0,0,0,13,111,68,112,113,114,115,116]), (6, [36,36,0,74,36,74,0,0,36,36,131,132,78,133]), (10, [134,134,61,0,0,135,136,137,134,134,0,138,139,140]), (4, [130,130,15,16,0,0,0,141,130,130,142,143,144,145]), (12, [0,0,129,17,146,147,148,129,149,150,151,129,0,152]), (13, [124,0,125,0,126,127,128,18,153,154,155,156,157,0]), (0, [0,0,19,158,159,160,161,162,163,164,165,166,167,0]), (6, [73,73,0,73,73,74,0,0,73,75,76,77,78,79]), (4, [175,175,21,175,0,0,0,141,175,176,177,178,144,179]), (12, [0,0,71,72,174,22,38,71,80,180,181,71,0,182]), (0, [0,0,23,158,183,184,185,186,163,187,165,166,167,0]), (12, [0,0,71,72,194,195,38,71,80,196,197,71,0,182]), (10, [188,188,34,0,0,189,190,191,188,188,0,192,193,25]), (5, [104,24,54,54,26,0,0,0,198,199,200,201,202,54]), (13, [124,0,170,0,171,172,173,27,203,204,205,156,157,0]), (3, [123,20,168,0,0,0,169,28,206,207,208,209,210,168]), (2, [0,31,0,5,67,14,117,0,118,119,120,121,122,29])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(10409, 854), (787, 108), (1795, 28), (8249, 3974), (8313, 3974), (851, 6316), (299, 6292), (315, 6340), (595, 6572), (1363, 6828), (851, 7340), (851, 14508), (8569, 3718), (8825, 3462), (9321, 2966), (10361, 6022), (12409, 3974), (3027, 44), (2771, 300), (3539, 556), (3027, 1068), (10297, 6022), (12345, 3974), (3027, 8236), (4067, 28), (4035, 28), (3971, 28), (3843, 28), (5891, 28), (9987, 28), (8217, 3974), (2963, 108)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(1811, 108), (2835, 108), (4883, 108), (8979, 108), (2475, 84), (267, 100), (283, 100), (8233, 2966), (315, 6276), (819, 6284), (347, 6308), (8297, 2966), (859, 6308), (1371, 6308), (2395, 4260), (12393, 2966), (8539, 6308), (563, 6540), (299, 6804), (299, 7316), (819, 14476), (2523, 36), (363, 6292), (1795, 52), (8281, 4006), (4035, 52), (3971, 52), (3843, 52), (5891, 52), (9987, 52), (8553, 2710), (8809, 3478)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(10345, 5014), (10281, 5014), (12329, 2966), (2459, 100), (795, 100), (1307, 100), (2331, 100), (4379, 100), (8475, 100), (8233, 3030), (10441, 822), (2507, 52), (2507, 564), (2507, 1076), (12489, 2870), (10441, 4918), (2443, 100), (779, 100), (1291, 100), (2315, 100), (4363, 100), (8459, 100), (2491, 68), (2731, 1364), (2475, 596), (2475, 1108), (12457, 2902), (10409, 4950), (8201, 2998), (8193, 2446), (267, 8196), (267, 8308)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(267, 8292), (267, 8260), (267, 6276), (787, 6316), (1875, 6316), (2899, 4268), (9043, 6316), (1795, 6300), (4067, 8220), (4035, 8220), (3971, 8220), (3843, 4252), (5891, 8220), (9987, 6300), (2963, 8300), (1811, 6316), (2835, 4268), (4883, 8300), (8979, 6316), (267, 6324), (267, 6308), (267, 6340), (523, 7604), (267, 6836), (267, 7348), (267, 14468), (523, 9588), (267, 8820), (267, 9332), (10241, 4494), (12289, 2446), (2217, 9046)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(2289, 8462), (2273, 8462), (2241, 8462), (2177, 8462), (2473, 8790), (2801, 8462), (3241, 9046), (2049, 4494), (4097, 2446), (3059, 8204), (2995, 8268), (2555, 8196), (2443, 8308), (2443, 8292), (2491, 8260), (299, 6356), (283, 6308), (795, 6308), (1307, 6308), (2331, 4260), (8475, 6308), (299, 6868), (299, 7380), (315, 14468), (2257, 8494), (2209, 8542), (2241, 8510), (2177, 8510), (2769, 8494), (1795, 8252), (4003, 8284), (4035, 8252)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(3971, 8252), (3843, 8252), (5891, 8252), (9987, 6324), (9987, 6308), (315, 16004), (315, 15492), (2771, 8492), (3539, 8748), (3027, 9260), (10281, 5078), (12329, 3030), (2731, 9556), (2475, 8788), (2475, 9300), (2803, 8460), (3571, 8716), (3059, 9228), (10249, 5046), (12297, 2998)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 31 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (br.1 < 14 ∧ (g br.1).length < 3) &&
        (List.range 14).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 31
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) →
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 14, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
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
theorem hcert : check 10 30 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29807_aux

theorem PEqualNP.Outside.L_lib_29807 : (let N : List (List ℕ) := [[1, 13], [8, 9], [0, 7], [4, 5], [5, 6], [6, 7], [2, 7], [11, 12], [3, 9, 10], [3, 4, 10], [3, 4], [0, 1, 12], [0, 1], [1, 3]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29807_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 10 30 PEqualNP.Outside.L_lib_29807_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29807_aux.hcert

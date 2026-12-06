import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30179_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 9], [3, 5], [4, 12], [0, 6], [3, 11], [0, 1], [1, 15], [1, 2], [2, 10], [2, 5], [3, 4], [4, 13], [6, 14], [4, 6], [2, 8]]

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
  a.testBit 5 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(4, [0,25,26,26,0,27,0,28,29,30,31,27,32,33,34,26]), (6, [0,0,50,51,52,51,0,53,54,55,56,52,51,51,57,58]), (1, [63,0,0,64,65,66,67,68,69,0,70,71,72,73,74,69]), (2, [76,77,0,0,78,0,79,80,81,82,83,84,85,86,87,88]), (14, [49,1,59,60,0,60,0,61,62,2,75,3,60,60,0,89]), (6, [0,0,50,51,52,51,0,53,54,55,92,52,51,51,57,58]), (1, [93,0,0,64,94,66,95,96,97,0,98,99,72,73,74,97]), (2, [101,77,0,0,102,0,79,103,104,82,105,106,107,108,109,110]), (14, [49,5,59,60,0,60,0,61,62,6,100,7,60,60,0,89]), (9, [45,46,0,47,48,4,90,91,46,0,0,8,111,112,113,46]), (8, [42,0,0,43,44,9,114,115,0,116,117,118,119,120,121,122]), (10, [36,37,0,38,39,0,40,41,37,37,0,10,123,124,125,37]), (0, [0,0,128,128,129,129,130,0,131,132,133,129,134,135,136,128]), (6, [0,0,143,144,144,144,0,145,146,147,148,149,150,151,152,143]), (14, [153,154,155,156,0,156,0,157,158,159,160,79,156,156,0,155]), (6, [0,0,170,171,171,171,0,145,146,172,173,174,175,176,177,143]), (1, [161,0,0,161,161,161,162,163,164,0,165,166,167,168,169,15]), (1, [179,0,0,179,179,179,180,181,182,0,183,184,185,186,187,172]), (9, [83,83,0,83,83,83,188,189,190,0,0,105,191,192,193,194]), (6, [0,0,143,178,178,178,0,145,146,17,18,195,196,197,198,143]), (3, [199,200,201,0,0,202,203,204,205,206,207,208,0,209,210,201]), (14, [221,222,223,224,0,224,0,225,226,227,228,108,229,223,0,223]), (12, [211,212,213,214,0,214,215,216,217,218,219,220,0,0,21,213]), (2, [101,13,0,0,102,0,14,103,104,16,19,106,20,22,230,110]), (11, [0,35,11,0,0,126,127,12,137,138,139,0,140,141,142,23])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(3634, 45261), (3619, 32796), (2096, 45135), (3619, 32924), (3619, 33052), (3632, 45135), (3120, 45135), (3619, 36892), (3619, 57372), (3619, 49180), (3618, 32925), (2084, 34563), (2084, 34562), (2084, 34587), (2084, 34579), (2084, 34626), (2084, 34690), (126, 33153), (2084, 33177), (12398, 33169), (2084, 33539), (2084, 33538), (2084, 33563), (2084, 33555), (2674, 61581), (12396, 36627), (12392, 36627), (2160, 61454), (2611, 45260), (2611, 45388), (2672, 61454), (2611, 46156)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(28776, 36627), (2611, 45132), (28716, 36627), (28712, 36627), (2611, 61580), (2611, 61708), (29224, 33027), (2084, 33051), (29224, 33043), (2099, 61964), (29224, 33090), (29224, 33154), (29224, 33026), (29224, 36115), (29224, 35091), (2084, 37139), (2084, 41282), (2084, 49427), (2611, 62476), (634, 32901), (30760, 32774), (12906, 32917), (30760, 32839), (571, 32900), (571, 33028), (30760, 33284), (571, 33796), (571, 34820), (571, 63492), (571, 59396), (571, 51204), (571, 32772)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(2611, 61452), (2084, 33602), (2084, 33666), (13416, 35603), (29228, 33027), (29228, 33043), (29228, 33090), (29228, 33154), (29228, 33026), (29228, 36115), (29228, 35091), (29736, 35603), (1658, 32901), (13930, 32917), (1595, 32900), (1595, 33028), (2619, 33796), (1595, 34820), (1595, 63492), (1595, 59396), (1595, 51204), (1595, 32772), (2084, 37651), (2084, 41794), (2084, 49939), (2084, 33217), (63, 33152), (12398, 36753), (12398, 36241), (12398, 35217), (2084, 37265), (2084, 41409)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(12398, 49553), (63, 33024), (2084, 38675), (2084, 42818), (2084, 50963), (2080, 32799), (3682, 32925), (3746, 32797), (2097, 45134), (3746, 32861), (3746, 33053), (3633, 45134), (3121, 45134), (3746, 36893), (3746, 41053), (18481, 45134), (3874, 32925), (3616, 32799), (3104, 32799), (15970, 32925), (11874, 32925), (20066, 32925), (3635, 45132), (120, 32774), (3635, 45260), (3635, 45388), (1656, 32774), (1144, 32774), (2168, 32774), (4216, 32774), (8312, 32774), (16504, 32774)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(3698, 61581), (30250, 32965), (3635, 61452), (28712, 32839), (3635, 61580), (30506, 32965), (30248, 32839), (29736, 32839), (59, 33284), (123, 33284), (187, 33284), (315, 33284), (1083, 33284), (2107, 33284), (4155, 33284), (8315, 33284), (16443, 33284), (124, 33026), (120, 33284), (636, 33026), (1144, 33284), (2168, 33284), (4216, 33284), (8312, 33284), (16504, 33284), (120, 33796), (59, 33796), (123, 33796), (187, 33796), (315, 33796), (3123, 45644), (2107, 33796)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(4155, 33796), (8315, 33796), (16443, 33796), (635, 33796), (699, 33796), (827, 33796), (4667, 33796), (8827, 33796), (16955, 33796), (1144, 33538), (2168, 33796), (4216, 33796), (8312, 33796), (16504, 33796), (3698, 32909), (1578, 37013), (3635, 32780), (40, 36887), (1642, 37013), (3635, 32908), (1834, 37013), (1576, 36887), (1064, 36887), (2088, 36887), (9834, 37013), (18026, 37013), (3698, 37005), (5674, 41157), (3635, 36876), (4136, 41031), (5738, 57493), (3635, 37004)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf6 : List (ℕ × ℕ) := [(5930, 41157), (5672, 41031), (5160, 41031), (6184, 41031), (1658, 57477), (22058, 41157), (1595, 57348), (20520, 41031), (1595, 57476), (1595, 57604), (22056, 41031), (21544, 41031), (1595, 61444), (13930, 49301)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5, lf6]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 25 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 25
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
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
theorem hcert : check 8 24 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30179_aux

theorem PEqualNP.Outside.L_lib_30179 : (let N : List (List ℕ) := [[1, 7], [2, 9], [3, 5], [4, 12], [0, 6], [3, 11], [0, 1], [1, 15], [1, 2], [2, 10], [2, 5], [3, 4], [4, 13], [6, 14], [4, 6], [2, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30179_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 8 24 PEqualNP.Outside.L_lib_30179_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30179_aux.hcert

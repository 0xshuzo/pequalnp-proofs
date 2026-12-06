import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29783_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6]]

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
  a.testBit 11 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(3, [57,58,59,0,0,0,60,61,62,63,64,65,66,67,68]), (5, [91,92,93,94,95,0,0,96,97,98,99,94,100,101,0]), (3, [86,58,59,0,0,0,60,87,88,89,64,65,90,67,1]), (0, [0,0,103,104,105,106,106,0,107,108,109,104,106,110,111]), (7, [112,0,113,114,115,112,112,0,0,116,117,114,112,118,119]), (14, [0,83,84,85,2,102,0,3,4,120,121,85,102,122,0]), (11, [74,75,76,0,0,77,78,79,80,81,82,0,5,123,124]), (13, [54,55,56,0,69,0,0,70,71,72,73,6,125,0,126]), (6, [0,0,46,47,48,49,0,50,51,52,53,7,49,127,128]), (2, [44,45,0,0,8,44,44,44,44,129,130,0,44,131,132]), (2, [44,45,0,0,134,44,44,44,44,129,130,0,44,131,132]), (9, [42,0,0,43,9,42,42,42,42,0,133,10,42,135,136]), (5, [150,151,93,94,95,0,0,96,97,98,152,94,153,154,0]), (3, [86,58,59,0,0,0,148,87,88,89,64,65,90,149,12]), (0, [0,0,103,104,105,156,156,0,107,108,109,104,156,157,158]), (7, [159,0,113,114,115,159,159,0,0,116,117,114,159,160,161]), (14, [0,83,84,85,13,155,0,14,15,120,121,85,155,162,0]), (11, [74,145,76,0,0,77,146,79,80,81,147,0,16,163,124]), (10, [140,140,0,0,141,140,140,142,143,144,0,17,140,164,165]), (9, [139,0,0,134,18,139,139,139,139,0,166,134,139,167,168]), (2, [138,138,0,0,19,138,138,169,170,171,172,0,138,173,174]), (10, [176,177,0,0,141,176,177,178,179,180,0,181,177,177,176]), (3, [182,183,184,0,0,0,185,186,187,188,189,190,185,185,191]), (1, [195,0,0,196,197,195,198,199,200,201,0,202,198,198,195]), (5, [205,206,207,208,208,0,0,209,210,211,212,208,213,214,0]), (6, [0,0,175,21,48,22,0,192,193,194,23,203,204,204,24]), (3, [233,234,235,0,0,0,60,236,237,238,64,65,185,239,240]), (10, [232,177,0,0,141,26,177,241,242,180,0,243,177,177,244]), (9, [231,0,0,134,27,231,231,231,231,0,166,134,231,245,246]), (6, [0,0,223,224,225,226,0,227,228,229,230,28,247,247,248]), (3, [233,256,235,0,0,0,257,236,237,258,185,259,185,260,240]), (10, [232,177,0,0,141,30,177,241,242,180,0,243,177,177,244])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br1 : List (ℕ × List ℕ) := [(9, [130,0,0,130,130,130,231,130,130,0,31,130,231,245,130]), (6, [0,0,252,224,225,226,0,253,254,255,252,32,247,247,248]), (2, [222,222,0,0,29,222,222,249,250,251,33,0,222,261,262]), (1, [218,0,0,219,197,218,198,220,221,201,0,34,198,198,263]), (6, [0,0,266,267,48,268,0,269,270,271,272,273,204,204,274]), (10, [276,177,0,0,141,276,177,277,278,180,0,279,177,177,280]), (1, [285,0,0,286,197,285,198,287,288,201,0,289,198,198,290]), (13, [265,36,275,37,281,0,0,282,283,284,38,291,292,0,293]), (4, [41,11,137,20,0,0,25,215,216,217,35,264,0,39,294])]

def branches : List (List (ℕ × List ℕ)) := [br0, br1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(2453, 5226), (2078, 5089), (2070, 5097), (3098, 4581), (19385, 12358), (19499, 12372), (2070, 4200), (18479, 12368), (2078, 4192), (18479, 13264), (18479, 13136), (18479, 12880), (2070, 5224), (2152, 12311), (2152, 12310), (2152, 12308), (2160, 12303), (2062, 5105), (2060, 5105), (2120, 20535), (2160, 12430), (2160, 12556), (3594, 4597), (3080, 4215), (2056, 4215), (2070, 12296), (10248, 4215), (2160, 28687), (2152, 12304), (2152, 12438), (2152, 12564), (2152, 12822)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(2152, 13332), (2437, 5226), (2054, 5105), (2052, 5227), (18853, 13402), (2112, 20527), (2436, 5227), (2308, 5227), (2564, 5227), (3076, 5105), (18478, 13265), (18476, 13265), (18472, 12375), (2063, 20528), (2190, 20528), (2316, 20528), (2574, 20528), (18480, 12367), (18504, 4151), (18504, 4150), (19467, 4148), (2088, 12375), (18447, 4144), (18447, 5040), (18447, 4912), (18447, 4656), (18504, 5172), (2078, 4128), (2078, 12320), (2078, 20512), (19626, 12373), (18473, 12374)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(18606, 12369), (2078, 4193), (18606, 13137), (18606, 12881), (19497, 12374), (2078, 12385), (2078, 20577), (2078, 4321), (20266, 12501), (18601, 12374), (18732, 12497), (18732, 13009), (19625, 12374), (2078, 12513), (2078, 20705), (20010, 12757), (19496, 12375), (2078, 28704), (10240, 4207), (18821, 5226), (2078, 12288), (2152, 28695), (2078, 12384), (2078, 20576), (3098, 5093), (19385, 13382), (3098, 12773), (3098, 20965), (2070, 6121), (19369, 12374), (2078, 13281), (2078, 21473)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(2068, 5227), (2072, 4199), (2072, 5089), (2072, 5219), (18861, 13394), (2072, 5347), (2072, 5987), (2072, 5731), (3074, 4589), (3138, 20909), (3072, 4207), (2127, 20528), (10319, 20528), (18510, 5041), (3114, 12757), (3112, 12375), (2072, 4128), (2072, 12320), (2072, 20512), (2072, 4193), (2072, 12385), (2072, 20577), (2072, 4321), (2072, 12513), (2072, 20705), (2072, 28704), (11330, 20909), (2072, 13411), (2072, 21603), (20393, 12374), (2072, 13281), (2072, 21473)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(2072, 4327), (2072, 4455), (2072, 4711), (2072, 5223), (2072, 12391), (2072, 20583), (2132, 21547), (2136, 21539), (18877, 13378), (2136, 21667), (2136, 22307), (18877, 13890), (3154, 20909), (2063, 4192), (2062, 4192), (2060, 4192), (18869, 13386), (2190, 4192), (2316, 4192), (2574, 4192), (3080, 4192), (2056, 4192), (18447, 4192), (2516, 21547), (2388, 21547), (2644, 21547), (3160, 20515), (3156, 20523), (18861, 12370), (18877, 12354), (3160, 20643), (3160, 21283)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(18877, 12866), (2130, 20909), (2128, 20527), (18495, 12352), (2111, 28736), (2110, 28736), (2108, 28736), (2104, 28736), (2238, 28736), (2364, 28736), (2622, 28736), (3128, 28736), (2143, 4128), (2143, 12320), (2452, 5227), (2324, 5227), (2580, 5227), (3096, 4195), (3092, 4203), (3096, 4323), (3096, 4963), (3096, 4199), (18475, 12372), (3092, 4200), (18475, 12368), (3096, 4192), (18475, 12756), (18475, 12628), (18475, 12884), (18475, 13396), (3096, 5089), (3985, 4206)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf6 : List (ℕ × ℕ) := [(2445, 5218), (2058, 4597), (2060, 5219), (2444, 5219), (2316, 5219), (2570, 4597), (10312, 20535), (18829, 5218), (3984, 4207), (3856, 4207), (3088, 4207), (20369, 4206), (3096, 13281), (3096, 21473), (18491, 12352), (3096, 20576), (3096, 4327), (3096, 4455), (3096, 4711), (18491, 13380), (18491, 13764), (18491, 13636), (18491, 13892), (2058, 5605), (2120, 21543), (2572, 5219), (2056, 5223), (10312, 21543), (3096, 12391), (3096, 20583), (3096, 20579), (2064, 4207)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf7 : List (ℕ × ℕ) := [(10645, 5226), (10324, 21547), (10262, 4200), (10270, 4192), (10708, 21547), (10580, 21547), (10836, 21547), (10262, 5224), (10320, 20527), (10270, 20576), (10260, 5227), (10264, 5219), (10264, 5347), (10264, 5987), (11346, 20909), (10264, 21603), (2159, 12304), (10644, 5227), (10516, 5227), (10772, 5227), (11288, 4195), (11284, 4203), (11288, 4323), (11288, 4963), (10322, 20909), (11288, 20579), (10256, 4207), (2175, 12288), (27029, 5226), (18837, 5226)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5, lf6, lf7]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 41 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (br.1 < 15 ∧ (g br.1).length < 3) &&
        (List.range 15).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 41
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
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

end PEqualNP.Outside.L_lib_29783_aux

theorem PEqualNP.Outside.L_lib_29783 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29783_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 11 40 PEqualNP.Outside.L_lib_29783_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29783_aux.hcert

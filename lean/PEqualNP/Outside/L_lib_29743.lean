import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29743_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 4], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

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
  a.testBit 3 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(10, [17,17,0,0,18,19,20,17,21,22,0,23,24,25,17,20]), (6, [0,33,34,35,36,35,0,37,38,39,40,35,41,42,43,0]), (13, [27,27,27,28,27,0,0,27,29,30,31,28,32,0,27,1]), (1, [48,0,0,49,50,51,52,48,53,54,0,49,55,56,48,52]), (15, [0,0,16,0,26,2,44,45,46,47,3,57,58,59,44,0]), (15, [0,0,75,19,19,27,19,76,77,78,79,19,80,19,81,0]), (1, [87,0,0,88,89,90,91,87,92,93,0,88,94,95,87,96]), (6, [0,33,98,99,99,35,0,100,101,102,40,99,103,99,104,0]), (13, [74,5,82,83,83,0,0,84,85,86,6,83,97,0,74,7]), (12, [64,65,66,67,0,0,68,69,70,71,72,67,0,73,8,105]), (9, [63,0,0,9,106,107,108,63,63,0,109,110,111,112,63,113]), (10, [61,61,0,0,62,10,114,61,115,116,0,117,118,119,61,120]), (2, [122,122,0,0,0,123,124,122,125,126,127,128,129,130,122,131]), (4, [143,144,143,145,0,0,146,147,148,149,150,145,151,0,143,152]), (2, [137,138,0,0,0,123,139,137,140,141,142,128,129,13,137,153]), (5, [4,60,11,121,12,0,0,132,133,134,135,121,136,14,0,154])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(3243, 57428), (34936, 17539), (2221, 58450), (43096, 17571), (2237, 50242), (34936, 17795), (34936, 18051), (45144, 19619), (43096, 21667), (2237, 58434), (2223, 57424), (34920, 24727), (10264, 49248), (34920, 24983), (34920, 25239), (34920, 25751), (34920, 28823), (3178, 57493), (3243, 24660), (2152, 57495), (2223, 24656), (3306, 57621), (3434, 57493), (3690, 57493), (3176, 57495), (6248, 57495), (2239, 24640), (2239, 16448), (2239, 49216), (3371, 57556), (3243, 57684), (3243, 57940)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(35960, 16515), (2219, 58452), (2221, 57426), (44120, 16547), (2237, 49218), (35960, 16771), (35960, 17027), (44120, 20643), (2237, 57410), (4271, 59472), (2223, 61520), (2239, 57408), (3114, 24789), (2108, 17539), (2092, 25811), (2108, 17281), (7049, 49270), (7178, 16565), (6156, 17571), (6152, 16567), (40010, 16565), (7306, 16693), (7434, 16565), (6664, 16567), (7176, 16567), (48202, 16565), (35946, 24725), (43100, 17571), (43228, 17699), (43356, 17571), (43608, 17571), (35944, 24727)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(47192, 17571), (2108, 49216), (10268, 17571), (10264, 17571), (10396, 17699), (10524, 17571), (10776, 17571), (2108, 16515), (34922, 25749), (2092, 24787), (11288, 16547), (2108, 16579), (2108, 16771), (2108, 17027), (2108, 20611), (2108, 24771), (2108, 49283), (14360, 17571), (10332, 17571), (10328, 17571), (10460, 17699), (10588, 17571), (10840, 17571), (14424, 17571), (2108, 16448), (39946, 16565), (2092, 25553), (43102, 17313), (2108, 17345), (43102, 18337), (45150, 19361), (43102, 21409)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(2108, 25537), (2108, 50049), (2108, 17603), (2108, 17795), (2108, 18051), (4140, 27859), (2092, 29907), (2108, 25795), (2108, 50307), (2088, 24791), (2104, 16519), (44122, 16549), (2104, 16583), (2104, 16775), (2104, 17031), (2104, 17543), (46170, 18597), (44122, 20645), (2104, 24775), (2104, 49287), (3242, 24917), (3370, 24789), (3626, 24789), (3112, 24791), (6184, 24791), (35962, 16517), (10296, 16519), (10296, 16583), (35962, 16773), (35962, 17029), (10296, 17543), (35946, 16533)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(3098, 24741), (2072, 24743), (35930, 24741), (3226, 24869), (3354, 24741), (3610, 24741), (3096, 24743), (6168, 24743), (35866, 24741), (10296, 49287), (35882, 24789)]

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
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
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
theorem hcert : check 8 15 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29743_aux

theorem PEqualNP.Outside.L_lib_29743 : (let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 4], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29743_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 8 15 PEqualNP.Outside.L_lib_29743_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29743_aux.hcert

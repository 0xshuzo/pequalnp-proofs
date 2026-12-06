import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29991_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[2, 7], [0, 8], [7, 10], [4, 12], [5, 6], [6, 14], [1, 9], [3, 4], [0, 9], [0, 10], [11, 12], [7, 12], [13, 14], [4, 14], [1, 15], [6, 8]]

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
  a.testBit 1 && b.testBit 7 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(5, [33,34,35,36,36,0,0,36,37,38,39,40,41,42,0,43]), (10, [46,46,46,47,47,47,48,47,49,50,0,0,0,51,52,53]), (13, [31,31,31,32,0,0,44,45,1,54,31,31,31,0,0,55]), (2, [24,24,0,25,26,27,28,0,29,30,0,2,56,57,58,59]), (6, [62,0,63,64,64,64,0,64,65,0,66,67,68,69,70,71]), (0, [0,76,0,77,78,79,80,0,81,82,83,84,85,86,87,88]), (9, [0,75,5,89,89,89,89,89,90,0,0,91,92,93,94,95]), (10, [97,97,97,98,98,99,98,98,100,101,0,0,0,51,102,103]), (12, [116,116,116,117,118,118,119,117,120,121,116,116,0,0,0,122]), (3, [109,109,109,0,0,110,111,112,113,114,109,115,0,8,123,124]), (11, [108,108,108,9,125,126,127,0,128,129,108,0,0,130,131,132]), (10, [105,105,105,98,98,98,98,98,106,107,0,0,0,51,10,133]), (6, [62,0,63,73,73,73,0,73,74,0,6,96,7,104,11,134]), (15, [72,12,135,136,136,136,0,136,0,137,138,139,140,141,136,0]), (2, [24,24,0,25,26,27,61,0,29,4,0,13,56,57,58,59]), (12, [153,153,153,117,154,155,156,117,157,158,153,153,0,0,0,159]), (3, [148,148,148,0,0,149,150,112,151,152,148,115,0,15,160,161]), (11, [147,147,147,16,162,163,164,0,165,166,147,0,0,167,131,168]), (10, [46,46,46,98,144,145,48,98,49,50,0,0,0,146,17,133]), (2, [24,24,0,25,142,143,28,0,29,30,0,18,56,169,58,59]), (8, [0,21,22,23,3,60,14,19,0,0,170,171,172,173,174,175])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(258, 761), (32006, 761), (28938, 753), (7, 3832), (28687, 3824), (119, 63368), (103, 63368), (71, 49592), (263, 3832), (519, 49592), (15367, 49592), (15375, 49584), (338, 12457), (306, 62153), (338, 12460), (31751, 184), (31751, 440), (338, 12969), (338, 13480), (29703, 2232), (338, 12456), (23559, 8376), (31751, 33208), (15431, 49592), (370, 12424), (1031, 49592), (14599, 1784), (1095, 49592), (30727, 2040), (1543, 49592), (22535, 9976), (14599, 50936)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(14599, 34552), (15879, 49592), (16690, 45769), (28679, 3832), (8311, 55176), (16391, 3832), (33031, 3832), (16674, 729), (71, 53176), (32514, 249), (32514, 252), (519, 248), (519, 504), (519, 3320), (519, 2296), (519, 12536), (519, 8440), (519, 49400), (519, 33016), (322, 49337), (31751, 248), (31751, 504), (770, 3320), (3, 764), (28683, 756), (115, 62348), (99, 62348), (67, 50108), (259, 764), (515, 3320), (31747, 764), (30723, 764)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(28675, 764), (8307, 54156), (16387, 764), (32771, 764), (31751, 760), (31751, 1016), (29703, 2808), (29442, 3320), (23559, 8952), (17154, 3320), (31751, 33528), (29703, 2296), (1031, 12536), (30727, 1784), (17447, 12504), (1287, 12536), (1543, 12536), (17415, 12536), (33799, 12536), (23559, 8440), (1031, 49400), (1287, 49400), (1543, 49400), (3079, 49400), (3087, 49392), (18479, 14032), (2127, 51120), (15479, 136), (3343, 49392), (3599, 49392), (13431, 2184), (7175, 49400)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(17415, 4232), (26639, 5872), (6223, 51120), (7431, 49400), (7687, 49400), (26639, 38640), (18447, 14064), (34831, 14064), (2167, 63368), (2151, 63368), (2119, 51128), (3335, 49400), (3591, 49400), (10359, 55176), (18439, 14072), (34823, 14072), (30727, 34552), (31751, 33016), (322, 49340), (322, 49336), (322, 49849), (322, 52408), (322, 51384), (322, 53432), (322, 57528), (119, 61832), (103, 61832), (1143, 61832), (1127, 61832), (9335, 53640), (3079, 49592), (3087, 49584)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(15447, 49576), (3151, 49584), (15479, 392), (3599, 49584), (7175, 49592), (7287, 57736), (7271, 57736), (7239, 49592), (17415, 4488), (7687, 49592), (17415, 37256), (15479, 49544), (15479, 33160), (3191, 61832), (3175, 61832), (3143, 49592), (2311, 14072), (3591, 49592), (11383, 53640), (35079, 14072), (8311, 53640), (32002, 761), (30978, 761), (28930, 761), (24834, 761), (16642, 761), (33026, 761)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 21 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 21
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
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
theorem hcert : check 10 20 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29991_aux

theorem PEqualNP.Outside.L_lib_29991 : (let N : List (List ℕ) := [[2, 7], [0, 8], [7, 10], [4, 12], [5, 6], [6, 14], [1, 9], [3, 4], [0, 9], [0, 10], [11, 12], [7, 12], [13, 14], [4, 14], [1, 15], [6, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29991_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 10 20 PEqualNP.Outside.L_lib_29991_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29991_aux.hcert

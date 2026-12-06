import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30164_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 5], [3, 5], [4, 13], [6, 12], [3, 10], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [6, 15], [4, 14], [4, 6], [0, 6]]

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
  a.testBit 5 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(4, [22,23,24,25,0,25,0,26,27,28,29,30,0,31,32,33]), (1, [35,0,0,36,37,0,35,38,39,40,41,42,35,43,44,45]), (6, [0,0,1,46,46,46,0,47,48,49,50,51,52,53,54,55]), (4, [22,23,2,25,0,25,0,26,27,28,29,30,0,31,32,33]), (3, [59,60,61,0,0,62,63,59,59,64,65,66,59,0,67,59]), (9, [21,0,0,0,34,3,56,21,21,0,57,58,21,4,68,21]), (4, [22,70,71,25,0,25,0,26,27,28,29,30,0,31,32,33]), (1, [35,0,0,36,73,0,35,38,39,40,74,75,35,43,44,45]), (6, [0,0,7,46,46,46,0,47,48,49,50,51,52,76,54,55]), (4, [22,70,8,25,0,25,0,26,27,28,29,30,0,31,32,33]), (3, [59,80,81,0,0,62,63,59,59,64,65,66,59,0,82,59]), (9, [21,0,0,6,72,9,77,21,21,0,78,79,21,10,83,21]), (13, [20,5,20,69,0,69,11,20,20,84,85,86,20,0,0,20]), (14, [19,12,19,87,0,87,0,19,19,88,89,90,19,87,0,19]), (14, [19,92,19,87,0,87,0,19,19,93,89,90,19,87,0,19]), (3, [59,97,59,0,0,98,99,59,59,100,101,102,59,0,103,59]), (13, [20,104,20,105,0,105,106,20,20,107,108,109,20,0,0,20]), (2, [18,13,0,0,91,0,14,18,18,94,95,96,18,15,16,18])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(122, 37253), (3186, 61837), (3186, 45453), (122, 37761), (953, 4166), (3122, 29133), (3124, 29641), (56, 4167), (952, 4167), (824, 4167), (568, 4167), (1080, 4167), (2104, 4167), (8248, 4167), (16440, 4167), (33721, 4166), (8234, 5073), (60, 4163), (3124, 12363), (24684, 36883), (60, 4291), (60, 4931), (60, 4675), (24684, 39955), (24684, 38931), (60, 12355), (60, 20547), (60, 36931), (120, 36871), (1016, 36871), (888, 36871), (632, 36871)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(1144, 36871), (2168, 36871), (60, 4160), (60, 28736), (60, 20544), (60, 36928), (8234, 5057), (8234, 8145), (8234, 7121), (3186, 37261), (42, 13265), (44, 13265), (40, 4167), (106, 45969), (3186, 37773), (1064, 4167), (2088, 4167), (16426, 13265), (8234, 21441), (8232, 4167), (3122, 12749), (3124, 13257), (8298, 37777), (8300, 36883), (8300, 39955), (8300, 38931), (60, 12352), (24618, 5057), (8298, 40849), (8298, 39825), (42, 13249), (44, 13249)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(16426, 13249), (8298, 54161), (3186, 45965), (9256, 4167), (10280, 4167), (24616, 4167), (3186, 62349), (25640, 4167), (26664, 4167), (24682, 37269), (24618, 4549), (25130, 4549), (122, 37765), (24682, 40341), (24682, 39317), (42, 12757), (40, 12375), (106, 45461), (554, 12757), (1064, 12375), (2088, 12375), (16490, 45461), (8234, 20933), (8232, 20551), (8298, 53653), (8746, 20933), (9256, 20551), (10280, 20551)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 18 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 18
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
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
theorem hcert : check 9 17 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30164_aux

theorem PEqualNP.Outside.L_lib_30164 : (let N : List (List ℕ) := [[1, 7], [2, 5], [3, 5], [4, 13], [6, 12], [3, 10], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [6, 15], [4, 14], [4, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30164_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 9 17 PEqualNP.Outside.L_lib_30164_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30164_aux.hcert

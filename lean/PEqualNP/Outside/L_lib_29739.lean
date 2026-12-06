import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29739_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 5], [11, 12], [13, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [5, 6, 12], [5, 6], [0, 6, 14], [0, 6], [0, 1]]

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
  a.testBit 6 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(9, [19,0,0,20,21,22,19,19,19,0,23,24,25,26,27,28]), (12, [32,33,32,33,33,0,0,34,35,36,33,33,0,37,38,33]), (2, [30,30,0,0,0,31,1,30,39,40,41,42,43,44,45,30]), (12, [47,47,47,47,47,0,0,47,48,49,50,47,0,51,52,47]), (9, [19,0,0,56,21,57,19,19,19,0,58,24,25,26,59,60]), (3, [63,64,63,0,0,0,65,66,67,68,64,69,70,71,72,64]), (10, [4,61,0,0,62,5,73,74,75,76,0,77,78,79,80,61]), (6, [0,0,29,2,46,3,0,53,54,55,6,81,82,83,84,0]), (2, [85,86,0,0,0,87,85,85,88,89,90,91,92,93,94,86]), (9, [19,0,0,20,8,22,19,19,19,0,23,24,25,26,27,28]), (2, [85,30,0,0,0,31,85,85,95,89,41,91,92,93,45,30]), (12, [47,47,47,47,47,0,0,47,48,49,50,47,0,51,52,47]), (9, [19,0,0,98,90,99,19,19,19,0,58,24,25,26,100,101]), (3, [102,64,102,0,0,0,102,102,67,68,64,103,104,105,72,64]), (10, [12,61,0,0,62,13,73,74,75,76,0,77,78,79,80,61]), (2, [85,96,0,0,0,97,85,85,95,89,14,91,92,93,106,96]), (6, [0,9,29,10,46,11,0,53,54,55,15,81,82,83,84,0]), (14, [0,18,7,18,16,18,0,107,108,109,18,110,111,18,0,18])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(2261, 58410), (961, 59454), (2134, 41897), (3025, 57390), (2142, 41889), (2134, 42921), (3009, 61502), (5057, 59454), (9153, 51262), (2142, 50049), (2142, 33665), (2132, 42155), (2136, 32903), (2136, 41127), (8296, 39063), (197, 39962), (325, 40090), (197, 40218), (197, 40474), (16488, 47255), (8296, 55447), (2136, 33159), (2136, 33415), (2136, 33927), (4184, 43175), (2136, 45223), (2136, 41095), (2136, 49287), (2128, 41135), (8288, 39071), (8288, 39327), (8288, 39583)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(8288, 40095), (16480, 47263), (8288, 55455), (2260, 42283), (2388, 42155), (2644, 42155), (3156, 41897), (3164, 41889), (1985, 59454), (3164, 50049), (3164, 33665), (2269, 33794), (3152, 41135), (9312, 32911), (2261, 33802), (1096, 43191), (2389, 33930), (2261, 34058), (2261, 34314), (3144, 45239), (5192, 43191), (9288, 51383), (17480, 43191), (1088, 43199), (2397, 33922), (2269, 34050), (2269, 34306), (3136, 45247), (5184, 43199), (9280, 51391), (17472, 43199), (2112, 45247)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(4160, 43199), (8256, 51391), (16448, 43199), (197, 60474), (3025, 32774), (3162, 41125), (2769, 33030), (709, 60474), (3025, 33798), (2245, 62522), (4293, 60474), (8389, 52282), (16454, 43953), (453, 60474), (3160, 32903), (3160, 41127), (3033, 33798), (9185, 33798), (17345, 33798), (1092, 33665), (205, 60466), (2253, 62514), (4301, 60466), (8397, 52274), (3160, 49287), (2389, 58538), (2261, 58666), (2261, 58922), (4309, 60458), (2261, 62506)]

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
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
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
theorem hcert : check 7 17 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29739_aux

theorem PEqualNP.Outside.L_lib_29739 : (let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 5], [11, 12], [13, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [5, 6, 12], [5, 6], [0, 6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29739_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 7 17 PEqualNP.Outside.L_lib_29739_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29739_aux.hcert

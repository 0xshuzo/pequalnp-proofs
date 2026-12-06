import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30377_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 4], [2, 4], [3, 5], [5, 6], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [0, 12], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 13).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 13) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 13 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 13).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(11, [0,17,18,19,19,19,19,19,19,19,19,0,0]), (5, [23,24,25,26,26,0,0,0,27,28,29,30,31]), (7, [33,34,35,36,36,36,36,0,0,0,37,38,39]), (9, [41,42,43,44,44,44,44,44,44,0,0,0,45]), (2, [0,20,0,0,21,0,22,1,32,2,40,3,46]), (11, [0,48,49,50,50,49,50,50,50,50,50,0,0]), (7, [54,55,56,57,57,56,57,0,0,0,58,59,60]), (9, [62,63,64,65,65,64,65,65,65,0,0,0,66]), (5, [5,51,52,52,52,0,0,0,53,6,61,7,67]), (11, [0,69,70,71,71,70,71,70,71,71,71,0,0]), (9, [75,76,77,78,78,77,78,77,78,0,0,0,79]), (7, [9,72,73,73,73,73,73,0,0,0,74,10,80]), (11, [0,82,83,84,84,83,84,83,84,83,84,0,0]), (9, [12,85,86,86,86,86,86,86,86,0,0,0,87]), (11, [0,89,90,90,90,90,90,90,90,90,90,0,0]), (0, [0,0,16,4,0,47,8,68,11,81,13,88,14])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(2725, 5466), (5449, 2742), (5449, 2740), (7, 4088), (4073, 22), (4073, 20), (2729, 5462), (41, 8086), (4041, 54), (4041, 52), (3975, 56), (2761, 5430), (2601, 5526), (3017, 5174), (2089, 6038), (4041, 4150), (2793, 5398), (233, 7702), (3913, 182), (3913, 180), (3591, 248), (2889, 5302), (2281, 5654), (3913, 4278), (3049, 5142), (1001, 6166), (3401, 694), (3401, 692), (2055, 1016), (3401, 4790), (4073, 4118), (2721, 5470)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(5441, 2750), (5441, 2748), (39, 4056), (4033, 62), (4033, 60), (2753, 5438), (193, 7742), (3905, 190), (3905, 188), (3623, 216), (2881, 5310), (2241, 5694), (3905, 4286), (3009, 5182), (961, 6206), (3393, 702), (3393, 700), (2087, 984), (3393, 4798), (4033, 4158), (2689, 5502), (5377, 2814), (5377, 2812), (167, 3928), (3841, 254), (3841, 252), (2817, 5374), (769, 6398), (3329, 766), (3329, 764), (2215, 856), (3329, 4862)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(3841, 4350), (2561, 5630), (5121, 3070), (5121, 3068), (679, 3416), (3073, 1022), (3073, 1020), (3073, 5118), (2049, 6142), (4097, 4094), (4097, 4092)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (br.1 < 13 ∧ (g br.1).length < 3) &&
        (List.range 13).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 16
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 13, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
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
theorem hcert : check 5 15 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30377_aux

theorem PEqualNP.Outside.L_lib_30377 : (let N : List (List ℕ) := [[1, 4], [2, 4], [3, 5], [5, 6], [2, 3], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [0, 12], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30377_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 5 15 PEqualNP.Outside.L_lib_30377_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30377_aux.hcert

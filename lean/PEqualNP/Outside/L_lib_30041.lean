import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30041_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [0, 6], [0, 1]]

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
  a.testBit 2 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 15 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(14, [0,11,12,12,12,12,0,13,14,15,11,16,17,18,0,11]), (3, [21,22,23,0,0,0,24,25,26,27,22,28,29,30,31,22]), (0, [0,0,33,33,33,33,33,0,34,35,36,37,38,39,40,41]), (1, [46,0,0,47,48,49,50,51,52,53,0,54,55,56,57,58]), (6, [0,2,42,42,42,42,0,43,44,45,3,59,60,61,62,0]), (8, [64,65,0,66,67,68,69,64,0,0,65,70,71,72,73,65]), (7, [63,0,63,63,63,63,63,0,0,5,74,75,76,77,78,79]), (1, [46,0,0,47,48,49,50,51,52,53,0,54,55,56,57,58]), (6, [0,6,80,80,80,80,0,43,81,82,7,83,84,85,86,0]), (5, [91,92,93,93,93,0,0,94,95,96,92,97,98,99,0,92]), (10, [0,19,0,0,20,1,32,4,8,87,0,88,89,90,9,19])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(6613, 50218), (16444, 33795), (16828, 33795), (16700, 33795), (16956, 33795), (18492, 33795), (20540, 33795), (24636, 33795), (509, 33794), (16813, 33874), (397, 33890), (6645, 33802), (12, 33891), (22965, 33866), (396, 33891), (268, 33891), (524, 33891), (2060, 33891), (12300, 33891), (8204, 33891), (16781, 33890), (16829, 33858), (125, 33922), (381, 33922), (637, 33922), (6230, 50217), (2173, 33922), (4221, 33922), (8317, 33922), (16509, 33922), (126, 32769), (124, 33923)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(6612, 50219), (380, 33923), (636, 33923), (1148, 32771), (7252, 49195), (16813, 32850), (1116, 49187), (16829, 32834), (1148, 32899), (1148, 33539), (509, 33282), (16813, 38994), (16813, 36946), (16813, 41042), (1148, 49155), (509, 32770), (2172, 33923), (4220, 33923), (8316, 33923), (16508, 33923), (253, 34562), (126, 33153), (765, 34050), (6230, 49577), (17069, 34130), (94, 49569), (17085, 34114), (17069, 40274), (17069, 38226), (17069, 42322), (126, 49537), (6230, 50345)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(2301, 34562), (4349, 34562), (8445, 34562), (16637, 34562), (126, 32897), (124, 34563), (6484, 50219), (6740, 50219), (2172, 34563), (4220, 34563), (8316, 34563), (16508, 34563), (509, 34306), (16813, 40018), (16813, 37970), (16813, 42066), (445, 50242), (6613, 33834), (60, 50179), (444, 50179), (316, 50179), (572, 50179), (2108, 50179), (4156, 50179), (8252, 50179)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 11
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 15 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 15 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 15 ∧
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
theorem hcert : check 6 10 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30041_aux

theorem PEqualNP.Outside.L_lib_30041 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 6], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30041_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 6 10 PEqualNP.Outside.L_lib_30041_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30041_aux.hcert

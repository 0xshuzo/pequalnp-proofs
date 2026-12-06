import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29857_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 3], [3, 4], [0, 1], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [2, 14], [0, 2]]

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
  a.testBit 2 && b.testBit 3 && closed g a && closed g b &&
    (List.range 15).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(0, [0,0,15,0,16,17,18,19,20,21,22,23,24,25,26]), (14, [0,0,0,27,27,27,27,27,27,27,27,27,27,27,0]), (13, [14,1,0,28,28,28,28,28,28,28,28,28,28,0,0]), (4, [2,29,29,30,0,0,0,31,32,33,34,35,36,37,38]), (6, [3,39,39,40,40,40,0,0,0,41,42,43,44,45,46]), (8, [4,47,47,48,48,48,48,48,0,0,0,49,50,51,52]), (10, [5,53,53,54,54,54,54,54,54,54,0,0,0,55,56]), (12, [6,57,57,58,58,58,58,58,58,58,58,58,0,0,0]), (4, [61,62,62,63,0,0,0,64,65,66,67,68,69,70,71]), (6, [73,74,74,75,75,75,0,0,0,76,77,78,79,80,81]), (8, [83,84,84,85,85,85,85,85,0,0,0,86,87,88,89]), (10, [91,92,92,93,93,93,93,93,93,93,0,0,0,94,95]), (12, [97,57,57,98,98,98,98,98,98,98,98,98,0,0,0]), (1, [7,0,59,0,0,60,8,72,9,82,10,90,11,96,12])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(21846, 10921), (5, 16378), (21, 16362), (10917, 21850), (69, 16314), (10885, 21882), (261, 16122), (10757, 22010), (1029, 15354), (10245, 22522), (4101, 12282), (8197, 24570), (16389, 16378), (7, 32760), (7, 16376), (22, 105), (7, 24), (16278, 105), (16150, 105), (15894, 105), (15382, 105), (14358, 105), (12310, 105), (8214, 105), (16406, 105), (86, 425), (7, 120), (15958, 425), (15446, 425), (14422, 425), (12374, 425), (8278, 425)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(16470, 425), (342, 1705), (7, 504), (14678, 1705), (12630, 1705), (8534, 1705), (16726, 1705), (1366, 6825), (7, 2040), (9558, 6825), (17750, 6825), (5462, 27305), (7, 8184), (6, 32761), (10918, 21849), (16326, 25), (22, 32745), (16327, 24), (10902, 21865), (10950, 21785), (10774, 21993), (11206, 21529), (10262, 22505), (12230, 20505), (8214, 24553), (16326, 16409), (10886, 21881), (16134, 121), (86, 32681), (16135, 120), (10838, 21929), (11014, 21625)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(10326, 22441), (12038, 20601), (8278, 24489), (16134, 16505), (10758, 22009), (15366, 505), (342, 32425), (15367, 504), (10582, 22185), (11270, 20985), (8534, 24233), (15366, 16889), (10246, 22521), (12294, 2041), (1366, 31401), (12295, 2040), (9558, 23209), (12294, 18425), (8198, 24569), (16390, 8185), (16391, 8184)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (br.1 < 15 ∧ (g br.1).length < 3) &&
        (List.range 15).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 14
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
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
theorem hcert : check 11 13 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29857_aux

theorem PEqualNP.Outside.L_lib_29857 : (let N : List (List ℕ) := [[1, 3], [3, 4], [0, 1], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [2, 14], [0, 2]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29857_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 11 13 PEqualNP.Outside.L_lib_29857_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29857_aux.hcert

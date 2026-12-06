import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30873_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 13], [10, 11], [11, 14], [12, 15], [0, 16, 17], [9, 10], [11, 12], [0, 12, 17], [0, 1, 17], [1, 2]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 18).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 18) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 18 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 14 && closed g a && closed g b &&
    (List.range 18).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(3, [14,15,16,0,0,0,17,18,19,20,21,22,23,24,15,25,26,27]), (5, [29,30,31,31,31,0,0,0,32,33,34,35,36,37,30,38,39,40]), (7, [42,43,44,44,44,44,44,0,0,0,45,46,47,48,43,49,50,51]), (9, [53,54,55,55,55,55,55,55,55,0,0,0,56,57,54,58,59,60]), (17, [103,0,0,104,105,106,107,108,109,110,111,103,103,112,103,113,114,0]), (0, [0,0,0,91,92,93,94,95,96,97,98,99,99,100,99,101,102,4]), (10, [90,5,115,115,115,115,115,115,115,115,0,0,116,117,0,118,119,120]), (3, [80,81,82,0,0,0,83,84,85,86,87,81,88,89,81,6,121,122]), (5, [72,73,74,74,74,0,0,0,75,76,77,73,78,79,73,7,123,124]), (7, [66,67,68,68,68,68,68,0,0,0,69,67,70,71,67,8,125,126]), (9, [63,54,64,64,64,64,64,64,64,0,0,0,56,65,54,9,127,128]), (1, [12,0,0,0,13,0,28,1,41,2,52,3,61,62,61,10,61,129])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(167932, 20483), (35501, 95570), (13, 89058), (36853, 86026), (12, 23523), (35509, 95562), (35469, 95586), (35573, 95498), (35341, 95714), (35829, 87050), (34829, 88034), (200716, 52195), (35829, 95242), (32781, 89058), (196620, 23523), (131084, 23523), (35517, 95554), (61, 88962), (36821, 86058), (60, 23427), (35541, 95530), (35389, 95618), (35797, 87082), (34877, 87938), (200764, 52099), (35797, 95274), (32829, 88962), (196668, 23427), (131132, 23427), (35581, 95490), (253, 88578), (36693, 86186)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(252, 23043), (35669, 87210), (35069, 87554), (200956, 51715), (35669, 95402), (33021, 88578), (196860, 23043), (131324, 23043), (35837, 87042), (1021, 88066), (44373, 86698), (1020, 22531), (201724, 51203), (9212, 22531), (33789, 88066), (197628, 22531), (132092, 22531), (36861, 86018), (35837, 95234), (1021, 120834), (1020, 55299), (9212, 55299), (253, 120834), (33621, 88234), (252, 55299), (33621, 89258), (200956, 51203), (33621, 97450), (61, 120834), (33749, 88106), (60, 55299), (33493, 97578)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(32981, 88618), (33749, 89130), (200764, 51203), (33749, 97322), (13, 120834), (33781, 88074), (12, 55299), (33461, 97610), (32821, 88970), (33525, 97546), (33013, 88586), (33781, 89098), (200716, 51203), (33781, 97290), (2045, 120834), (2038, 55305), (164524, 32081), (2014, 55329), (164540, 32065), (1918, 55425), (164604, 32001), (9726, 23041), (164860, 23553), (2046, 22529), (164860, 31745), (2046, 55297), (2046, 88065), (2046, 153601), (2038, 186377), (33453, 228688), (2014, 186401), (33469, 228672)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(1918, 186497), (33533, 228608), (9726, 154113), (33789, 220160), (33789, 228352), (2046, 186369), (2046, 219137), (2044, 55299), (202748, 51203), (10236, 55299), (42325, 88746), (198652, 55299), (133116, 55299), (196620, 55299), (131084, 55299), (196668, 55299), (131132, 55299), (196860, 55299), (131324, 55299), (197628, 55299), (132092, 55299), (36861, 217090)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (br.1 < 18 ∧ (g br.1).length < 3) &&
        (List.range 18).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 12
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 18, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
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
theorem hcert : check 10 11 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30873_aux

theorem PEqualNP.Outside.L_lib_30873 : (let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 13], [10, 11], [11, 14], [12, 15], [0, 16, 17], [9, 10], [11, 12], [0, 12, 17], [0, 1, 17], [1, 2]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30873_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 10 11 PEqualNP.Outside.L_lib_30873_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30873_aux.hcert

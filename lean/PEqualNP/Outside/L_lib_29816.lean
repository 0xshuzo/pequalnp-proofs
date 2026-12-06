import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29816_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[2, 8], [0, 2], [3, 4], [4, 11], [5, 12], [6, 7], [1, 7], [1, 13], [3, 9], [2, 3], [4, 5], [4, 10], [5, 6], [1, 2]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 14).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 14) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 14 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(6, [38,0,38,39,40,40,0,0,41,42,40,43,44,45]), (12, [47,48,47,49,50,0,0,51,52,53,50,54,0,55]), (4, [61,62,61,63,0,0,64,65,66,67,68,69,0,70]), (2, [37,0,0,0,0,46,1,56,57,58,59,60,2,71]), (12, [89,90,89,49,50,0,0,91,52,53,50,54,0,92]), (4, [97,98,97,63,0,0,99,100,66,67,68,69,0,101]), (2, [87,43,0,0,0,88,4,93,94,95,59,96,5,102]), (6, [83,0,83,83,83,84,0,0,85,86,84,6,83,103]), (3, [76,77,76,0,0,78,79,80,81,82,7,0,104,105]), (1, [0,0,0,3,72,72,72,73,74,75,72,8,106,107]), (11, [35,36,9,35,0,108,109,110,35,111,0,0,112,113]), (3, [114,77,115,0,0,116,79,117,114,118,115,0,104,119]), (9, [29,30,0,0,31,32,33,34,29,0,10,11,120,121]), (2, [123,124,0,0,0,59,125,59,126,127,59,96,128,59]), (12, [132,133,132,132,132,0,0,134,135,136,137,138,0,139]), (1, [0,0,0,38,140,141,142,141,143,144,141,83,145,146]), (6, [15,0,147,148,149,150,0,0,151,152,150,91,153,154]), (12, [132,133,132,132,132,0,0,16,135,136,155,138,0,156]), (5, [17,157,158,159,160,0,0,0,161,162,163,164,165,166]), (6, [169,0,170,169,171,171,0,0,169,172,171,169,173,169]), (11, [130,131,130,130,0,14,109,18,167,168,0,0,112,19]), (4, [184,185,184,63,0,0,186,187,188,189,190,69,0,191]), (1, [0,0,0,193,140,140,140,194,195,196,140,197,145,198]), (5, [22,199,200,201,160,0,0,0,202,203,160,204,165,205]), (4, [184,185,184,63,0,0,186,23,188,189,206,69,0,207]), (6, [210,0,170,210,171,171,0,0,210,172,171,210,173,210]), (11, [182,183,182,182,0,21,192,24,208,209,0,0,112,25]), (2, [177,178,0,0,0,59,179,59,180,181,59,96,26,59]), (13, [12,0,0,122,13,129,20,129,174,175,129,176,27,0])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(769, 1142), (771, 9460), (4947, 11436), (9121, 5206), (835, 9396), (9089, 1142), (2313, 1142), (2315, 9460), (5, 1146), (4181, 3242), (7, 1144), (7, 1136), (7, 1400), (7, 1648), (7, 3184), (7, 5232), (12373, 3242), (8357, 5210), (4117, 3178), (8389, 5146), (71, 5144), (2061, 5136), (12437, 3178), (2061, 5904), (2061, 5648), (71, 7184), (12309, 3178), (8325, 1146), (773, 1146), (517, 1146), (4443, 9380), (2053, 1146)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(21, 3178), (12517, 1050), (4199, 1048), (12453, 1114), (8341, 3178), (2061, 1808), (2061, 1552), (2061, 1040), (4199, 3088), (8213, 3178), (8197, 1146), (2061, 1138), (2061, 1266), (2061, 1906), (2061, 1650), (13, 3186), (267, 9460), (8365, 7250), (331, 9396), (8333, 3186), (269, 3186), (525, 3186), (4189, 3234), (2061, 1136), (4445, 3234), (4701, 3234), (5, 3186), (167, 7248), (4125, 3170), (8389, 7186), (4255, 3168), (12317, 3170)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(135, 3184), (773, 3186), (517, 3186), (4443, 11428), (29, 3170), (12517, 3090), (4263, 3152), (159, 3168), (8221, 3170), (8197, 3186), (12381, 3234), (4427, 9396), (8205, 3186), (2061, 5234), (2061, 9330), (10665, 5206), (2379, 9396), (10633, 1142), (2825, 1142), (6475, 9396), (10505, 1142), (265, 1142), (6995, 9388), (8617, 5206), (8585, 1142), (777, 1142), (8457, 1142), (4931, 9396), (8961, 1142), (4183, 11432), (5, 9456), (7, 9456)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(71, 9392), (773, 9456), (517, 9456), (4167, 9392), (4191, 9376), (2061, 9456), (2063, 9456), (4125, 9440), (4127, 9440), (2411, 13460), (4381, 9440), (4637, 9440), (2159, 5136), (6173, 9440), (2411, 13332), (10381, 1138), (4189, 1186), (12445, 1122), (4181, 3498), (4181, 3754), (10381, 5234), (4189, 9378), (2443, 1140), (4247, 3176), (2191, 1136), (4255, 1120), (4247, 3432), (4247, 3688), (2191, 5232), (4255, 9312), (2191, 5136), (2443, 13332)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(10697, 1078), (2443, 1076), (4183, 3112), (2191, 1072), (4183, 3368), (4183, 3624), (4191, 1056), (4191, 3104), (2191, 5168), (2443, 9268), (2317, 9456), (2573, 9456), (10569, 1206), (10507, 1140), (10253, 1136), (10507, 1652), (10253, 5232), (4183, 11688), (4183, 11944), (4191, 11424), (5, 13552), (7, 13552), (71, 13488), (773, 13552), (517, 13552), (2061, 13552), (2063, 13552), (29, 13536), (31, 13536), (95, 13472), (2411, 9364), (4199, 1304)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(4199, 1560), (2159, 1040), (2411, 9236), (2127, 13488), (4133, 1178), (4133, 1170), (4133, 1434), (4133, 1690), (4133, 3218), (4133, 9362), (14793, 1078), (411, 5156), (4167, 1080), (4167, 1336), (4167, 1592), (4167, 3120), (2191, 13360), (2191, 1040), (2443, 9236), (2317, 13552), (2573, 13552), (14665, 1206)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 29 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (br.1 < 14 ∧ (g br.1).length < 3) &&
        (List.range 14).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 29
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 14, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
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
theorem hcert : check 10 28 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29816_aux

theorem PEqualNP.Outside.L_lib_29816 : (let N : List (List ℕ) := [[2, 8], [0, 2], [3, 4], [4, 11], [5, 12], [6, 7], [1, 7], [1, 13], [3, 9], [2, 3], [4, 5], [4, 10], [5, 6], [1, 2]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29816_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 10 28 PEqualNP.Outside.L_lib_29816_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29816_aux.hcert

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30015_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [13, 14], [0, 6], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6, 14], [5, 6], [0, 1]]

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
  a.testBit 6 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(8, [32,0,0,33,34,35,32,32,0,36,37,38,39,40,41,42]), (2, [31,0,0,0,43,44,31,31,45,46,47,0,48,49,50,51]), (5, [0,1,52,53,53,0,0,54,55,56,57,53,58,53,59,60]), (15, [0,0,22,23,24,25,26,27,28,29,30,2,61,62,63,0]), (15, [0,0,71,72,72,73,26,74,75,76,77,72,78,72,72,0]), (14, [21,3,64,65,65,0,0,66,67,68,69,65,70,65,0,4]), (12, [5,79,80,81,0,0,79,82,83,84,85,81,0,86,87,79]), (12, [90,79,91,92,0,0,79,93,94,95,85,92,0,86,87,79]), (8, [105,0,0,106,107,108,105,105,0,109,110,106,111,112,113,114]), (12, [116,117,116,118,0,0,116,116,119,120,121,118,0,122,123,124]), (5, [0,43,8,115,9,0,0,125,126,127,128,115,115,129,130,131]), (8, [105,0,0,137,107,108,105,105,0,138,139,137,111,112,113,114]), (12, [146,147,146,148,0,0,146,146,149,150,151,148,0,122,87,152]), (5, [0,50,11,140,140,0,0,141,142,143,144,140,145,140,12,153]), (2, [104,104,0,0,10,132,104,104,133,104,134,0,135,136,13,154]), (2, [164,164,0,0,165,166,164,164,167,164,168,0,169,170,171,172]), (3, [160,160,160,0,0,161,160,160,162,160,163,15,0,173,174,175]), (14, [21,102,103,14,155,0,0,156,157,158,159,155,16,155,0,176]), (11, [98,99,100,0,0,101,17,177,178,179,180,0,181,182,183,184]), (3, [185,186,187,0,0,188,186,189,190,191,192,193,0,194,195,186]), (10, [6,88,0,0,89,7,88,96,97,88,0,18,19,196,197,88])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(37482, 26773), (36972, 28307), (36968, 27158), (41040, 6795), (32864, 27162), (32832, 10939), (37100, 28435), (37228, 28307), (37484, 27795), (37992, 27158), (197, 10810), (449, 10810), (4553, 10806), (8657, 6698), (481, 27162), (5065, 11318), (1473, 10810), (33350, 10681), (4545, 10810), (8641, 18970), (16833, 10810), (33217, 10810), (8405, 6698), (229, 27162), (453, 10810), (709, 11322), (1221, 10810), (4293, 10810), (8389, 18970), (16581, 10810), (32965, 10810), (1731, 10300)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(1731, 10296), (1859, 10428), (1731, 10556), (1219, 10808), (4811, 11316), (1731, 14392), (1731, 26680), (1731, 43064), (36960, 27162), (41024, 18970), (49216, 10939), (1731, 26652), (1731, 26648), (1859, 26780), (1731, 26908), (1219, 27160), (4811, 27668), (1731, 30744), (1731, 59420), (1731, 59416), (32864, 6795), (1859, 59548), (1731, 59676), (1219, 59928), (4811, 60436), (1731, 63512), (37450, 10421), (1731, 6156), (1731, 6152), (1859, 6284), (1731, 6412), (1219, 6664)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(38474, 10421), (45642, 18613), (53834, 10421), (34370, 10429), (42578, 6317), (34402, 6285), (1763, 6156), (1763, 6152), (1891, 6284), (1763, 6412), (1251, 6664), (34498, 10557), (34626, 10429), (41562, 2181), (8413, 3586), (8923, 2052), (41562, 2213), (4333, 28178), (4843, 26644), (711, 26648), (449, 10300), (41558, 6569), (8657, 6188), (481, 26648), (42070, 7081), (41558, 7593), (4577, 26648), (8641, 18456), (16833, 10300), (33217, 10300), (8919, 6184), (4815, 10288)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(8405, 6666), (8919, 6152), (8405, 6922), (9431, 6664), (8919, 7176), (13007, 18480), (8919, 22536), (8405, 39434), (8533, 6826), (8405, 6954), (9431, 6696), (8919, 7208), (17111, 14376), (8919, 22568), (8405, 39466), (743, 26648), (967, 26648), (1735, 26648), (4839, 26648), (8903, 18456), (49734, 10681), (50246, 11193), (49734, 11705), (17095, 10296), (16709, 10938), (16581, 11066), (17607, 10808), (17095, 11320), (17095, 14392), (4815, 26672), (16581, 6666), (17095, 6152)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(16581, 6922), (17607, 6664), (17095, 7176), (16581, 39434), (16581, 43578), (33479, 26648), (4847, 26640), (4971, 26772), (4843, 26900), (5355, 27156), (4847, 27664), (719, 30736), (751, 30736), (975, 30736), (1743, 30736), (711, 2056), (8919, 2056), (743, 2056), (967, 2056), (1735, 2056), (13015, 2056), (8903, 2056), (17095, 2056), (33479, 2056), (8911, 22544), (49738, 10421), (33487, 30736), (4333, 60946), (9051, 2180), (8923, 2308), (9435, 2564), (8927, 3072)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(41562, 6309), (49754, 10405), (41562, 18597), (8413, 36354), (46674, 2189), (33354, 10421), (14035, 2060), (46674, 2221), (14163, 2188), (14035, 2316), (13523, 2568), (34378, 10421), (14035, 2056), (54866, 10413), (46674, 18605), (42562, 18621), (50754, 10429)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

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
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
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
theorem hcert : check 9 20 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30015_aux

theorem PEqualNP.Outside.L_lib_30015 : (let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [13, 14], [0, 6], [0, 15], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6, 14], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30015_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 9 20 PEqualNP.Outside.L_lib_30015_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30015_aux.hcert

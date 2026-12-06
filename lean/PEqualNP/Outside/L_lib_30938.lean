import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30938_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 2], [2, 9], [3, 10], [4, 11], [5, 12], [6, 13], [7, 15], [8, 18], [0, 1], [2, 3], [3, 4], [4, 5], [5, 6], [6, 14], [6, 7], [7, 16], [8, 17], [7, 8], [8, 19], [0, 8]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 20).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 20) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 20 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 19 && closed g a && closed g b &&
    (List.range 20).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 19 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(18, [24,25,26,27,27,27,27,27,0,28,29,30,31,32,33,34,35,36,0,0]), (9, [19,19,0,0,20,21,22,23,0,0,37,38,39,40,41,42,43,44,45,19]), (2, [48,49,0,0,50,51,52,53,54,55,0,56,57,58,59,60,61,62,63,48]), (8, [0,0,1,46,46,46,46,46,0,47,2,64,65,66,67,68,69,70,71,72]), (17, [18,3,18,73,73,73,73,0,0,74,18,75,76,77,78,73,73,0,79,18]), (12, [81,82,81,83,83,0,0,84,85,86,81,87,0,88,89,90,91,92,93,81]), (17, [18,95,18,96,96,96,96,0,0,97,18,98,99,100,101,96,96,0,79,18]), (8, [0,0,102,103,103,103,103,103,0,104,105,106,107,108,109,110,111,112,113,114]), (1, [7,0,0,115,115,115,115,115,115,0,116,117,118,119,120,121,122,123,124,125]), (1, [126,0,0,115,115,115,115,115,115,0,127,117,118,119,120,121,122,123,124,126]), (2, [48,130,0,0,131,51,132,53,133,134,0,56,135,58,59,136,137,138,63,48]), (18, [8,25,9,128,128,128,128,128,0,129,10,139,140,141,142,143,144,145,0,0]), (4, [147,148,147,149,0,0,150,151,152,153,147,154,0,155,156,157,158,159,160,147]), (6, [163,164,163,165,165,165,0,0,166,167,163,168,169,170,171,0,172,173,174,163]), (17, [184,185,184,186,186,186,186,0,0,187,184,188,189,190,191,192,184,0,193,184]), (15, [175,176,175,177,177,177,177,0,178,179,175,180,181,182,183,0,0,14,194,175]), (10, [17,4,17,0,0,80,5,94,6,11,0,146,12,161,162,13,15,195,196,17])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(1018, 525317), (27562, 758869), (508, 524803), (27052, 758355), (102748, 811683), (25020, 754243), (98684, 787075), (262397, 525058), (289450, 628053), (262396, 525059), (262392, 525319), (262904, 525319), (263416, 525059), (264440, 525319), (266488, 525319), (270584, 525319), (278776, 525319), (295160, 525319), (459000, 525319), (393464, 525319), (508, 525827), (102748, 813731), (25020, 758339), (98684, 811651), (98684, 803459), (508, 754179), (508, 721411), (508, 655875), (508, 786947), (504, 525319), (1016, 525319), (1018, 524293)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(1528, 524295), (28072, 757847), (103258, 811173), (26040, 753735), (99194, 786565), (230010, 524549), (1528, 524807), (103258, 813221), (26040, 757831), (99194, 811141), (99194, 802949), (1528, 753671), (1528, 720903), (1528, 655367), (1018, 786437), (2552, 525319), (4600, 525319), (8696, 525319), (16888, 525319), (33272, 525319), (66040, 525319), (131576, 525319), (262648, 525319), (229502, 524544), (229496, 525319), (230008, 525319), (231544, 525319), (233592, 525319), (237688, 525319), (245880, 525319), (27562, 1021013), (103258, 812197)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(3050, 529429), (4634, 525765), (4120, 525767), (101226, 791701), (4890, 787653), (4632, 525767), (6168, 525767), (101226, 816277), (101226, 808085), (103194, 787653), (70426, 787653), (135962, 787653), (3050, 791573), (99194, 787589), (230010, 525573), (229496, 525575), (230008, 525575), (231544, 525575), (233592, 525575), (237688, 525575), (245880, 525575), (508, 524291), (504, 524291), (1016, 524291), (1528, 524291), (2552, 524291), (4600, 524291), (8696, 524291), (16888, 524291), (33272, 524291), (66040, 524291), (131576, 524291)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(262648, 524291), (262395, 524544), (506, 525829), (288941, 628050), (2554, 525829), (4602, 525829), (8698, 525829), (16890, 525829), (33274, 525829), (66042, 525829), (131578, 525829), (262650, 525829), (262397, 524546), (262396, 524291), (288940, 628051), (262392, 525831), (289448, 628055), (263416, 524295), (289960, 627031), (287928, 622919), (263416, 524551), (263416, 524807), (287928, 627015), (263416, 622855), (263416, 590087), (263416, 655623), (264440, 525831), (266488, 525831), (270584, 525831), (278776, 525831), (295160, 525831), (459000, 525831)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(393464, 525831), (103258, 814245), (3050, 525333), (538, 529893), (24, 529895), (99162, 816293), (101226, 787605), (794, 791781), (536, 529895), (2072, 529895), (101226, 812181), (101226, 803989), (99098, 791781), (66330, 791781), (131866, 791781), (3050, 787477), (99194, 812165), (99194, 803973), (27562, 529493), (634, 558469), (120, 558471), (890, 820357), (632, 558471), (2168, 558471), (4216, 558471), (8312, 558471), (16504, 558471), (66426, 820357), (131962, 820357), (27562, 791637), (27562, 562261), (33402, 591109)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(32888, 591111), (33658, 984197), (33400, 591111), (34936, 591111), (36984, 591111), (41080, 591111), (49272, 591111), (1018, 721925), (164474, 591109), (163960, 591111), (164472, 591111), (166008, 591111), (168056, 591111), (172152, 591111), (180344, 591111), (1018, 754693), (1018, 984069), (27562, 824405), (99194, 918661), (1018, 787461)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (br.1 < 20 ∧ (g br.1).length < 3) &&
        (List.range 20).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 17
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 19 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 19 ∧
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 20, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 19 ∧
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
theorem hcert : check 7 16 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30938_aux

theorem PEqualNP.Outside.L_lib_30938 : (let N : List (List ℕ) := [[1, 2], [2, 9], [3, 10], [4, 11], [5, 12], [6, 13], [7, 15], [8, 18], [0, 1], [2, 3], [3, 4], [4, 5], [5, 6], [6, 14], [6, 7], [7, 16], [8, 17], [7, 8], [8, 19], [0, 8]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30938_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 7 16 PEqualNP.Outside.L_lib_30938_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30938_aux.hcert

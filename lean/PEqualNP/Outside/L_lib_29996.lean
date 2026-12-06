import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29996_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 3], [2, 11], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [0, 2], [0, 15], [0, 1]]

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
  a.testBit 7 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(2, [0,21,0,22,23,24,25,26,26,27,28,29,30,31,0,21]), (0, [0,0,33,0,34,35,36,37,38,39,40,41,42,43,44,45]), (6, [52,53,0,52,52,52,0,0,54,55,56,57,58,59,60,52]), (5, [50,0,51,50,50,0,0,2,61,62,63,64,65,66,67,50]), (4, [48,49,0,48,0,0,3,49,68,69,70,71,72,73,74,48]), (3, [46,0,47,0,0,4,75,76,77,78,79,80,81,82,83,46]), (13, [0,32,0,1,5,84,85,32,86,87,88,32,32,0,89,90]), (1, [98,0,0,99,100,101,102,103,104,105,106,0,107,108,109,110]), (12, [0,120,121,122,123,124,125,120,126,127,128,120,0,0,129,130]), (11, [111,112,0,113,114,115,116,112,117,118,119,0,0,8,131,132]), (14, [0,6,91,92,93,94,95,91,91,96,97,7,9,133,0,0]), (10, [12,0,0,13,14,15,16,17,17,17,0,18,19,20,0,10])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(2041, 49158), (2040, 32775), (2032, 32775), (2016, 32775), (1984, 32775), (1920, 32775), (8185, 49158), (6137, 49158), (10233, 49158), (18425, 32774), (412, 38915), (404, 38915), (484, 38915), (452, 38915), (388, 38915), (1924, 38915), (1412, 38915), (18425, 34822), (18425, 45062), (8580, 38915), (14466, 32797), (14474, 32773), (14474, 32789), (14474, 32869), (14474, 32837), (389, 47114), (16518, 34561), (16518, 34305), (16518, 33793), (16518, 38913), (16518, 36865), (16518, 40961)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(14474, 49153), (16518, 32769), (16518, 32777), (14514, 32781), (16518, 32793), (14482, 32877), (16518, 32825), (14546, 32813), (16518, 32889), (429, 47186), (16518, 34681), (16518, 34425), (16518, 33913), (16518, 39033), (16518, 36985), (16518, 41081), (429, 63570), (16518, 34617), (16518, 34361), (16518, 33849), (16518, 38969), (16518, 36921), (16518, 41017), (14546, 49193), (16518, 34585), (16518, 34329), (16518, 33817), (16518, 38937), (16518, 36889), (16518, 40985), (30866, 32877), (14514, 32845)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(397, 47154), (16518, 34569), (16518, 34313), (16518, 33801), (16518, 38921), (16518, 36873), (16518, 40969), (14514, 49161), (14498, 32797), (14530, 32797), (15234, 32797), (14978, 32797), (15490, 32797), (30850, 32797), (413, 47106), (16772, 38915), (16796, 38915), (16788, 38915), (16868, 38915), (16836, 38915), (18308, 38915), (17796, 38915), (18820, 32771), (18820, 32779), (18820, 32819), (162, 32797), (194, 32797), (130, 32797), (898, 32797), (642, 32797), (1154, 32797), (18820, 36867)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(18820, 40963), (413, 49154), (413, 32770), (29060, 34819), (2178, 32797), (29060, 34827), (29060, 34867), (2210, 32797), (2242, 32797), (2946, 32797), (2690, 32797), (3202, 32797), (6274, 32797), (20868, 43011), (20892, 43011), (20884, 43011), (6306, 32797), (6338, 32797), (7042, 32797), (6786, 32797), (7298, 32797), (22658, 32797), (413, 38914), (413, 51202), (413, 34818), (24964, 38915)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 12
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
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
theorem hcert : check 9 11 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29996_aux

theorem PEqualNP.Outside.L_lib_29996 : (let N : List (List ℕ) := [[1, 3], [2, 11], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [0, 2], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29996_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 9 11 PEqualNP.Outside.L_lib_29996_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29996_aux.hcert

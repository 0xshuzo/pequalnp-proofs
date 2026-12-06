import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30180_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 6], [13, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [0, 6, 14], [0, 6]]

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
  a.testBit 1 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(6, [0,0,19,19,19,19,0,20,21,19,19,22,23,19,24]), (11, [25,26,26,0,0,27,28,29,30,31,26,0,32,33,34]), (6, [0,0,37,38,37,38,0,39,40,38,41,42,38,38,43]), (4, [36,2,44,44,0,0,0,45,46,44,44,47,48,49,50]), (14, [0,56,57,58,57,58,0,59,60,58,61,62,58,58,0]), (11, [64,26,26,0,0,65,28,29,66,67,26,0,68,33,34]), (12, [4,63,5,69,0,0,70,71,72,69,73,74,0,75,76]), (1, [0,0,0,1,35,3,51,52,53,0,54,55,6,77,78]), (6, [0,0,19,19,19,19,0,20,21,19,19,22,23,19,24]), (4, [80,81,81,82,0,0,0,83,84,82,81,85,86,87,88]), (11, [25,79,79,0,0,27,9,89,30,31,79,0,32,90,91]), (4, [36,81,81,44,0,0,0,83,46,44,81,85,48,49,50]), (14, [0,95,95,58,95,95,0,96,60,58,95,97,58,95,0]), (11, [98,79,79,0,0,99,86,89,100,101,79,0,102,103,104]), (12, [12,63,13,69,0,0,70,71,72,69,73,74,0,75,76]), (4, [92,81,81,93,0,0,0,83,94,93,81,85,14,105,106]), (1, [8,0,0,10,35,11,51,52,53,0,54,55,15,77,78]), (8, [18,0,0,18,7,18,16,18,0,18,107,108,18,18,109])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(1110, 13225), (131, 9852), (259, 9980), (131, 10108), (131, 11900), (131, 13948), (131, 26236), (8314, 3717), (3078, 9145), (90, 11941), (3142, 9145), (3206, 9017), (8379, 3844), (8379, 3588), (90, 16037), (11334, 17337), (19526, 9145), (82, 13997), (8290, 1693), (8355, 1628), (1046, 12904), (8483, 1756), (8355, 1884), (2070, 13928), (1046, 14952), (1046, 29288), (8355, 1564), (8483, 1692), (8355, 1820), (8355, 3612), (8355, 5660), (16482, 9885)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(8290, 18077), (66, 9917), (130, 10045), (258, 9917), (1106, 15021), (2130, 13997), (28706, 1757), (4227, 26172), (1110, 29224), (4355, 26300), (4227, 26428), (2134, 30248), (1110, 31272), (4098, 9917), (12402, 3717), (4178, 11941), (12467, 3844), (12467, 3588), (7174, 9145), (9399, 4616), (4162, 9917), (4226, 10045), (4354, 9917), (10423, 5640), (9399, 6664), (12354, 18109), (20546, 9917), (8258, 18109), (16450, 9917), (3078, 9209), (12394, 1685), (1046, 13289)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(3142, 536), (1174, 13161), (282, 3781), (3094, 13289), (3142, 4632), (20586, 9877), (12394, 18069), (3206, 9081), (16506, 11909), (8314, 20101), (12386, 1693), (12451, 1564), (12451, 1820), (25654, 5065), (25782, 4937), (27702, 5065), (3207, 4632), (11431, 4632), (3334, 4632), (4114, 3588), (7174, 9209), (11399, 4632), (19591, 4632), (20578, 9885), (12386, 18077), (2134, 14249), (1110, 15273), (1110, 29609)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 18 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (br.1 < 15 ∧ (g br.1).length < 3) &&
        (List.range 15).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 18
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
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

end PEqualNP.Outside.L_lib_30180_aux

theorem PEqualNP.Outside.L_lib_30180 : (let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 6], [13, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [0, 6, 14], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30180_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 7 17 PEqualNP.Outside.L_lib_30180_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30180_aux.hcert

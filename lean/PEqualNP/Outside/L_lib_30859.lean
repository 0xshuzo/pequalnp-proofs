import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30859_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 2], [9, 10], [12, 13], [4, 15], [16, 17], [6, 7], [18, 19], [22, 23], [0, 24], [2, 10, 11], [2, 3, 11], [2, 3], [3, 13, 14], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [7, 19, 20], [8, 20, 21], [7, 8, 21], [7, 8], [0, 8, 23], [0, 8], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 25).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 25) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 25) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 25 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 25 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 12 && closed g a && closed g b &&
    (List.range 25).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(24, [0,0,6,7,7,7,7,7,7,8,9,10,7,11,12,13,7,14,7,15,16,17,7,18,0]), (17, [21,22,23,24,24,0,0,25,26,27,28,29,24,30,31,32,24,0,33,34,35,36,37,38,39]), (21, [41,42,43,44,44,44,44,0,0,45,46,47,44,48,49,50,44,51,44,44,44,0,52,53,54]), (8, [0,68,69,70,70,70,70,70,0,71,72,73,70,74,75,76,70,77,70,78,79,80,70,81,0]), (14, [5,0,19,0,0,20,1,40,2,55,56,57,58,58,0,59,60,61,62,63,64,65,66,67,3])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(24581, 21305338), (4228779, 17641812), (25095, 21303800), (25607, 21306360), (25095, 21304824), (25095, 21305848), (4228779, 17641808), (4235951, 17650000), (25095, 21336568), (25095, 21434872), (25095, 21828088), (25095, 22352376), (25095, 23400952), (25095, 29692408), (4523771, 28676), (4219045, 17635162), (204821, 21272554), (4481221, 202266), (4490987, 208916), (4481735, 200728), (4399253, 17602410), (4481221, 16979738), (4482247, 203288), (4481735, 201752), (4481735, 202776), (4490987, 208912), (4498159, 217104), (4481735, 233496), (4661397, 17340266), (7020693, 18126698), (5447829, 17602410), (6496405, 17602410)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(4399125, 25466858), (8593429, 21272554), (4481221, 16979482), (4219013, 17635194), (4005973, 21010346), (24837, 4003450), (4228779, 4010068), (25351, 4001912), (25863, 4004472), (25351, 4002936), (25351, 4003960), (4228779, 4010064), (4235951, 4018256), (25351, 4034680), (25351, 4132984), (8200277, 25204650), (12394581, 21010346), (24837, 20780666), (4523259, 29188), (4524795, 29700), (4523771, 30724), (4523771, 28672), (4251813, 17635162), (4284581, 17700698), (4350117, 17635162), (4481157, 17373050), (6840453, 18159482), (5267589, 17635194), (6316165, 17635194), (4218885, 25499642), (8413189, 21305338), (16801797, 4528122)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(4228779, 864596), (16802311, 4526584), (16802823, 4529144), (16802311, 4527608), (16802311, 4528632), (4228779, 864592), (4235951, 872784), (16802311, 4559352), (16802311, 4657656), (16802311, 5050872), (16802311, 5575160), (16802311, 6623736), (16802311, 12915192)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (br.1 < 25 ∧ (g br.1).length < 3) &&
        (List.range 25).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 5
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 25) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 25, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 25, w ≠ v → w ∉ g v →
      (∀ u < 25, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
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
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 25, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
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
theorem hcert : check 4 4 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30859_aux

theorem PEqualNP.Outside.L_lib_30859 : (let N : List (List ℕ) := [[1, 2], [9, 10], [12, 13], [4, 15], [16, 17], [6, 7], [18, 19], [22, 23], [0, 24], [2, 10, 11], [2, 3, 11], [2, 3], [3, 13, 14], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [7, 19, 20], [8, 20, 21], [7, 8, 21], [7, 8], [0, 8, 23], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30859_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 4 4 PEqualNP.Outside.L_lib_30859_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30859_aux.hcert

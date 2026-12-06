import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30480_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [17, 18], [5, 19], [20, 21], [7, 8], [8, 22], [9, 23], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6], [6, 7, 21], [6, 7], [8, 9], [9, 10]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 24).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 24) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 24 ∧ st.testBit v = true}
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
  a.testBit 14 && b.testBit 22 && closed g a && closed g b &&
    (List.range 24).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 22 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 22 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(10, [0,0,8,9,10,11,12,13,14,14,0,15,16,17,8,8,18,19,20,21,22,23,14,24]), (19, [27,28,29,30,29,0,0,31,32,33,34,35,36,37,29,29,38,39,40,0,41,42,43,44]), (6, [46,47,48,49,48,49,0,0,0,50,51,52,53,54,48,48,55,56,57,48,58,59,60,61]), (23, [63,64,65,66,67,68,69,70,71,0,0,72,73,74,65,65,75,76,77,78,79,80,71,0]), (4, [86,87,88,89,0,0,90,91,92,93,94,95,96,97,88,88,98,99,100,0,101,102,103,104]), (8, [108,109,110,111,112,113,114,115,0,0,116,117,118,119,110,110,120,121,122,123,124,125,126,0]), (16, [7,0,25,0,0,26,1,45,2,62,3,81,82,83,25,25,0,84,85,4,105,106,107,5])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(116741, 5384058), (8963412, 5384875), (114694, 5375864), (114694, 5244784), (114694, 5244768), (114694, 4196160), (114694, 4196224), (114694, 4196096), (8965460, 5386923), (8967508, 5384875), (114694, 5384056), (9028948, 5384875), (114694, 5375856), (114694, 5506928), (114694, 5769056), (114694, 5244736), (114694, 6293312), (114694, 12584704), (114692, 5385083), (9061722, 5343909), (575509, 5384042), (671770, 4295493), (573460, 5385067), (671768, 4303687), (9586026, 4754069), (9061658, 4295365), (576021, 13772138), (672794, 4295493), (575508, 5387115), (577556, 5385067), (679960, 4295493), (638996, 5385067)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(704532, 5516139), (835604, 5385067), (10634602, 5802645), (9586026, 6851221), (9586154, 4753941), (9061402, 4295493), (9586042, 4295301), (575573, 5384106), (1196154, 4295429), (573524, 5385131), (1196152, 4303623), (576085, 13772202), (1197178, 4295429), (575572, 5387179), (577620, 5385131), (1204344, 4295429), (639060, 5385131), (704596, 5516203), (835668, 5385131), (1622100, 6433707), (2670676, 5385131), (9586090, 4754005), (9585786, 4295429), (117253, 13772154), (8964437, 5383850), (117765, 13771130), (8962388, 5384875), (117765, 13762936), (117765, 13631856), (117765, 13631840), (117765, 12583232), (117765, 12583296)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(117765, 12583168), (119813, 13773178), (117765, 13775226), (117765, 13771128), (9027924, 5384875), (117765, 13762928), (117765, 13894000), (117765, 14156128), (117765, 13631808), (117765, 14680384), (116740, 5387131), (118788, 5385083), (9586170, 4303365), (9192794, 5474981), (9061722, 5606053), (51221, 5384042), (147482, 5868389), (49172, 5385067), (147480, 5876583), (8537434, 5868197), (9586026, 4229781), (8537370, 5868261), (51733, 13772138), (148506, 5868389), (51220, 5387115), (53268, 5385067), (155672, 5868389), (114708, 5385067), (180244, 5516139), (311316, 5385067), (9586010, 6916773), (10634586, 5868197)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(9586154, 4229653), (8537114, 5868389), (10634618, 5343877), (9586042, 6392453), (9586170, 4295173), (575829, 5383850), (8505861, 5382522), (573780, 5384875), (8505861, 5374328), (8505861, 5243248), (8505861, 5243232), (8505861, 4194624), (8505861, 4194688), (8505861, 5383546), (8507909, 5384570), (8505861, 5386618), (8505861, 5382520), (639316, 5384875), (8505861, 5374320), (8505861, 5505392), (8505861, 5767520), (8505861, 5243200), (8505861, 6291776), (8505861, 4194560)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (br.1 < 24 ∧ (g br.1).length < 3) &&
        (List.range 24).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 7
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 22 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 22 ∧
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 24, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 22 ∧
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
theorem hcert : check 4 6 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_30480_aux

theorem PEqualNP.Outside.L_lib_30480 : (let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [17, 18], [5, 19], [20, 21], [7, 8], [8, 22], [9, 23], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [5, 6], [6, 7, 21], [6, 7], [8, 9], [9, 10]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 22 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_30480_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 4 6 PEqualNP.Outside.L_lib_30480_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_30480_aux.hcert

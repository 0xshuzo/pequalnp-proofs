import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29375_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 7], [15, 16], [8, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8, 16], [7, 8], [0, 8]]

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
  a.testBit 14 && b.testBit 17 && closed g a && closed g b &&
    (List.range 18).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 17 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 14 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(11, [15,15,0,0,16,17,18,19,18,15,20,0,21,22,18,23,24,15]), (13, [26,26,26,26,0,0,27,28,27,26,29,30,31,0,27,32,33,26]), (7, [57,58,59,60,61,62,62,0,0,63,64,65,66,67,62,62,68,0]), (7, [75,58,76,60,77,62,62,0,0,63,64,65,78,67,62,62,68,0]), (5, [52,53,54,55,56,0,0,0,2,69,70,71,72,73,74,3,79,80]), (4, [49,49,49,49,0,0,50,51,4,49,81,82,83,84,0,85,86,49]), (3, [89,89,89,0,0,90,91,92,93,89,94,95,96,0,93,97,98,89]), (11, [46,46,0,0,47,48,48,5,48,46,87,0,88,6,48,48,99,46]), (16, [35,36,37,38,39,40,40,0,0,41,42,43,44,45,40,40,0,7]), (13, [26,26,26,26,0,0,27,8,27,26,29,30,31,0,27,27,100,26]), (1, [103,0,0,104,105,106,107,108,107,103,109,0,110,111,107,112,113,103]), (3, [115,115,115,0,0,116,93,117,93,115,118,119,120,0,93,121,122,115]), (7, [124,125,126,127,128,129,129,0,0,130,131,132,133,134,129,129,135,0]), (8, [0,0,14,0,25,1,34,9,0,101,102,10,114,11,34,34,123,12])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(53588, 141995), (49656, 133635), (51538, 139949), (49496, 133795), (51522, 131773), (49528, 133763), (49656, 134659), (55634, 139949), (49496, 141987), (82296, 166531), (49528, 199299), (49488, 139951), (49632, 139791), (59722, 135861), (49504, 139919), (49632, 140815), (49632, 141839), (49632, 143887), (82272, 172687), (49504, 205455), (49472, 131775), (119413, 141706), (114814, 131456), (118900, 141963), (114808, 131456), (114800, 139919), (114784, 139919), (119412, 142475), (119924, 141963), (116860, 131456), (118896, 139919), (122976, 131456)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(49632, 133635), (51570, 139917), (51554, 139917), (49632, 131615), (16800, 229983), (59754, 135829), (16957, 133506), (26666, 135957), (16444, 133763), (16440, 133763), (16432, 139919), (53973, 141610), (51426, 131869), (53460, 142123), (57576, 135959), (49360, 140079), (49376, 131871), (51938, 132381), (52450, 131869), (51424, 131871), (53456, 140079), (57568, 131871), (114912, 131871), (21044, 142475), (27690, 135957), (26664, 135959), (20536, 133763), (24608, 131871), (16416, 131871), (86741, 174378), (86228, 174891), (82128, 172847)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(86224, 172847), (49600, 197183), (49600, 131647), (49632, 132639), (49632, 133663), (49632, 135711), (49632, 139807), (92522, 168597), (49632, 197151), (49632, 134659), (55666, 139917), (49632, 131599), (59730, 131757), (16800, 229967), (59746, 131725), (51530, 135861), (49632, 132623), (49632, 133647), (49632, 135695), (92514, 164493), (49632, 197135), (49632, 199171), (125258, 135861), (54100, 142507), (54612, 141995), (51708, 131587), (55636, 139947), (49490, 139949), (51548, 131747), (49474, 131773), (51580, 131715), (51708, 132611)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(53586, 139949), (51548, 139939), (84348, 164483), (51580, 197251), (53584, 139951), (57824, 131599), (57680, 131759), (57696, 131727), (57824, 132623), (57824, 133647), (57824, 135695), (90464, 164495), (57696, 197263), (115008, 131775), (49919, 131328), (49406, 131328), (49404, 131328), (49400, 131328), (49392, 131328), (49376, 131328), (49918, 131328), (50430, 131328), (51452, 131328), (53496, 131328), (57568, 131328), (114912, 131328)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 14 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (br.1 < 18 ∧ (g br.1).length < 3) &&
        (List.range 18).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 14
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 17 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 17 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 17 ∧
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
theorem hcert : check 9 13 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29375_aux

theorem PEqualNP.Outside.L_lib_29375 : (let N : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [6, 7], [15, 16], [8, 17], [0, 1], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8, 16], [7, 8], [0, 8]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29375_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 9 13 PEqualNP.Outside.L_lib_29375_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29375_aux.hcert

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29742_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [11, 12], [5, 6], [13, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5, 12], [4, 5], [0, 6, 14], [0, 6], [0, 1]]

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
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(9, [24,0,0,25,24,24,26,24,24,0,27,28,29,24,30,31]), (14, [0,33,34,34,35,34,0,36,37,38,39,34,40,34,0,41]), (1, [45,0,0,46,47,45,47,48,49,50,0,51,52,53,54,47]), (1, [76,0,0,77,47,78,47,48,49,50,0,51,52,53,54,47]), (15, [0,0,71,71,72,71,72,73,74,75,3,71,79,71,80,0]), (14, [0,68,34,34,69,34,0,36,37,38,70,34,40,34,0,4]), (9, [61,0,0,62,61,61,63,61,61,0,64,65,66,61,67,5]), (4, [60,60,6,81,0,0,0,60,82,83,60,84,85,86,87,88]), (6, [0,59,7,89,90,91,0,92,93,94,95,96,97,98,99,0]), (2, [23,0,0,0,0,32,1,42,43,44,2,55,56,57,58,8]), (9, [24,0,0,25,24,24,26,24,24,0,27,28,29,24,30,31]), (9, [103,0,0,104,103,105,103,103,103,0,106,107,108,109,110,111]), (14, [0,102,11,112,35,35,0,113,114,115,116,117,118,35,0,119]), (1, [45,0,0,46,47,45,47,48,49,50,0,51,52,53,54,47]), (14, [0,68,111,111,136,111,0,137,138,139,70,111,140,111,0,141]), (1, [142,0,0,77,47,142,47,48,49,50,0,51,52,53,54,47]), (15, [0,0,135,135,72,14,72,73,74,75,15,135,79,143,80,0]), (12, [125,126,127,127,0,0,128,129,130,131,132,127,0,133,134,16]), (4, [123,124,17,81,0,0,0,123,144,145,146,84,85,147,148,123]), (9, [61,0,0,62,61,61,63,61,61,0,64,65,66,61,67,18]), (6, [0,122,19,89,90,91,0,149,150,151,152,96,97,98,99,0]), (2, [101,10,0,0,0,32,12,42,43,44,13,55,56,120,121,20]), (10, [9,100,0,0,100,21,100,153,154,155,0,156,157,158,159,100])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(133, 44154), (6, 9137), (6, 11193), (6, 9201), (6, 10161), (6, 11185), (6, 13233), (6, 25521), (6, 41905), (8357, 35930), (197, 27706), (26668, 1235), (197, 24624), (26796, 1363), (26924, 1235), (27180, 1235), (197, 27704), (30764, 1235), (197, 60474), (132, 9523), (260, 9395), (516, 9395), (1028, 8371), (1028, 10427), (10413, 32850), (10541, 32978), (10413, 33106), (10413, 33362), (12461, 34898), (10413, 36946), (18605, 41042), (10413, 49234)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(10405, 37978), (12453, 35930), (8325, 52346), (16517, 44154), (32901, 11386), (10348, 1171), (32774, 9137), (32774, 11193), (32774, 9201), (32774, 10161), (32774, 11185), (32774, 13233), (32774, 25521), (26670, 33745), (32901, 24624), (27692, 33745), (59436, 1235), (10413, 32848), (10541, 33488), (10413, 33616), (10413, 33360), (60460, 211), (33796, 10427), (33796, 8371), (10413, 36944), (10413, 49232), (32901, 2072), (10348, 1299), (10348, 1683), (12461, 2064), (10413, 4112), (18540, 9363)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(10348, 17555), (10348, 33939), (32901, 10360), (10413, 80), (32901, 8304), (33029, 11514), (32901, 11642), (32901, 11898), (32901, 11384), (12461, 2128), (10413, 4176), (18605, 8272), (10413, 16464), (10413, 33874), (133, 42098), (197, 25650), (26668, 977), (32838, 11193), (32838, 9137), (32838, 10161), (28716, 3025), (26668, 5073), (18476, 9169), (32838, 25521), (26668, 33745), (197, 26680), (325, 25778), (197, 25906), (197, 26162), (197, 25648), (197, 26672), (197, 28720)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(197, 58418), (8325, 50290), (16517, 42098), (32901, 9330), (10348, 33681), (32901, 3098), (6285, 42098), (6158, 41905), (6156, 9395), (6220, 9395), (6284, 9523), (6412, 9395), (6668, 9395), (7180, 41905), (14477, 50290), (22669, 42098), (38924, 9395), (39053, 24624), (26796, 33617), (26924, 33489), (39053, 26162), (30764, 33745), (57380, 3291), (39948, 8371), (18605, 41040), (10348, 33553), (10348, 33425), (32901, 3096), (18540, 41873), (10348, 50065), (33029, 9458), (32901, 9586)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(32901, 9842), (32901, 9328), (10541, 34002), (10413, 34130), (10413, 34386), (12461, 35922), (10413, 37970), (18605, 42066), (10413, 50258)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 23 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 23
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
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
theorem hcert : check 10 22 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29742_aux

theorem PEqualNP.Outside.L_lib_29742 : (let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [11, 12], [5, 6], [13, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5, 12], [4, 5], [0, 6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29742_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 10 22 PEqualNP.Outside.L_lib_29742_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29742_aux.hcert

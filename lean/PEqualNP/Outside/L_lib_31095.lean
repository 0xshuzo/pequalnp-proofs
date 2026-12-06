import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31095_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 3], [2, 7], [0, 14], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 39], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 40).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 40) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 40) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 40 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 40 ∧ st.testBit v = true}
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
  a.testBit 28 && b.testBit 36 && closed g a && closed g b &&
    (List.range 40).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 28 ∧ q 0 = 36 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 28 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 36 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(0, [0,0,6,0,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42]), (5, [47,0,48,47,47,0,0,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,47,70,71,72,73,74,75,76,77,78,79,80]), (4, [45,46,0,45,0,0,1,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,45,102,103,104,105,106,107,108,46,46,109,110]), (3, [43,0,44,0,0,2,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,43,133,134,135,136,137,138,139,140,141,142,143]), (13, [0,5,0,0,3,144,145,5,5,5,5,5,5,0,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,5,5,168,169])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(268435485, 206158446466), (268435461, 206158446474), (268435477, 206158446474), (268435557, 206158446474), (268435525, 206158446474), (268435841, 206158479366), (268435713, 206158479366), (268436993, 206158479366), (268436481, 206158479366), (268441601, 206158479366), (268439553, 206158479366), (268443649, 206158479366), (268451841, 206158446474), (268533761, 206158446474), (268500993, 206158479366), (268828673, 206158479366), (268697601, 206158479366), (270008321, 206158479366), (269484033, 206158479366), (274726913, 206158479366), (272629761, 206158479366), (293601281, 206158479366), (285212673, 206158479366), (369098753, 206158479366), (335544321, 206158479366), (402653185, 206158479366), (268435457, 206158479366), (1879048193, 206158479366), (1342177281, 206158479366), (6710886401, 206158479366), (4563402753, 206158479366), (26038239233, 206158479366)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(17448304641, 206158479366), (805355526, 103079215105), (805355526, 68719476737), (805355526, 481036337153), (275146342401, 206158479366), (550024249345, 206158479366), (268435465, 206158479366), (268435469, 206158446514), (268435481, 206158479366), (268435565, 206158446482), (268435513, 206158479366), (268435501, 206158446546), (268435897, 206158479366), (268435769, 206158479366), (268437049, 206158479366), (268436537, 206158479366), (268441657, 206158479366), (268439609, 206158479366), (268443705, 206158479366), (268451881, 206158446546), (268533801, 206158446546), (268501049, 206158479366), (268828729, 206158479366), (268697657, 206158479366), (270008377, 206158479366), (269484089, 206158479366), (274726969, 206158479366), (272629817, 206158479366), (293601337, 206158479366), (285212729, 206158479366), (369098809, 206158479366), (335544377, 206158479366)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(402653241, 206158479366), (1879048249, 206158479366), (1342177337, 206158479366), (6710886457, 206158479366), (4563402809, 206158479366), (26038239289, 206158479366), (17448304697, 206158479366), (805355526, 103079215161), (805355526, 68719476793), (805355526, 481036337209), (275146342457, 206158479366), (550024249401, 206158479366), (268435865, 206158479366), (268435737, 206158479366), (268437017, 206158479366), (268436505, 206158479366), (268441625, 206158479366), (268439577, 206158479366), (268443673, 206158479366), (268435565, 206158495634), (268435565, 206158479250), (268501017, 206158479366), (268828697, 206158479366), (268697625, 206158479366), (270008345, 206158479366), (269484057, 206158479366), (274726937, 206158479366), (272629785, 206158479366), (293601305, 206158479366), (285212697, 206158479366), (369098777, 206158479366), (335544345, 206158479366)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(402653209, 206158479366), (1879048217, 206158479366), (1342177305, 206158479366), (6710886425, 206158479366), (4563402777, 206158479366), (26038239257, 206158479366), (17448304665, 206158479366), (268435565, 240518184850), (275146342425, 206158479366), (550024249369, 206158479366), (268435533, 206158446514), (268435849, 206158479366), (268435721, 206158479366), (268437001, 206158479366), (268436489, 206158479366), (268441609, 206158479366), (268439561, 206158479366), (268443657, 206158479366), (268451849, 206158446514), (268533769, 206158446514), (268501001, 206158479366), (268828681, 206158479366), (268697609, 206158479366), (270008329, 206158479366), (269484041, 206158479366), (274726921, 206158479366), (272629769, 206158479366), (293601289, 206158479366), (285212681, 206158479366), (369098761, 206158479366), (335544329, 206158479366), (402653193, 206158479366)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(1879048201, 206158479366), (1342177289, 206158479366), (6710886409, 206158479366), (4563402761, 206158479366), (26038239241, 206158479366), (17448304649, 206158479366), (805355526, 103079215113), (805355526, 68719476745), (805355526, 481036337161), (275146342409, 206158479366), (550024249353, 206158479366), (268435485, 206158446498), (268435485, 206158446530), (268435485, 206158495618), (268435485, 206158479234), (268435485, 206158643074), (268435485, 206158577538), (268435485, 206159232898), (268435485, 206158970754), (268435485, 206161592194), (268435485, 206160543618), (268435485, 206171029378), (268435485, 206166835074), (268435485, 206208778114), (268435485, 206192000898), (268435485, 206359773058), (268435485, 206292664194), (805322626, 68719476765), (268435485, 206695317378), (268435485, 209379671938), (268435485, 208305930114), (268435485, 219043348354)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(268435485, 214748381058), (268435485, 257698054018), (268435485, 240518184834), (268435485, 1030792167298), (268435485, 755914260354)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (40, [])
      decide (br.1 < 40 ∧ (g br.1).length < 3) &&
        (List.range 40).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 5
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 40) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 40, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 40, w ≠ v → w ∉ g v →
      (∀ u < 40, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 28 ∧ q 0 = 36 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 28 ∧ q 0 = 36 ∧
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
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 40, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 28 ∧ q 0 = 36 ∧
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
theorem hcert : check 6 4 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_31095_aux

theorem PEqualNP.Outside.L_lib_31095 : (let N : List (List ℕ) := [[1, 3], [2, 7], [0, 14], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 28 ∧ q 0 = 36 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_31095_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 6 4 PEqualNP.Outside.L_lib_31095_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_31095_aux.hcert

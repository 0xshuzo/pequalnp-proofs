import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31111_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[3, 4], [2, 10], [11, 12], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [0, 2], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 34, 35], [1, 35, 36], [0, 36, 37], [1, 37, 38], [0, 38, 39], [0, 1, 39], [0, 1]]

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
  a.testBit 32 && b.testBit 36 && closed g a && closed g b &&
    (List.range 40).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 32 ∧ q 0 = 36 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 32 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 36 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(39, [0,0,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,44,44,0]), (10, [0,2,0,3,4,5,6,7,8,9,0,0,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,2,65,66,67,68,69,70,71])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(4294968322, 206158432285), (4294968330, 206158432277), (4294968658, 206158432941), (4294968354, 206158432285), (4294968514, 206158432285), (4294968450, 206158432285), (4294968578, 206158432285), (4294968834, 206158432285), (4294968331, 1060856920068), (4294968659, 1060856920748), (4294968331, 1060856920084), (4294968331, 1060856920164), (4294968331, 1060856920132), (4294968331, 1060856920452), (4294968331, 1060856920324), (4294968331, 1060856920580), (4294971398, 1060856916992), (4294971398, 1060856915968), (4294969359, 1060856918016), (4294969359, 1060856913920), (4294969359, 1060856905728), (4294969359, 1060856889344), (4294969359, 1060856856576), (4294969359, 1060856791040), (4294969359, 1060856659968), (4294969359, 1060856397824), (4294969359, 1060855873536), (4294969359, 1060854824960), (4294969359, 1060852727808), (4294969359, 1060848533504), (4294969359, 1060840144896), (4294969359, 1060823367680)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(4294969359, 1060789813248), (4294969359, 1060722704384), (4294969359, 1060588486656), (4294969359, 1060320051200), (4294969359, 1059783180288), (4294969359, 1058709438464), (1026497183744, 68719478799), (4294969359, 1056561954816), (4294969359, 1047972020224), (4294969359, 1065151889408), (4294969359, 1030792151040), (4294972418, 206158432285), (4294992898, 206158432285), (4294984706, 206158432285), (4295066626, 206158432285), (4295033858, 206158432285), (4295361538, 206158432285), (4295230466, 206158432285), (4296541186, 206158432285), (4296016898, 206158432285), (4301259778, 206158432285), (4299162626, 206158432285), (4320134146, 206158432285), (4311745538, 206158432285), (4395631618, 206158432285), (4362077186, 206158432285), (4697621506, 206158432285), (4563403778, 206158432285), (5905581058, 206158432285), (5368710146, 206158432285), (6442451970, 206158432285), (30064772098, 206158432285)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(21474837506, 206158432285), (725849474050, 343597385757), (12884903965, 68719477762), (691489735682, 343597385757), (279172875266, 206158432285), (554050782210, 206158432285)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 2 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (40, [])
      decide (br.1 < 40 ∧ (g br.1).length < 3) &&
        (List.range 40).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 2
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 40) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 40, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 40, w ≠ v → w ∉ g v →
      (∀ u < 40, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 32 ∧ q 0 = 36 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 32 ∧ q 0 = 36 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 32 ∧ q 0 = 36 ∧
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
theorem hcert : check 4 1 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_31111_aux

theorem PEqualNP.Outside.L_lib_31111 : (let N : List (List ℕ) := [[3, 4], [2, 10], [11, 12], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [0, 2], [0, 12, 13], [1, 13, 14], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 32, 33], [1, 33, 34], [0, 34, 35], [1, 35, 36], [0, 36, 37], [1, 37, 38], [0, 38, 39], [0, 1, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 32 ∧ q 0 = 36 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_31111_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 4 1 PEqualNP.Outside.L_lib_31111_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_31111_aux.hcert

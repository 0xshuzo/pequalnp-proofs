import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31152_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 13], [2, 14], [3, 4], [4, 5], [5, 15], [6, 16], [17, 18], [19, 20], [23, 24], [10, 25], [26, 27], [29, 30], [31, 32], [1, 2], [2, 3], [5, 6], [6, 7], [7, 8, 18], [7, 8], [8, 20, 21], [9, 21, 22], [8, 9, 22], [8, 9], [9, 10, 24], [9, 10], [10, 11], [11, 27, 28], [11, 12, 28], [11, 12], [0, 12, 30], [0, 12], [0, 32, 33], [1, 33, 34], [0, 1, 34], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 35).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 35) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 35, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 35) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 35 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 35 ∧ st.testBit v = true}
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
  a.testBit 17 && b.testBit 29 && closed g a && closed g b &&
    (List.range 35).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 35, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 29 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 17 < 35) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 29 < 35) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(2, [9,10,0,0,0,11,12,13,14,15,16,17,10,9,18,19,20,13,21,13,22,23,24,25,26,27,28,29,30,10,31,10,10,32,33]), (15, [35,36,36,36,36,0,0,37,38,39,40,41,36,35,42,0,43,37,44,37,45,46,47,48,49,50,51,52,53,36,54,36,36,55,56]), (18, [58,59,59,59,59,59,59,0,0,60,61,62,59,58,63,64,65,66,0,67,68,69,70,71,72,73,74,75,76,59,77,59,59,78,79]), (24, [81,82,83,84,85,86,87,88,88,0,0,89,90,81,91,92,93,88,94,88,95,96,97,88,0,98,99,100,101,102,103,104,105,106,107]), (28, [109,110,111,112,113,114,115,116,116,116,116,0,0,109,117,118,119,116,120,116,121,122,123,116,124,125,116,116,0,109,126,127,128,129,130]), (4, [132,133,133,133,0,0,134,135,136,137,138,139,133,132,140,0,141,135,142,135,143,144,145,146,147,148,149,150,151,133,152,133,133,153,154]), (13, [7,0,0,8,0,34,1,57,2,80,3,108,4,0,131,5,155,57,156,57,157,158,159,160,161,162,163,164,165,7,166,167,168,169,170])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(7592353790, 536879105), (1109076649, 7189337430), (7592370170, 536879109), (1149906929, 6979325958), (1109076645, 7189353818), (1109076657, 7189304646), (1109011077, 7189321082), (1109011185, 7189042438), (6652843514, 570436101), (1116351473, 7180653574), (6652844026, 536881157), (1149906929, 6979342342), (1109076657, 7189337414), (1109076613, 7189321082), (1109011185, 7189304582), (6652843514, 571484677), (6652843514, 572533253), (6652843514, 574630405), (1124740081, 7189042182), (1116351473, 7197430790), (6652844026, 570435589), (1217015793, 7314870278), (1149906929, 7113543686), (1149906929, 7247761414), (6652844026, 1610620933), (1149906929, 15569260550), (1149906929, 24159195142), (1109076641, 7189337438), (7592370154, 536911893), (1149906881, 6979358750), (1109043861, 7189321066), (1109011137, 7189075230)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(6652843498, 570468885), (1116351425, 7180686366), (6652844010, 536913941), (1149906881, 6979375134), (1109109397, 7189321066), (1109011137, 7189337374), (6652843498, 571517461), (6652843498, 572566037), (6652843498, 574663189), (1124740033, 7189074974), (1116351425, 7197463582), (6652844010, 570468373), (1217015745, 7314903070), (1149906881, 7113576478), (1149906881, 7247794206), (6652844010, 1610653717), (1149906881, 15569293342), (1149906881, 24159227934), (1109011073, 7189304702), (7592435626, 537174101), (1149906817, 6979588222), (6652908970, 570731093), (1116351361, 7180915838), (6652909482, 537176149), (1149906817, 6979604606), (1149906817, 6979620990), (1149906817, 6979653758), (393216, 612962239), (6657627562, 573352533), (6652908970, 571779669), (6652908970, 572828245), (6652908970, 574925397)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(1124739969, 7189304446), (1116351361, 7197693054), (6652909482, 570730581), (1217015681, 7315132542), (1149906817, 7113805950), (1149906817, 7248023678), (6652909482, 1610915925), (1149906817, 15569522814), (1149906817, 24159457406), (6652827134, 570436097), (7585095338, 562340181), (25821694, 603991041), (25821692, 603991041), (25821688, 603991041), (25821680, 603991041), (25821664, 603991041), (25821632, 603991041), (25821568, 603991041), (6645569194, 562342229), (6468276734, 603991041), (25838076, 603991041), (25854432, 603991041), (25887104, 603991041), (26083712, 603991041), (28967296, 603991041), (27918720, 603991041), (30015872, 603991041), (6645569194, 595896661), (6803821054, 671099905), (6602494462, 603991041), (6736712190, 603991041), (1142566529, 7004754302)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(7542018558, 603991041), (6468272638, 603991041), (4320788990, 603991041), (8615756286, 603991041), (17205690878, 603991041), (6652827646, 536881153), (7551539882, 1015326037), (478808062, 2684366849), (478808060, 2684366849), (478808056, 2684366849), (478808048, 2684366849), (478808032, 2684366849), (478808000, 2684366849), (478807936, 2684366849), (478824444, 2684366849), (478840800, 2684366849), (478873472, 2684366849), (479070080, 2684366849), (479856512, 2684366849), (480905088, 2684366849), (483002240, 2684366849), (495585152, 2684366849), (512362368, 2684366849), (1552065877, 7014537898), (11216226302, 22011719681), (4773775358, 2684366849), (9068742654, 2684366849), (17658677246, 2684366849), (1109093033, 7189337430), (7592370154, 536879125), (1149939681, 6979325982), (1109109409, 7189304670)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(1109011093, 7189321066), (1109043937, 7189042462), (6652843498, 570436117), (1116384225, 7180653598), (6652844010, 536881173), (1149939681, 6979342366), (1109076629, 7189321066), (1109043937, 7189304606), (6652843498, 571484693), (6652843498, 572533269), (6652843498, 574630421), (1124772833, 7189042206), (1116384225, 7197430814), (6652844010, 570435605), (1217048545, 7314870302), (1149939681, 7113543710), (1149939681, 7247761438), (6652844010, 1610620949), (1149939681, 15569260574), (1149939681, 24159195166), (1109076609, 7189304702), (6652302718, 572271233), (6652827134, 571484673), (6652827134, 572533249), (6652827134, 574630401), (6661215742, 578824705), (6652827134, 587213313), (6652827646, 570435585), (6585718782, 603990017), (6787045374, 671098881), (6652827646, 805316609), (6652827646, 1610620929)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(5444870142, 2684362753), (11887321086, 22011715585), (7592353790, 9126813697), (7592353790, 17716748289)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (35, [])
      decide (br.1 < 35 ∧ (g br.1).length < 3) &&
        (List.range 35).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 7
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 35) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 35, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 35, w ≠ v → w ∉ g v →
      (∀ u < 35, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 29 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 29 ∧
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
    (deg : ∀ v < 35, (∀ w ∈ m v, w < 35 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 35, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 29 ∧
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

end PEqualNP.Outside.L_lib_31152_aux

theorem PEqualNP.Outside.L_lib_31152 : (let N : List (List ℕ) := [[1, 13], [2, 14], [3, 4], [4, 5], [5, 15], [6, 16], [17, 18], [19, 20], [23, 24], [10, 25], [26, 27], [29, 30], [31, 32], [1, 2], [2, 3], [5, 6], [6, 7], [7, 8, 18], [7, 8], [8, 20, 21], [9, 21, 22], [8, 9, 22], [8, 9], [9, 10, 24], [9, 10], [10, 11], [11, 27, 28], [11, 12, 28], [11, 12], [0, 12, 30], [0, 12], [0, 32, 33], [1, 33, 34], [0, 1, 34], [0, 1]]
∀ M : List (List ℕ), M.length = 35 →
  (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 29 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_31152_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 4 6 PEqualNP.Outside.L_lib_31152_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_31152_aux.hcert

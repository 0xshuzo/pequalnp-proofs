import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29744_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 6], [0, 1]]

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
  a.testBit 1 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(11, [15,16,16,0,0,15,17,18,19,20,21,0,22,23,15,24]), (15, [0,0,26,27,28,29,29,30,31,32,33,34,35,36,37,0]), (14, [0,44,44,44,45,46,0,47,48,49,50,51,52,53,0,54]), (13, [1,38,38,38,38,0,0,39,40,41,42,43,38,0,2,55]), (14, [0,65,65,65,66,67,0,68,69,70,71,72,73,74,0,75]), (3, [3,56,56,0,0,0,57,58,59,60,61,62,63,64,4,76]), (11, [15,25,25,0,0,15,5,77,78,20,79,0,80,81,15,82]), (2, [84,85,0,0,86,84,87,88,89,90,91,0,92,93,84,94]), (6, [0,97,97,97,98,99,0,100,101,102,103,104,105,106,107,0]), (11, [115,116,116,0,0,15,66,117,118,119,120,0,121,122,15,123]), (14, [0,114,114,114,9,67,0,124,125,126,127,128,73,74,0,129]), (3, [8,108,108,0,0,0,57,109,110,111,112,113,63,64,10,130]), (9, [13,0,0,14,0,13,6,13,13,0,83,7,95,96,13,11])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(36958, 17313), (38998, 17321), (37978, 18597), (2054, 5105), (34886, 21425), (2182, 4977), (2310, 4849), (37978, 19109), (3078, 5105), (38982, 25521), (43078, 21425), (34822, 5105), (2054, 993), (1163, 34916), (14487, 32872), (143, 36976), (143, 32864), (271, 33504), (143, 33632), (143, 33376), (14487, 33896), (143, 34912), (143, 36960), (143, 41056), (143, 49248), (12318, 993), (12446, 865), (12574, 737), (13850, 2277), (13342, 993), (14366, 993), (28702, 993)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(143, 20528), (143, 16416), (28830, 865), (28958, 737), (1163, 23092), (29726, 993), (143, 22576), (143, 20512), (143, 24608), (61470, 993), (45086, 993), (14, 993), (33866, 22709), (142, 865), (270, 737), (1546, 2277), (1038, 993), (2062, 993), (37962, 26805), (42058, 22709), (16398, 993), (2247, 20528), (4319, 16416), (16526, 865), (16654, 737), (17930, 2277), (17422, 993), (18446, 993), (8415, 20512), (4319, 24608), (49166, 993), (32782, 993)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(2182, 865), (2310, 737), (3078, 993), (42074, 22693), (37978, 26789), (34822, 993), (38998, 18345), (37978, 16549), (6, 3049), (36950, 19369), (32838, 19369), (134, 2921), (262, 2793), (37978, 17061), (1030, 3049), (36934, 19369), (41030, 19369), (32774, 3049), (41054, 21409), (36958, 25505), (4190, 50081), (143, 4208), (143, 96), (4318, 49953), (4446, 49825), (1163, 6772), (5214, 50081), (143, 6256), (143, 4192), (143, 8288), (143, 16480), (14, 33761)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(142, 33633), (270, 33505), (1546, 6389), (1038, 33761), (2062, 33761), (16398, 33761), (2183, 20528), (2054, 33761), (2182, 33633), (2310, 33505), (2566, 20528), (3078, 33761), (6343, 24624), (10439, 20528), (34822, 20528), (16526, 33633), (16654, 33505), (17930, 6389), (17422, 33761), (18446, 33761), (50186, 6389), (33802, 6389)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 13
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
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
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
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
theorem hcert : check 7 12 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29744_aux

theorem PEqualNP.Outside.L_lib_29744 : (let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [12, 13], [6, 14], [0, 15], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6, 13], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29744_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 7 12 PEqualNP.Outside.L_lib_29744_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29744_aux.hcert

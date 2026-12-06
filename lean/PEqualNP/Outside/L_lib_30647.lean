import Mathlib

namespace PEqualNP.Outside.L_lib_30647

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [17, 18], [7, 8], [8, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [6, 7, 18], [6, 7], [8, 9], [0, 10, 21], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 19 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 17 && b.testBit 19 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 17 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 19 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(6, [6,1,7,2,8,3,0,0,0,9,4,10,11,12,13,14,5,15,16,17,18,19]), (10, [0,0,20,21,22,23,24,25,26,27,0,28,29,30,31,32,33,34,35,36,37,38]), (14, [39,40,0,0,41,42,43,44,45,46,47,48,49,50,0,51,52,53,54,55,56,57]), (16, [58,59,60,61,0,0,62,63,64,65,66,67,68,69,70,71,0,72,73,74,75,76]), (8, [77,78,79,80,81,82,83,84,0,0,0,85,86,87,88,89,90,91,92,93,94,95]), (3, [96,97,98,0,0,99,100,101,102,103,104,105,106,107,108,109,0,110,111,112,113,114])]]

def leaves : List (List (Nat × Nat)) := [
  [(165973, 4024234), (163924, 4030379), (131152, 4063151), (1215061, 877994), (165972, 4028331), (168020, 4026283), (172116, 4022187), (180308, 4013995), (163920, 4030383), (131136, 4063167), (206250, 3971669), (206250, 3709525), (1214549, 2975658), (2263125, 1927082), (165204, 4029099), (172118, 3999656), (132432, 4061871), (188510, 3934112), (132416, 4061887), (254078, 3671936), (254078, 3671808), (254078, 3671808), (167252, 4027051), (169300, 4025003), (180310, 4007848), (172118, 4016040), (165200, 4029103), (188510, 3999648), (132416, 4061887), (254078, 3934080), (254078, 3671808), (254078, 3671808)],
  [(254078, 3671808), (196728, 3702531), (196728, 3702531), (157010, 4037293), (131160, 3964835), (156994, 4037309), (196728, 3702659), (196728, 3702531), (196728, 3702531), (196728, 3702531), (196728, 3702531), (196728, 3702531), (196728, 3702531), (189778, 4004525), (131160, 4030371), (156994, 4037309), (196728, 3964803), (196728, 3702531), (196728, 3702531), (196728, 3702531), (131168, 3800847), (131168, 3800847), (131168, 3800847), (131168, 3800847), (206154, 3971765), (131168, 3800975), (131168, 3800847), (131168, 3800847), (131168, 3800847), (131168, 3800847), (131168, 3800847), (131168, 3800847)],
  [(131168, 3800847), (131168, 3800847), (206154, 3971765), (131168, 4063119), (131168, 3800847), (131168, 3800847), (131168, 3800847), (166229, 4023978), (166997, 876970), (164180, 4030123), (179287, 852392), (131408, 4062895), (195679, 786848), (131392, 4062911), (261247, 524672), (166228, 4028075), (168276, 4026027), (172372, 4021931), (180564, 4013739), (164176, 4030127), (195679, 852384), (131392, 4062911), (261247, 786816), (261247, 524544), (1214805, 2975402), (2263381, 1926826), (196720, 3735311), (140618, 3971765), (196720, 3735311), (196688, 3997615), (140618, 3971765), (196720, 3735439)],
  [(140618, 3971765), (196720, 3735311), (140618, 3971765), (142666, 3969717), (144714, 3967669), (140618, 3971765), (157002, 3971765), (196720, 3735311), (140618, 3971765), (196720, 3997583), (196720, 3735311), (1189194, 2923189), (2237770, 1874613)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_root : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 g_0 sub cert_root

end PEqualNP.Outside.L_lib_30647

theorem PEqualNP.Outside.L_lib_30647 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [5, 6], [17, 18], [7, 8], [8, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [6, 7, 18], [6, 7], [8, 9], [0, 10, 21], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30647.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

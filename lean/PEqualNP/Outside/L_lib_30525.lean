import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30525

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [6, 19], [7, 20], [21, 22], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7], [7, 8], [8, 9, 22], [8, 9]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 15 ∧ q 0 = 21 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 15 && b.testBit 21 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 15 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [7, 1, 8, 2, 9, 3, 10, 4, 0, 0, 0, 11, 12, 13, 14, 15, 5, 16, 17, 6, 18, 19, 20]), (10, [0, 0, 21, 22, 23, 24, 25, 26, 27, 28, 0, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 28, 39]), (14, [40, 40, 0, 0, 41, 42, 43, 44, 45, 40, 40, 40, 40, 40, 0, 46, 47, 48, 49, 50, 51, 40, 52]), (16, [53, 54, 55, 56, 0, 0, 57, 58, 59, 60, 61, 62, 63, 64, 65, 56, 0, 66, 67, 68, 69, 70, 71]), (19, [72, 73, 74, 75, 75, 75, 0, 0, 76, 77, 78, 79, 80, 81, 82, 75, 83, 75, 84, 0, 85, 86, 87]), (3, [88, 89, 90, 0, 0, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 0, 102, 103, 104, 105, 106, 107]), (5, [108, 109, 110, 111, 111, 0, 0, 112, 113, 114, 115, 116, 117, 118, 119, 111, 120, 111, 121, 0, 122, 123, 124])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1214805, 6907562), (1212756, 6913707), (4819629, 3539280), (4885181, 3146048), (1214804, 6911659), (1216852, 6909611), (1220948, 6905515), (1229140, 6897323), (1212752, 6913711), (5016253, 3277120), (4885181, 3408192), (4360957, 3145984), (4360957, 2097408), (5407056, 2719407), (1213780, 6912683), (1220950, 6882984), (4819629, 3540304), (1220954, 6817440), (4885181, 3147072), (1220986, 6293120), (4360957, 2098432), (4366842, 2098688), (1215828, 6910635), (1217876, 6908587), (1229142, 6891176), (1220950, 6899368), (1213776, 6912687), (1220954, 6882976), (5016253, 3278144), (4885181, 3409216), (1220986, 6817408), (4360957, 3147008)]
private def lf_1 : List (Nat × Nat) := [(1220986, 6292992), (4358648, 2129411), (4819629, 3564882), (1212760, 6848163), (4885181, 3171650), (1212792, 6323843), (4360957, 2123010), (1230162, 6888109), (1212760, 6913699), (5016253, 3302722), (4885181, 3433794), (1212792, 6848131), (4360957, 3171586), (1212792, 6323715), (100365, 7864800), (106506, 7864800), (98316, 7864800), (98312, 7864800), (4885173, 3237194), (4295309, 3670368), (4360949, 2188554), (100877, 7864800), (101389, 7864800), (100364, 7864800), (102412, 7864800), (106504, 7864800), (114696, 7864800), (5016245, 3368266), (4885173, 3499338), (4819597, 3146080), (4360949, 3237130), (4358640, 2194959)]
private def lf_2 : List (Nat × Nat) := [(4295181, 3670496), (690237, 6291840), (696378, 6291840), (688188, 6291840), (688184, 6291840), (4360917, 2712874), (690749, 6291840), (691261, 6291840), (690236, 6291840), (692284, 6291840), (696376, 6291840), (704568, 6291840), (753720, 6291840), (950328, 6291840), (4360917, 3761450), (4358608, 2719279), (4885053, 2097536), (34829, 8323568), (40970, 8323568), (32780, 8323568), (4754093, 3604816), (4885173, 3171658), (4229773, 4129136), (4360949, 2123018), (35341, 8323568), (35853, 8323568), (34828, 8323568), (36876, 8323568), (40968, 8323568), (49160, 8323568), (32776, 8323568), (4885165, 3473744)]
private def lf_3 : List (Nat × Nat) := [(5016237, 3342672), (4754061, 3604848), (4360949, 3171594), (4424176, 2129423), (4229645, 4129264), (165949, 7864768), (172090, 7864768), (163900, 7864768), (163896, 7864768), (4360893, 3670336), (4360917, 2188586), (166461, 7864768), (166973, 7864768), (165948, 7864768), (167996, 7864768), (172088, 7864768), (180280, 7864768), (229432, 7864768), (426040, 7864768), (4360917, 3237162), (4882896, 2194991), (4360765, 3670464)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30525

theorem PEqualNP.Outside.L_lib_30525 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 16], [17, 18], [6, 19], [7, 20], [21, 22], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5], [5, 6, 18], [5, 6], [6, 7], [7, 8], [8, 9, 22], [8, 9]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30525.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

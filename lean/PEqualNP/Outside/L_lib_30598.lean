import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30598

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [6, 17], [7, 18], [19, 20], [9, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7], [7, 8], [8, 9, 20], [8, 9], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 18 ∧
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
  a.testBit 9 && b.testBit 18 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 18 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [1, 13, 0, 0, 14, 4, 15, 5, 13, 6, 13, 16, 17, 0, 18, 19, 20, 9, 13, 21, 22, 13, 10]), (21, [23, 2, 24, 25, 26, 27, 28, 29, 29, 0, 0, 30, 31, 3, 32, 33, 34, 35, 29, 29, 29, 0, 36]), (10, [0, 0, 37, 38, 39, 40, 41, 42, 43, 44, 0, 45, 46, 47, 48, 49, 50, 51, 43, 52, 53, 43, 54]), (1, [55, 0, 0, 56, 57, 58, 59, 60, 61, 62, 62, 55, 63, 0, 64, 65, 66, 67, 61, 68, 69, 61, 70]), (3, [71, 72, 71, 0, 0, 0, 73, 74, 72, 71, 72, 71, 75, 72, 71, 76, 77, 78, 72, 79, 80, 72, 71]), (17, [81, 82, 81, 81, 81, 81, 0, 0, 82, 81, 82, 81, 83, 82, 81, 84, 85, 0, 82, 86, 87, 82, 81]), (21, [88, 7, 24, 25, 26, 27, 28, 29, 29, 0, 0, 30, 31, 8, 32, 33, 34, 35, 29, 29, 29, 0, 89]), (10, [0, 0, 90, 91, 92, 93, 94, 95, 43, 96, 0, 97, 98, 99, 100, 101, 102, 103, 43, 104, 105, 43, 106]), (1, [55, 0, 0, 56, 57, 58, 59, 60, 61, 107, 107, 55, 63, 0, 64, 65, 66, 67, 61, 68, 69, 61, 70]), (5, [108, 109, 108, 108, 110, 0, 0, 111, 109, 108, 109, 108, 112, 109, 108, 113, 114, 0, 109, 115, 116, 109, 108]), (21, [117, 11, 118, 119, 120, 121, 122, 123, 124, 0, 0, 125, 126, 12, 127, 128, 129, 130, 124, 131, 132, 0, 36]), (10, [0, 0, 133, 134, 135, 136, 137, 138, 43, 139, 0, 140, 141, 142, 143, 144, 145, 146, 43, 147, 148, 43, 106]), (1, [55, 0, 0, 56, 57, 58, 59, 60, 61, 149, 149, 55, 63, 0, 64, 65, 66, 67, 61, 68, 69, 61, 70])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4737789, 2368770), (4868781, 2434386), (4868797, 2368834), (4739837, 2370818), (4737789, 2372866), (4885165, 2450770), (4868781, 2467154), (4868797, 2434370), (5262077, 2893058), (4737789, 3417346), (665258, 2480469), (11779, 4178428), (11779, 4129272), (11779, 4129264), (11779, 4063712), (11779, 3932608), (11779, 3932544), (13827, 4180476), (11779, 4182524), (11779, 4178424), (11779, 4162040), (11779, 4129248), (11779, 4063680), (665258, 6674773), (542460, 2373891), (526072, 2373891), (526064, 2373891), (526048, 2373891), (526016, 2373891), (525952, 2619775), (4205059, 3933568), (1536, 4192767)]
private def lf_1 : List (Nat × Nat) := [(544508, 2371843), (546556, 2369795), (665256, 2474326), (542456, 2373891), (558840, 2373891), (591584, 2373891), (657088, 2373891), (525824, 3668479), (1050112, 3144191), (4195840, 4192767), (3587, 4186620), (659115, 2482516), (4868781, 2426194), (659107, 2482524), (4868797, 2360642), (528003, 2613628), (4737789, 2360578), (1538, 4192765), (7683, 4186620), (675499, 2466132), (691883, 2449748), (4868797, 2426178), (659075, 2482556), (527875, 3662332), (1052163, 3138044), (4197891, 4186620), (4213261, 4072930), (4737781, 2368778), (4868789, 2368842), (4737677, 2499938), (4217357, 4072930), (4246029, 4072930)]
private def lf_2 : List (Nat × Nat) := [(4868789, 2434378), (4868749, 2368866), (4737549, 3548642), (5261837, 3024354), (4344381, 3941762), (4803285, 2499882), (4348477, 3941762), (4377149, 3941762), (4409917, 3941762), (4868669, 3417474), (5392957, 2893186), (9730, 4184573), (9730, 8378877), (4205059, 4179452), (657064, 2482518), (4205059, 4130288), (657056, 2482526), (4205059, 3933632), (525952, 2613630), (1536, 4186622), (4207107, 4181500), (4205059, 4183548), (9728, 4178430), (673448, 2466134), (689832, 2449750), (4205059, 4130272), (657024, 2482558), (525824, 3662334), (1050112, 3138046), (4195840, 4186622), (1538, 4186620), (4213293, 4072898)]
private def lf_3 : List (Nat × Nat) := [(4803285, 2368810), (4213309, 4072898), (4737725, 2499906), (4217405, 4072898), (4246077, 4072898), (4278845, 4072898), (4737597, 3548610), (5261885, 3024322), (4204034, 4184573), (4206083, 4178428), (4206083, 4129272), (675503, 2425168), (4206083, 4063712), (675519, 2359616), (4206083, 3932544), (544511, 2359552), (4208131, 4180476), (4206083, 4182524), (691887, 2441552), (675503, 2457936), (675519, 2425152), (4206083, 4063680), (1068799, 2883840), (544511, 3408128), (542460, 6568195), (526072, 6568195), (526064, 6568195), (526048, 6568195), (526016, 6568195), (525952, 6814079), (1536, 8387071), (544508, 6566147)]
private def lf_4 : List (Nat × Nat) := [(546556, 6564099), (4204032, 4178430), (542456, 6568195), (558840, 6568195), (591584, 6568195), (657088, 6568195), (525824, 7862783), (1050112, 7338495), (1538, 8387069)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30598

theorem PEqualNP.Outside.L_lib_30598 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [6, 17], [7, 18], [19, 20], [9, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7], [7, 8], [8, 9, 20], [8, 9], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30598.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30569

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [15, 16], [7, 8], [8, 17], [9, 18], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7, 16], [6, 7], [8, 9], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
  a.testBit 11 && b.testBit 17 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [9, 0, 0, 10, 1, 11, 2, 12, 3, 9, 4, 13, 0, 14, 5, 15, 16, 9, 6, 9, 7]), (2, [17, 18, 0, 0, 0, 19, 20, 21, 22, 17, 23, 24, 17, 25, 26, 27, 28, 17, 29, 17, 30]), (14, [31, 32, 32, 32, 32, 0, 0, 33, 34, 31, 35, 32, 31, 36, 0, 37, 38, 31, 39, 31, 40]), (6, [41, 42, 42, 42, 42, 42, 0, 0, 0, 41, 43, 42, 41, 44, 45, 42, 46, 41, 47, 41, 48]), (18, [49, 50, 50, 50, 50, 50, 50, 50, 50, 0, 0, 50, 51, 52, 53, 50, 54, 55, 0, 56, 57]), (4, [58, 59, 59, 60, 0, 0, 61, 62, 63, 58, 64, 59, 58, 65, 0, 66, 67, 58, 68, 58, 69]), (8, [70, 71, 71, 71, 71, 71, 71, 72, 0, 0, 73, 71, 74, 75, 76, 71, 77, 78, 0, 79, 80]), (10, [0, 81, 81, 81, 81, 81, 81, 81, 81, 82, 0, 81, 8, 83, 84, 81, 85, 82, 81, 86, 0]), (18, [87, 50, 50, 50, 50, 50, 50, 50, 50, 0, 0, 50, 51, 52, 53, 50, 54, 88, 0, 89, 90])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1347070, 659969), (1330518, 758441), (1330526, 758433), (1346942, 660097), (6144, 2091006), (1330518, 766633), (1379710, 692865), (1346942, 725633), (1355258, 659973), (2054, 2086897), (1338714, 758437), (1314118, 774833), (1355130, 660101), (1314054, 774897), (1051654, 1037297), (2052, 2095099), (10246, 2086897), (1330502, 758449), (1346886, 742065), (1379654, 709297), (1313798, 775153), (1050630, 1038321), (1355242, 676373), (18462, 1972161), (1355114, 676501), (1330462, 660161), (1068062, 922561), (26654, 1972161), (1387882, 709269), (1355114, 742037), (1330206, 660417), (1067038, 923585)]
private def lf_1 : List (Nat × Nat) := [(1355178, 676437), (34942, 1971969), (1084542, 922369), (43134, 1971969), (51326, 1971969), (100478, 1971969), (1346686, 660225), (1083518, 923393), (285013, 1222314), (297470, 1709569), (285012, 1222314), (305662, 1709569), (313854, 1709569), (363006, 1709569), (1055745, 393472), (809301, 1222314), (1346046, 660993), (1355242, 659989), (2070, 2086881), (2078, 2086881), (1314142, 774817), (1355114, 660117), (1314078, 774881), (1051678, 1037281), (10270, 2086881), (1346910, 742049), (1379678, 709281), (1313822, 775137), (1050654, 1038305), (18773, 1812138), (35198, 1971713), (35326, 1971713)]
private def lf_2 : List (Nat × Nat) := [(1084926, 922113), (22868, 1812138), (43518, 1971713), (51710, 1971713), (100862, 1971713), (1842689, 131328), (547157, 1222314), (1083902, 923137), (298494, 1708545), (1054721, 132864), (306686, 1708545), (314878, 1708545), (364030, 1708545), (1054721, 657152), (280917, 177834), (1054721, 393472), (805205, 177834), (1329493, 177834)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30569

theorem PEqualNP.Outside.L_lib_30569 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [15, 16], [7, 8], [8, 17], [9, 18], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7, 16], [6, 7], [8, 9], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30569.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

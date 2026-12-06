import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30597

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [13, 14], [4, 15], [16, 17], [18, 19], [20, 21], [0, 8], [0, 22], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7, 19], [6, 7], [7, 8, 21], [7, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 13 ∧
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
  a.testBit 7 && b.testBit 13 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [0, 9, 1, 10, 2, 11, 3, 0, 0, 12, 13, 14, 15, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24]), (10, [25, 0, 0, 26, 27, 28, 27, 25, 27, 29, 0, 30, 31, 27, 32, 33, 34, 35, 36, 37, 38, 39, 27]), (14, [40, 41, 42, 0, 0, 43, 44, 40, 45, 40, 46, 47, 48, 49, 0, 50, 51, 52, 53, 54, 55, 56, 57]), (17, [58, 59, 60, 61, 62, 0, 0, 58, 63, 58, 64, 65, 66, 62, 67, 61, 62, 0, 68, 69, 70, 71, 72]), (14, [40, 5, 42, 0, 0, 43, 6, 40, 7, 40, 46, 47, 48, 49, 0, 50, 51, 52, 53, 54, 55, 56, 8]), (22, [0, 0, 73, 74, 74, 74, 74, 75, 74, 76, 77, 78, 79, 74, 80, 74, 74, 74, 74, 74, 74, 74, 0]), (17, [58, 81, 60, 82, 62, 0, 0, 58, 83, 58, 64, 84, 85, 62, 67, 82, 62, 0, 68, 69, 70, 71, 86]), (21, [87, 88, 89, 90, 90, 90, 90, 0, 0, 91, 92, 93, 94, 90, 95, 90, 90, 90, 90, 90, 90, 0, 96]), (8, [0, 97, 98, 99, 99, 99, 99, 100, 0, 101, 102, 103, 104, 99, 105, 99, 99, 99, 99, 99, 99, 99, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(297130, 7563093), (295080, 7569239), (262304, 7602015), (297642, 7562581), (298154, 7562069), (297128, 7567191), (299176, 7565143), (311464, 7552855), (295072, 7569247), (327840, 7536479), (393376, 7470943), (262272, 8126335), (524416, 7864191), (1048704, 7339903), (2097280, 6291327), (4491434, 3368789), (1153, 8386942), (296617, 7567702), (311468, 7546705), (263841, 7600478), (1665, 8386942), (298665, 7565654), (300713, 7563606), (313001, 7551318), (296609, 7567710), (329377, 7534942), (394913, 7469406), (263809, 8124798), (525953, 7862654), (1050241, 7338366), (2098817, 6289790), (17029, 8370554)]
private def lf_1 : List (Nat × Nat) := [(327856, 30726), (330427, 24580), (279205, 7584090), (327856, 7372615), (327856, 4226823), (330427, 25604), (332475, 26628), (330427, 28676), (330427, 24576), (311973, 7551322), (344741, 7518554), (410277, 7453018), (279173, 8108410), (541317, 7846266), (1065605, 7321978), (2114181, 6273402), (327856, 4226567), (148117, 8173930), (1048768, 260126), (297643, 221204), (1048768, 253976), (314031, 204816), (1048768, 4456223), (297643, 222228), (299691, 223252), (297643, 225300), (297643, 221200), (475797, 7911786), (737941, 7649642), (1262229, 7125354), (2310805, 6076778), (1048768, 4455967)]
private def lf_2 : List (Nat × Nat) := [(297643, 7561556), (19079, 8364408), (4194688, 30726), (298155, 7562068), (297643, 7562580), (21127, 8366456), (19079, 8368504), (297643, 7561552), (1065669, 243738), (1067719, 237592), (1065669, 4438298), (1069767, 239640), (1067719, 241688), (1065669, 4438042), (4491690, 3368533), (17285, 4175994), (297643, 3366996), (19335, 4169848), (298155, 3367508), (297643, 3368020), (21383, 4171896), (19335, 4173944), (297643, 3366992), (17285, 8370298), (4211333, 4176250), (297643, 3367252), (4213383, 4170104), (384, 4226567), (298155, 3367764), (297643, 3368276), (4215431, 4172152), (4213383, 4174200)]
private def lf_3 : List (Nat × Nat) := [(297643, 3367248)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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

end PEqualNP.Outside.L_lib_30597

theorem PEqualNP.Outside.L_lib_30597 : let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 15], [16, 17], [18, 19], [20, 21], [0, 8], [0, 22], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [5, 6, 17], [5, 6], [6, 7, 19], [6, 7], [7, 8, 21], [7, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30597.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

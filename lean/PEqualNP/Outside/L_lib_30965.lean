import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30965

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [11, 12], [3, 13], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 10], [18, 19], [20, 21], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 10, 19], [0, 10], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 23 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 23 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 23 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 7, 0, 0, 8, 2, 9, 3, 10, 4, 11, 7, 0, 12, 5, 13, 6, 14, 15, 16, 17, 18, 19, 7]), (19, [0, 20, 21, 22, 23, 24, 25, 26, 27, 27, 0, 28, 20, 29, 30, 31, 32, 33, 34, 0, 35, 36, 37, 20]), (14, [38, 39, 38, 39, 0, 0, 40, 41, 42, 43, 44, 39, 39, 38, 0, 45, 46, 47, 48, 49, 50, 51, 52, 39]), (16, [53, 54, 53, 54, 53, 54, 0, 0, 55, 56, 57, 54, 54, 53, 54, 53, 0, 58, 59, 60, 61, 62, 63, 54]), (7, [64, 65, 64, 65, 64, 65, 64, 0, 0, 0, 66, 65, 65, 64, 65, 64, 65, 64, 67, 68, 69, 70, 71, 65]), (3, [72, 73, 72, 0, 0, 74, 75, 76, 77, 78, 79, 73, 73, 72, 0, 80, 81, 82, 83, 84, 85, 86, 87, 73]), (5, [88, 89, 88, 89, 88, 0, 0, 90, 91, 92, 93, 89, 89, 88, 89, 88, 0, 94, 95, 96, 97, 98, 99, 89])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(263165, 8394754), (1219922, 9265837), (1187138, 9298621), (1053954, 9429757), (263165, 15735810), (1228114, 9257645), (1219906, 9265853), (1187074, 9298685), (525309, 15997954), (263165, 16260098), (263165, 15734786), (263165, 14686210), (263165, 12589058), (1221973, 9263786), (787452, 8394755), (787448, 8394755), (787440, 8394755), (787424, 8394755), (787392, 8394755), (787328, 8394755), (525056, 8394755), (789500, 8392707), (795640, 8394755), (803824, 8394755), (820192, 8394755), (852864, 8394755), (918272, 8394755), (787200, 8394755), (2270549, 14506666), (1221973, 15555242), (1221973, 13458090), (1318882, 8413197)]
private def lf_1 : List (Nat × Nat) := [(271349, 8411146), (1199434, 9282229), (1187170, 9200269), (1068298, 9413365), (1056226, 9200141), (271349, 15752202), (1232202, 9249461), (1187170, 9265805), (1199370, 9282293), (533493, 16014346), (271349, 16276490), (271349, 15751178), (271349, 14702602), (271349, 12605450), (1318786, 8511549), (304085, 8476714), (1133866, 9347797), (1056130, 9298493), (304085, 15817770), (1264938, 9216725), (566229, 16079914), (304085, 16342058), (304085, 15816746), (304085, 14768170), (304085, 12671018), (1316610, 8642813), (435029, 8476842), (435029, 15817898), (697173, 16080042), (435029, 16342186), (435029, 15816874), (435029, 14768298)]
private def lf_2 : List (Nat × Nat) := [(435029, 12671146), (1335282, 8396813), (271349, 8394762), (1236306, 9249453), (1183050, 9282229), (1203570, 9183885), (1051914, 9413365), (1072626, 9183757), (271349, 15735818), (1215818, 9249461), (1203570, 9249421), (1182986, 9282293), (533493, 15997962), (271349, 16260106), (271349, 15734794), (271349, 14686218), (271349, 12589066), (1384322, 8446013), (304085, 8411178), (1252674, 9233085), (1068330, 9347797), (1121666, 9232957), (304085, 15752234), (1199402, 9216725), (566229, 16014378), (304085, 16276522), (304085, 15751210), (304085, 14702634), (304085, 12605482)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30965

theorem PEqualNP.Outside.L_lib_30965 : let N : List (List ℕ) := [[1, 2], [11, 12], [3, 13], [4, 14], [5, 15], [6, 16], [7, 17], [8, 9], [9, 10], [18, 19], [20, 21], [2, 3, 12], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [0, 10, 19], [0, 10], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30965.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

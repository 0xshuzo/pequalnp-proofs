import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30499

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [15, 16], [7, 8], [8, 17], [0, 18], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 16], [6, 7], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 16 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [0, 8, 1, 9, 2, 10, 3, 11, 0, 12, 13, 14, 6, 15, 7, 16, 11, 0, 17]), (10, [18, 0, 0, 19, 20, 21, 22, 23, 18, 24, 0, 25, 26, 27, 28, 29, 23, 23, 30]), (12, [31, 31, 31, 0, 0, 32, 33, 34, 31, 31, 35, 36, 0, 37, 38, 39, 34, 34, 40]), (14, [41, 41, 41, 41, 41, 0, 0, 42, 41, 41, 43, 44, 45, 46, 0, 4, 42, 42, 47]), (6, [48, 49, 50, 51, 52, 53, 0, 0, 0, 54, 55, 56, 57, 58, 59, 5, 60, 61, 62]), (5, [63, 63, 63, 63, 63, 0, 64, 65, 63, 63, 66, 67, 68, 69, 70, 0, 0, 71, 72]), (2, [73, 74, 0, 0, 75, 76, 77, 78, 73, 73, 79, 80, 0, 81, 82, 83, 78, 78, 84]), (4, [85, 85, 85, 85, 0, 0, 86, 87, 85, 85, 88, 89, 90, 91, 0, 92, 87, 87, 93])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(21333, 239786), (21335, 237736), (17247, 229536), (33663, 196736), (21845, 240298), (21333, 240810), (21335, 239784), (17247, 237728), (17247, 229504), (21333, 501930), (1281, 258300), (282966, 239273), (18257, 241836), (278878, 231073), (1857, 258236), (295294, 198273), (1793, 258300), (282966, 241321), (22353, 237740), (278878, 239265), (18241, 241852), (34625, 225468), (263937, 258300), (4871, 246000), (280922, 235173), (4935, 245936), (297338, 202373), (5895, 246000), (6919, 246000), (280922, 243365), (21319, 229552), (37703, 213168)]
private def lf_1 : List (Nat × Nat) := [(267015, 246000), (17183, 196800), (305514, 217749), (18207, 196800), (19231, 196800), (21279, 196800), (25375, 196800), (279327, 196800), (436650, 86613), (54165, 75882), (43947, 86100), (54167, 73832), (41903, 82000), (50079, 65632), (44459, 86612), (43947, 87124), (54167, 75880), (41903, 86096), (50079, 73824), (33727, 81984), (33727, 65600), (33727, 196672), (54165, 338026), (831, 229568), (272746, 250517), (959, 98368), (1855, 229568), (2879, 229568), (4927, 229568), (9023, 229568), (17215, 229568), (131903, 98368)]
private def lf_2 : List (Nat × Nat) := [(262975, 229568), (773, 258296), (775, 258296), (17239, 241832), (280922, 231077), (839, 258232), (297338, 198277), (1799, 258296), (2823, 258296), (280922, 239269), (17223, 241848), (33607, 225464), (262919, 258296), (799, 245984), (863, 245920), (305514, 202389), (1823, 245984), (2847, 245984), (4895, 245984), (8991, 245984), (33631, 213152), (262943, 245984)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 8 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 8
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30499

theorem PEqualNP.Outside.L_lib_30499 : let N : List (List ℕ) := [[9, 10], [2, 11], [3, 12], [4, 13], [5, 14], [15, 16], [7, 8], [8, 17], [0, 18], [1, 2, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 16], [6, 7], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 19 →
  (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30499.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

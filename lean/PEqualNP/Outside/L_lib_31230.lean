import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31230

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 3], [0, 2, 4], [0, 1, 12], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 22 ∧ q 0 = 23 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 32).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 32) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 32) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 32 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 32 ∧ st.testBit v = true}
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
  a.testBit 22 && b.testBit 23 && closed g a && closed g b &&
    (List.range 32).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 22 < 32) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 23 < 32) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [4, 0, 0, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 4, 1, 23, 24, 25, 26, 27, 28, 29, 30]), (11, [0, 31, 0, 32, 31, 31, 31, 31, 31, 31, 31, 0, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 2, 31, 31, 31, 31, 31, 31, 31, 31, 31]), (22, [0, 43, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 0, 0, 3, 63, 64, 65, 66, 67, 68, 69]), (31, [0, 0, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 91, 91, 91, 91, 91, 91, 91, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4194313, 4290772982), (4194361, 4290768902), (4194345, 4290768918), (4194505, 4290768918), (4194441, 4290769014), (4195081, 4290769014), (4194825, 4290769398), (4197385, 4290769398), (4196361, 4290770934), (4198409, 4286582774), (4218889, 4286582774), (4210697, 4286595062), (4292617, 4286595062), (4259849, 4286644214), (4587529, 4286644214), (4456457, 4286840822), (5767177, 4286840822), (5242889, 4287627254), (6291465, 4287627254), (20971529, 12582902), (104857609, 12582902), (71303177, 62914550), (406847497, 62914550), (272629769, 264241142), (1614807049, 264241142), (1077936137, 1069547510), (2151677961, 1069547510), (4194309, 4286582770), (4194309, 4286582778), (4194309, 4290772978), (4194309, 4290768882), (4194309, 4290760690)]
private def lf_1 : List (Nat × Nat) := [(4194309, 4290744306), (4194309, 4290711538), (4194309, 4290646002), (4194309, 4290514930), (4194309, 4290252786), (4194309, 4289728498), (4194309, 4288679922), (4194310, 4286578697), (4198394, 4288671749), (4194326, 4286578697), (4194406, 4286578697), (4194374, 4286578697), (4194694, 4286578697), (4194566, 4286578697), (4197888, 4290769407), (4197376, 4290769919), (4196352, 4290770943), (4206598, 4286578697), (4202502, 4286578697), (4243462, 4286578697), (4227078, 4286578697), (4390918, 4286578697), (4325382, 4286578697), (4980742, 4286578697), (4718598, 4286578697), (7340032, 4287627263), (6291456, 4288675839), (37748742, 25165833), (205520902, 25165833), (138412038, 125829129), (809500678, 125829129), (541065222, 528482313)]
private def lf_2 : List (Nat × Nat) := [(3225419782, 528482313), (2151677958, 2139095049), (4286574596, 8392699), (4194307, 4286578696), (4286574612, 8388619), (4286574692, 8388619), (4286574660, 8388667), (4286574980, 8388667), (4286574852, 8388859), (4282387968, 12579327), (4282387456, 12579839), (4282386432, 12580863), (4286574592, 8392703), (4286570496, 8396799), (4286562304, 8404991), (4286545920, 8421375), (4286513152, 8454143), (4286447616, 8519679), (4286316544, 8650751), (4286054400, 8912895), (4285530112, 9437183), (4284481536, 10485759), (4282384384, 12582911), (4194307, 4286578688)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 4 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (32, [])
      decide (v < 32 ∧ (g v).length < 3) && (List.range 32).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 4
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 32) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 32, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 32, w ≠ v → w ∉ g v →
      (∀ u < 32, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 32, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (32, []) = entry at hc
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
    (deg : ∀ v < 32, (∀ w ∈ m v, w < 32 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 32, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31230

theorem PEqualNP.Outside.L_lib_31230 : let N : List (List ℕ) := [[1, 2, 3], [0, 2, 4], [0, 1, 12], [1, 2], [2, 5], [0, 6], [2, 7], [0, 8], [2, 9], [0, 10], [2, 11], [0, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]
∀ M : List (List ℕ), M.length = 32 →
  (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 22 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31230.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

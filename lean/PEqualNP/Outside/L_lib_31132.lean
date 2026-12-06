import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31132

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 17], [18, 19], [20, 21], [6, 22], [7, 8], [23, 24], [0, 25], [1, 2, 10], [1, 2], [2, 3, 12, 13], [2, 3, 13, 14], [2, 3, 14, 15], [2, 3, 15, 16], [2, 3, 16], [2, 3], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21], [5, 6], [6, 7], [0, 8, 24], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 15 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 26).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 26) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 26) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 26 ∧ st.testBit v = true}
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
  a.testBit 15 && b.testBit 16 && closed g a && closed g b &&
    (List.range 26).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 15 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [5, 1, 6, 0, 0, 7, 2, 8, 3, 9, 10, 11, 12, 13, 14, 6, 15, 0, 16, 17, 18, 19, 20, 21, 22, 4]), (25, [0, 0, 23, 24, 24, 24, 24, 24, 24, 25, 26, 27, 28, 29, 30, 23, 24, 23, 24, 24, 24, 24, 24, 24, 24, 0]), (21, [31, 32, 33, 34, 33, 0, 0, 35, 36, 37, 38, 39, 40, 41, 42, 33, 34, 33, 43, 44, 45, 0, 46, 47, 48, 49]), (6, [50, 51, 52, 53, 52, 53, 0, 0, 0, 54, 55, 56, 57, 58, 59, 52, 53, 52, 60, 61, 52, 62, 53, 63, 64, 65]), (8, [0, 66, 67, 68, 67, 68, 67, 68, 0, 69, 70, 71, 72, 73, 74, 67, 68, 67, 75, 76, 67, 77, 68, 78, 79, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(164357, 66943482), (163844, 66945019), (12747429, 37583194), (8553093, 41777530), (164356, 66944507), (164868, 66943995), (165892, 66942971), (167940, 66940923), (172036, 66936827), (180228, 66928635), (9734907, 196612), (13009573, 37321050), (13271717, 37058906), (13796005, 36534618), (14844581, 35486042), (12747397, 37583226), (8552965, 58554874), (16941573, 50166266), (34767188, 30244523), (165894, 66912760), (34767700, 30244011), (34768212, 30243499), (167942, 66939384), (165894, 66941432), (165894, 66937336), (165894, 66929144), (3310101, 63797738), (8553157, 4028442), (2261012, 63799275), (8553157, 3997720), (11698837, 38631786), (8553157, 37583130)]
private def lf_1 : List (Nat × Nat) := [(3310100, 63798763), (3310612, 63798251), (3311636, 63797227), (3313684, 63795179), (3317780, 63791083), (3325972, 63782891), (3571732, 63537131), (3833876, 63274987), (3309588, 63799275), (15893141, 34437482), (11698709, 55409130), (20087317, 47020522), (8553157, 37582874), (1213013, 63797674), (164613, 8222842), (1212500, 63799211), (164613, 8192120), (1213012, 63798699), (1213524, 63798187), (1214548, 63797163), (1216596, 63795115), (1220692, 63791019), (1228884, 63782827), (1474644, 63537067), (1736788, 63274923), (3309652, 63799211), (9601621, 55409066), (17990229, 47020458), (164613, 41777274), (33718789, 33389050), (1212756, 30244523), (33718789, 33358328)]
private def lf_2 : List (Nat × Nat) := [(1213268, 30244011), (1213780, 30243499), (1214804, 30242475), (1216852, 30240427), (1220948, 30236331), (1229140, 30228139), (1474900, 29982379), (1737044, 29720235), (3309908, 30244523), (9601364, 21855915), (17989972, 13467307)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (26, [])
      decide (v < 26 ∧ (g v).length < 3) && (List.range 26).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 26) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 26, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 26, w ≠ v → w ∉ g v →
      (∀ u < 26, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 26, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (26, []) = entry at hc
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
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31132

theorem PEqualNP.Outside.L_lib_31132 : let N : List (List ℕ) := [[9, 10], [11, 12], [3, 17], [18, 19], [20, 21], [6, 22], [7, 8], [23, 24], [0, 25], [1, 2, 10], [1, 2], [2, 3, 12, 13], [2, 3, 13, 14], [2, 3, 14, 15], [2, 3, 15, 16], [2, 3, 16], [2, 3], [3, 4], [4, 5, 19], [4, 5], [5, 6, 21], [5, 6], [6, 7], [0, 8, 24], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31132.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)

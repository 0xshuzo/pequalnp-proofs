import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30715_aux

private def target : List (List ℕ) :=
  [[0, 2, 4, 6], [1, 3, 4, 6], [1, 2, 5, 6], [1, 2, 4, 7], [1, 2, 8, 10], [0, 3, 8, 10],
   [0, 2, 9, 10], [0, 2, 8, 11], [5, 6, 8, 10], [4, 7, 8, 10], [4, 6, 9, 10], [4, 6, 8, 11]]

private def value (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

private def good (A : ℕ → Bool) (L : List ℕ) : Prop :=
  ∃ p < L.length, ∃ q < L.length, value A (L.getD p 0) ≠ value A (L.getD q 0)

private def check (A : ℕ → Bool) (L : List ℕ) : Bool :=
  (value A (L.getD 0 0) != value A (L.getD 1 0)) ||
  (value A (L.getD 0 0) != value A (L.getD 2 0)) ||
  (value A (L.getD 0 0) != value A (L.getD 3 0))

private theorem good_of_check {A : ℕ → Bool} {L : List ℕ}
    (hL : L.length = 4) (h : check A L = true) : good A L := by
  simp only [check, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with (h | h) | h
  · exact ⟨0, by simp [hL], 1, by simp [hL], h⟩
  · exact ⟨0, by simp [hL], 2, by simp [hL], h⟩
  · exact ⟨0, by simp [hL], 3, by simp [hL], h⟩

private def code (C : List (List ℕ)) (i p : ℕ) : ℕ := (C.getD i []).getD p 0

private def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem img_var (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

private theorem par (r s : ℕ) :
    ((r % 2 + s % 2) % 2 == 1) = ((r % 2 == 1) != (s % 2 == 1)) := by
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hs : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hr with h | h <;> rcases hs with g | g <;> rw [h, g] <;> rfl

private theorem img_par (f : ℕ → ℕ) (l : ℕ) :
    (img f l % 2 == 1) = ((f (l / 2) % 2 == 1) != (l % 2 == 1)) := by
  have h : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold img; omega
  rw [h, par]

private theorem mapped (f : ℕ → ℕ) {L R : List ℕ} (h : L.map (img f) = R)
    (p : ℕ) (hp : p < L.length) : img f (L.getD p 0) = R.getD p 0 := by
  have hmp : p < (L.map (img f)).length := by simpa using hp
  subst R
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hmp, List.getElem_map]

private theorem lift_good {L R : List ℕ} {f : ℕ → ℕ} {a b : ℕ → Bool}
    (h : L.map (img f) = R)
    (agree : ∀ p < L.length, a (L.getD p 0 / 2) = b (R.getD p 0 / 2))
    (ok : good b R) : good (fun v => a v != (f v % 2 == 1)) L := by
  have hl : L.length = R.length := by rw [← h, List.length_map]
  have hv (p : ℕ) (hp : p < L.length) :
      value (fun v => a v != (f v % 2 == 1)) (L.getD p 0) = value b (R.getD p 0) := by
    simp only [value, agree p hp]
    rw [← mapped f h p hp, img_var, img_par]
    have assoc : ∀ x y z : Bool, ((x != y) != z) = (x != (y != z)) := by decide
    exact assoc _ _ _
  obtain ⟨p, hp, q, hq, hn⟩ := ok
  have hp' : p < L.length := hl ▸ hp
  have hq' : q < L.length := hl ▸ hq
  exact ⟨p, hp', q, hq', by simpa only [hv p hp', hv q hq'] using hn⟩

private abbrev Pos := Fin 12 × Fin 4

private def tv (p : Pos) : ℕ := code target p.1.val p.2.val / 2

private def load (i : ℕ) : Pos := (⟨i / 4 % 12, Nat.mod_lt _ (by decide)⟩,
  ⟨i % 4, Nat.mod_lt _ (by decide)⟩)

private def packet (p : Pos) : ℕ :=
  ([0, 1, 2, 3, 4816, 5825, 5408, 4977, 8, 9, 10, 11, 3720, 4009, 4024, 3737,
    6000, 4609, 18, 19, 4608, 5905, 4362, 1675, 4040, 3561, 26, 27, 3512, 3897, 3922, 2675,
    5714, 4611, 4154, 2331, 4610, 5331, 3770, 1947, 4042, 3563, 4482, 1795, 3226, 3323, 3330, 2947]
    : List ℕ).getD (4 * p.1.val + p.2.val) 0

private def parent (p : Pos) : Pos := load (packet p % 48)
private def side (p : Pos) : Bool := packet p / 48 % 2 == 1
private def trial (p : Pos) (b : Bool) (v : ℕ) : Bool :=
  if v = tv p then b else (packet p / 96).testBit v

private def half (d v : ℕ) : Bool :=
  if v < 2 then d == 0 || d == 1 || d == 4 || d == 5
  else if v < 4 then d == 0 || d == 1 || d == 8 || d == 9
  else d == 6 || d == 7 || d == 8 || d == 9

private def label (d v : ℕ) : ℕ := (v + if half d v then 0 else 6) % 12

private def tag (p : Pos) : Fin 12 := ⟨label p.1.val (tv p), Nat.mod_lt _ (by decide)⟩

private def root (t : Fin 12) : Pos :=
  load (([0, 1, 2, 3, 26, 27, 8, 9, 10, 11, 18, 19] : List ℕ).getD t.val 0)

private def slot (d : Fin 12) (v : ℕ) : Fin 4 :=
  ⟨((target.getD d.val []).findIdx fun l => l / 2 == v) % 4, Nat.mod_lt _ (by decide)⟩

private def deletion (d : Fin 12) (v : ℕ) : Bool :=
  (([0, 3, 21, 22, 1, 2, 20, 23, 4, 8, 17, 29] : List ℕ).getD d.val 0).testBit v

private theorem width : ∀ d : Fin 12, (target.getD d.val []).length = 4 := by decide

private theorem locate : ∀ p : Pos, slot p.1 (tv p) = p.2 := by decide +kernel

private theorem root_check : ∀ p : Pos, parent (parent p) = root (tag p) := by decide +kernel

private theorem same_var : ∀ p : Pos, tv (parent p) = tv p := by decide +kernel

set_option maxRecDepth 10000 in
private theorem delete_check : ∀ d e : Fin 12, e ≠ d →
    check (deletion d) (target.getD e.val []) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem link_check : ∀ (p : Pos) (d : Fin 12) (b : Bool), p ≠ parent p →
    (d = p.1 → b = side p) → (d = (parent p).1 → b = !(side p)) →
    check (trial p b) (target.getD d.val []) = true := by decide +kernel

private theorem whole_check : ∀ d : Fin 12,
    check (fun v => (84 : ℕ).testBit (label d.val v)) (target.getD d.val []) = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem no_small (C : List (List ℕ)) (f : ℕ → ℕ)
    (bound : ∀ i < C.length, ∀ p < (C.getD i []).length, code C i p / 2 < C.length)
    (used : ∀ v < C.length, ∃ i < C.length, ∃ p < (C.getD i []).length, code C i p / 2 = v)
    (map_all : ∀ i < C.length, ∃ j < target.length, (C.getD i []).map (img f) = target.getD j [])
    (small : C.length ≤ 12) (bad : ¬ ∃ A : ℕ → Bool, ∀ i < C.length, good A (C.getD i [])) :
    False := by
  classical
  let d (i : Fin C.length) : Fin 12 := ⟨(map_all i.val i.isLt).choose, (map_all i.val i.isLt).choose_spec.1⟩
  have maps (i : Fin C.length) : (C.getD i.val []).map (img f) = target.getD (d i).val [] :=
    (map_all i.val i.isLt).choose_spec.2
  have surj : Function.Surjective d := by
    intro e
    by_contra h
    apply bad
    refine ⟨fun v => deletion e (f v / 2) != (f v % 2 == 1), ?_⟩
    intro i hi
    let j : Fin C.length := ⟨i, hi⟩
    have he : d j ≠ e := fun eq => h ⟨j, eq⟩
    apply lift_good (maps j) _ (good_of_check (width (d j)) (delete_check e (d j) he))
    intro p hp
    rw [← mapped f (maps j) p hp, img_var]
  have eqN : C.length = 12 := Nat.le_antisymm small (by simpa using Fintype.card_le_of_surjective d surj)
  have inj : Function.Injective d :=
    ((Fintype.bijective_iff_surjective_and_card d).2 ⟨surj, by simpa using eqN⟩).1
  let back (e : Fin 12) : Fin C.length := (surj e).choose
  have back_spec (e : Fin 12) : d (back e) = e := (surj e).choose_spec
  have back_d (j : Fin C.length) : back (d j) = j := inj (back_spec (d j))
  have len (i : Fin C.length) : (C.getD i.val []).length = 4 := by
    rw [← width (d i), ← maps i, List.length_map]
  let src (p : Pos) : Fin C.length := ⟨code C (back p.1).val p.2.val / 2,
    bound _ (back p.1).isLt _ (by rw [len (back p.1)]; exact p.2.isLt)⟩
  have src_pos (j : Fin C.length) (k : Fin 4) : (src (d j, k)).val = code C j.val k.val / 2 := by
    change code C (back (d j)).val k.val / 2 = _
    rw [back_d]
  have var_at (j : Fin C.length) (k : Fin 4) :
      f (code C j.val k.val / 2) / 2 = tv (d j, k) := by
    have h := mapped f (maps j) k.val (by rw [len j]; exact k.isLt)
    change img f (code C j.val k.val) = code target (d j).val k.val at h
    rw [tv, ← h, img_var]
  have parent_eq (p : Pos) : src p = src (parent p) := by
    by_contra hd
    have hn : p ≠ parent p := fun h => hd (congrArg src h)
    apply bad
    let b (v : ℕ) : Bool := if v = (src p).val then side p else !(side p)
    let a (v : ℕ) : Bool := if f v / 2 = tv p then b v else (packet p / 96).testBit (f v / 2)
    refine ⟨fun v => a v != (f v % 2 == 1), ?_⟩
    intro i hi
    let j : Fin C.length := ⟨i, hi⟩
    let e := d j
    let w := b (src (e, slot e (tv p))).val
    have left (h : e = p.1) : w = side p := by
      have hs : (e, slot e (tv p)) = p := by
        rw [h, locate p]
      simp [w, hs, b]
    have right (h : e = (parent p).1) : w = !(side p) := by
      have hs : (e, slot e (tv p)) = parent p := by
        rw [h, ← same_var p, locate (parent p)]
      have diff : (src (parent p)).val ≠ (src p).val := fun eq => hd ((Fin.ext eq).symm)
      simp [w, hs, b, diff]
    apply lift_good (maps j) _ (good_of_check (width e) (link_check p e w hn left right))
    intro t ht
    let k : Fin 4 := ⟨t, by rw [len j] at ht; exact ht⟩
    change a (code C j.val k.val / 2) = trial p w (tv (e, k))
    have hx := var_at j k
    change f (code C j.val k.val / 2) / 2 = tv (e, k) at hx
    by_cases he : tv (e, k) = tv p
    · have hs : slot e (tv p) = k := by rw [← he]; exact locate (e, k)
      simp only [a, trial, hx, ite_eq_left he, w, hs]
      exact congrArg b (src_pos j k).symm
    · simp only [a, trial, hx, ite_eq_right he]
  let pick (t : Fin 12) : Fin C.length := src (root t)
  have picked (p : Pos) : src p = pick (tag p) := by
    change src p = src (root (tag p))
    rw [← root_check p]
    exact (parent_eq p).trans (parent_eq (parent p))
  have all_pick : Function.Surjective pick := by
    intro v
    obtain ⟨i, hi, p, hp, hv⟩ := used v.val v.isLt
    let j : Fin C.length := ⟨i, hi⟩
    let k : Fin 4 := ⟨p, by rw [len j] at hp; exact hp⟩
    refine ⟨tag (d j, k), (picked (d j, k)).symm.trans ?_⟩
    exact Fin.ext ((src_pos j k).trans hv)
  have pick_inj : Function.Injective pick :=
    ((Fintype.bijective_iff_surjective_and_card pick).2 ⟨all_pick, by simpa using eqN.symm⟩).1
  let select (v : Fin C.length) : Fin 12 := (all_pick v).choose
  have select_spec (v : Fin C.length) : pick (select v) = v := (all_pick v).choose_spec
  let a (v : ℕ) := if h : v < C.length then (84 : ℕ).testBit (select ⟨v, h⟩).val else false
  apply bad
  refine ⟨fun v => a v != (f v % 2 == 1), ?_⟩
  intro i hi
  let j : Fin C.length := ⟨i, hi⟩
  apply lift_good (maps j) _ (good_of_check (width (d j)) (whole_check (d j)))
  intro p hp
  let k : Fin 4 := ⟨p, by rw [len j] at hp; exact hp⟩
  let q : Pos := (d j, k)
  have exact_tag : select (src q) = tag q :=
    pick_inj ((select_spec (src q)).trans (picked q))
  change a (code C j.val k.val / 2) = (84 : ℕ).testBit (tag q).val
  rw [← src_pos j k]
  change a (src q).val = (84 : ℕ).testBit (tag q).val
  simpa only [a, dite_eq_left (src q).isLt] using congrArg (fun t : Fin 12 => (84 : ℕ).testBit t.val) exact_tag

end PEqualNP.Outside.L_lib_30715_aux

theorem PEqualNP.Outside.L_lib_30715 :
    ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4, 6], [1, 3, 4, 6], [1, 2, 5, 6], [1, 2, 4, 7], [1, 2, 8, 10], [0, 3, 8, 10], [0, 2, 9, 10], [0, 2, 8, 11], [5, 6, 8, 10], [4, 7, 8, 10], [4, 6, 9, 10], [4, 6, 8, 11]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 12) := by
  intro h
  obtain ⟨C, f, ⟨⟨hbound, hused⟩, hbad, _, hmap⟩, hsmall⟩ :=
    h PEqualNP.Outside.L_lib_30715_aux.target rfl
  exact PEqualNP.Outside.L_lib_30715_aux.no_small C f hbound hused hmap hsmall hbad

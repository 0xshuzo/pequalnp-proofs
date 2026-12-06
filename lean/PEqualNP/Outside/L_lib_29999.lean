import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29999

abbrev Arc := ℕ × ℕ
abbrev Node := ℕ × ℕ

def base : List (List ℕ) := [[1, 3], [2, 9], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 2], [0, 14], [0, 1]]

abbrev InGraph (M : List (List ℕ)) (e : Arc) : Prop := e.2 ∈ M.getD e.1 []
abbrev Available (M : List (List ℕ)) (es : List Arc) : Prop := ∀ e ∈ es, InGraph M e

abbrev TwoWalks (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

abbrev ClosedBy (es : List Arc) (vs : List ℕ) : Prop :=
  ∀ x ∈ vs, x < 15 ∧ ((∃ y ∈ base.getD x [], y ∈ vs) ∨ ∃ e ∈ es, e.1 = x ∧ e.2 ∈ vs)

abbrev Valid (es : List Arc) (P Q : List ℕ) : Prop :=
  7 ∈ P ∧ 14 ∈ Q ∧ (∀ x ∈ P, x ∉ Q) ∧ ClosedBy es P ∧ ClosedBy es Q

theorem walkWithin (M : List (List ℕ)) {s : ℕ} (vs : List ℕ) (start : s ∈ vs)
    (step : ∀ x ∈ vs, ∃ y ∈ vs, InGraph M (x, y)) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, InGraph M (p i, p (i + 1))) ∧ (∀ i, p i ∈ vs) := by
  classical
  let next (x : {c // c ∈ vs}) : {c // c ∈ vs} :=
    ⟨Classical.choose (step x.val x.property), (Classical.choose_spec (step x.val x.property)).1⟩
  let path : ℕ → {c // c ∈ vs} := Nat.rec ⟨s, start⟩ (fun _ x => next x)
  exact ⟨fun i => (path i).val, rfl,
    fun i => (Classical.choose_spec (step (path i).val (path i).property)).2,
    fun i => (path i).property⟩

theorem realize (M : List (List ℕ))
    (extendsBase : ∀ x, x < 15 → ∀ y ∈ base.getD x [], InGraph M (x, y))
    (es : List Arc) (P Q : List ℕ) (valid : Valid es P Q) (available : Available M es) :
    TwoWalks M := by
  obtain ⟨hs, ht, apart, left, right⟩ := valid
  have follow (vs : List ℕ) (h : ClosedBy es vs) (x : ℕ) (hx : x ∈ vs) :
      ∃ y ∈ vs, InGraph M (x, y) := by
    obtain ⟨bound, ⟨y, hyb, hy⟩ | ⟨e, he, rfl, hev⟩⟩ := h x hx
    · exact ⟨y, hy, extendsBase x bound y hyb⟩
    · exact ⟨e.2, hev, available e he⟩
  obtain ⟨p, hp, mp, stayP⟩ := walkWithin M _ hs (follow _ left)
  obtain ⟨q, hq, mq, stayQ⟩ := walkWithin M _ ht (follow _ right)
  exact ⟨p, q, hp, hq, fun i => ⟨mp i, mq i⟩,
    fun i j he => apart (p i) (stayP i) (he ▸ stayQ j)⟩

def validB (es : List Arc) (P Q : List ℕ) : Bool :=
  decide (7 ∈ P) && decide (14 ∈ Q) && decide (∀ x ∈ P, x ∉ Q) &&
    decide (ClosedBy es P) && decide (ClosedBy es Q)

theorem validB_sound (es : List Arc) (P Q : List ℕ) (h : validB es P Q = true) :
    Valid es P Q := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

def known (es : List Arc) (x : ℕ) : List ℕ :=
  base.getD x [] ++ (es.filter (fun e => decide (e.1 = x))).map Prod.snd

def choices (es : List Arc) (x : ℕ) : List Arc :=
  ((List.range 15).filter (fun y => decide (y ≠ x ∧ y ∉ known es x))).map (fun y => (x, y))

theorem hasChoice (M : List (List ℕ)) (x : ℕ) (_hx : x < 15)
    (targets : ∀ y ∈ M.getD x [], y < 15 ∧ y ≠ x)
    (degree : 3 ≤ (M.getD x []).toFinset.card) (es : List Arc)
    (small : (known es x).length ≤ 2) : ∃ e ∈ choices es x, InGraph M e := by
  have extra : ∃ y ∈ M.getD x [], y ∉ known es x := by
    by_contra! h
    have sub : (M.getD x []).toFinset ⊆ (known es x).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (h y (List.mem_toFinset.mp hy))
    have bound := Finset.card_le_card sub
    have bound2 := List.toFinset_card_le (known es x)
    omega
  obtain ⟨y, hy, fresh⟩ := extra
  obtain ⟨hyn, hyx⟩ := targets y hy
  exact ⟨(x, y), List.mem_map.mpr ⟨y, List.mem_filter.mpr
    ⟨List.mem_range.mpr hyn, decide_eq_true ⟨hyx, fresh⟩⟩, rfl⟩, hy⟩

set_option maxRecDepth 100000 in
def witChunks : List (List (List ℕ × List ℕ)) :=
  [[([7, 8, 0, 3, 4, 5, 6], [14, 1, 2, 13]),
    ([7, 1, 9, 10, 11, 12, 4], [14, 0, 3, 5, 6, 2]),
    ([7, 1, 9, 10, 11, 12], [14, 0, 3, 4, 2]),
    ([7, 1, 2, 13], [14, 0, 3, 4, 5, 6]),
    ([7, 8, 2, 0, 3, 5], [14, 1, 9, 10, 11, 12, 4, 6]),
    ([7, 8, 2, 3, 4], [14, 0, 1, 9, 10]),
    ([7, 1, 2, 13], [14, 0, 3, 4, 5]),
    ([7, 8, 2, 13, 10, 12], [14, 0, 1, 9, 11]),
    ([7, 1, 2, 13], [14, 0, 3, 4]),
    ([7, 8, 2, 13], [14, 0, 1, 9, 10]),
    ([7, 8, 2, 13, 10, 11], [14, 0, 1, 9]),
    ([7, 1, 9, 10], [14, 0, 3, 4, 2]),
    ([7, 8, 2, 13, 10], [14, 0, 1, 9, 11, 12]),
    ([7, 1, 9, 10, 11, 6], [14, 0, 3, 4, 2]),
    ([7, 8, 9, 10, 0, 3, 4, 5, 6], [14, 1, 2, 13]),
    ([7, 8, 11, 12, 0, 3, 4, 5, 6], [14, 1, 2, 13]),
    ([7, 8, 13, 0, 3, 4, 5, 6], [14, 1, 2]),
    ([7, 8, 2, 5, 6], [14, 0, 1, 9, 10]),
    ([7, 8, 13, 0, 3, 4, 5, 6], [14, 1, 2, 10, 11]),
    ([7, 1, 9, 10, 11, 12, 3], [14, 0, 2]),
    ([7, 1, 9, 10, 11, 12, 3], [14, 0, 5, 6, 2]),
    ([7, 8, 2, 0], [14, 1, 9, 10, 11, 12, 3]),
    ([7, 1, 2, 13], [14, 0, 9, 10]),
    ([7, 1, 2, 13], [14, 0, 11, 12]),
    ([7, 1, 2, 13], [14, 0, 3]),
    ([7, 1, 2, 13], [14, 0, 3, 4, 5, 9, 10]),
    ([7, 1, 2, 13], [14, 0, 3, 4, 5, 11, 12]),
    ([7, 8, 2, 0, 3], [14, 1, 9, 10, 11, 12, 4, 5]),
    ([7, 1, 2, 13], [14, 0, 3, 9, 10]),
    ([7, 1, 2, 13], [14, 0, 3, 11, 12]),
    ([7, 8, 2, 13, 3, 4], [14, 0, 1, 9, 10]),
    ([7, 8, 2, 13, 5, 6], [14, 0, 1, 9, 10]),
    ([7, 8, 2, 13, 9], [14, 0, 1]),
    ([7, 8, 2, 13, 9], [14, 0, 1, 4, 5]),
    ([7, 1, 6], [14, 0, 3, 4, 2]),
    ([7, 8, 2, 13, 9], [14, 0, 1, 11, 12]),
    ([7, 8, 2, 13, 10, 11], [14, 0, 1, 9, 4, 5]),
    ([7, 1, 9, 6], [14, 0, 3, 4, 2]),
    ([7, 8, 2, 13, 10, 3, 4], [14, 0, 1, 9, 11, 12]),
    ([7, 8, 2, 13, 10, 12], [14, 0, 1, 9, 11, 4, 5]),
    ([7, 8, 13, 0, 3, 4, 5, 6], [14, 1, 2, 9]),
    ([7, 8, 2, 12], [14, 0, 1, 9, 10]),
    ([7, 1, 9, 10, 11, 12, 3], [14, 0, 4, 2]),
    ([7, 1, 9, 10, 11, 12, 3], [14, 0, 13]),
    ([7, 1, 9, 10, 11, 12, 4, 5], [14, 0, 3, 2]),
    ([7, 1, 9, 10, 11, 12, 4, 6], [14, 0, 3, 5, 2]),
    ([7, 1, 2, 13], [14, 0, 3, 4, 5, 6, 8]),
    ([7, 8, 2, 0, 3, 5], [14, 1, 9, 10, 11, 12, 4, 6, 13]),
    ([7, 1, 2, 13], [14, 0, 3, 4, 5, 8]),
    ([7, 1, 9, 10, 11, 12, 4, 6], [14, 0, 3, 5, 13]),
    ([7, 1, 2, 13], [14, 0, 3, 4, 8]),
    ([7, 1, 9, 10, 11, 12, 4, 13], [14, 0, 3, 5, 6, 2]),
    ([7, 1, 9, 10, 11, 12, 4, 5], [14, 0, 3, 6, 2]),
    ([7, 1, 9, 10, 11, 12, 4, 5], [14, 0, 3, 13]),
    ([7, 1, 9, 10, 11, 12, 5], [14, 0, 3, 4, 2]),
    ([7, 1, 9, 10, 11, 12, 6], [14, 0, 3, 4, 2]),
    ([7, 1, 9, 10, 11, 12, 8], [14, 0, 3, 4, 2]),
    ([7, 1, 9, 10, 11, 12, 13], [14, 0, 3, 4, 2]),
    ([7, 8, 2, 0, 3, 4], [14, 1, 9, 10, 11, 12]),
    ([7, 8, 2, 13, 9], [14, 0, 1, 3]),
    ([7, 1, 8], [14, 0, 3, 4, 2]),
    ([7, 8, 2, 13, 9], [14, 0, 1, 10]),
    ([7, 8, 2, 0, 3, 4], [14, 1, 13]),
    ([7, 8, 2, 13, 10, 11], [14, 0, 1, 9, 3])],
   [([7, 1, 9, 8], [14, 0, 3, 4, 2]),
    ([7, 1, 9, 10, 5], [14, 0, 3, 4, 2]),
    ([7, 1, 9, 10, 6], [14, 0, 3, 4, 2]),
    ([7, 8, 2, 13, 10, 12], [14, 0, 1, 9, 11, 3]),
    ([7, 1, 9, 10, 11, 8], [14, 0, 3, 4, 2]),
    ([7, 1, 9, 10, 11, 13], [14, 0, 3, 4, 2]),
    ([7, 8, 2, 0, 3, 4], [14, 1, 9, 10]),
    ([7, 8, 2, 13, 10, 11], [14, 0, 1, 9, 12]),
    ([7, 8, 2, 0, 3, 4], [14, 1, 9, 13]),
    ([7, 8, 2, 13, 11], [14, 0, 1, 9, 10]),
    ([7, 8, 2, 13, 12], [14, 0, 1, 9, 10])]]

def wit (k : ℕ) : List ℕ × List ℕ := (witChunks.getD (k / 64) []).getD (k % 64) ([], [])

def chk : ℕ → List Arc → List Node → Option (List Node)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, es, (0, k) :: rest =>
    if validB es (wit k).1 (wit k).2 then some rest else none
  | f + 1, es, (x + 1, _) :: rest =>
    if decide (x < 15 ∧ (known es x).length ≤ 2) then
      (choices es x).foldl (fun acc e => acc.bind (chk f (e :: es))) (some rest)
    else none

theorem foldl_none (g : Arc → List Node → Option (List Node)) :
    ∀ cs : List Arc, cs.foldl (fun acc e => acc.bind (g e)) none = none := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem foldl_some (g : Arc → List Node → Option (List Node)) :
    ∀ (cs : List Arc) (acc : Option (List Node)) (r : List Node),
      cs.foldl (fun acc e => acc.bind (g e)) acc = some r →
      ∀ e ∈ cs, ∃ t t', g e t = some t' := by
  intro cs
  induction cs with
  | nil => intro acc r _ e he; simp at he
  | cons c cs ih =>
    intro acc r h e he
    rcases List.mem_cons.mp he with rfl | he
    · cases hacc : acc with
      | none =>
        rw [hacc] at h
        rw [List.foldl_cons, Option.bind_none, foldl_none] at h
        exact absurd h (by simp)
      | some t =>
        rw [hacc] at h
        rw [List.foldl_cons, Option.bind_some] at h
        cases hg : g e t with
        | none =>
          rw [hg, foldl_none] at h
          exact absurd h (by simp)
        | some t' => exact ⟨t, t', hg⟩
    · exact ih _ r h e he

theorem chk_sound (M : List (List ℕ))
    (extendsBase : ∀ x, x < 15 → ∀ y ∈ base.getD x [], InGraph M (x, y))
    (next : ∀ x es, x < 15 → (known es x).length ≤ 2 → ∃ e ∈ choices es x, InGraph M e) :
    ∀ f es ts r, chk f es ts = some r → Available M es → TwoWalks M := by
  intro f
  induction f with
  | zero => intro es ts r h; simp [chk] at h
  | succ f ih =>
    intro es ts r h av
    rcases ts with _ | ⟨⟨_ | x, k⟩, rest⟩
    · simp [chk] at h
    · simp only [chk] at h
      split at h
      · exact realize M extendsBase es _ _ (validB_sound es _ _ ‹_›) av
      · exact absurd h (by simp)
    · simp only [chk] at h
      split at h
      · obtain ⟨hx, hs⟩ := of_decide_eq_true ‹_›
        obtain ⟨e, he, act⟩ := next x es hx hs
        obtain ⟨t, t', ht⟩ := foldl_some _ _ _ _ h e he
        refine ih (e :: es) t t' ht ?_
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact act
        · exact av g hg
      · exact absurd h (by simp)

set_option maxRecDepth 100000 in
def treeChunks : List (List Node) :=
  [[(9, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 14), (0, 14), (0, 15), (0, 15), (3, 0),
   (0, 16), (0, 5), (0, 5), (0, 17), (0, 17), (0, 5), (0, 5), (0, 40), (0, 18), (0, 18), (0, 41),
   (0, 16), (14, 0), (13, 0), (0, 2), (1, 0), (0, 19), (0, 42), (0, 20), (0, 20), (0, 21), (0, 21),
   (0, 22), (0, 22), (0, 23), (0, 23), (0, 43), (0, 19), (4, 0), (0, 24), (0, 27), (5, 0), (0, 8),
   (0, 1), (0, 8), (6, 0), (0, 6), (0, 45), (0, 6), (0, 6), (7, 0), (0, 3), (0, 4), (0, 3), (0, 3),
   (0, 3), (0, 46), (0, 4), (0, 4), (0, 4), (0, 4), (0, 47)],
   [(0, 3), (0, 48), (0, 25), (0, 25), (0, 26), (0, 26), (0, 49), (0, 6), (0, 1), (0, 50), (0, 1),
   (0, 1), (0, 1), (0, 1), (0, 51), (0, 8), (0, 52), (0, 27), (0, 27), (0, 28), (0, 28), (0, 29),
   (0, 29), (0, 53), (0, 24), (0, 54), (0, 55), (0, 2), (0, 56), (0, 2), (0, 2), (0, 2), (0, 57),
   (0, 58), (0, 9), (0, 30), (0, 30), (0, 31), (0, 31), (0, 9), (0, 9), (2, 0), (0, 32), (0, 59),
   (0, 33), (0, 33), (0, 34), (0, 34), (0, 60), (0, 61), (0, 35), (0, 35), (0, 62), (0, 32), (10, 0),
   (0, 10), (0, 10), (0, 63), (0, 36), (0, 36), (0, 37), (0, 37), (0, 64), (11, 0)],
   [(0, 11), (0, 12), (0, 38), (0, 38), (0, 65), (0, 66), (0, 11), (0, 12), (0, 11), (12, 0), (0, 7),
   (0, 7), (0, 67), (0, 39), (0, 39), (0, 13), (0, 13), (0, 68), (0, 7), (0, 13), (0, 69), (0, 7),
   (0, 12), (0, 70), (0, 71), (0, 72), (0, 10), (0, 73), (0, 74)]]

def tree : List Node := treeChunks.flatten

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree_ok : chk 9 [] tree = some [] := by decide +kernel

end PEqualNP.Outside.L_lib_29999

theorem PEqualNP.Outside.L_lib_29999 : (let N : List (List ℕ) := [[1, 3], [2, 9], [0, 13], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [2, 12], [0, 2], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29999.chk_sound M (fun x hx => (hM x hx).1)
    (fun x es hx hs => PEqualNP.Outside.L_lib_29999.hasChoice M x hx (hM x hx).2.1 (hM x hx).2.2 es hs)
    9 [] PEqualNP.Outside.L_lib_29999.tree [] PEqualNP.Outside.L_lib_29999.tree_ok (by simp)

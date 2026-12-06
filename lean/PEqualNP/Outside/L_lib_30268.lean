import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30268

abbrev Arc := ℕ × ℕ
abbrev Node := ℕ × ℕ

def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

abbrev InGraph (M : List (List ℕ)) (e : Arc) : Prop := e.2 ∈ M.getD e.1 []
abbrev Available (M : List (List ℕ)) (es : List Arc) : Prop := ∀ e ∈ es, InGraph M e

abbrev TwoWalks (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

abbrev ClosedBy (es : List Arc) (vs : List ℕ) : Prop :=
  ∀ x ∈ vs, x < 16 ∧ ((∃ y ∈ base.getD x [], y ∈ vs) ∨ ∃ e ∈ es, e.1 = x ∧ e.2 ∈ vs)

abbrev Valid (es : List Arc) (P Q : List ℕ) : Prop :=
  0 ∈ P ∧ 6 ∈ Q ∧ (∀ x ∈ P, x ∉ Q) ∧ ClosedBy es P ∧ ClosedBy es Q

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
    (extendsBase : ∀ x, x < 16 → ∀ y ∈ base.getD x [], InGraph M (x, y))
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
  decide (0 ∈ P) && decide (6 ∈ Q) && decide (∀ x ∈ P, x ∉ Q) &&
    decide (ClosedBy es P) && decide (ClosedBy es Q)

theorem validB_sound (es : List Arc) (P Q : List ℕ) (h : validB es P Q = true) :
    Valid es P Q := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

def known (es : List Arc) (x : ℕ) : List ℕ :=
  base.getD x [] ++ (es.filter (fun e => decide (e.1 = x))).map Prod.snd

def choices (es : List Arc) (x : ℕ) : List Arc :=
  ((List.range 16).filter (fun y => decide (y ≠ x ∧ y ∉ known es x))).map (fun y => (x, y))

theorem hasChoice (M : List (List ℕ)) (x : ℕ) (_hx : x < 16)
    (targets : ∀ y ∈ M.getD x [], y < 16 ∧ y ≠ x)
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
  [[([0, 1, 10, 3, 11, 12, 5, 14], [6, 15, 2, 4, 13]),
    ([0, 1, 3, 4, 5, 14], [6, 15, 10, 2]),
    ([0, 7, 8, 2, 4, 13, 15], [6, 1, 10, 3, 11, 12, 5]),
    ([0, 1, 2, 3, 11, 12], [6, 15, 5]),
    ([0, 1, 2, 3, 4, 13], [6, 15, 14]),
    ([0, 1, 2, 3, 11, 12, 5, 14], [6, 4, 13]),
    ([0, 1, 2, 3, 4, 5, 14], [6, 7, 8, 9]),
    ([0, 1, 10, 3, 11, 12, 5, 14], [6, 15, 7, 8, 2, 4, 13]),
    ([0, 7, 8, 2, 3, 11, 12, 5, 14], [6, 15, 1, 10, 4, 13]),
    ([0, 1, 2, 3, 11], [6, 15, 12, 4, 5]),
    ([0, 7, 8, 2, 4, 5, 14], [6, 15, 1, 10, 3, 11, 12]),
    ([0, 7, 8, 2, 3, 4, 5, 14], [6, 15, 1]),
    ([0, 1, 2, 3], [6, 15, 11, 4, 5]),
    ([0, 7, 8, 2, 4, 5, 14], [6, 15, 1, 10, 3]),
    ([0, 7, 8, 2, 4, 5, 14], [6, 15, 1, 10, 3, 11]),
    ([0, 7, 8, 2, 13, 5, 14], [6, 15, 1, 10, 3, 4]),
    ([0, 1, 10, 3, 11, 12, 5, 14], [6, 15, 9, 2, 4, 13]),
    ([0, 7, 8, 9, 3, 4, 5, 14], [6, 15, 1, 2]),
    ([0, 1, 10], [6, 15, 3, 4, 5]),
    ([0, 1, 10, 5, 14], [6, 15, 3, 4, 13]),
    ([0, 1, 10, 11, 12, 5, 14], [6, 15, 3, 4, 13]),
    ([0, 1, 2, 3, 5, 14], [6, 15, 11, 4, 13]),
    ([0, 1, 2, 3, 11, 5, 14], [6, 15, 12, 4, 13]),
    ([0, 1, 10, 3, 4, 5, 14], [6, 2]),
    ([0, 7, 8, 3, 4, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 2, 4], [6, 15, 1, 10, 3, 11, 12, 5]),
    ([0, 7, 8, 2, 15], [6, 1, 10, 3, 4, 5]),
    ([0, 7, 8, 2], [6, 15, 1, 10, 3, 4, 5]),
    ([0, 7, 8, 9], [6, 15, 1, 2]),
    ([0, 1], [6, 15, 10, 2]),
    ([0, 1, 7], [6, 15, 10, 2]),
    ([0, 1, 9], [6, 15, 10, 2]),
    ([0, 1, 11, 4, 5, 14], [6, 15, 10, 2]),
    ([0, 1, 12, 4, 5, 14], [6, 15, 10, 2]),
    ([0, 1, 13, 5, 14], [6, 15, 10, 2]),
    ([0, 1, 2], [6, 15, 3, 4, 5]),
    ([0, 7, 8, 2, 5, 14], [6, 15, 1, 10, 3, 4, 13]),
    ([0, 7, 8], [6, 15, 1, 2]),
    ([0, 1, 10, 7], [6, 15, 3, 4, 5]),
    ([0, 1, 10, 9], [6, 15, 3, 4, 5]),
    ([0, 1, 2, 3, 11, 12, 7], [6, 15, 5]),
    ([0, 1, 2, 3, 11, 12, 8], [6, 15, 5]),
    ([0, 1, 2, 3, 11, 12, 9], [6, 15, 5]),
    ([0, 7, 8, 2, 4, 5, 14], [6, 15, 1, 10, 3, 11, 12, 13]),
    ([0, 1, 2, 3, 11, 12, 14], [6, 15, 5]),
    ([0, 1, 2, 3, 7], [6, 15, 11, 4, 5]),
    ([0, 1, 2, 3, 8], [6, 15, 11, 4, 5]),
    ([0, 1, 2, 3, 9], [6, 15, 11, 4, 5]),
    ([0, 1, 2, 3, 12, 5, 14], [6, 15, 11, 4, 13]),
    ([0, 7, 8, 2, 4, 5, 14], [6, 15, 1, 10, 3, 13]),
    ([0, 1, 2, 3, 11, 7], [6, 15, 12, 4, 5]),
    ([0, 1, 2, 3, 11, 8], [6, 15, 12, 4, 5]),
    ([0, 1, 2, 3, 11, 9], [6, 15, 12, 4, 5]),
    ([0, 7, 8, 2, 4, 5, 14], [6, 15, 1, 10, 3, 11, 13]),
    ([0, 1, 2, 3, 4, 13, 7], [6, 15, 14]),
    ([0, 1, 2, 3, 4, 13, 8], [6, 15, 14]),
    ([0, 1, 2, 3, 4, 13, 9], [6, 15, 14]),
    ([0, 1, 2, 3, 4, 13, 10], [6, 15, 14]),
    ([0, 1, 2, 3, 4, 13, 11], [6, 15, 14]),
    ([0, 1, 2, 3, 4, 13, 12], [6, 15, 14]),
    ([0, 7, 8, 2, 4, 13, 14], [6, 15, 1, 10, 3, 11, 12, 5]),
    ([0, 1, 2, 3, 4, 13, 15], [6, 14]),
    ([0, 1, 8, 9], [6, 15, 10, 2]),
    ([0, 7, 8, 15], [6, 3, 4, 5])],
   [([0, 7, 8, 9, 15], [6, 3, 4, 5]),
    ([0, 1, 10, 3, 4, 5, 14], [6, 7, 8, 2]),
    ([0, 1, 2, 10], [6, 15, 3, 4, 5]),
    ([0, 7, 8, 2, 11, 12, 5, 14], [6, 15, 1, 10, 3, 4, 13]),
    ([0, 1, 10, 3, 11, 12, 5, 14], [6, 7, 8, 2, 4, 13]),
    ([0, 1, 2], [6, 15, 10, 3, 4, 5]),
    ([0, 1, 2], [6, 15, 11, 4, 5]),
    ([0, 1, 2], [6, 15, 12, 4, 5]),
    ([0, 1, 2], [6, 15, 14]),
    ([0, 1, 10, 8], [6, 15, 3, 4, 5]),
    ([0, 1, 8], [6, 15, 10, 2]),
    ([0, 1, 10, 8, 9], [6, 15, 3, 4, 5]),
    ([0, 7, 8, 10, 3, 4, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 11, 4, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 12, 4, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 13, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 15], [6, 1, 2]),
    ([0, 7, 8, 15], [6, 10, 2]),
    ([0, 7, 8, 15], [6, 11, 4, 5]),
    ([0, 7, 8, 15], [6, 12, 4, 5]),
    ([0, 7, 8, 15], [6, 14]),
    ([0, 7, 8, 9, 10, 3, 4, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 9, 11, 4, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 9, 12, 4, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 9, 13, 5, 14], [6, 15, 1, 2]),
    ([0, 7, 8, 9, 15], [6, 1, 2]),
    ([0, 1, 10, 3, 4, 5, 14], [6, 9, 2]),
    ([0, 7, 8, 9, 15], [6, 10, 2]),
    ([0, 7, 8, 9, 15], [6, 11, 4, 5]),
    ([0, 7, 8, 9, 15], [6, 12, 4, 5]),
    ([0, 7, 8, 9, 15], [6, 14]),
    ([0, 7, 8, 2, 9], [6, 15, 1, 10, 3, 4, 5]),
    ([0, 1, 2, 10], [6, 15, 11, 4, 5]),
    ([0, 1, 2, 10], [6, 15, 12, 4, 5]),
    ([0, 1, 2, 10], [6, 15, 14]),
    ([0, 7, 8, 2, 4, 9], [6, 15, 1, 10, 3, 11, 12, 5]),
    ([0, 7, 8, 2, 13, 5, 14], [6, 15, 1, 10, 3, 4, 11]),
    ([0, 7, 8, 2, 13, 5, 14], [6, 15, 1, 10, 3, 4, 12]),
    ([0, 7, 8, 2, 4, 14], [6, 15, 1, 10, 3, 11, 12, 5]),
    ([0, 1, 10, 3, 11, 12, 5, 14], [6, 2, 4, 13]),
    ([0, 1, 10, 3, 11, 12, 5, 14], [6, 9, 2, 4, 13]),
    ([0, 1, 2, 15], [6, 11, 4, 5]),
    ([0, 1, 2, 15], [6, 12, 4, 5]),
    ([0, 1, 2, 15], [6, 14])]]

def wit (k : ℕ) : List ℕ × List ℕ := (witChunks.getD (k / 64) []).getD (k % 64) ([], [])

def chk : ℕ → List Arc → List Node → Option (List Node)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, es, (0, k) :: rest =>
    if validB es (wit k).1 (wit k).2 then some rest else none
  | f + 1, es, (x + 1, _) :: rest =>
    if decide (x < 16 ∧ (known es x).length ≤ 2) then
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
    (extendsBase : ∀ x, x < 16 → ∀ y ∈ base.getD x [], InGraph M (x, y))
    (next : ∀ x es, x < 16 → (known es x).length ≤ 2 → ∃ e ∈ choices es x, InGraph M e) :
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
  [[(3, 0), (0, 27), (16, 0), (0, 0), (0, 35), (0, 0), (0, 35), (0, 0), (0, 7), (0, 7), (0, 16), (0, 69),
   (0, 70), (0, 71), (0, 0), (0, 72), (0, 36), (10, 0), (0, 17), (0, 17), (0, 17), (0, 17), (9, 0),
   (0, 24), (16, 0), (0, 0), (11, 0), (0, 18), (0, 8), (0, 8), (0, 19), (0, 8), (0, 38), (0, 73),
   (0, 39), (0, 20), (0, 20), (0, 8), (0, 19), (0, 8), (0, 0), (13, 0), (0, 3), (0, 3), (0, 3), (0, 3),
   (0, 10), (0, 40), (0, 41), (0, 42), (0, 10), (0, 3), (0, 43), (0, 44), (0, 10), (0, 0), (0, 7),
   (0, 7), (0, 16), (2, 0), (0, 1), (0, 1), (0, 1), (0, 1)],
   [(0, 11), (0, 30), (0, 62), (0, 31), (0, 32), (0, 33), (0, 34), (0, 1), (0, 11), (4, 0), (0, 12),
   (0, 12), (0, 12), (0, 21), (0, 13), (0, 45), (0, 46), (0, 47), (0, 13), (0, 48), (0, 49), (0, 21),
   (0, 13), (12, 0), (0, 9), (0, 9), (0, 9), (0, 9), (0, 22), (0, 14), (0, 50), (0, 51), (0, 52),
   (0, 14), (0, 53), (0, 22), (0, 14), (0, 0), (14, 0), (0, 4), (0, 4), (0, 4), (0, 4), (0, 4), (0, 54),
   (0, 55), (0, 56), (0, 57), (0, 58), (0, 59), (0, 60), (7, 0), (0, 2), (0, 23), (0, 2), (0, 5),
   (0, 2), (0, 6), (0, 6), (0, 6), (0, 2), (0, 2), (0, 2), (0, 5)],
   [(0, 61), (0, 24), (0, 24), (0, 24), (16, 0), (0, 0), (11, 0), (0, 18), (0, 8), (0, 8), (0, 19),
   (0, 8), (0, 38), (0, 75), (0, 39), (0, 20), (0, 20), (0, 8), (0, 19), (0, 8), (0, 0), (13, 0),
   (0, 3), (0, 3), (0, 3), (0, 3), (0, 10), (0, 40), (0, 41), (0, 42), (0, 10), (0, 3), (0, 43),
   (0, 44), (0, 10), (0, 0), (0, 7), (0, 7), (0, 16), (2, 0), (0, 1), (0, 1), (0, 1), (0, 1), (0, 11),
   (0, 30), (0, 62), (0, 31), (0, 32), (0, 33), (0, 34), (0, 1), (0, 11), (4, 0), (0, 12), (0, 12),
   (0, 12), (0, 21), (0, 13), (0, 45), (0, 46), (0, 47), (0, 13), (0, 48)],
   [(0, 49), (0, 21), (0, 13), (12, 0), (0, 9), (0, 9), (0, 9), (0, 9), (0, 22), (0, 14), (0, 50),
   (0, 51), (0, 52), (0, 14), (0, 53), (0, 22), (0, 14), (0, 0), (14, 0), (0, 4), (0, 4), (0, 4),
   (0, 4), (0, 4), (0, 54), (0, 55), (0, 56), (0, 57), (0, 58), (0, 59), (0, 60), (7, 0), (0, 2),
   (0, 23), (0, 2), (0, 5), (0, 2), (0, 6), (0, 6), (0, 6), (0, 2), (0, 2), (0, 2), (0, 5), (0, 61),
   (0, 24), (0, 76), (0, 77), (0, 78), (0, 79), (0, 24), (7, 0), (0, 80), (0, 23), (0, 63), (0, 5),
   (0, 63), (0, 6), (0, 6), (0, 6), (0, 81), (0, 82), (0, 83), (0, 5)],
   [(0, 84), (0, 17), (0, 17), (0, 85), (0, 86), (0, 87), (0, 88), (0, 17), (7, 0), (0, 89), (0, 23),
   (0, 64), (0, 5), (0, 64), (0, 65), (0, 65), (0, 90), (0, 91), (0, 92), (0, 93), (0, 5), (0, 94),
   (0, 27), (0, 27), (0, 95), (16, 0), (0, 0), (0, 66), (0, 0), (0, 66), (0, 0), (0, 7), (0, 7),
   (0, 16), (2, 0), (0, 1), (0, 1), (0, 1), (0, 1), (0, 11), (0, 30), (0, 62), (0, 31), (0, 32),
   (0, 33), (0, 34), (0, 1), (0, 11), (0, 96), (0, 97), (0, 0), (0, 98), (0, 67), (0, 67), (5, 0),
   (0, 25), (0, 15), (0, 25), (0, 15), (0, 15), (0, 25), (0, 25), (0, 99), (0, 15)],
   [(0, 100), (0, 101), (0, 102), (0, 15), (0, 36), (7, 0), (0, 26), (0, 68), (0, 26), (0, 5), (0, 26),
   (0, 68), (0, 68), (0, 104), (0, 26), (0, 105), (0, 106), (0, 5), (0, 107)]]

def tree : List Node := treeChunks.flatten

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree_ok : chk 8 [] tree = some [] := by decide +kernel

end PEqualNP.Outside.L_lib_30268

theorem PEqualNP.Outside.L_lib_30268 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30268.chk_sound M (fun x hx => (hM x hx).1)
    (fun x es hx hs => PEqualNP.Outside.L_lib_30268.hasChoice M x hx (hM x hx).2.1 (hM x hx).2.2 es hs)
    8 [] PEqualNP.Outside.L_lib_30268.tree [] PEqualNP.Outside.L_lib_30268.tree_ok (by simp)

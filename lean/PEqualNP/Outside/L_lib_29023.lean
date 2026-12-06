import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29023

def base : List (List ℕ) :=
  [[3, 5], [2, 7], [0, 9], [1, 4, 5], [1, 6], [1, 4], [1, 2], [2, 9], [0, 4], [0, 8]]

abbrev Graph := ℕ → List ℕ

def Goal (g : Graph) := ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
  (∀ i, p (i+1) ∈ g (p i) ∧ q (i+1) ∈ g (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (s : List ℕ) : Bool :=
  s.all fun v => (g v).any fun w => s.contains w

theorem walking {g : Graph} {s : List ℕ} {start : ℕ}
    (hs : start ∈ s) (h : closed g s = true) :
    ∃ p : ℕ → ℕ, p 0 = start ∧ (∀ i, p (i+1) ∈ g (p i)) ∧ ∀ i, p i ∈ s := by
  classical
  have suc (v : {v // v ∈ s}) : ∃ w : {w // w ∈ s}, w.val ∈ g v.val := by
    obtain ⟨w, hw, hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp h v.val v.property)
    exact ⟨⟨w, by simpa using hm⟩, hw⟩
  let walk : ℕ → {v // v ∈ s} := Nat.rec ⟨start,hs⟩ (fun _ v => (suc v).choose)
  exact ⟨fun i => (walk i).val, rfl, fun i => (suc (walk i)).choose_spec, fun i => (walk i).property⟩

inductive Cert where
  | leaf (a b : List ℕ)
  | fork (v : ℕ) (cs : List Cert)

def choices (v : ℕ) := (List.range 10).filter fun w =>
  w != v && !(base.getD v []).contains w

def add (g : Graph) (v w : ℕ) : Graph := fun x => if x = v then w :: g x else g x

def check : ℕ → Graph → Cert → Bool
  | 0, _, _ => false
  | _+1, g, .leaf a b => a.contains 4 && b.contains 9 &&
      a.all (fun v => !b.contains v) && closed g a && closed g b
  | n+1, g, .fork v cs => decide (v < 10 ∧ v ≠ 3) && (choices v).all fun w =>
      check n (add g v w) (cs.getD w (.leaf [] []))

theorem sound (n : ℕ) (g m : Graph) (c : Cert)
    (sub : ∀ v w, w ∈ g v → w ∈ m v)
    (extra : ∀ v < 10, v ≠ 3 → ∃ w ∈ choices v, w ∈ m v)
    (ok : check n g c = true) : Goal m := by
  induction n generalizing g c with
  | zero => contradiction
  | succ n ih =>
    cases c with
    | leaf a b =>
      simp only [check, Bool.and_eq_true, List.contains_iff_mem] at ok
      obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := ok
      obtain ⟨p, hp, ep, ap⟩ := walking ha ca
      obtain ⟨q, hq, eq', bq⟩ := walking hb cb
      refine ⟨p, q, hp, hq, fun i => ⟨sub _ _ (ep i), sub _ _ (eq' i)⟩, ?_⟩
      intro i j e
      have hh := List.all_eq_true.mp hd (p i) (ap i)
      simp [e, bq j] at hh
    | fork v cs =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
      obtain ⟨w, hw, hm⟩ := extra v ok.1.1 ok.1.2
      apply ih (add g v w) _ _ (ok.2 w hw)
      intro x y hy
      by_cases he : x = v
      · subst x
        simp [add] at hy
        rcases hy with rfl | hy
        · exact hm
        · exact sub _ _ hy
      · exact sub _ _ (by simpa [add, he] using hy)

theorem extras (m : Graph)
    (h : ∀ v < 10, (∀ w ∈ m v, w < 10 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ v < 10, v ≠ 3 → ∃ w ∈ choices v, w ∈ m v := by
  intro v hv h3
  by_contra! bad
  have ss : (m v).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    simp only [List.mem_toFinset] at hw ⊢
    by_contra hn
    obtain ⟨hlt,hne⟩ := (h v hv).1 w hw
    exact bad w (by simpa [choices, hlt, hne] using hn) hw
  have lim : ∀ i : Fin 10, i.val ≠ 3 → (base.getD i.val []).toFinset.card ≤ 2 := by decide +kernel
  exact (by decide : ¬ 3 ≤ 2) (((h v hv).2.trans (Finset.card_le_card ss)).trans (lim ⟨v,hv⟩ h3))

def branch0 : Cert := .fork 7 [.leaf [0, 1, 3, 4, 7] [2, 8, 9],
  .leaf [1, 4, 7] [0, 2, 5, 9],
  .leaf [] [],
  .leaf [1, 3, 4, 7] [0, 2, 5, 9],
  .leaf [1, 4, 7] [0, 2, 5, 9],
  .leaf [1, 4, 5, 7] [2, 8, 9],
  .leaf [1, 4, 6, 7] [0, 2, 5, 9],
  .leaf [] [],
  .leaf [1, 4, 7, 8] [0, 2, 5, 9],
  .leaf [] []]

def branch1 : Cert := .fork 7 [.leaf [0, 1, 3, 4, 7] [2, 6, 8, 9],
  .leaf [1, 4, 7] [0, 2, 5, 9],
  .leaf [] [],
  .leaf [1, 3, 4, 7] [0, 2, 5, 9],
  .leaf [1, 4, 7] [0, 2, 5, 9],
  .leaf [1, 4, 5, 7] [2, 6, 8, 9],
  .leaf [1, 4, 6, 7] [0, 2, 5, 9],
  .leaf [] [],
  .leaf [1, 4, 7, 8] [0, 2, 5, 9],
  .leaf [] []]

def branch2 : Cert := .fork 8 [.leaf [] [],
  .leaf [0, 2, 3, 4, 6] [1, 7, 8, 9],
  branch0,
  .leaf [0, 2, 4, 5, 6] [1, 3, 7, 8, 9],
  .leaf [] [],
  .leaf [0, 2, 3, 4, 6] [1, 5, 7, 8, 9],
  branch1,
  .leaf [1, 2, 4] [7, 8, 9],
  .leaf [] [],
  .leaf [1, 2, 4] [8, 9]]

def branch3 : Cert := .fork 6 [.leaf [1, 2, 4] [0, 5, 6, 9],
  .leaf [] [],
  .leaf [] [],
  .leaf [1, 2, 4] [0, 3, 5, 6, 9],
  .leaf [4, 6] [0, 1, 2, 3, 9],
  .leaf [1, 2, 4] [0, 5, 6, 9],
  .leaf [] [],
  .leaf [1, 2, 4] [0, 5, 6, 7, 9],
  .leaf [1, 2, 4] [0, 5, 6, 8, 9],
  .leaf [1, 2, 4] [0, 5, 6, 9]]

def branch4 : Cert := .fork 5 [.leaf [1, 2, 4] [0, 5, 9],
  .leaf [] [],
  branch2,
  .leaf [1, 2, 4] [0, 3, 5, 9],
  .leaf [] [],
  .leaf [] [],
  branch3,
  .leaf [1, 2, 4] [0, 5, 7, 9],
  .leaf [1, 2, 4] [0, 5, 8, 9],
  .leaf [1, 2, 4] [0, 5, 9]]

def branch5 : Cert := .fork 1 [.leaf [0, 1, 3, 4] [2, 8, 9],
  .leaf [] [],
  .leaf [] [],
  .leaf [1, 3, 4] [2, 8, 9],
  .leaf [1, 4] [2, 8, 9],
  .leaf [1, 4, 5] [2, 8, 9],
  .leaf [1, 4, 6] [2, 8, 9],
  .leaf [] [],
  .leaf [2, 4, 6, 7] [0, 1, 3, 8, 9],
  .leaf [2, 4, 6, 7] [0, 1, 3, 9]]

def branch6 : Cert := .fork 5 [.leaf [1, 4, 6] [0, 5, 9],
  .leaf [] [],
  .leaf [1, 4, 6] [0, 2, 5, 9],
  .leaf [1, 4, 6] [0, 3, 5, 9],
  .leaf [] [],
  .leaf [] [],
  .leaf [1, 2, 4, 7] [0, 5, 6, 9],
  .leaf [1, 4, 6] [0, 5, 7, 9],
  .leaf [1, 4, 6] [0, 5, 8, 9],
  .leaf [1, 4, 6] [0, 5, 9]]

def branch7 : Cert := .fork 6 [branch6,
  .leaf [] [],
  .leaf [] [],
  .leaf [3, 4, 6] [0, 1, 2, 5, 9],
  .leaf [4, 6] [0, 1, 2, 3, 9],
  .leaf [4, 5, 6] [0, 1, 2, 3, 9],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 4] [6, 7, 8, 9],
  .leaf [0, 1, 2, 3, 4] [6, 8, 9],
  .leaf [0, 1, 2, 3, 4] [6, 8, 9]]

def branch8 : Cert := .fork 1 [.leaf [0, 1, 3, 4] [2, 6, 8, 9],
  .leaf [] [],
  .leaf [] [],
  .leaf [1, 3, 4] [2, 6, 8, 9],
  .leaf [1, 4] [2, 6, 8, 9],
  .leaf [1, 4, 5] [2, 6, 8, 9],
  branch7,
  .leaf [] [],
  .leaf [2, 4, 6, 7] [0, 1, 3, 8, 9],
  .leaf [2, 4, 6, 7] [0, 1, 3, 9]]

def branch9 : Cert := .fork 8 [.leaf [] [],
  .leaf [0, 2, 3, 4, 6] [1, 7, 8, 9],
  branch5,
  .leaf [0, 2, 4, 5, 6] [1, 3, 7, 8, 9],
  .leaf [] [],
  .leaf [0, 2, 3, 4, 6] [1, 5, 7, 8, 9],
  branch8,
  .leaf [0, 1, 2, 3, 4] [7, 8, 9],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 4] [8, 9]]

def branch10 : Cert := .fork 2 [.leaf [] [],
  branch4,
  .leaf [] [],
  .leaf [2, 3, 4, 6] [0, 1, 5, 7, 9],
  .leaf [2, 4, 6] [0, 1, 3, 7, 9],
  .leaf [2, 4, 5, 6] [0, 1, 3, 7, 9],
  .leaf [2, 4, 6] [0, 1, 3, 7, 9],
  branch9,
  .leaf [2, 4, 6, 8] [0, 1, 3, 7, 9],
  .leaf [] []]

def certificate := branch10

theorem verified : check 13 (fun v => base.getD v []) certificate = true := by decide +kernel

end PEqualNP.Outside.L_lib_29023

open PEqualNP.Outside.L_lib_29023

theorem PEqualNP.Outside.L_lib_29023 : (let N : List (List ℕ) := [[3, 5], [2, 7], [0, 9], [1, 4, 5], [1, 6], [1, 4], [1, 2], [2, 9], [0, 4], [0, 8]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change (∀ v : ℕ, v < 10 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧ _) at h
  apply sound _ (fun v => base.getD v []) (fun v => M.getD v []) certificate
  · intro v w hw
    by_cases hv : v < 10
    · exact (h v hv).1 w hw
    · have hn : base.length ≤ v := by change 10 ≤ v; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at hw
  · exact extras _ (fun v hv => (h v hv).2)
  · exact verified

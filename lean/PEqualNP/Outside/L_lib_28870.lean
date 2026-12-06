import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28870

def base : List (List ℕ) :=
  [[1, 6], [2, 7], [3, 9], [0, 4], [0, 10], [1, 2], [1, 5], [2, 8], [2, 3], [3, 11], [0, 1], [3, 4]]

abbrev Graph := ℕ → List ℕ

def Goal (g : Graph) := ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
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

def choices (v : ℕ) := (List.range 12).filter fun w =>
  w != v && !(base.getD v []).contains w

def add (g : Graph) (v w : ℕ) : Graph := fun x => if x = v then w :: g x else g x

def check : ℕ → Graph → Cert → Bool
  | 0, _, _ => false
  | _+1, g, .leaf a b => a.contains 5 && b.contains 11 &&
      a.all (fun v => !b.contains v) && closed g a && closed g b
  | n+1, g, .fork v cs => decide (v < 12) && (choices v).all fun w =>
      check n (add g v w) (cs.getD w (.leaf [] []))

theorem sound (n : ℕ) (g m : Graph) (c : Cert)
    (sub : ∀ v w, w ∈ g v → w ∈ m v)
    (extra : ∀ v < 12, ∃ w ∈ choices v, w ∈ m v)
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
      obtain ⟨w, hw, hm⟩ := extra v ok.1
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
    (h : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ v < 12, ∃ w ∈ choices v, w ∈ m v := by
  intro v hv
  by_contra! bad
  have ss : (m v).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    simp only [List.mem_toFinset] at hw ⊢
    by_contra hn
    obtain ⟨hlt,hne⟩ := (h v hv).1 w hw
    exact bad w (by simpa [choices, hlt, hne] using hn) hw
  have lim : ∀ i : Fin 12, (base.getD i.val []).toFinset.card ≤ 2 := by decide +kernel
  exact (by decide : ¬ 3 ≤ 2) (((h v hv).2.trans (Finset.card_le_card ss)).trans (lim ⟨v,hv⟩))

def branch0 : Cert := .fork 9 [
  .leaf [0, 2, 5, 6, 9] [1, 3, 7, 8, 11],
  .leaf [1, 2, 5, 9] [0, 3, 6, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [] [],
  .leaf [0, 2, 4, 5, 6, 9] [1, 3, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 7, 9] [0, 3, 6, 11],
  .leaf [2, 5, 8, 9] [0, 3, 6, 11],
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [0, 3, 6, 11],
  .leaf [] []]

def branch1 : Cert := .fork 6 [
  .leaf [1, 2, 3, 5] [0, 4, 6, 11],
  .leaf [] [],
  .leaf [1, 3, 5, 7, 8] [0, 2, 4, 6, 9, 11],
  branch0,
  .leaf [1, 2, 3, 5] [0, 4, 6, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [1, 2, 3, 5] [0, 4, 6, 7, 8, 11],
  .leaf [1, 2, 3, 5] [0, 4, 6, 8, 11],
  .leaf [1, 2, 3, 5] [0, 4, 6, 9, 11],
  .leaf [1, 2, 3, 5] [0, 4, 6, 10, 11],
  .leaf [1, 2, 3, 5] [0, 4, 6, 11]]

def branch2 : Cert := .fork 9 [
  .leaf [0, 1, 2, 5, 9] [3, 7, 8, 11],
  .leaf [1, 2, 5, 9] [3, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 4, 5, 9] [3, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 11],
  .leaf [2, 5, 7, 9] [0, 1, 3, 11],
  .leaf [2, 5, 8, 9] [0, 1, 3, 11],
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [3, 7, 8, 11],
  .leaf [] []]

def branch3 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 7, 11],
  .leaf [] [],
  .leaf [] [],
  branch2,
  .leaf [0, 1, 4, 5] [2, 3, 7, 11],
  .leaf [1, 5] [2, 3, 7, 11],
  .leaf [1, 5, 6] [2, 3, 7, 11],
  .leaf [] [],
  .leaf [2, 3, 5, 7] [0, 1, 4, 8, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11]]

def branch4 : Cert := .fork 9 [
  .leaf [0, 1, 2, 5, 9] [3, 8, 11],
  .leaf [1, 2, 5, 9] [3, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 4, 5, 9] [3, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 7, 11],
  .leaf [2, 5, 7, 9] [3, 8, 11],
  .leaf [2, 5, 8, 9] [0, 1, 3, 7, 11],
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [3, 8, 11],
  .leaf [] []]

def branch5 : Cert := .fork 7 [
  .leaf [0, 1, 5, 7] [2, 3, 8, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [] [],
  branch4,
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [1, 5, 7] [2, 3, 8, 11],
  .leaf [1, 5, 6, 7] [2, 3, 8, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11]]

def branch6 : Cert := .fork 9 [
  .leaf [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10, 11],
  .leaf [1, 2, 5, 9] [0, 3, 6, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [] [],
  .leaf [0, 2, 4, 5, 6, 9] [1, 3, 7, 8, 10, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 7, 9] [0, 3, 6, 11],
  .leaf [2, 5, 8, 9] [0, 3, 6, 11],
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [0, 3, 6, 11],
  .leaf [] []]

def branch7 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 5, 7, 8] [2, 3, 4, 10, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 10, 11],
  .leaf [0, 2, 3, 5] [4, 10, 11],
  .leaf [5, 10] [0, 1, 2, 3, 11],
  .leaf [0, 2, 3, 5] [4, 6, 10, 11],
  .leaf [3, 5, 7, 8, 10] [0, 1, 2, 4, 9, 11],
  .leaf [3, 5, 8, 10] [0, 1, 2, 4, 9, 11],
  .leaf [0, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [4, 10, 11]]

def branch8 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5] [2, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11],
  .leaf [1, 5] [0, 3, 6, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 6, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 5, 8] [2, 3, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11]]

def branch9 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 5, 7] [2, 3, 4, 10, 11],
  .leaf [0, 1, 5, 7] [3, 4, 10, 11],
  .leaf [0, 2, 3, 5] [4, 10, 11],
  .leaf [2, 5, 10] [0, 1, 3, 7, 11],
  .leaf [0, 2, 3, 5] [4, 6, 10, 11],
  branch8,
  .leaf [0, 1, 5, 7] [2, 3, 4, 8, 10, 11],
  .leaf [0, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [4, 10, 11]]

def branch10 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5] [2, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11],
  .leaf [1, 5] [0, 3, 6, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 6, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 5, 8] [2, 3, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11]]

def branch11 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5, 7] [2, 4, 9, 10, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 10, 11],
  .leaf [0, 2, 3, 5] [4, 10, 11],
  .leaf [2, 5, 10] [0, 1, 3, 7, 11],
  .leaf [0, 2, 3, 5] [4, 6, 10, 11],
  branch10,
  .leaf [0, 1, 3, 5, 7] [2, 4, 8, 9, 10, 11],
  .leaf [0, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [4, 10, 11]]

def branch12 : Cert := .fork 7 [
  branch9,
  .leaf [0, 2, 3, 5] [1, 4, 7, 10, 11],
  .leaf [] [],
  branch11,
  .leaf [0, 2, 3, 5] [1, 4, 7, 10, 11],
  .leaf [1, 5, 7] [0, 3, 6, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 6, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [1, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 7, 10, 11]]

def branch13 : Cert := .fork 5 [
  .leaf [0, 5] [1, 2, 3, 4, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 3, 5] [1, 2, 4, 9, 10, 11],
  .leaf [4, 5] [0, 1, 2, 3, 11],
  .leaf [] [],
  .leaf [5, 6] [0, 1, 2, 3, 11],
  .leaf [0, 5, 7, 8] [1, 2, 3, 4, 10, 11],
  .leaf [0, 5, 8] [1, 2, 3, 4, 10, 11],
  .leaf [0, 3, 5, 9] [1, 2, 4, 10, 11],
  branch7,
  branch12]

def branch14 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 5, 7, 8] [2, 3, 4, 10, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 10, 11],
  .leaf [0, 2, 3, 5] [4, 10, 11],
  .leaf [5, 10] [0, 1, 2, 3, 11],
  .leaf [0, 2, 3, 5] [4, 6, 10, 11],
  .leaf [3, 5, 7, 8, 10] [0, 1, 2, 4, 9, 11],
  .leaf [3, 5, 8, 10] [0, 1, 2, 4, 9, 11],
  .leaf [0, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [4, 10, 11]]

def branch15 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5] [2, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11],
  .leaf [1, 5] [0, 3, 6, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 6, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 5, 8] [2, 3, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11]]

def branch16 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 5, 7] [2, 3, 4, 10, 11],
  .leaf [0, 1, 5, 7] [3, 4, 10, 11],
  .leaf [0, 2, 3, 5] [4, 10, 11],
  .leaf [2, 3, 5, 10] [0, 1, 4, 7, 11],
  .leaf [0, 2, 3, 5] [4, 6, 10, 11],
  branch15,
  .leaf [0, 1, 5, 7] [2, 3, 4, 8, 10, 11],
  .leaf [0, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [4, 10, 11]]

def branch17 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5] [2, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11],
  .leaf [1, 5] [0, 3, 6, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 6, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 5, 8] [2, 3, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 10, 11]]

def branch18 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5, 7] [2, 4, 9, 10, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 10, 11],
  .leaf [0, 2, 3, 5] [4, 10, 11],
  .leaf [2, 3, 5, 10] [0, 1, 4, 7, 8, 11],
  .leaf [0, 2, 3, 5] [4, 6, 10, 11],
  branch17,
  .leaf [0, 1, 3, 5, 7] [2, 4, 8, 9, 10, 11],
  .leaf [0, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [4, 10, 11]]

def branch19 : Cert := .fork 7 [
  branch16,
  .leaf [0, 2, 3, 5] [1, 4, 7, 10, 11],
  .leaf [] [],
  branch18,
  .leaf [0, 2, 3, 5] [1, 4, 7, 10, 11],
  .leaf [1, 5, 7] [0, 3, 6, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 6, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [1, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 7, 10, 11]]

def branch20 : Cert := .fork 5 [
  .leaf [0, 5] [1, 2, 3, 4, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 3, 5] [1, 2, 4, 9, 10, 11],
  .leaf [4, 5] [0, 1, 2, 3, 11],
  .leaf [] [],
  .leaf [5, 6] [0, 1, 2, 3, 11],
  .leaf [0, 5, 7, 8] [1, 2, 3, 4, 10, 11],
  .leaf [0, 5, 8] [1, 2, 3, 4, 10, 11],
  .leaf [0, 3, 5, 9] [1, 2, 4, 10, 11],
  branch14,
  branch19]

def branch21 : Cert := .fork 2 [
  .leaf [0, 2, 5] [1, 3, 4, 7, 8, 10, 11],
  .leaf [1, 2, 5] [0, 3, 6, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [2, 4, 5] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 6] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 7] [0, 3, 6, 10, 11],
  .leaf [2, 5, 8] [0, 3, 6, 10, 11],
  .leaf [] [],
  branch13,
  branch20]

def branch22 : Cert := .fork 11 [
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 11],
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 11],
  .leaf [0, 1, 5, 7, 8] [2, 9, 11],
  .leaf [] [],
  .leaf [] [],
  branch21,
  .leaf [2, 3, 4, 5] [0, 1, 6, 7, 8, 11],
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 11],
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 11],
  .leaf [0, 2, 3, 5] [9, 11],
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 10, 11],
  .leaf [] []]

def branch23 : Cert := .fork 4 [
  .leaf [] [],
  .leaf [0, 2, 5, 9, 10] [1, 3, 4, 7, 8, 11],
  .leaf [0, 1, 5, 7, 8] [2, 3, 4, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 11],
  .leaf [] [],
  branch22,
  .leaf [0, 2, 5, 9, 10] [1, 3, 4, 6, 7, 8, 11],
  .leaf [0, 2, 5, 9, 10] [3, 4, 7, 8, 11],
  .leaf [0, 2, 5, 9, 10] [3, 4, 8, 11],
  .leaf [0, 2, 3, 5] [4, 9, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [4, 11]]

def branch24 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 5, 7, 8] [2, 3, 4, 10, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11],
  .leaf [5, 10] [0, 1, 2, 3, 11],
  .leaf [0, 1, 2, 3, 5] [4, 6, 10, 11],
  .leaf [3, 5, 7, 8, 10] [0, 1, 2, 4, 9, 11],
  .leaf [3, 5, 8, 10] [0, 1, 2, 4, 9, 11],
  .leaf [0, 1, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11]]

def branch25 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5] [2, 4, 7, 9, 10, 11],
  .leaf [1, 4, 5] [0, 3, 6, 10, 11],
  .leaf [1, 5] [0, 3, 6, 10, 11],
  .leaf [1, 5, 6] [0, 3, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 5, 8] [2, 3, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11]]

def branch26 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 5, 7] [2, 3, 4, 10, 11],
  .leaf [0, 1, 5, 7] [3, 4, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11],
  .leaf [2, 5, 10] [0, 1, 3, 7, 11],
  .leaf [0, 1, 2, 3, 5] [4, 6, 10, 11],
  branch25,
  .leaf [0, 1, 5, 7] [2, 3, 4, 8, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11]]

def branch27 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5] [2, 4, 7, 9, 10, 11],
  .leaf [1, 4, 5] [0, 3, 6, 10, 11],
  .leaf [1, 5] [0, 3, 6, 10, 11],
  .leaf [1, 5, 6] [0, 3, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 5, 8] [2, 3, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11]]

def branch28 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5, 7] [2, 4, 9, 10, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11],
  .leaf [2, 5, 10] [0, 1, 3, 7, 11],
  .leaf [0, 1, 2, 3, 5] [4, 6, 10, 11],
  branch27,
  .leaf [0, 1, 3, 5, 7] [2, 4, 8, 9, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11]]

def branch29 : Cert := .fork 7 [
  branch26,
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [] [],
  branch28,
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [1, 5, 7] [0, 3, 6, 10, 11],
  .leaf [1, 5, 6, 7] [0, 3, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11]]

def branch30 : Cert := .fork 5 [
  .leaf [0, 5, 6] [1, 2, 3, 4, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 3, 5, 6] [1, 2, 4, 9, 10, 11],
  .leaf [4, 5] [0, 1, 2, 3, 11],
  .leaf [] [],
  .leaf [5, 6] [0, 1, 2, 3, 11],
  .leaf [0, 5, 6, 7, 8] [1, 2, 3, 4, 10, 11],
  .leaf [0, 5, 6, 8] [1, 2, 3, 4, 10, 11],
  .leaf [0, 3, 5, 6, 9] [1, 2, 4, 10, 11],
  branch24,
  branch29]

def branch31 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 5, 7, 8] [2, 3, 4, 10, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11],
  .leaf [5, 10] [0, 1, 2, 3, 11],
  .leaf [0, 1, 2, 3, 5] [4, 6, 10, 11],
  .leaf [3, 5, 7, 8, 10] [0, 1, 2, 4, 9, 11],
  .leaf [3, 5, 8, 10] [0, 1, 2, 4, 9, 11],
  .leaf [0, 1, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11]]

def branch32 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5] [2, 4, 7, 9, 10, 11],
  .leaf [1, 4, 5] [0, 3, 6, 10, 11],
  .leaf [1, 5] [0, 3, 6, 10, 11],
  .leaf [1, 5, 6] [0, 3, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 5, 8] [2, 3, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11]]

def branch33 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 5, 7] [2, 3, 4, 10, 11],
  .leaf [0, 1, 5, 7] [3, 4, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11],
  .leaf [2, 3, 5, 10] [0, 1, 4, 7, 11],
  .leaf [0, 1, 2, 3, 5] [4, 6, 10, 11],
  branch32,
  .leaf [0, 1, 5, 7] [2, 3, 4, 8, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11]]

def branch34 : Cert := .fork 1 [
  .leaf [0, 1, 5] [2, 3, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5] [2, 4, 7, 9, 10, 11],
  .leaf [1, 4, 5] [0, 3, 6, 10, 11],
  .leaf [1, 5] [0, 3, 6, 10, 11],
  .leaf [1, 5, 6] [0, 3, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 5, 8] [2, 3, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11]]

def branch35 : Cert := .fork 10 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 1, 3, 5, 7] [2, 4, 9, 10, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11],
  .leaf [2, 3, 5, 10] [0, 1, 4, 7, 8, 11],
  .leaf [0, 1, 2, 3, 5] [4, 6, 10, 11],
  branch34,
  .leaf [0, 1, 3, 5, 7] [2, 4, 8, 9, 10, 11],
  .leaf [0, 1, 2, 3, 5] [4, 9, 10, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 5] [4, 10, 11]]

def branch36 : Cert := .fork 7 [
  branch33,
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [] [],
  branch35,
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [1, 5, 7] [0, 3, 6, 10, 11],
  .leaf [1, 5, 6, 7] [0, 3, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11]]

def branch37 : Cert := .fork 5 [
  .leaf [0, 5, 6] [1, 2, 3, 4, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 3, 5, 6] [1, 2, 4, 9, 10, 11],
  .leaf [4, 5] [0, 1, 2, 3, 11],
  .leaf [] [],
  .leaf [5, 6] [0, 1, 2, 3, 11],
  .leaf [0, 5, 6, 7, 8] [1, 2, 3, 4, 10, 11],
  .leaf [0, 5, 6, 8] [1, 2, 3, 4, 10, 11],
  .leaf [0, 3, 5, 6, 9] [1, 2, 4, 10, 11],
  branch31,
  branch36]

def branch38 : Cert := .fork 2 [
  .leaf [0, 2, 5, 6] [1, 3, 4, 7, 8, 10, 11],
  .leaf [1, 2, 5] [0, 3, 6, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [2, 4, 5] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 6] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 7] [0, 3, 6, 10, 11],
  .leaf [2, 5, 8] [0, 3, 6, 10, 11],
  .leaf [] [],
  branch30,
  branch37]

def branch39 : Cert := .fork 11 [
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 11],
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 11],
  .leaf [0, 1, 5, 7, 8] [2, 9, 11],
  .leaf [] [],
  .leaf [] [],
  branch38,
  .leaf [2, 3, 4, 5] [0, 1, 6, 7, 8, 11],
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 11],
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 11],
  .leaf [0, 1, 2, 3, 5] [9, 11],
  .leaf [2, 3, 4, 5] [0, 1, 7, 8, 10, 11],
  .leaf [] []]

def branch40 : Cert := .fork 4 [
  .leaf [] [],
  .leaf [0, 2, 5, 9, 10] [1, 3, 4, 7, 8, 11],
  .leaf [0, 1, 5, 7, 8] [2, 3, 4, 11],
  .leaf [0, 1, 5, 7, 8] [3, 4, 11],
  .leaf [] [],
  branch39,
  .leaf [0, 2, 5, 9, 10] [1, 3, 4, 6, 7, 8, 11],
  .leaf [0, 2, 5, 9, 10] [3, 4, 7, 8, 11],
  .leaf [0, 2, 5, 9, 10] [3, 4, 8, 11],
  .leaf [0, 1, 2, 3, 5] [4, 9, 11],
  .leaf [] [],
  .leaf [0, 1, 2, 3, 5] [4, 11]]

def branch41 : Cert := .fork 0 [
  .leaf [] [],
  .leaf [] [],
  .leaf [1, 3, 5, 7, 8, 10] [0, 2, 4, 9, 11],
  .leaf [1, 2, 5, 9, 10] [0, 3, 11],
  .leaf [1, 2, 3, 5, 10] [0, 4, 11],
  branch23,
  .leaf [] [],
  .leaf [1, 2, 3, 5, 10] [0, 4, 7, 8, 11],
  .leaf [1, 2, 3, 5, 10] [0, 4, 8, 11],
  .leaf [1, 2, 3, 5, 10] [0, 4, 9, 11],
  branch40,
  .leaf [1, 2, 3, 5, 10] [0, 4, 11]]

def branch42 : Cert := .fork 9 [
  .leaf [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10, 11],
  .leaf [1, 2, 5, 9] [0, 3, 6, 10, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [] [],
  .leaf [0, 2, 4, 5, 6, 9] [1, 3, 7, 8, 10, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 7, 9] [0, 3, 6, 10, 11],
  .leaf [2, 5, 8, 9] [0, 3, 6, 10, 11],
  .leaf [] [],
  branch41,
  .leaf [] []]

def branch43 : Cert := .fork 6 [
  .leaf [1, 2, 3, 5, 10] [0, 4, 6, 11],
  .leaf [] [],
  .leaf [1, 3, 5, 7, 8, 10] [0, 2, 4, 6, 9, 11],
  branch6,
  .leaf [1, 2, 3, 5, 10] [0, 4, 6, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [1, 2, 3, 5, 10] [0, 4, 6, 7, 8, 11],
  .leaf [1, 2, 3, 5, 10] [0, 4, 6, 8, 11],
  .leaf [1, 2, 3, 5, 10] [0, 4, 6, 9, 11],
  branch42,
  .leaf [1, 2, 3, 5, 10] [0, 4, 6, 11]]

def branch44 : Cert := .fork 3 [
  .leaf [] [],
  branch1,
  .leaf [2, 3, 5] [0, 1, 4, 7, 8, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [2, 3, 5] [0, 1, 4, 7, 8, 11],
  .leaf [2, 3, 5, 6] [0, 1, 4, 7, 8, 11],
  branch3,
  branch5,
  .leaf [0, 1, 5, 7, 8] [3, 9, 11],
  branch43,
  .leaf [0, 1, 5, 7, 8] [3, 11]]

def branch45 : Cert := .fork 1 [
  .leaf [2, 5, 7, 9] [0, 1, 3, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [2, 5, 7, 9] [0, 1, 3, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [1, 5] [0, 2, 3, 6, 7, 11],
  .leaf [2, 5, 7, 9] [0, 1, 3, 6, 11],
  .leaf [] [],
  .leaf [1, 5, 8] [0, 2, 3, 6, 7, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11]]

def branch46 : Cert := .fork 1 [
  .leaf [2, 5, 8, 9] [0, 1, 3, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [2, 5, 8, 9] [0, 1, 3, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [1, 5] [0, 2, 3, 6, 7, 11],
  .leaf [2, 5, 8, 9] [0, 1, 3, 6, 11],
  .leaf [] [],
  .leaf [1, 5, 8] [0, 2, 3, 6, 7, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11]]

def branch47 : Cert := .fork 9 [
  .leaf [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10, 11],
  .leaf [1, 2, 5, 9] [0, 3, 6, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [] [],
  .leaf [1, 2, 4, 5, 9, 10] [0, 3, 6, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 7, 8, 11],
  branch45,
  branch46,
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [0, 3, 6, 7, 8, 11],
  .leaf [] []]

def branch48 : Cert := .fork 7 [
  .leaf [2, 5, 8, 9] [0, 1, 3, 7, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [2, 5, 8, 9] [0, 1, 3, 7, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [1, 5, 7] [0, 2, 3, 6, 8, 11],
  .leaf [2, 5, 8, 9] [0, 1, 3, 6, 7, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11]]

def branch49 : Cert := .fork 9 [
  .leaf [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10, 11],
  .leaf [1, 2, 5, 9] [0, 3, 6, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [] [],
  .leaf [1, 2, 4, 5, 9, 10] [0, 3, 6, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 7, 9] [0, 3, 6, 8, 11],
  branch48,
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [0, 3, 6, 8, 11],
  .leaf [] []]

def branch50 : Cert := .fork 6 [
  .leaf [1, 5, 7, 8] [0, 3, 6, 11],
  .leaf [] [],
  .leaf [1, 5, 7, 8] [0, 2, 3, 6, 11],
  .leaf [1, 5, 7, 8] [0, 3, 6, 11],
  .leaf [1, 5, 7, 8] [0, 3, 4, 6, 11],
  .leaf [] [],
  .leaf [] [],
  branch47,
  branch49,
  .leaf [1, 5, 7, 8] [0, 3, 6, 9, 11],
  .leaf [1, 5, 7, 8] [0, 3, 6, 10, 11],
  .leaf [1, 5, 7, 8] [0, 3, 6, 11]]

def branch51 : Cert := .fork 9 [
  .leaf [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10, 11],
  .leaf [1, 2, 5, 9] [0, 3, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 11],
  .leaf [] [],
  .leaf [1, 2, 4, 5, 9, 10] [0, 3, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 11],
  .leaf [2, 5, 7, 9] [0, 1, 3, 11],
  .leaf [2, 5, 8, 9] [0, 1, 3, 11],
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [0, 3, 7, 8, 11],
  .leaf [] []]

def branch52 : Cert := .fork 9 [
  .leaf [0, 2, 5, 6, 9] [1, 3, 4, 10, 11],
  .leaf [1, 2, 5, 9] [0, 3, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 11],
  .leaf [] [],
  .leaf [1, 2, 4, 5, 9, 10] [0, 3, 7, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 11],
  .leaf [2, 5, 7, 9] [0, 1, 3, 11],
  .leaf [2, 5, 8, 9] [0, 1, 3, 11],
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [0, 3, 7, 8, 11],
  .leaf [] []]

def branch53 : Cert := .fork 1 [
  branch51,
  .leaf [] [],
  .leaf [] [],
  branch52,
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [1, 5] [0, 2, 3, 7, 11],
  .leaf [1, 5, 6] [0, 2, 3, 7, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5, 7] [1, 4, 6, 8, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 10, 11]]

def branch54 : Cert := .fork 7 [
  .leaf [2, 5, 8, 9] [0, 1, 3, 7, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [] [],
  .leaf [2, 5, 8, 9] [0, 1, 3, 7, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [1, 5, 7] [0, 2, 3, 8, 11],
  .leaf [1, 5, 6, 7] [0, 2, 3, 8, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 10, 11]]

def branch55 : Cert := .fork 9 [
  .leaf [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10, 11],
  .leaf [1, 2, 5, 9] [0, 3, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [] [],
  .leaf [1, 2, 4, 5, 9, 10] [0, 3, 8, 11],
  .leaf [2, 5, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 6, 9] [0, 1, 3, 7, 8, 11],
  .leaf [2, 5, 7, 9] [0, 3, 8, 11],
  branch54,
  .leaf [] [],
  .leaf [1, 2, 5, 9, 10] [0, 3, 8, 11],
  .leaf [] []]

def branch56 : Cert := .fork 0 [
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5] [1, 4, 6, 7, 8, 10, 11],
  .leaf [0, 2, 3, 5] [1, 4, 6, 7, 8, 10, 11],
  .leaf [1, 5, 6, 7, 8] [0, 3, 4, 11],
  .leaf [0, 2, 3, 5] [1, 4, 6, 7, 8, 10, 11],
  .leaf [] [],
  branch53,
  branch55,
  .leaf [1, 5, 6, 7, 8] [0, 3, 9, 11],
  .leaf [1, 5, 6, 7, 8] [0, 3, 10, 11],
  .leaf [1, 5, 6, 7, 8] [0, 3, 11]]

def branch57 : Cert := .fork 8 [
  branch44,
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 8, 10, 11],
  .leaf [] [],
  .leaf [] [],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 8, 10, 11],
  branch50,
  branch56,
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 8, 10, 11],
  .leaf [] [],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 8, 9, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 8, 10, 11],
  .leaf [0, 2, 3, 5, 6] [1, 4, 7, 8, 10, 11]]

def certificate := branch57

theorem verified : check 13 (fun v => base.getD v []) certificate = true := by decide +kernel

end PEqualNP.Outside.L_lib_28870

open PEqualNP.Outside.L_lib_28870

theorem PEqualNP.Outside.L_lib_28870 : (let N : List (List ℕ) := [[1, 6], [2, 7], [3, 9], [0, 4], [0, 10], [1, 2], [1, 5], [2, 8], [2, 3], [3, 11], [0, 1], [3, 4]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change (∀ v : ℕ, v < 12 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧ _) at h
  apply sound _ (fun v => base.getD v []) (fun v => M.getD v []) certificate
  · intro v w hw
    by_cases hv : v < 12
    · exact (h v hv).1 w hw
    · have hn : base.length ≤ v := by change 12 ≤ v; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at hw
  · exact extras _ (fun v hv => (h v hv).2)
  · exact verified

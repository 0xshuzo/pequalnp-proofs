import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

open Finset

namespace PEqualNP.Outside.L_lib_24458

private lemma telescope (k : ℕ) (p : Fin (k + 1) → ZMod 3) :
    (∑ i : Fin k, (p i.succ - p i.castSucc)) = p (Fin.last k) - p 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let q : Fin (k + 1) → ZMod 3 := fun i => p i.succ
    rw [Fin.sum_univ_succ]
    change (q 0 - p 0) + (∑ i : Fin k, (q i.succ - q i.castSucc)) =
      q (Fin.last k) - p 0
    rw [ih q]
    abel

private def walkWeight {V : Type} {G : SimpleGraph V} (y : V → V → ZMod 3)
    {u v : V} : G.Walk u v → ZMod 3
  | .nil => 0
  | @SimpleGraph.Walk.cons _ _ a b _ _ p => y a b + walkWeight y p

private lemma weight_indexed {V : Type} {G : SimpleGraph V} (y : V → V → ZMod 3)
    {u v : V} (p : G.Walk u v) :
    (∑ i : Fin p.length, y (p.getVert i.val) (p.getVert (i.val + 1))) = walkWeight y p := by
  induction p with
  | nil =>
    apply Finset.sum_eq_zero
    intro i _
    exact Fin.elim0 i
  | @cons a b c e p ih =>
    rw [SimpleGraph.Walk.length_cons, Fin.sum_univ_succ]
    change y a (p.getVert 0) +
      (∑ i : Fin p.length, y (p.getVert i.val) (p.getVert (i.val + 1))) =
      y a b + walkWeight y p
    rw [SimpleGraph.Walk.getVert_zero, ih]

private lemma weight_append {V : Type} {G : SimpleGraph V} (y : V → V → ZMod 3)
    {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    walkWeight y (p.append q) = walkWeight y p + walkWeight y q := by
  induction p with
  | nil => simp [walkWeight]
  | cons e p ih => simp [SimpleGraph.Walk.cons_append, walkWeight, ih, add_assoc]

private lemma weight_reverse {V : Type} {G : SimpleGraph V} (y : V → V → ZMod 3)
    (hanti : ∀ ⦃u v⦄, G.Adj u v → y v u = -y u v)
    {a b : V} (p : G.Walk a b) : walkWeight y p.reverse = -walkWeight y p := by
  induction p with
  | nil => simp [walkWeight]
  | cons e p ih =>
    rw [SimpleGraph.Walk.reverse_cons, weight_append, ih]
    simp only [walkWeight, add_zero, hanti e]
    abel

private lemma edge_balance {V : Type} {G : SimpleGraph V} (y : V → V → ZMod 3)
    (hanti : ∀ ⦃u v⦄, G.Adj u v → y v u = -y u v)
    (hzero : ∀ {a : V} (p : G.Walk a a), walkWeight y p = 0)
    {r s u v : V} (p : G.Walk r u) (q : G.Walk s v) (hrs : r = s) (e : G.Adj u v) :
    walkWeight y p + y u v = walkWeight y q := by
  subst s
  have hz := hzero ((p.append (.cons e .nil)).append q.reverse)
  rw [weight_append, weight_append, weight_reverse y hanti] at hz
  apply sub_eq_zero.mp
  simpa only [walkWeight, add_zero, sub_eq_add_neg] using hz

end PEqualNP.Outside.L_lib_24458

open PEqualNP.Outside.L_lib_24458

theorem PEqualNP.Outside.L_lib_24458 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ u v, adj u v = adj v u) →
    ((∃ c : Fin n → ZMod 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
    ∃ y : Fin n → Fin n → ZMod 3, (∀ u v, adj u v = true → y u v ≠ 0 ∧ y v u = - y u v) ∧
      ∀ (k : ℕ) (p : Fin (k + 1) → Fin n), (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) →
        p 0 = p (Fin.last k) → ∑ i : Fin k, y (p i.castSucc) (p i.succ) = 0) := by
  classical
  intro n adj hs
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u v => c v - c u, ?_, ?_⟩
    · intro u v h
      refine ⟨fun hz => hc u v h (sub_eq_zero.mp hz).symm, ?_⟩
      rw [neg_sub]
    · intro k p _ hp
      change (∑ i : Fin k, ((c ∘ p) i.succ - (c ∘ p) i.castSucc)) = 0
      rw [telescope k (c ∘ p)]
      simp [Function.comp_apply, hp]
  · rintro ⟨y, hy, hclosed⟩
    have hn (u : Fin n) : adj u u ≠ true := by
      intro hu
      have hz := hclosed 1 (fun _ => u) (fun _ => hu) rfl
      exact (hy u u hu).1 (by simpa using hz)
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u v => adj u v = true
        symm := by
          constructor
          intro u v h
          exact (hs v u).trans h
        loopless := ⟨hn⟩ }
    have hanti {u v : Fin n} (h : G.Adj u v) : y v u = -y u v := (hy u v h).2
    have hzero {u : Fin n} (p : G.Walk u u) : walkWeight y p = 0 := by
      have hz := hclosed p.length (fun i => p.getVert i.val)
        (fun i => p.adj_getVert_succ i.isLt) (by simp)
      exact (weight_indexed y p).symm.trans hz
    let root (u : Fin n) : Fin n := Quot.out (G.connectedComponentMk u)
    have hr (u : Fin n) : G.Reachable (root u) u := by
      apply SimpleGraph.ConnectedComponent.exact
      exact Quot.out_eq (G.connectedComponentMk u)
    let p (u : Fin n) : G.Walk (root u) u := Classical.choice (hr u)
    refine ⟨fun u => walkWeight y (p u), ?_⟩
    intro u v huv heq
    have e : G.Adj u v := huv
    have hroots : root u = root v :=
      congrArg (fun cc : G.ConnectedComponent => Quot.out cc)
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e)
    have hb := edge_balance (G := G) y (fun {a b} h => @hanti a b h)
      (fun {a} w => @hzero a w) (p u) (p v) hroots e
    change walkWeight y (p u) = walkWeight y (p v) at heq
    apply (hy u v huv).1
    apply add_left_cancel (a := walkWeight y (p u))
    simpa only [add_zero, ← heq] using hb

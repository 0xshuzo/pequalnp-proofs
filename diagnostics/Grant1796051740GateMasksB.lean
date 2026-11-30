import PEqualNP.Defs

namespace GateMasks
open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

structure Invariant (a b n : Nat) (A : Finset Nat) (x y : List Bool) : Prop where
  len : x.length = y.length
  bound : n ≤ x.length
  agree : ∀ i, i ≠ a → i ≠ b → x.getD i false = y.getD i false
  mask : ∀ j ∈ A, j < n ∧ x.getD j false = false ∧ y.getD j false = false

def Covered (a b : Nat) (A : Finset Nat) (g : Gate) : Prop :=
  ∀ i ∈ g.inputs, i = a ∨ i = b → ∃ j ∈ A, g.op = .and ∧
    (g.inputs = [i,j] ∨ g.inputs = [j,i])

lemma result {a b n A x y} (h : Invariant a b n A x y) (g : Gate)
    (cov : Covered a b A g) :
    g.op.eval (g.inputs.map fun i => x.getD i false) =
    g.op.eval (g.inputs.map fun i => y.getD i false) := by
  classical
  by_cases hit : ∃ i ∈ g.inputs, i = a ∨ i = b
  · obtain ⟨i,hi,hs⟩ := hit
    obtain ⟨j,hj,op,ij|ji⟩ := cov i hi hs
    · have hx : x[j]?.getD false = false := by simpa only [List.getD_eq_getElem?_getD] using (h.mask j hj).2.1
      have hy : y[j]?.getD false = false := by simpa only [List.getD_eq_getElem?_getD] using (h.mask j hj).2.2
      simp [op,ij,GateOp.eval,hx,hy]
    · have hx : x[j]?.getD false = false := by simpa only [List.getD_eq_getElem?_getD] using (h.mask j hj).2.1
      have hy : y[j]?.getD false = false := by simpa only [List.getD_eq_getElem?_getD] using (h.mask j hj).2.2
      simp [op,ji,GateOp.eval,hx,hy]
  · apply congrArg g.op.eval
    apply List.map_congr_left
    intro i hi
    exact h.agree i (fun e => hit ⟨i,hi,Or.inl e⟩) (fun e => hit ⟨i,hi,Or.inr e⟩)

lemma propagate {a b n A x y} (h : Invariant a b n A x y) (g : Gate)
    (cov : Covered a b A g) : Invariant a b n A (step x g) (step y g) := by
  have E := result h g cov
  simp only [List.getD_eq_getElem?_getD] at E
  have H := h.len
  have B := h.bound
  constructor
  · simp [step,H]
  · simp [step]; omega
  · intro i ia ib
    by_cases lo : i < x.length
    · have ly : i < y.length := H ▸ lo
      simpa only [step,List.getD_eq_getElem?_getD,List.getElem?_append_left lo,
        List.getElem?_append_left ly] using h.agree i ia ib
    · have rx : x.length ≤ i := by omega
      have ry : y.length ≤ i := by omega
      simp only [step,List.getD_eq_getElem?_getD,List.getElem?_append_right rx,
        List.getElem?_append_right ry,H,E]
  · intro j hj
    obtain ⟨lt,hx,hy⟩ := h.mask j hj
    have lx : j<x.length := by omega
    have ly : j<y.length := by omega
    exact ⟨lt,by simpa only [step,List.getD_eq_getElem?_getD,List.getElem?_append_left lx] using hx,
      by simpa only [step,List.getD_eq_getElem?_getD,List.getElem?_append_left ly] using hy⟩

theorem physical {a b n A} (L : List Gate) (allCov : ∀ g ∈ L, Covered a b A g)
    (x y : List Bool) (h : Invariant a b n A x y) :
    Invariant a b n A (L.foldl step x) (L.foldl step y) := by
  induction L generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun t ht => allCov t (List.mem_cons_of_mem g ht)) _ _
      (propagate h g (allCov g (List.mem_cons_self ..)))
end GateMasks

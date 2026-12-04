import PEqualNP.Defs

namespace PEqualNP.Outside.HeawoodRisingLeaves
inductive Tree (α : Type*) where
  | pos (i : α)
  | neg (i : α)
  | both (a b : Tree α)
  | either (a b : Tree α)

namespace Tree
variable {α : Type*}
def eval (x : α → Prop) : Tree α → Prop
  | .pos i => x i
  | .neg i => ¬x i
  | .both a b => eval x a ∧ eval x b
  | .either a b => eval x a ∨ eval x b

def tickets (positive : Bool) : Tree α → List α
  | .pos i => if positive then [i] else []
  | .neg i => if positive then [] else [i]
  | .both a b | .either a b => tickets positive a ++ tickets positive b

def binaries : Tree α → Nat
  | .pos _ | .neg _ => 0
  | .both a b | .either a b => binaries a + binaries b + 1

theorem leaf_count (t : Tree α) : (tickets true t).length + (tickets false t).length = binaries t + 1 := by
  induction t with
  | pos i => rfl
  | neg i => rfl
  | both a b ih jh => simp only [tickets,binaries,List.length_append]; omega
  | either a b ih jh => simp only [tickets,binaries,List.length_append]; omega

theorem move (t : Tree α) (x y : α → Prop)
    (hp : ∀ i ∈ tickets true t, x i → y i)
    (hn : ∀ i ∈ tickets false t, y i → x i) : eval x t → eval y t := by
  induction t with
  | pos i => exact hp i (by simp [tickets])
  | neg i => exact fun h k => h (hn i (by simp [tickets]) k)
  | both a b ih jh =>
    exact fun h => ⟨ih (fun i hi => hp i (List.mem_append_left _ hi))
      (fun i hi => hn i (List.mem_append_left _ hi)) h.1,
      jh (fun i hi => hp i (List.mem_append_right _ hi))
      (fun i hi => hn i (List.mem_append_right _ hi)) h.2⟩
  | either a b ih jh =>
    exact Or.imp (ih (fun i hi => hp i (List.mem_append_left _ hi))
      (fun i hi => hn i (List.mem_append_left _ hi)))
      (jh (fun i hi => hp i (List.mem_append_right _ hi))
      (fun i hi => hn i (List.mem_append_right _ hi)))

/-- On every rising example in monotone supplied wires, a positive leaf must change.
If the signed tree has a negative leaf, the binary-site count bounds the whole positive list. -/
theorem rising {X : Type*} [Preorder X] (t : Tree α) (signals : α → X → Prop)
    (mon : ∀ i, Monotone (signals i)) (hasNeg : (tickets false t).length > 0) :
    (tickets true t).length ≤ binaries t ∧
    ∀ x y : X, x ≤ y → ¬eval (fun i => signals i x) t → eval (fun i => signals i y) t →
       ∃ i ∈ tickets true t, ¬signals i x ∧ signals i y := by
  classical
  refine ⟨by have := leaf_count t; omega,?_⟩
  intro x y le off on
  by_contra absent
  apply off
  apply move t (fun i => signals i y) (fun i => signals i x) _ _ on
  · intro i hi hy
    by_contra hx
    exact absent ⟨i,hi,hx,hy⟩
  · intro i _ hx
    exact mon i le hx
end Tree

/-- An intersecting nonempty family of edges in a bipartite graph has a common endpoint. -/
theorem common_endpoint {α β : Type*} (B : Set (α × β)) (ne : B.Nonempty)
    (touch : ∀ e ∈ B, ∀ e' ∈ B, e.1 = e'.1 ∨ e.2 = e'.2) :
    (∃ a : α, ∀ e ∈ B, e.1 = a) ∨ ∃ b : β, ∀ e ∈ B, e.2 = b := by
  classical
  obtain ⟨p,hp⟩ := ne
  by_cases all : ∀ e ∈ B, e.1 = p.1
  · exact Or.inl ⟨_,all⟩
  push_neg at all
  obtain ⟨q,hq,neq⟩ := all
  have same := (touch q hq p hp).resolve_left neq
  refine Or.inr ⟨p.2,?_⟩
  intro e he
  by_contra miss
  have first := (touch e he p hp).resolve_right miss
  have other := (touch e he q hq).resolve_right (fun h => miss (h.trans same))
  exact neq (other.symm.trans first)
end PEqualNP.Outside.HeawoodRisingLeaves

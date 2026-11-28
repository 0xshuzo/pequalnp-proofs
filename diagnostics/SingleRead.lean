import PEqualNP.Defs

namespace PEqualNP.Outside.Read9838

structure Stage (X : Type) where
  gate : Bool → Bool → Bool
  side : X → Bool

def ev {X : Type} : List (Stage X) → X → Bool → Bool
  | [], _, b => b
  | s :: ss, x, b => s.gate (ev ss x b) (s.side x)

def active {X : Type} (s : Stage X) (x : X) : Prop :=
  s.gate false (s.side x) ≠ s.gate true (s.side x)

theorem xorPath {X : Type} (ss : List (Stage X)) (x : X) :
    ev ss x false ≠ ev ss x true ↔ ∀ s ∈ ss, active s x := by
  induction ss with
  | nil => simp [ev]
  | cons s ss ih =>
    simp only [ev,List.forall_mem_cons,← ih,active]
    cases a : ev ss x false <;> cases b : ev ss x true <;> simp [a,b,ne_comm]

/-- If each sibling on a unique path sees the same local data as it does
on at least one sensitive row, the present row must be sensitive as well. -/
theorem splice {X : Type} (ss : List (Stage X)) (x : X)
    (examples : ∀ s ∈ ss, ∃ y, s.side x=s.side y ∧ ev ss y false ≠ ev ss y true) :
    ev ss x false ≠ ev ss x true := by
  apply (xorPath ss x).2
  intro s hs
  obtain ⟨y,eq,hy⟩ := examples s hs
  have ha := (xorPath ss y).1 hy s hs
  simpa only [active,eq] using ha

/-- Every private selector in a circuit with arbitrary gate tables and a unique
path to the root has a sibling cone seeing every neighbor. -/
theorem neighborhood {V : Type} [DecidableEq V] (N : Finset V)
    (ss : List (Stage (V → Bool))) (visible : Stage (V → Bool) → Finset V)
    (depends : ∀ s ∈ ss, ∀ x y, (∀ v ∈ visible s, x v=y v) → s.side x=s.side y)
    (off : ev ss (fun _ => false) false = ev ss (fun _ => false) true)
    (on : ∀ v ∈ N, ev ss (fun p => decide (p=v)) false ≠ ev ss (fun p => decide (p=v)) true) :
    ∃ s ∈ ss, N ⊆ visible s := by
  classical
  by_contra none
  apply (splice ss (fun _ => false) ?_) off
  intro s hs
  have hnot : ¬ N ⊆ visible s := fun h => none ⟨s,hs,h⟩
  obtain ⟨v,hN,hv⟩ := Finset.not_subset.mp hnot
  refine ⟨fun p => decide (p=v),depends s hs _ _ ?_,on v hN⟩
  intro p hp
  have ne : p≠v := fun e => hv (e ▸ hp)
  simp [ne]

end PEqualNP.Outside.Read9838

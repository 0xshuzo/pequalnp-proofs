import PEqualNP.Defs

namespace Grant1796044508.Guard
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sibling values on the private path through an isolated component. -/
inductive Path (V : Type*) where
 | leaf
 | step (isAnd : Bool) (sibling : Finset V → Bool) (below : Path V)

def value (X : Finset V) (b : Bool) : Path V → Bool
 | .leaf => b
 | .step op f r => if op then (value X b r && f X) else (value X b r || f X)

def guards : Path V → List (Finset V → Bool)
 | .leaf => []
 | .step op f r => if op then f :: guards r else guards r

theorem swapValue (X : Finset V) (p : Path V) :
 value X true p = (value X false p || (guards p).all (fun f => f X)) := by
 induction p with
 | leaf => rfl
 | step op f p ih =>
   cases op <;> simp only [value,guards,if_true,if_false,Bool.false_eq_true,List.all_cons,ih]
     <;> cases value X false p <;> cases f X <;> cases (guards p).all (fun g => g X) <;> rfl

def hits (N X : Finset V) : Prop := ∃ a ∈ N, a ∈ X

theorem bitDecoder (d : Bool → Bool) {lo hi : Bool} (grow : lo = true → hi = true)
    (off : d lo = false) (on : d hi = true) :
    lo = false ∧ hi = true ∧ d false = false ∧ d true = true := by
  cases lo <;> cases hi <;> simp_all

/-- Other private inputs are held low in the path. At the complement of N,
another private input makes the outer decoder sensitive to its one imported
bit. The resulting actual guard computes all of N on the unrestricted chart. -/
theorem exactGuard (N : Finset V) (p : Path V) (decode : Finset V → Bool → Bool)
    (inc : ∀ g ∈ guards p, ∀ X Y : Finset V, X ⊆ Y → g X=true → g Y=true)
    (down : ∀ X, decode X (value X false p)=false)
    (up : ∀ X, decode X (value X true p)=true ↔ hits N X)
    (nd : ∃ b, (value (Finset.univ \ N) false p=true → b=true) ∧
      decode (Finset.univ \ N) b = true) :
    ∃ g ∈ guards p, ∀ X, g X = true ↔ hits N X := by
  classical
  let Z := Finset.univ \ N
  have gray : ¬hits N Z := by
    rintro ⟨v,n,vz⟩
    exact (Finset.mem_sdiff.mp vz).2 n
  obtain ⟨b,mono,lit⟩ := nd
  have obj := bitDecoder (decode Z) mono (down Z) lit
  have shut : value Z true p = false := by
    cases h : value Z true p with
    | false => rfl
    | true => exact False.elim (gray ((up Z).mp (by rw [h]; exact obj.2.2.2)))
  have no : ¬ ∀ f ∈ guards p, f Z=true := by
    intro allOn
    have eq : (guards p).all (fun f => f Z) = true := List.all_eq_true.mpr allOn
    rw [swapValue,eq,Bool.or_true] at shut
    contradiction
  push_neg at no
  obtain ⟨g,mem,off⟩ := no
  refine ⟨g,mem, fun X => ⟨?_,?_⟩⟩
  · intro h
    by_contra bad
    have sub : X ⊆ Z := by
      intro v vX
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,fun vN => bad ⟨v,vN,vX⟩⟩
    have impossible := inc g mem X Z sub h
    simp_all
  · intro h
    have growth : value X false p=true → value X true p=true := by
      intro low
      rw [swapValue,low,Bool.true_or]
    have obj' := bitDecoder (decode X) growth (down X) ((up X).mpr h)
    have high := obj'.2.1
    rw [swapValue,obj'.1,Bool.false_or] at high
    exact List.all_eq_true.mp high g mem
end Grant1796044508.Guard

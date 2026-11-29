import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17599
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.GenericRejection PEqualNP.HeptadCover

abbrev I := Fin 13
abbrev Flag := { e : I × I // e.1 ∈ singerLines3 e.2 }
abbrev Row := {q : Finset I // IsQuadrangle singerLines3 q}
def positive (e : Flag) := incidenceInput {e.val.1} {e.val.2}
def negative (q : Row) := incidenceInput q.val (missLines singerLines3 q.val)
def marks : Finset ℕ := Finset.Ico 13 26
def initialDeg : List ℕ := (List.range 26).map (fun i => if i ∈ marks then 1 else 0)
def value (g : Gate) (A : List Bool) := g.op.eval (g.inputs.map (fun i => A.getD i false))
def clipped : Option Flag → Gate
  | none => ⟨.or, []⟩
  | some e => ⟨.and, [e.val.1.val, 13+e.val.2.val]⟩
def legal (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

theorem clip_legal (o : Option Flag) : legal (clipped o) := by
  cases o <;> simp [clipped, legal]

theorem clip_prefix (o : Option Flag) (A t : List Bool) (h : A.length=26) :
    value (clipped o) (A ++ t) = value (clipped o) A := by
  cases o with
  | none => rfl
  | some e =>
    have hi : e.val.1.val < A.length := by rw [h]; have := e.val.1.isLt; omega
    have hj : 13+e.val.2.val < A.length := by rw [h]; have := e.val.2.isLt; omega
    simp only [clipped, value, List.map_cons, List.map_nil,
      List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj]

theorem clip_positive (o : Option Flag) (f : Flag) :
    value (clipped o) (positive f) = decide (o = some f) := by
  revert f o
  decide +kernel

theorem clip_negative (o : Option Flag) (q : Row) :
    value (clipped o) (negative q) = false := by
  cases o with
  | none => rfl
  | some e =>
    obtain ⟨⟨p,l⟩,hp⟩ := e
    have hi : p.val < (List.ofFn (fun i : I => decide (i ∈ q.val))).length := by simpa using p.isLt
    have hj : (List.ofFn (fun i : I => decide (i ∈ q.val))).length ≤ 13+l.val := by simp
    have eq : 13+l.val - (List.ofFn (fun i : I => decide (i ∈ q.val))).length = l.val := by simp
    simp only [clipped, value, negative, incidenceInput, List.map_cons, List.map_nil,
      List.getD_append _ _ _ _ hi, List.getD_append_right _ _ _ _ hj, eq, GateOp.eval]
    by_cases h : p ∈ q.val
    · have off : l ∉ missLines singerLines3 q.val := by
        intro hl
        have hd := (Finset.mem_filter.mp hl).2
        exact Finset.disjoint_left.mp hd hp h
      simp [List.getD_eq_getElem?_getD, h, off, p.isLt, l.isLt]
    · simp [List.getD_eq_getElem?_getD, h, p.isLt]

theorem clip_degree (o : Option Flag) (t : List ℕ) : (clipped o).lineDegree (initialDeg ++ t) ≤ 1 := by
  cases o with
  | none => decide
  | some e =>
    have hi : e.val.1.val < initialDeg.length := by simpa [initialDeg] using (show e.val.1.val < 26 by have := e.val.1.isLt; omega)
    have hj : 13+e.val.2.val < initialDeg.length := by simpa [initialDeg] using (show 13+e.val.2.val < 26 by have := e.val.2.isLt; omega)
    have base : ∀ a b : I, (initialDeg.getD a.val 0) + (initialDeg.getD (13+b.val) 0) ≤ 1 := by decide +kernel
    simpa [clipped, Gate.lineDegree, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hj] using base e.val.1 e.val.2

end PEqualNP.Outside.L_meta_17599

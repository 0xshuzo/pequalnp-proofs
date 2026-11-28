import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18548.Boundary
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open PEqualNP.EdgeOwnership PEqualNP.TopForm PEqualNP.GenericRejection
attribute [local instance] gateOpDecEq
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

def C : Circuit := ⟨[
  ⟨.or, [7, 11]⟩,
  ⟨.or, [14, 13]⟩,
  ⟨.and, [0, 15]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [17, 12]⟩,
  ⟨.or, [16, 1]⟩,
  ⟨.or, [16, 18]⟩,
  ⟨.and, [19, 20]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [22, 13]⟩,
  ⟨.and, [2, 23]⟩,
  ⟨.or, [21, 24]⟩,
  ⟨.or, [7, 9]⟩,
  ⟨.or, [26, 10]⟩,
  ⟨.and, [3, 27]⟩,
  ⟨.or, [25, 28]⟩,
  ⟨.or, [8, 10]⟩,
  ⟨.or, [30, 11]⟩,
  ⟨.and, [4, 31]⟩,
  ⟨.or, [29, 32]⟩,
  ⟨.or, [9, 11]⟩,
  ⟨.or, [34, 12]⟩,
  ⟨.and, [5, 35]⟩,
  ⟨.or, [33, 36]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.or, [38, 13]⟩,
  ⟨.and, [6, 39]⟩,
  ⟨.or, [37, 40]⟩], 41⟩

def edges : List (Fin 7 × Fin 7) := [
  (0,0), (0,4), (0,6), (1,0), (1,1), (1,5), (2,1), (2,2), (2,6), (3,0), (3,2), (3,3), (4,1), (4,3), (4,4), (5,2), (5,4), (5,5), (6,3), (6,5), (6,6)]

theorem gateTable : ∀ j : Fin C.gates.length,
      let g := C.gates[j.val]'(j.isLt)
      let a := g.inputs.getD 0 0
      let b := g.inputs.getD 1 0
      (g.op = .and ∨ g.op = .or) ∧ g.inputs = [a,b] ∧ a ≠ b ∧ a < 14+j.val ∧ b < 14+j.val := by decide

theorem legal (i : Nat) (g : Gate) (h : C.gates[i]? = some g) :
    (g.op = .and ∨ g.op = .or) ∧ ∃ a b : Nat, g.inputs = [a,b] ∧ a ≠ b ∧ a < 14+i ∧ b < 14+i := by
  have hi : i < C.gates.length := by
    by_contra! bad
    rw [List.getElem?_eq_none bad] at h
    contradiction
  have he : g = C.gates[i] := by simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using h.symm
  subst g
  obtain ⟨op, ins, ne, ha, hb⟩ := gateTable ⟨i,hi⟩
  exact ⟨op, _, _, ins, ne, ha, hb⟩


theorem outputCorrect (x : Fin 14 → Bool) : C.eval (List.ofFn x) = true ↔
    ∃ p l : Fin 7, p ∈ fanoLines l ∧ x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 l) = true := by
  have memEdge : ∀ p l : Fin 7, (p,l) ∈ edges ↔ p ∈ fanoLines l := by decide
  have he : C.eval (List.ofFn x) =
      edges.any (fun e => x (Fin.castAdd 7 e.1) && x (Fin.natAdd 7 e.2)) := by
    change C.eval [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13] = _
    simp [C, edges, Circuit.eval, Circuit.wires, GateOp.eval]
    first | decide | bv_decide
  rw [he,List.any_eq_true]
  constructor
  · rintro ⟨⟨p,l⟩,m,h⟩
    exact ⟨p,l,(memEdge p l).mp m,by simpa using h⟩
  · rintro ⟨p,l,m,h⟩
    exact ⟨(p,l),(memEdge p l).mpr m,by simpa using h⟩

theorem sizeAndMarks : C.size = 28 ∧ (0 : Fin 7) ∈ fanoLines 0 ∧
    2 ≤ C.lineDeg 14 {0} ∧ 2 ≤ C.lineDeg 14 {7} := by decide

theorem wellFormed : IsAO2 14 C ∧ ∀ g ∈ C.gates, g.inputs.Nodup := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro g hg
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hg
      exact (legal j g hj).1
    · intro j hj i hi
      have lookup : gateAt C j = C.gates[j] := List.getD_eq_getElem _ _ hj
      rw [lookup] at hi
      obtain ⟨_,a,b,eq,_,ha,hb⟩ := legal j C.gates[j] (List.getElem?_eq_getElem hj)
      simp only [eq,List.mem_cons,List.mem_nil_iff,or_false] at hi
      rcases hi with rfl | rfl <;> assumption
    · intro g hg
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hg
      obtain ⟨_,a,b,eq,_,_,_⟩ := legal j g hj
      simp [eq]
  · intro g hg
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hg
    obtain ⟨_,a,b,eq,ne,_,_⟩ := legal j g hj
    simp [eq,ne]

theorem incidence : ComputesIncidence fanoLines C := by
  intro X Y
  let x : Fin 14 → Bool := Fin.append (fun u => decide (u ∈ X)) (fun v => decide (v ∈ Y))
  have eq : List.ofFn x = incidenceInput X Y := List.ofFn_fin_append _ _
  rw [← eq]
  apply Bool.eq_iff_iff.mpr
  rw [outputCorrect x]
  change _ ↔ decide (∃ p ∈ X, ∃ l ∈ Y, p ∈ fanoLines l) = true
  simp only [x, Fin.append_left, Fin.append_right, decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,hit,hu,hv⟩
    exact ⟨u,hu,v,hv,hit⟩
  · rintro ⟨u,hu,v,hv,hit⟩
    exact ⟨u,v,hit,hu,hv⟩


def hits : List (Fin 7 × Fin 7) := [(0, 4),(0, 0),(0, 6),(0, 0),(0, 0),(0, 0),(1, 1),(0, 0),(1, 5),(0, 0),(1, 0),(0, 0),(1, 0),(0, 4),(0, 0),(0, 0),(2, 2),(1, 1),(0, 6),(1, 1),(0, 0),(0, 0),(2, 1),(0, 0),(2, 2),(0, 0),(3, 3),(0, 0),(0, 0),(0, 0),(3, 0),(0, 0),(3, 3),(1, 1),(0, 4),(1, 1),(0, 0),(0, 0),(4, 1),(0, 0),(0, 4),(2, 2),(1, 5),(0, 4),(0, 0),(0, 0),(5, 2),(0, 0),(1, 5),(3, 3),(0, 6),(1, 5),(0, 0),(0, 0),(6, 3),(0, 0)]
def negatives : List Nat := [127,127,127,127,127,244,127,127,127,127,127,127,127,127,127,244,127,127,127,127,127,361,127,127,127,127,127,127,127,244,127,127,127,127,127,127,127,361,127,127,127,127,127,127,127,595,127,127,127,127,127,127,127,1063,127,127]

def bits (s : Nat) (k : Fin 14) := s.testBit k.val
def W (k : Nat) (x : Fin 14 → Bool) := (C.wires (List.ofFn x)).getD k false
def Exposed (s : Nat) := ∀ k : Fin 14, bits s k=false →
    ∃p l : Fin 7, p∈fanoLines l ∧ (Fin.castAdd 7 p=k ∨ bits s (Fin.castAdd 7 p)=true) ∧
      (Fin.natAdd 7 l=k ∨ bits s (Fin.natAdd 7 l)=true)
instance (s : Nat) : Decidable (Exposed s) := inferInstanceAs (Decidable (∀ _ : Fin 14, _))
theorem high (s : Nat) (off : C.eval (List.ofFn (bits s))=false) (all : Exposed s) :
    Maximal (fun x : Fin 14 → Bool => C.eval (List.ofFn x)=false) (bits s) := by
  refine ⟨off,?_⟩
  intro y hy le
  change y ≤ bits s
  intro k
  cases h : bits s k
  · cases hk : y k
    · exact le_refl _
    · exfalso
      obtain ⟨p,l,hit,hp,hl⟩ := all k h
      have on (i : Fin 14) (hi : i=k ∨ bits s i=true) : y i=true := by
        rcases hi with rfl|t
        · exact hk
        · have z:=le i
          rw [t] at z
          exact top_unique z
      have yes := (outputCorrect y).mpr ⟨p,l,hit,on _ hp,on _ hl⟩
      exact Bool.noConfusion (hy.symm.trans yes)
  · exact le_top

def first (j : Fin C.gates.length) (b : Bool) : Nat :=
  C.gates[j].inputs.getD (if b then 1 else 0) 0
def ix (j : Fin C.gates.length) (b : Bool) : Nat := 2*j.val + (if b then 1 else 0)
def F (j : Fin C.gates.length) (b : Bool) := hits.getD (ix j b) (0,0)
def M (j : Fin C.gates.length) (b : Bool) := negatives.getD (ix j b) 127
def pair (p l : Fin 7) := pairInput (Fin.castAdd 7 p) (Fin.natAdd 7 l)
theorem tabOr : ∀(j : Fin C.gates.length) (b : Bool), C.gates[j].op=.or →
    (F j b).1 ∈ fanoLines (F j b).2 ∧
      W (first j b) (pair (F j b).1 (F j b).2)=false ∧
      W (first j (!b)) (pair (F j b).1 (F j b).2)=true := by decide +kernel
theorem tabAnd : ∀(j : Fin C.gates.length) (b : Bool), C.gates[j].op=.and →
    C.eval (List.ofFn (bits (M j b)))=false ∧ Exposed (M j b) ∧
      W (first j b) (bits (M j b))=true ∧ W (first j (!b)) (bits (M j b))=false := by decide +kernel
theorem priv (i : Nat) (g : Gate) (a b : Nat) (pick : C.gates[i]?=some g)
    (ord : g.inputs=[a,b] ∨ g.inputs=[b,a]) :
    (g.op=.or → ∃p l : Fin 7,p∈fanoLines l ∧ W a (pair p l)=false ∧ W b (pair p l)=true) ∧
    (g.op=.and → ∃x : Fin 14 → Bool,Maximal (fun z=>C.eval (List.ofFn z)=false) x ∧ W a x=true ∧ W b x=false) := by
  obtain ⟨hi,gi⟩ := List.getElem?_eq_some_iff.mp pick
  let j : Fin C.gates.length := ⟨i,hi⟩
  have eq : C.gates[j]=g := gi
  obtain ⟨rev,ha,hb⟩ : ∃ rev : Bool,first j rev=a ∧ first j (!rev)=b := by
    rcases ord with f|f
    · exact ⟨false,by simp [first,eq,f],by simp [first,eq,f]⟩
    · exact ⟨true,by simp [first,eq,f],by simp [first,eq,f]⟩
  constructor
  · intro o
    have h := tabOr j rev (eq.symm ▸ o)
    exact ⟨(F j rev).1,(F j rev).2,h.1,ha ▸ h.2.1,hb ▸ h.2.2⟩
  · intro o
    obtain ⟨off,exposed,x,y⟩ := tabAnd j rev (eq.symm ▸ o)
    exact ⟨_,high _ off exposed,ha ▸ x,hb ▸ y⟩
theorem boundary : ¬ (have x1 : PEqualNP.CircuitLowerBounds.Circuit → ℕ → (Fin (14 : ℕ) → Bool) → Bool := fun (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : ℕ) (x3 : Fin (14 : ℕ) → Bool) => (x1.wires (List.ofFn x3)).getD x2 Bool.false; have x2 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) =>   ∀ (x3 : ℕ) (x4 : PEqualNP.CircuitLowerBounds.Gate) (x5 x6 : ℕ),     x2.gates[x3]? = Option.some x4 →       x4.inputs = [x5, x6] ∨ x4.inputs = [x6, x5] →         (x4.op = PEqualNP.CircuitLowerBounds.GateOp.or →             ∃ (x10 : Fin (7 : ℕ)) (x11 : Fin (7 : ℕ)),               x10 ∈ PEqualNP.CircuitLowerBounds.fanoLines x11 ∧                 have x12 : Fin ((7 : ℕ) + (7 : ℕ)) → Bool := PEqualNP.EdgeOwnership.pairInput (Fin.castAdd (7 : ℕ) x10) (Fin.natAdd (7 : ℕ) x11);                 x1 x2 x5 x12 = Bool.false ∧ x1 x2 x6 x12 = Bool.true) ∧           (x4.op = PEqualNP.CircuitLowerBounds.GateOp.and → ∃ (x10 : Fin (14 : ℕ) → Bool), Maximal (fun (x11 : Fin (14 : ℕ) → Bool) => x2.eval (List.ofFn x11) = Bool.false) x10 ∧ x1 x2 x5 x10 = Bool.true ∧ x1 x2 x6 x10 = Bool.false); ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 x5 : Fin (7 : ℕ)), x3.size ≤ (28 : ℕ) → PEqualNP.TopForm.IsAO2 (14 : ℕ) x3 → (∀ x8 ∈ x3.gates, x8.inputs.Nodup) → PEqualNP.GenericRejection.ComputesIncidence PEqualNP.CircuitLowerBounds.fanoLines x3 → x2 x3 → x4 ∈ PEqualNP.CircuitLowerBounds.fanoLines x5 → (2 : ℕ) ≤ x3.lineDeg (14 : ℕ) {↑x4} → (2 : ℕ) ≤ x3.lineDeg (14 : ℕ) {(7 : ℕ) + ↑x5} → False) := by
  intro claim
  exact claim C 0 0 (by decide) wellFormed.1 wellFormed.2 incidence priv sizeAndMarks.2.1 sizeAndMarks.2.2.1 sizeAndMarks.2.2.2
end PEqualNP.Outside.L_meta_18548.Boundary

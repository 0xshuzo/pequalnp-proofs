import PEqualNP.Outside.L_meta_5268
import PEqualNP.Outside.L_meta_2225
import PEqualNP.Outside.L_meta_17415
import PEqualNP.Outside.L_meta_4926

namespace Fano17417
open PEqualNP PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_17415_aux

def Inc (p l : Fin 7) : Prop := p = l ∨ p = l + 1 ∨ p = l + 3
def Good (C : Circuit) : Prop := C.size ≤ 27 ∧ ConcreteModel.Valid C ∧
  ∀ x : Fin 14 → Bool, C.eval (List.ofFn x) = true ↔
    ∃ u v : Fin 7, Inc u v ∧ x (u.castAdd 7) = true ∧ x (Fin.natAdd 7 v) = true
def Formula (C : Circuit) : Prop :=
  ((C.output :: C.gates.flatMap Gate.inputs).filter (fun w => decide (14 ≤ w))).Nodup
def Marks (C : Circuit) (p l : Fin 7) : Prop := 2 ≤ C.lineDeg 14 {p.val} ∧
  2 ≤ C.lineDeg 14 {7 + l.val}
def Clean (C : Circuit) : Prop := ∀ j, ReadTwo.isAnd C j → ∀ u v : Fin 14,
  let x := EdgeOwnership.pairInput u v
  EdgeOwnership.gateVal 14 C j x = true → C.eval (List.ofFn x) = true

theorem notFormula {C : Circuit} {p l : Fin 7} (good : Good C)
    (e : Inc p l) (m : Marks C p l) : ¬ Formula C := by
  intro hf
  have h := PEqualNP.Outside.L_meta_2225 C p l good hf e
  rcases m with ⟨mp,ml⟩
  rcases h with h | h
  · change C.lineDeg 14 {p.val} ≤ 1 at h
    omega
  · change C.lineDeg 14 {7+l.val} ≤ 1 at h
    omega

theorem notClean {C : Circuit} {p l : Fin 7} (good : Good C)
    (e : Inc p l) (m : Marks C p l) : ¬ Clean C := by
  intro hc
  have h := PEqualNP.Outside.L_meta_17415 C good hc p l e
  rcases m with ⟨mp,ml⟩
  rcases h with h | h
  · change C.lineDeg 14 {p.val} ≤ 1 at h
    omega
  · change C.lineDeg 14 {7+l.val} ≤ 1 at h
    omega

theorem ao {C : Circuit} (good : Good C) : TopForm.IsAO2 14 C := by
  have gate (g : Gate) (hg : g ∈ C.gates) :
      (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hg
    subst g
    obtain ⟨hop,a,b,inp,_,_,_⟩ := good.2.1 i C.gates[i] (List.getElem?_eq_getElem hi)
    exact ⟨hop,by simp [inp]⟩
  exact ⟨fun g hg => (gate g hg).1, ConcreteModel.readsBack C good.2.1,
    fun g hg => (gate g hg).2⟩

theorem deep {C : Circuit} {p l : Fin 7} (good : Good C) (m : Marks C p l) :
    2 ≤ (MetaComplexity.SingleLevel.andDepths C 14).getD C.output 0 := by
  apply PEqualNP.Outside.L_meta_4926 14 C (p.castAdd 7) (ao good) _ m.1
  let x : Fin 14 → Bool := fun i => decide (i = p.castAdd 7)
  change C.eval (List.ofFn x) = false
  cases h : C.eval (List.ofFn x) with
  | false => rfl
  | true =>
    obtain ⟨_,v,_,_,hv⟩ := (good.2.2 x).mp h
    have eq : Fin.natAdd 7 v = p.castAdd 7 := of_decide_eq_true hv
    have en := congrArg Fin.val eq
    change 7+v.val = p.val at en
    have hp := p.isLt
    omega

def Posted : Prop := have x1 : Fin (7 : ℕ) → Fin (7 : ℕ) → Prop := fun (x1 x2 : Fin (7 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (7 : ℕ)) ∨ x1 = x2 + (3 : Fin (7 : ℕ)); have x2 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) => x2.size ≤ (27 : ℕ) ∧ (∀ (x3 : ℕ) (x4 : PEqualNP.CircuitLowerBounds.Gate), x2.gates[x3]? = Option.some x4 → (x4.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x4.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x6 : ℕ) (x7 : ℕ), x4.inputs = [x6, x7] ∧ x6 ≠ x7 ∧ x6 < (14 : ℕ) + x3 ∧ x7 < (14 : ℕ) + x3) ∧ ∀ (x3 : Fin (14 : ℕ) → Bool), x2.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (7 : ℕ)) (x5 : Fin (7 : ℕ)), x1 x4 x5 ∧ x3 (Fin.castAdd (7 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (7 : ℕ) x5) = Bool.true; have x3 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) => (List.filter (fun (x4 : ℕ) => Decidable.decide ((14 : ℕ) ≤ x4)) (x3.output :: List.flatMap PEqualNP.CircuitLowerBounds.Gate.inputs x3.gates)).Nodup; ∀ (x4 x5 : Fin (7 : ℕ)),   x1 x4 x5 →     have x7 : PEqualNP.CircuitLowerBounds.Circuit → Prop := fun (x7 : PEqualNP.CircuitLowerBounds.Circuit) => x2 x7 ∧ (2 : ℕ) ≤ x7.lineDeg (14 : ℕ) {↑x4} ∧ (2 : ℕ) ≤ x7.lineDeg (14 : ℕ) {(7 : ℕ) + ↑x5};     ∀ (x8 : PEqualNP.CircuitLowerBounds.Circuit),       x7 x8 →         (¬∀ (x10 : ℕ),               PEqualNP.ReadTwo.isAnd x8 x10 →                 ∀ (x12 x13 : Fin (14 : ℕ)),                   have x14 : Fin (14 : ℕ) → Bool := PEqualNP.EdgeOwnership.pairInput x12 x13;                   PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x8 x10 x14 = Bool.true → x8.eval (List.ofFn x14) = Bool.true) →           (2 : ℕ) ≤ (PEqualNP.MetaComplexity.SingleLevel.andDepths x8 (14 : ℕ)).getD x8.output (0 : ℕ) → ¬x3 x8 → ∃ (x13 : PEqualNP.CircuitLowerBounds.Circuit), x7 x13 ∧ x3 x13

theorem exact_equivalence : Posted ↔ ∀ (C : Circuit) (p l : Fin 7),
    Good C → Inc p l → ¬ Marks C p l := by
  constructor
  · intro original C p l good edge marks
    obtain ⟨D,⟨gd,dp,dl⟩,form⟩ :=
      original p l edge C ⟨good,marks⟩ (notClean good edge marks) (deep good marks)
        (notFormula good edge marks)
    exact notFormula gd edge ⟨dp,dl⟩ form
  · intro impossible
    change ∀ p l : Fin 7, Inc p l → ∀ C : Circuit, (Good C ∧ Marks C p l) →
      (¬ Clean C) → 2 ≤ (MetaComplexity.SingleLevel.andDepths C 14).getD C.output 0 →
      ¬ Formula C → ∃ D, (Good D ∧ Marks D p l) ∧ Formula D
    intro p l edge C good _ _ _
    exact (impossible C p l good.1 edge good.2).elim

abbrev I := Fin 7
instance : DecidableRel Inc := fun p l => inferInstanceAs (Decidable
  (p = l ∨ p = l+1 ∨ p = l+3))
def grade (p l : I) : I := if p=l then 1 else if p=l+1 then 4 else 2
def igrade (p l : I) : I := if p=l then 1 else if p=l+1 then 2 else 4
def tr (p l o v : I) := grade p l * (v-o)
def invtr (p l o v : I) := igrade p l * v + o
theorem left_inv : ∀p l o v : I, invtr p l o (tr p l o v)=v := by decide +kernel
theorem right_inv : ∀p l o v : I, tr p l o (invtr p l o v)=v := by decide +kernel
def move (p l o : I) : Equiv.Perm I := ⟨tr p l o,invtr p l o,left_inv p l o,right_inv p l o⟩
theorem edge_move : ∀p l : I, Inc p l → ∀a b : I,
    Inc (move p l p a) (move p l l b) ↔ Inc a b := by decide +kernel
theorem zero_move : ∀p l o : I,move p l o o=0 := by decide +kernel

theorem canonical : Posted ↔ ∀ C : Circuit, Good C → ¬Marks C 0 0 := by
  rw [exact_equivalence]
  constructor
  · intro ban C gc
    exact ban C 0 0 gc (Or.inl rfl)
  · intro ban C p l gc edge ⟨hp,hl⟩
    obtain ⟨D,gd,_,ep,el⟩ := PEqualNP.Outside.L_meta_5268
      (move p l p) (move p l l) (edge_move p l edge) C gc
    have ep0 := ep p
    have el0 := el l
    rw [zero_move] at ep0 el0
    exact ban D gd ⟨by rw [ep0]; exact hp,by rw [el0]; exact hl⟩
end Fano17417

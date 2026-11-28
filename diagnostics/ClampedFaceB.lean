import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9815.ClampedFace
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def good (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def readGate (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
def stage (w : List Bool) (g : Gate) := w ++ [readGate g w]
def run (gs : List Gate) (w : List Bool) := gs.foldl stage w
def below (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true
theorem extend {a b : List Bool} {v w : Bool} (h : below a b) (hv : v=true → w=true) :
    below (a++[v]) (b++[w]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases lt : i<a.length
  · have lt' : i<b.length := h.1 ▸ lt
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,
      List.getElem?_append_left lt'] using h.2 i
  · by_cases eq : i=a.length
    · subst i
      have last (l : List Bool) (x : Bool) : (l++[x]).getD l.length false=x := by
        simp [List.getD_eq_getElem?_getD]
      rw [last,h.1,last]
      exact hv
    · have lo : (a++[v]).length ≤ i := by simp; omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none lo]
theorem gate_mono {a b : List Bool} {g : Gate} (h : below a b) (hg : good g) :
    readGate g a=true → readGate g b=true := by
  have op : g.op=GateOp.and ∨ g.op=GateOp.or := by simpa using hg.1
  rcases op with ha | ho
  · simp only [readGate,ha,GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
    intro ht i hi
    exact h.2 i (ht i hi)
  · simp only [readGate,ho,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
    rintro ⟨i,hi,hh⟩
    exact ⟨i,hi,h.2 i hh⟩
theorem run_mono {a b : List Bool} (gs : List Gate) (ok : ∀ g ∈ gs, good g)
    (h : below a b) : below (run gs a) (run gs b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun t ht => ok _ (by simp [ht])) (extend h (gate_mono h (ok _ (by simp))))


def finish (post : List Gate) (out : Nat) (w : List Bool) (bit : Bool) :=
  (run post (w ++ [bit])).getD out false

theorem finish_order (post : List Gate) (goodPost : ∀ g ∈ post, good g)
    (out : Nat) (w : List Bool) :
    finish post out w false = true → finish post out w true = true := by
  have same : below w w := ⟨rfl, fun _ h => h⟩
  have ord : below (w ++ [false]) (w ++ [true]) := extend same (by simp)
  exact (run_mono post goodPost ord).2 out

theorem retap {α : Type} (post : List Gate) (mono : ∀ g ∈ post, good g)
    (out : Nat) (bank : α → List Bool) (h f r : α → Bool)
    (old : ∀ x, finish post out (bank x) (!(h x)) = f x)
    (keepOn : ∀ x, f x=true → h x=false → r x=true)
    (keepOff : ∀ x, f x=false → h x=true → r x=false) :
    ∀ x, finish post out (bank x) (r x) = f x := by
  intro x
  let lo := finish post out (bank x) false
  let hi := finish post out (bank x) true
  have law : ∀ H F R A B : Bool, (A=true → B=true) →
      (if H then A else B)=F → (F=true → H=false → R=true) →
      (F=false → H=true → R=false) → (if R then B else A)=F := by
    intro H F R A B
    cases H <;> cases F <;> cases R <;> cases A <;> cases B <;> decide
  have comp : (if h x then lo else hi)=f x := by
    cases hh : h x <;> simpa [hh,lo,hi] using old x
  have result := law (h x) (f x) (r x) lo hi (finish_order post mono out (bank x))
    comp (keepOn x) (keepOff x)
  cases hr : r x <;> simpa [hr,lo,hi] using result



def Less {α : Type} (f g : α → Bool) : Prop := ∀ x, f x=true → g x=true

theorem clampHigh {α : Type} (post : List Gate) (mono : ∀ g∈post,good g)
    (out : Nat) (bank : α → List Bool) (h f : α → Bool)
    (actual : ∀ x, finish post out (bank x) (!(h x))=f x) (le : Less h f) :
    ∀ x, finish post out (bank x) true=f x := by
  apply retap post mono out bank h f (fun _ => true) actual
  · intro x _ _; rfl
  · intro x off hi
    exact Bool.noConfusion (off.symm.trans (le x hi))

theorem clampLow {α : Type} (post : List Gate) (mono : ∀ g∈post,good g)
    (out : Nat) (bank : α → List Bool) (h f : α → Bool)
    (actual : ∀ x, finish post out (bank x) (!(h x))=f x) (le : Less f h) :
    ∀ x, finish post out (bank x) false=f x := by
  apply retap post mono out bank h f (fun _ => false) actual
  · intro x on lo
    exact Bool.noConfusion (lo.symm.trans (le x on))
  · intro x _ _; rfl

theorem requiredCrossings {α β : Type} (face : β → α) (post : List Gate)
    (mono : ∀ g∈post,good g) (out : Nat) (bank : α → List Bool) (h f : α → Bool)
    (actual : ∀ x, finish post out (bank x) (!(h x))=f x)
    (essential : ∀ b : Bool, ¬ ∀ y : β, finish post out (bank (face y)) b=f (face y)) :
    (∃ x, h (face x)=true ∧ f (face x)=false) ∧
    (∃ y, h (face y)=false ∧ f (face y)=true) := by
  classical
  constructor
  · by_contra missing
    apply essential true
    apply clampHigh post mono out (fun y => bank (face y))
      (fun y => h (face y)) (fun y => f (face y)) (fun y => actual (face y))
    intro y hi
    cases hv : f (face y) with
    | true => exact hv
    | false => exact False.elim (missing ⟨y,hi,hv⟩)
  · by_contra missing
    apply essential false
    apply clampLow post mono out (fun y => bank (face y))
      (fun y => h (face y)) (fun y => f (face y)) (fun y => actual (face y))
    intro y hi
    cases hv : h (face y) with
    | true => exact hv
    | false => exact False.elim (missing ⟨y,hv,hi⟩)
end PEqualNP.Outside.L_meta_9815.ClampedFace

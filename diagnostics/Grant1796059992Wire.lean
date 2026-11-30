import Mathlib
import PEqualNP.Defs

-- The absorbing-wire elimination lemma is from jerry22717, PR 77, with the original credits below.
namespace PEqualNP.Outside.L_meta_8259
namespace Absorb193

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The wire semantics and constant propagation below reuse the project’s
-- Shannon, Support and Elim helpers within the allowed dependency set.

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]


end Absorb193
namespace Sole
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def pins (g : Gate) := g.inputs.take (bif g.op.eval [false] then 1 else 2)
def reads (v : Nat) (g : Gate) := (pins g).contains v
def mark {n : Nat} (S : Finset (Fin n)) (v : Fin n) := decide (v ∈ S)
def atBank (g : Gate) (z : List Bool) := g.op.eval (g.inputs.map fun k => z.getD k false)

lemma read_only {v : Nat} {gs : List Gate} {a b : Gate}
    (le : (gs.filter (reads v)).length ≤ 1) (ha : a ∈ gs.filter (reads v))
    (hb : b ∈ gs) (read : v ∈ pins b) : b = a := by
  have both : b ∈ gs.filter (reads v) := List.mem_filter.mpr ⟨hb,List.contains_iff_mem.mpr read⟩
  generalize gs.filter (reads v) = ls at le ha both
  cases ls with
  | nil => simp at ha
  | cons c t =>
    have e : t = [] := by simpa using le
    subst t
    simpa using (List.mem_singleton.mp both).trans (List.mem_singleton.mp ha).symm

lemma raw {n} (x : Fin n → Bool) (tail : List Bool) (i : Fin n) :
    (List.ofFn x ++ tail).getD i.val false = x i := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,i.isLt]

lemma same_pin {n} (x y : Fin n → Bool) (tail : List Bool) (i : Nat)
    (h : ∀ j : Fin n, i=j.val → x j=y j) :
    (List.ofFn x ++ tail).getD i false = (List.ofFn y ++ tail).getD i false := by
  by_cases b : i<n
  · let j : Fin n := ⟨i,b⟩
    exact (raw x tail j).trans ((h j rfl).trans (raw y tail j).symm)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append,b]

lemma eval_from_pins (g : Gate) (z w : List Bool)
    (fan : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (agree : ∀ i ∈ pins g, z.getD i false = w.getD i false) : atBank g z = atBank g w := by
  obtain ⟨op,ins⟩ := g
  rcases fan with ⟨opok,arity⟩
  change op = .and ∨ op = .or ∨ op = .not at opok
  change ins.length ≤ 2 at arity
  rcases opok with rfl|rfl|rfl <;> cases ins with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil =>
      have ha := agree a (by simp [pins,GateOp.eval])
      simp [atBank,GateOp.eval,List.getD_eq_getElem?_getD] at ha ⊢ <;> simp [ha]
    | cons b t =>
      have empty : t=[] := by simpa using arity
      subst t
      have ha := agree a (by simp [pins,GateOp.eval])
      simp [atBank,GateOp.eval,List.getD_eq_getElem?_getD] at ha ⊢
      rw [ha]
      all_goals
        have hb := agree b (by simp [pins,GateOp.eval])
        simp only [List.getD_eq_getElem?_getD] at hb
        rw [hb]

lemma parallel_wires {n} (x y : Fin n → Bool) (gs : List Gate)
    (step : ∀ g ∈ gs, ∀ rest, atBank g (List.ofFn x ++ rest) = atBank g (List.ofFn y ++ rest))
    (t : List Bool) : ∃ suffix, (Circuit.mk gs 0).wires (List.ofFn x ++ t) = List.ofFn x ++ suffix ∧
      (Circuit.mk gs 0).wires (List.ofFn y ++ t) = List.ofFn y ++ suffix := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    have eq := step g (by simp) t
    obtain ⟨s,hx,hy⟩ := ih (fun a ha => step a (List.mem_cons_of_mem _ ha)) (t++[atBank g (List.ofFn x ++ t)])
    refine ⟨s,?_,?_⟩
    · change (Circuit.mk gs 0).wires ((List.ofFn x ++ t) ++ [atBank g _]) = _
      simpa only [List.append_assoc] using hx
    · change (Circuit.mk gs 0).wires ((List.ofFn y ++ t) ++ [atBank g _]) = _
      rw [←eq]
      simpa only [List.append_assoc] using hy

/-- Equal computed wire banks at the cut force equal final results when no gate
after the cut has a raw read of the changing input. -/
theorem observed {n : Nat} (u : Fin n) (C : Circuit) (fan : FanInTwo C)
    (before after : List Gate) (q : Gate) (layout : C.gates = before ++ q :: after)
    (quiet : ∀ g ∈ before ++ after, u.val ∉ pins g)
    (out : n ≤ C.output) (x y : Fin n → Bool) (diff : ∀ i, x i ≠ y i → i = u)
    (changes : circuitFun n C x ≠ circuitFun n C y) :
    atBank q (Absorb193.wiresFrom before (List.ofFn x)) ≠
      atBank q (Absorb193.wiresFrom before (List.ofFn y)) := by
  intro same
  have step (g : Gate) (mem : g ∈ before ++ after) (tail : List Bool) :
      atBank g (List.ofFn x ++ tail) = atBank g (List.ofFn y ++ tail) := by
    have inC : g ∈ C.gates := by
      rw [layout]
      rcases List.mem_append.mp mem with h|h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    apply eval_from_pins _ _ _ (fan _ inC)
    intro i hi
    apply same_pin
    rintro j rfl
    by_contra bad
    exact quiet g mem (diff j bad ▸ hi)
  obtain ⟨t,tx,ty⟩ := parallel_wires x y before
    (fun g hg => step g (List.mem_append_left _ hg)) []
  simp only [List.append_nil] at tx ty
  change Absorb193.wiresFrom before (List.ofFn x) = _ at tx
  change Absorb193.wiresFrom before (List.ofFn y) = _ at ty
  rw [tx,ty] at same
  let a := atBank q (List.ofFn x ++ t)
  obtain ⟨s,sx,sy⟩ := parallel_wires x y after
    (fun g hg => step g (List.mem_append_right _ hg)) (t ++ [a])
  change Absorb193.wiresFrom after _ = _ at sx sy
  apply changes
  change (Absorb193.wiresFrom C.gates (List.ofFn x)).getD C.output false =
    (Absorb193.wiresFrom C.gates (List.ofFn y)).getD C.output false
  rw [layout,Absorb193.wiresFrom_append,Absorb193.wiresFrom_append,tx,ty]
  change (Absorb193.wiresFrom after ((List.ofFn x ++ t) ++ [atBank q (List.ofFn x ++ t)])).getD _ _ =
    (Absorb193.wiresFrom after ((List.ofFn y ++ t) ++ [atBank q (List.ofFn y ++ t)])).getD _ _
  rw [←same]
  simp only [List.append_assoc]
  rw [sx,sy]
  exact same_pin x y s C.output (fun i h => by have := i.isLt; omega)

end Sole
end PEqualNP.Outside.L_meta_8259

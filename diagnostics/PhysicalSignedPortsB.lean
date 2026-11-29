import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9822_aux.SignedPorts
open PEqualNP.CircuitLowerBounds
structure Wire where
  full : Bool
  cut : Bool
  pos : Bool
  neg : Bool
deriving DecidableEq, Fintype

def zero : Wire := ⟨false,false,false,false⟩
def safe (w : Wire) : Prop :=
  (w.pos = false → w.full = true → w.cut = true) ∧
  (w.neg = false → w.cut = true → w.full = true)
instance (w : Wire) : Decidable (safe w) := by unfold safe; infer_instance
def join (o : Bool) (a b : Wire) : Wire :=
  ⟨if o then a.full || b.full else a.full && b.full,
   if o then a.cut || b.cut else a.cut && b.cut,
   a.pos || b.pos, a.neg || b.neg⟩
def inv (a : Wire) : Wire := ⟨!a.full,!a.cut,a.neg,a.pos⟩
theorem join_safe : ∀ (o : Bool) (a b : Wire), safe a → safe b → safe (join o a b) := by decide +kernel
theorem inv_safe : ∀ a : Wire, safe a → safe (inv a) := by decide +kernel

def collect (o : Bool) (xs : List Wire) :=
  xs.foldr (join o) ⟨!o,!o,false,false⟩
theorem collect_safe (o : Bool) (xs : List Wire) (h : ∀ x∈xs,safe x) : safe (collect o xs) := by
  induction xs with
  | nil => cases o <;> decide
  | cons a xs ih =>
    exact join_safe o a _ (h _ (by simp)) (ih (fun b hb => h _ (by simp [hb])))

theorem collect_full (o : Bool) (xs : List Wire) :
  (collect o xs).full = (if o then GateOp.or else GateOp.and).eval (xs.map Wire.full) := by
  induction xs with
  | nil => cases o <;> rfl
  | cons a xs ih =>
    cases o <;> simp_all [collect,join,GateOp.eval]
theorem collect_cut (o : Bool) (xs : List Wire) :
  (collect o xs).cut = (if o then GateOp.or else GateOp.and).eval (xs.map Wire.cut) := by
  induction xs with
  | nil => cases o <;> rfl
  | cons a xs ih =>
    cases o <;> simp_all [collect,join,GateOp.eval]

def point (op : GateOp) (xs : List Wire) :=
  match op with
  | .and => collect false xs
  | .or => collect true xs
  | .not => inv (xs.headD zero)
  | _ => zero

def legal (op : GateOp) := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
theorem point_safe (op : GateOp) (xs : List Wire) (h : ∀ x∈xs,safe x) : safe (point op xs) := by
  cases op with
  | and => exact collect_safe _ _ h
  | or => exact collect_safe _ _ h
  | not =>
    cases xs with
    | nil => decide
    | cons a xs => exact inv_safe _ (h _ (by simp))
  | mod => exact (by decide : safe zero)
  | maj => exact (by decide : safe zero)

theorem point_eval (op : GateOp) (xs : List Wire) (h : legal op) :
    (point op xs).full = op.eval (xs.map Wire.full) ∧ (point op xs).cut = op.eval (xs.map Wire.cut) := by
  rcases h with rfl|rfl|rfl
  · exact ⟨collect_full false xs,collect_cut false xs⟩
  · exact ⟨collect_full true xs,collect_cut true xs⟩
  · cases xs <;> exact ⟨rfl,rfl⟩

def state (w : List Wire) (g : Gate) := w ++ [point g.op (g.inputs.map (fun i => w.getD i zero))]
theorem read_safe (w : List Wire) (h : ∀ x∈w,safe x) (i : Nat) : safe (w.getD i zero) := by
  induction w generalizing i with
  | nil => exact (by decide : safe zero)
  | cons x ws ih =>
    cases i with
    | zero => exact h _ (by simp)
    | succ j => exact ih (fun a ha => h _ (by simp [ha])) j
theorem track (gs : List Gate) (w : List Wire) (h : ∀ x∈w,safe x) :
    ∀ x ∈ gs.foldl state w, safe x := by
  induction gs generalizing w with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    intro a ha
    rcases List.mem_append.mp ha with old|new
    · exact h _ old
    · obtain rfl := List.mem_singleton.mp new
      apply point_safe
      intro b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact read_safe w h i


private theorem get_map (w : List Wire) (p : Wire → Bool) (hz : p zero = false) (i : Nat) :
    p (w.getD i zero) = (w.map p).getD i false := by
  induction w generalizing i with
  | nil => exact hz
  | cons a w ih => cases i with
    | zero => rfl
    | succ j => exact ih j

def evalStep (b : List Bool) (g : Gate) :=
  b ++ [g.op.eval (g.inputs.map fun i => b.getD i false)]
theorem replay (p : Wire → Bool) (hz : p zero = false)
    (pointLaw : ∀ op xs, legal op → p (point op xs) = op.eval (xs.map p))
    (gs : List Gate) (ok : ∀ g ∈ gs,legal g.op) (w : List Wire) :
    (gs.foldl state w).map p = gs.foldl evalStep (w.map p) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (fun a ha => ok a (by simp [ha]))]
    have hs : (state w g).map p = evalStep (w.map p) g := by
      simp only [state,evalStep,List.map_append,List.map_cons,List.map_nil,
        pointLaw _ _ (ok g (by simp)),List.map_map,Function.comp_def,get_map w p hz]
    rw [hs]

theorem physical (C : Circuit) (ok : ∀ g∈C.gates,legal g.op)
    (w : List Wire) (base : ∀ a∈w,safe a)
    (unexposed : ((C.gates.foldl state w).getD C.output zero).pos = false)
    (before : C.eval (w.map Wire.full) = true) : C.eval (w.map Wire.cut) = true := by
  have F := replay Wire.full rfl (fun op xs h => (point_eval op xs h).1) C.gates ok w
  have G := replay Wire.cut rfl (fun op xs h => (point_eval op xs h).2) C.gates ok w
  let bank := C.gates.foldl state w
  have hs := read_safe bank (track C.gates w base) C.output
  have e := get_map bank Wire.full rfl C.output
  have z := get_map bank Wire.cut rfl C.output
  change bank.map Wire.full = _ at F
  change bank.map Wire.cut = _ at G
  rw [F] at e
  rw [G] at z
  exact z.symm.trans (hs.1 unexposed (e.trans before))
end PEqualNP.Outside.L_meta_9822_aux.SignedPorts

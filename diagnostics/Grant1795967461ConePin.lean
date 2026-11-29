import PEqualNP.Defs
namespace SignedCone
open PEqualNP.CircuitLowerBounds
abbrev Wire (X : Type) := X → Bool
def val {X} (g : Gate) (ws : List (Wire X)) : Wire X := fun r =>
  g.op.eval (g.inputs.map (fun j => (ws.map (fun w => w r)).getD j false))
def extend {X} (ws : List (Wire X)) (g : Gate) := ws ++ [val g ws]
def walk {X} (gs : List Gate) (ws : List (Wire X)) := gs.foldl extend ws
def cost (g : Gate) : Nat := match g.op with | .not => 0 | _ => 1
def bill (gs : List Gate) := (gs.map cost).sum
def legal (g : Gate) := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

inductive Build {X} (raw : List (Wire X)) : Nat → List (Wire X) → Prop
  | start : Build raw 0 raw
  | step {k ws} (h : Build raw k ws) (g : Gate) (hg : legal g) :
      Build raw (k + cost g) (extend ws g)
  | fixed {k ws} (h : Build raw k ws) (b : Bool) :
      Build raw k (ws ++ [fun _ => b])

  | copy {k ws} (h : Build raw k ws) (i : Nat) :
      Build raw k (ws ++ [fun r => (ws.map (fun w => w r)).getD i false])

theorem evalWalk {X} (gs : List Gate) (ws : List (Wire X)) (r : X) :
    (walk gs ws).map (fun w => w r) = (Circuit.mk gs 0).wires (ws.map (fun w => w r)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (walk gs (extend ws g)).map _ = _
    rw [ih]
    simp only [Circuit.wires,List.foldl_cons,extend,List.map_append,List.map_cons,List.map_nil,val]

theorem appendWalk {X} {raw ws : List (Wire X)} {k} (h : Build raw k ws)
    (gs : List Gate) (legalGs : ∀ g ∈ gs, legal g) : Build raw (k + bill gs) (walk gs ws) := by
  induction gs generalizing k ws with
  | nil => simpa [bill,walk] using h
  | cons g gs ih =>
    have hh := ih (Build.step h g (legalGs g (by simp))) (fun z hz => legalGs z (by simp [hz]))
    simpa [bill,walk,Nat.add_assoc] using hh

theorem paidCut {X} (raw : List (Wire X)) (pre post : List Gate) (g : Gate) (b : Bool)
    (hpre : ∀ z ∈ pre, legal z) (hpost : ∀ z ∈ post, legal z)
    (fixed : ∀ r, val g (walk pre raw) r = b) :
    Build raw (bill pre + bill post) (walk (pre ++ g::post) raw) := by
  have hp : Build raw (bill pre) (walk pre raw) := by
    simpa using appendWalk (Build.start (raw := raw)) pre hpre
  have hf : Build raw (bill pre) (extend (walk pre raw) g) := by
    unfold extend
    rw [show val g (walk pre raw) = (fun _ => b) from funext fixed]
    exact hp.fixed b
  simpa [walk,List.foldl_append] using appendWalk hf post hpost

theorem bill_cons (a b : List Gate) (g : Gate) :
    bill (a ++ g :: b) = bill a + cost g + bill b := by
  simp [bill,Nat.add_assoc]
theorem skipReader {X} (raw : List (Wire X)) (pre mid post : List Gate) (g h : Gate)
    (b : Bool) (i : Nat)
    (leftLegal : ∀ z ∈ pre, legal z) (midLegal : ∀ z ∈ mid, legal z)
    (rightLegal : ∀ z ∈ post, legal z)
    (fixed : ∀ r, val g (walk pre raw) r = b)
    (same : let ws := walk (pre ++ g :: mid) raw
            ∀ r, val h ws r = (ws.map (fun w => w r)).getD i false) :
    Build raw ((bill pre + bill mid) + bill post)
      (walk ((pre ++ g :: mid) ++ h :: post) raw) := by
  let ws := walk (pre ++ g :: mid) raw
  have hw : Build raw (bill pre + bill mid) ws := paidCut raw pre mid g b leftLegal midLegal fixed
  have hr : Build raw (bill pre + bill mid) (extend ws h) := by
    unfold extend
    rw [show val h ws = (fun r => (ws.map (fun w => w r)).getD i false) from funext same]
    exact hw.copy i
  simpa [ws,walk,List.foldl_append] using appendWalk hr post rightLegal

theorem andReader {X} (ws : List (Wire X)) (code i : Nat)
    (hi : ∀ r, (ws.map (fun w => w r)).getD code false = true) (r : X) :
    val ⟨.and,[code,i]⟩ ws r = (ws.map (fun w => w r)).getD i false := by
  simp [val,GateOp.eval,hi r]
theorem orReader {X} (ws : List (Wire X)) (code i : Nat)
    (hi : ∀ r, (ws.map (fun w => w r)).getD code false = false) (r : X) :
    val ⟨.or,[code,i]⟩ ws r = (ws.map (fun w => w r)).getD i false := by
  simp [val,GateOp.eval,hi r]

theorem inherited {X} (mode : Bool) (f b : X → Bool) (clamp : X → X)
    (path : ∀ x, f x = mode → b x = mode) (miss : ∀ x, b (clamp x) = b x) :
    ∀ x, f (clamp x) = mode → b x = mode := by
  intro x hx
  rw [← miss x]
  exact path _ hx

end SignedCone

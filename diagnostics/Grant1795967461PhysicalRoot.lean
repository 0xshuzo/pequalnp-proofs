import PEqualNP.Defs
namespace SignedPin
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
end SignedPin

namespace SignedPin
open PEqualNP.CircuitLowerBounds
def port {n : Nat} (gs : List Gate) (i : Nat) (x : Fin n → Bool) : Bool :=
  (Circuit.mk gs i).eval (List.ofFn x)
def driver {n : Nat} (pre : List Gate) (g : Gate) (x : Fin n → Bool) : Bool :=
  g.op.eval (g.inputs.map (fun i => port pre i x))
def join (mode a b : Bool) : Bool := if mode then a && b else a || b

theorem neutral {mode a b f u : Bool} (test : join mode u b = mode)
    (real : join mode a b = f) : b = mode ∧ a = f := by
  cases mode <;> cases a <;> cases b <;> cases f <;> cases u <;> simp_all [join]

def rawOf {X} {n : Nat} (e : X → (Fin n → Bool)) : List (Wire X) :=
  List.ofFn (fun i r => e r i)

theorem source {X} {n : Nat} (e : X → (Fin n → Bool)) (r : X) :
    (rawOf e).map (fun w => w r) = List.ofFn (e r) := by
  rw [rawOf,List.map_ofFn]
  rfl

theorem pinnedSibling {n : Nat} (pre post : List Gate) (g : Gate) (s : Nat)
    (mode : Bool) (target : (Fin n → Bool) → Bool)
    (force : (Fin n → Bool) → (Fin n → Bool))
    (hpre : ∀ z ∈ pre, legal z) (hpost : ∀ z ∈ post, legal z)
    (stable : ∀ x, driver pre g (force x) = driver pre g x)
    (real : ∀ x, join mode (port (pre ++ g :: post) s x) (driver pre g x) = target x) :
    let X := { x : Fin n → Bool // target (force x) = mode }
    let e : X → (Fin n → Bool) := fun r => r.val
    ∃ ws, Build (rawOf e) (bill pre + bill post) ws ∧
      ∀ r : X, (ws.map (fun w => w r)).getD s false = target r.val := by
  let X := { x : Fin n → Bool // target (force x) = mode }
  let e : X → (Fin n → Bool) := Subtype.val
  let raw := rawOf e
  have hl (r : X) : driver pre g (e r) = mode ∧
      port (pre ++ g::post) s (e r) = target (e r) := by
    have he := real (force (e r))
    rw [stable (e r),r.property] at he
    exact neutral he (real (e r))
  have evalGate (r : X) : val g (walk pre raw) r = mode := by
    unfold val
    rw [evalWalk,show raw = rawOf e from rfl,source]
    exact (hl r).1
  refine ⟨walk (pre ++ g :: post) raw,paidCut raw pre post g mode hpre hpost evalGate,?_⟩
  intro r
  rw [evalWalk,show raw = rawOf e from rfl,source]
  exact (hl r).2
end SignedPin

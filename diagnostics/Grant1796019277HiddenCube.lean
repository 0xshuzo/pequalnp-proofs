import PEqualNP.Defs
namespace HiddenCube
abbrev B := BitVec 4
def val (x : B) (i : Nat) := x.getLsbD i
def first (s : Fin 5) (a b : Bool) : Bool :=
  match s.val with
  | 0 => a && b
  | 1 => a || b
  | 2 => !a
  | 3 => a
  | _ => false
def arm (s : Fin 3) (h x : Bool) : Bool := if s=0 then h else if s=1 then x else h||x
def last (s : Fin 3) (a b : Bool) : Bool := if s=0 then a&&b else if s=1 then a||b else !a
def eval (p : Fin 5) (a b z : Fin 3) (x : B) : Bool :=
  let h := first p (val x 0) (val x 1)
  last z (arm a h (val x 2)) (arm b h (val x 3))
def cheap (m x : B) : Bool := m != 15 || decide ((Finset.univ.filter
  (fun i : Fin 4 => val x i.val = true)).card ≤ 2)
def ticket (p : Fin 5) (a b z : Fin 3) (x m : B) : Bool := cheap m x && decide
 (∀ y : B, y &&& m = x &&& m → eval p a b z y = eval p a b z x)
def pass (p : Fin 5) (a b z : Fin 3) : Bool :=
  decide (∀ x : B, ∃ m : B, ticket p a b z x m = true)
theorem all : ∀ p a b z, pass p a b z = true := by decide +kernel
end HiddenCube

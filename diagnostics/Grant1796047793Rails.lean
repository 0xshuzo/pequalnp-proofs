import PEqualNP.Defs

namespace FanoRailCosts

def goals : List Nat := [11, 69, 98, 49, 88, 44, 22]
def raws : List Nat := [0, 1, 2, 4, 8, 16, 32, 64]

/-- Row values are complemented exactly when the signal is high at zero. -/
def orient (base row : Bool) : Bool := xor base row
def bitOp (isAnd : Bool) (x y : Bool) : Bool := if isAnd then x && y else x || y
def profile (kind : Nat) (x y : Bool) : Bool :=
  if kind = 0 then x && y else if kind = 1 then x || y
  else if kind = 2 then x && !y else y && !x

theorem signedBinary (gate a b : Bool) :
    ∃ kind : Fin 4, ∀ x y : Bool,
      orient (bitOp gate a b) (bitOp gate x y) =
        profile kind.val (orient a x) (orient b y) := by
  cases gate <;> cases a <;> cases b <;> decide

theorem signedUnary (base row : Bool) : orient (!base) (!row) = orient base row := by
  cases base <;> cases row <;> rfl

def gives (t x y : Nat) : Bool :=
  ((x &&& y) == t) || ((x ||| y) == t) ||
  ((x ^^^ (x &&& y)) == t) || ((y ^^^ (x &&& y)) == t)

/-- A target can feed a new target gate only if that target was already present. -/
def outputIndependent : Bool :=
  goals.all fun t => goals.all fun a => (List.range 128).all fun x =>
    !(gives t a x) || t == a || t == x

theorem noOutputShortcut : outputIndependent = true := by decide +kernel

def privateInputs (t : Nat) : List Nat := (List.range 128).filter fun a =>
  !(goals.contains a) && !(raws.contains a) && raws.any (gives t a)

def jointInputs (t : Nat) : List (Nat × Nat) :=
  let forbidden := goals ++ raws ++ privateInputs t
  let available := (List.range 128).filter (fun x => !(forbidden.contains x))
  available.flatMap fun a =>
    (available.filter (fun b => a < b && gives t a b)).map (fun b => (a,b))

theorem sevenAndThirtySix :
    goals.all (fun t => (privateInputs t).length == 7 &&
                         (jointInputs t).length == 36) = true := by
  decide +kernel

end FanoRailCosts

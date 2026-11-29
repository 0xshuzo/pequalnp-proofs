import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9822.GuardPair

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

abbrev Ctx := Fin 8 → Bool
-- The eight context variables are original pins 0,3,4,5,6,7,8,9.
def full (c : Ctx) (x y : Bool) : Bool :=
  (x && y) || (c 1 && c 2) || (c 0 && c 2) || (c 0 && c 3) ||
  (x && c 4) || (y && c 5) || (c 1 && c 6) || (c 2 && c 7) ||
  (c 3 && c 5) || (c 5 && c 7) || (c 4 && c 7) || (c 4 && c 6) || (c 3 && c 6)
def core (c : Ctx) := full c false false
def board (side : Bool) (c : Ctx) (x y : Bool) :=
  if side then full c y x else full c x y
def partner (side : Bool) (c : Ctx) := if side then c 5 else c 4
def other (side : Bool) (c : Ctx) := if side then c 4 else c 5
def virtual (side : Bool) (c : Ctx) :=
  if side then c 4 && c 3 else c 5 && c 6
def raised (side : Bool) (c : Ctx) : Ctx := fun i =>
  if i=(if side then 5 else 4) then true else c i
def weak (side : Bool) (c : Ctx) : Bool :=
  core c || (!partner side c && other side c)
def strong (side : Bool) (c : Ctx) : Bool := core c || virtual side c

theorem first_reader {side : Bool} (guard : Ctx → Bool)
    (decoder : Ctx → Bool → Bool → Bool)
    (works : ∀ c x y, decoder c (x || guard c) y = board side c x y)
    (c : Ctx) (h : guard c = true) : weak side c = true := by
  have eqs : ∀ y, board side c false y = board side c true y := by
    intro y
    calc
      _ = decoder c (false || guard c) y := (works c false y).symm
      _ = decoder c (true || guard c) y := by simp [h]
      _ = _ := works c true y
  have tab : ∀ (s : Bool) (d : Ctx),
      (board s d false false = board s d true false ∧
       board s d false true = board s d true true) → weak s d = true := by decide +kernel
  exact tab side c ⟨eqs false,eqs true⟩

theorem monotone_reader {side : Bool} (guard : Ctx → Bool)
    (decoder : Ctx → Bool → Bool → Bool)
    (works : ∀ c x y, decoder c (x || guard c) y = board side c x y)
    (up : ∀ c, guard c = true → guard (raised side c) = true)
    (c : Ctx) (h : guard c = true) : strong side c = true := by
  have tab : ∀ (s : Bool) (d : Ctx),
      weak s d = true → weak s (raised s d) = true → strong s d = true := by decide +kernel
  exact tab side c (first_reader guard decoder works c h)
    (first_reader guard decoder works _ (up c h))

-- The monotone mask is attainable as a safe guard, so its two exceptional pairs cannot be deleted.
theorem sharp : ∀ (s : Bool) (c : Ctx) (x y : Bool),
    board s c (x || strong s c) y = board s c x y := by decide +kernel

theorem raw_excluded {side : Bool} (i : Fin 8)
    (decoder : Ctx → Bool → Bool → Bool) :
    ¬ ∀ c x y, decoder c (x || c i) y = board side c x y := by
  intro h
  have miss : ∀ (s : Bool) (j : Fin 8), ∃ c : Ctx, c j = true ∧ weak s c = false := by decide +kernel
  obtain ⟨c,good,bad⟩ := miss side i
  have eq := first_reader (fun d => d i) decoder h c good
  rw [bad] at eq
  contradiction

end PEqualNP.Outside.L_meta_9822.GuardPair

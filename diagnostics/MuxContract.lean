import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.L_meta_9755_aux.MuxContract

def mux (s h l : Bool) := if s then h else l
def join (kind x y : Bool) := if kind then x || y else x && y

/-- A direct binary continuation of the low arm needs at most three sites
in total together with the selector, once the two input rails are available. -/
theorem one_tail (s a h kind : Bool) :
    mux s (join kind a h) a =
      if kind then a || (s && h) else a && ((!s) || h) := by
  cases s <;> cases a <;> cases h <;> cases kind <;> rfl

/-- If the low arm is sound everywhere, absorption erases every use of its
output in the high continuation. The continuation itself can be arbitrary. -/
theorem safe_tail (s a : Bool) (k : Bool → Bool)
    (safe : a = true → mux s (k a) a = true) :
    mux s (k a) a = (a || (s && k false)) := by
  cases a <;> cases s <;> simp_all [mux]

/-- Every context with a single binary use of the low arm collapses to a
constant or the other wire when that arm is false. -/
theorem erase_operand (kind h : Bool) :
    join kind false h = (if kind then h else false) ∧
    join kind h false = (if kind then h else false) := by
  cases kind <;> cases h <;> decide

/-- The order requirement for a low arm independent of the two selector
inputs follows directly from monotonicity of the computed graph. -/
theorem safe_zero_row {X : Type} (s a h f : X → Bool) (clamp : X → X)
    (constant : ∀ x, s (clamp x) = false) (indep : ∀ x, a (clamp x) = a x)
    (increasing : ∀ x, f (clamp x) = true → f x = true)
    (exactRow : ∀ x, mux (s x) (h x) (a x) = f x) :
    ∀ x, a x = true → mux (s x) (h x) (a x) = true := by
  intro x yes
  apply (exactRow x).trans
  apply increasing x
  calc
    f (clamp x) = mux (s (clamp x)) (h (clamp x)) (a (clamp x)) := (exactRow _).symm
    _ = a x := by simp [mux, constant, indep]
    _ = true := yes

abbrev X := BitVec 10
def graph (x : X) : Bool := ((x &&& 17) == 17) || ((x &&& 33) == 33) || ((x &&& 6) == 6) || ((x &&& 66) == 66) || ((x &&& 12) == 12) || ((x &&& 132) == 132) || ((x &&& 24) == 24) || ((x &&& 264) == 264) || ((x &&& 528) == 528) || ((x &&& 160) == 160) || ((x &&& 288) == 288) || ((x &&& 320) == 320) || ((x &&& 576) == 576) || ((x &&& 640) == 640)
theorem monotone_on_clamp (x mask : X) : graph (x &&& mask) = true → graph x = true := by
  simp only [graph]
  bv_decide
end PEqualNP.Outside.L_meta_9755_aux.MuxContract

import PEqualNP.Outside.L_meta_18717
import PEqualNP.MetaComplexity.Helpers.ForestElim

namespace PEqualNP.Outside.L_meta_9838.Pendant11
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MetaComplexity.Helpers.Forest

def cycle (x : Fin 6 → Bool) := (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) ||
  (x 3 && x 4) || (x 4 && x 5) || (x 5 && x 0)
def block (x : Fin 8 → Bool) := (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) ||
  (x 3 && x 4) || (x 4 && x 5) || (x 5 && x 0) || (x 0 && x 6) || (x 6 && x 7)
def clamp (f : (Fin 8 → Bool) → Bool) (i : Fin 8) (b : Bool) (x : Fin 8 → Bool) :=
  f (Function.update x i b)
def w (v : Nat) (i : Fin 8) := v.testBit i.val
def rel : Fin 8 → Fin 6 := ![0,1,2,3,4,5,0,0]

theorem floor : ¬ HasCircuitSize 8 block 10 := by
  intro h
  have dep : ∃ x, block (Function.update x 7 (!(x 7))) ≠ block x := by
    exact ⟨w 64,by decide +kernel⟩
  have surv : ∀ b, ∃ x y, clamp block 7 b x ≠ clamp block 7 b y := by
    intro b
    cases b <;> exact ⟨w 0,w 3,by decide +kernel⟩
  obtain ⟨b,t,price,bought⟩ := gate_elim_at 7 block 7 10 dep surv h
  obtain ⟨C,ok,sz,ev⟩ := bought
  have small : HasCircuitSize 8 (clamp block 7 b) 8 := ⟨C,ok,by omega,ev⟩
  have mid : ∃ x, clamp block 7 b (Function.update x 6 (!(x 6))) ≠ clamp block 7 b x := by
    cases b <;> exact ⟨w 1,by decide +kernel⟩
  have more : ∃ x y, clamp (clamp block 7 b) 6 false x ≠ clamp (clamp block 7 b) 6 false y := by
    cases b <;> exact ⟨w 0,w 3,by decide +kernel⟩
  have fixed := one_gate_at 7 (clamp block 7 b) 6 false 7 mid more small
  have renamed := relabel_size rel (clamp (clamp block 7 b) 6 false) 7 fixed
  have eq : (fun x => clamp (clamp block 7 b) 6 false (x ∘ rel)) = cycle := by
    funext x
    simp [clamp, Function.update, block,cycle,Function.comp_def,rel]
  apply PEqualNP.Outside.L_meta_18717
  change HasCircuitSize 6 cycle 7
  rwa [eq] at renamed
end PEqualNP.Outside.L_meta_9838.Pendant11

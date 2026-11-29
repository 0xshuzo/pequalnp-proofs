import PEqualNP.Outside.L_meta_18717
import PEqualNP.MetaComplexity.Helpers.ForestElim
namespace PEqualNP.Outside.L_meta_9838.ThetaPorts
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MetaComplexity.Helpers.Forest
abbrev Word := Fin 11 → Bool
abbrev Ticket := Fin 11 × Nat
def target (x : Word) := (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) ||
  (x 3 && x 4) || (x 4 && x 5) || (x 5 && x 0) ||
  (x 0 && x 6) || (x 6 && x 7) || (x 7 && x 3) ||
  (x 0 && x 8) || (x 8 && x 9) || (x 9 && x 3)
def word (m : Nat) (i : Fin 11) : Bool := m.testBit i.val
def leave (f : Word → Bool) : List Ticket → (Word → Bool)
  | [] => f
  | t :: ts => leave (fun x => f (Function.update x t.1 false)) ts

def certified (f : Word → Bool) (z : Nat) : List Ticket → Bool
  | [] => true
  | t :: ts =>
      let a := word t.2
      let g := fun x => f (Function.update x t.1 false)
      (decide (f (Function.update a t.1 (!(a t.1))) ≠ f a) &&
        decide (g (word z) ≠ g (word 0))) && certified g z ts

theorem deduct (s : Nat) (z : Nat) (f : Word → Bool) (ts : List Ticket) :
    certified f z ts = true → HasCircuitSize 14 f (s+ts.length) →
      HasCircuitSize 14 (leave f ts) s := by
  induction ts generalizing f with
  | nil => intro _ h; simpa [leave] using h
  | cons t ts ih =>
    intro hcert h
    simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at hcert
    apply ih (f:=fun x => f (Function.update x t.1 false)) hcert.2
    apply one_gate_at 10 f t.1 false (s+ts.length)
    · exact ⟨word t.2,hcert.1.1⟩
    · exact ⟨word z,word 0,hcert.1.2⟩
    · simpa [Nat.add_assoc] using h



def tickets : List Ticket := [(6,1),(7,8),(8,1),(9,8)]
def transport : Fin 11 → Fin 6 := ![0,1,2,3,4,5,0,0,0,0,0]
theorem valid : certified target 3 tickets=true := by decide +kernel
def cycle (x : Fin 6 → Bool) := (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) ||
  (x 3 && x 4) || (x 4 && x 5) || (x 5 && x 0)
set_option maxRecDepth 8192 in
theorem finalMap (x : Fin 6 → Bool) : leave target tickets (x ∘ transport) = cycle x := by
  simp [leave,target,tickets,Function.update,Function.comp_def,transport,cycle] <;> ac_rfl
theorem floor : ¬ HasCircuitSize 11 target 11 := by
  intro h
  have hh := deduct 7 3 target tickets valid h
  have rr := relabel_size transport (leave target tickets) 7 hh
  apply PEqualNP.Outside.L_meta_18717
  change HasCircuitSize 6 cycle 7
  have eq : (fun x => leave target tickets (x ∘ transport)) = cycle := funext finalMap
  rw [← eq]
  exact rr
theorem sliceFloor (f : Word→Bool) (agree : ∀x, x 10=false → f x=target x) :
    ¬ HasCircuitSize 11 f 11 := by
  intro h
  have eq : (fun x => f (Function.update x 10 false))=target := by
    funext x
    rw [agree _ (by simp)]
    simp [target,Function.update]
  have sub : HasCircuitSize 11 (fun x => f (Function.update x 10 false)) 11 := by
    by_cases active : ∃a : Word, f (Function.update a 10 (!(a 10)))≠f a
    · have nc : ∃ x y : Word, f (Function.update x 10 false) ≠ f (Function.update y 10 false) := by
        refine ⟨word 3,word 0,?_⟩
        have e : target (word 3) ≠ target (word 0) := by decide +kernel
        simpa only [←congrFun eq (word 3),←congrFun eq (word 0)] using e
      obtain ⟨C,ok,sz,ev⟩ := one_gate_at 10 f 10 false 10 active nc h
      exact ⟨C,ok,by omega,ev⟩
    · have same : (fun x => f (Function.update x 10 false))=f := by
        funext x
        cases val : x 10 with
        | true =>
          have e : f (Function.update x 10 (!(x 10)))=f x := by
            by_contra ne
            exact active ⟨x,ne⟩
          simpa only [val,Bool.not_true] using e
        | false =>
          have e : Function.update x 10 false=x := by rw [←val];exact Function.update_eq_self _ _
          rw [e]
      rw [same]
      exact h
  exact floor (eq ▸ sub)

/-- Free taps that become raw coordinates, aliases or the dummy false bit on the
    clamped face cannot realize the four-arm block within eleven paid gates. -/
theorem namedPorts {n : Nat} (f : (Fin n → Bool) → Bool) (label : Fin n → Fin 11)
    (h : ∀ x : Word, x 10 = false → f (x ∘ label) = target x) : ¬ HasCircuitSize n f 11 := by
  intro c
  apply sliceFloor (fun x => f (x ∘ label)) h
  exact relabel_size label f 11 c
end PEqualNP.Outside.L_meta_9838.ThetaPorts

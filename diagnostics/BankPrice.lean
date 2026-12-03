import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_121.BankPrice
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Domain (V : Type) := (V → Bool) → Prop
inductive Query (F : Set (LinClause V)) (P : Set (Finset V)) : Domain V → Nat → Prop where
  | stop {S : Domain V} {C} (h : C ∈ F) (falseOn : ∀ x, S x → ¬LinClauseSat x C) : Query F P S 0
  | split {S : Domain V} {i j} (f : Finset V) (h : f ∈ P)
      (left : Query F P (fun x => S x ∧ ¬LinEqSat x (f,false)) i)
      (right : Query F P (fun x => S x ∧ ¬LinEqSat x (f,true)) j) : Query F P S (i+j+1)


/-- A lower potential may price a learned failure region by its own earlier derivation. -/
theorem price {F : Set (LinClause V)} {P : Set (Finset V)}
    (v : Domain V → Nat)
    (stop : ∀ (S : Domain V) (C : LinClause V), C ∈ F →
      (∀ x, S x → ¬LinClauseSat x C) → v S = 0)
    (split : ∀ (S : Domain V) (f : Finset V), f ∈ P →
      v S ≤ v (fun x => S x ∧ ¬LinEqSat x (f,false)) +
        v (fun x => S x ∧ ¬LinEqSat x (f,true)) + 1)
    {S n} (tree : Query F P S n) : v S ≤ n := by
  induction tree with
  | stop h falseOn => rw [stop _ _ h falseOn]
  | split f h l r il ir =>
    exact (split _ f h).trans (by omega)

/-- Replacing a learned clause by any stronger source can only help every later tree. -/
theorem replace {F G : Set (LinClause V)} {P : Set (Finset V)}
    (strong : ∀ C ∈ F, ∃ D ∈ G, ∀ x, LinClauseSat x D → LinClauseSat x C)
    {S n} (prog : Query F P S n) : Query G P S n := by
  induction prog with
  | stop h falseOn =>
    obtain ⟨D, hd, ent⟩ := strong _ h
    exact .stop hd (fun x hx hit => falseOn x hx (ent x hit))
  | split f h left right il ir => exact .split f h il ir

theorem restrict {F : Set (LinClause V)} {P : Set (Finset V)} {S n}
    (prog : Query F P S n) : ∀ U : Domain V, (∀ x, U x → S x) → Query F P U n := by
  induction prog with
  | stop h falseOn =>
    intro U sub
    exact .stop h (fun x hx => falseOn x (sub x hx))
  | split f h left right il ir =>
    intro U sub
    apply Query.split f h
    · exact il _ (fun x hx => ⟨sub x hx.1, hx.2⟩)
    · exact ir _ (fun x hx => ⟨sub x hx.1, hx.2⟩)

end PEqualNP.Outside.L_pcx_121.BankPrice

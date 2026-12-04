import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_181.SharpCover
open PEqualNP.ProofComplexity
abbrev C := LinClause Bool

def A : C := {({false},true),({false,true},true)}
def B : C := {({false},false),({false,true},false)}
def R : C := {({true},true)}
def F : Set C := { E | E=A ∨ E=B }
def boards : List (Bool → Bool) := [fun _ => false, fun i => i, fun i => !i, fun _ => true]

def truth (a : Bool → Bool) (E : C) : Bool :=
  decide (∃ q ∈ E, (Odd ((q.1.filter fun v => a v = true).card) ↔ q.2=true))

theorem truth_ok (a : Bool → Bool) (E : C) : truth a E = true ↔ LinClauseSat a E := by
  simp [truth,LinClauseSat,LinEqSat]

def weakTest (P E : C) : Bool := boards.all fun a => !(truth a P) || truth a E

def resTest (P Q E : C) : Bool := decide (∃ q ∈ P,
  q.2 = false ∧ (q.1,true)∈Q ∧ E = P.erase (q.1,false) ∪ Q.erase (q.1,true))

def step (xs : List C) (E : C) : Bool :=
  xs.any fun P => weakTest P E || xs.any fun Q => resTest P Q E

private theorem wacc {xs : List C} {P E : C} (m : P ∈ xs)
    (w : ∀ a, LinClauseSat a P → LinClauseSat a E) : step xs E = true := by
  apply List.any_eq_true.mpr
  refine ⟨P,m,?_⟩
  suffices z : weakTest P E = true by simp [z]
  apply List.all_eq_true.mpr
  intro a _
  cases h : truth a P with
  | false => simp [h]
  | true => simp [h,(truth_ok a E).2 (w a ((truth_ok a P).1 h))]

private theorem racc {xs : List C} {P Q E : C} (m : P ∈ xs) (n : Q ∈ xs)
    (r : IsLinResolvent P Q E) : step xs E = true := by
  apply List.any_eq_true.mpr
  refine ⟨P,m,?_⟩
  suffices good : (xs.any fun Q => resTest P Q E) = true by simp [good]
  apply List.any_eq_true.mpr
  refine ⟨Q,n,?_⟩
  obtain ⟨f,mf,nf,ef⟩ := r
  apply decide_eq_true
  exact ⟨(f,false),mf,rfl,nf,ef⟩

private theorem accepted {xs : List C} {E : C} (ax : ∀ P∈F, P∈xs)
    (d : IsLinDerivation F (E::xs)) : step xs E = true := by
  cases d with
  | ax _ a => exact wacc (ax _ a) (fun _ h => h)
  | weak _ m w => exact wacc m w
  | res _ m n r => exact racc m n r

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem table :
    ∀ E ∈ (Finset.univ : Finset C),
      (!(step [A,B] E) || !(step [E,A,B] R)) = true := by decide

theorem two_impossible (E : C) : ¬ IsLinDerivation F [R,E,A,B] := by
  intro d
  have prev : IsLinDerivation F [E,A,B] := by cases d <;> assumption
  have a := accepted (xs:=[A,B]) (fun P h => by change P=A ∨ P=B at h; rcases h with rfl|rfl <;> simp) prev
  have b := accepted (xs:=[E,A,B]) (fun P h => by change P=A ∨ P=B at h; rcases h with rfl|rfl <;> simp) d
  have bad := table E (Finset.mem_univ E)
  simp [a,b] at bad

end PEqualNP.Outside.L_pcx_181.SharpCover

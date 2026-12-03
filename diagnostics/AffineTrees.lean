import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_121.AffineTrees
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev Domain (V : Type) := (V → Bool) → Prop
inductive Tree (F : Set (LinClause V)) (P : Set (Finset V)) :
    LinClause V → Nat → Nat → Prop where
  | leaf {C} (h : C ∈ F) : Tree F P C 0 0
  | weak {C D n u} (d : Tree F P C n u)
      (ent : ∀ a, LinClauseSat a C → LinClauseSat a D) : Tree F P D n (u+1)
  | split {A B f i j u v} (visible : f ∈ P) (left : Tree F P A i u) (right : Tree F P B j v)
      (a : (f,false) ∈ A) (b : (f,true) ∈ B) :
      Tree F P (A.erase (f,false) ∪ B.erase (f,true)) (i+j+1) (u+v)
inductive Query (F : Set (LinClause V)) (P : Set (Finset V)) : Domain V → Nat → Prop where
  | stop {S C} (h : C ∈ F) (falseOn : ∀ x, S x → ¬LinClauseSat x C) : Query F P S 0
  | split {S i j} (f : Finset V) (h : f ∈ P)
      (left : Query F P (fun x => S x ∧ ¬LinEqSat x (f,false)) i)
      (right : Query F P (fun x => S x ∧ ¬LinEqSat x (f,true)) j) : Query F P S (i+j+1)

theorem extract {F : Set (LinClause V)} {P : Set (Finset V)} {C n u}
    (prog : Tree F P C n u) : ∀ S : Domain V,
    (∀ x, S x → ¬LinClauseSat x C) → Query F P S n := by
  induction prog with
  | leaf h => intro S falseOn; exact .stop h falseOn
  | weak prog ent ih =>
    intro S falseOn
    exact ih S (fun x hx yes => falseOn x hx (ent x yes))
  | @split A B f i j u v visible left right a b il ir =>
    intro S hx
    apply Query.split f visible
    · apply il
      intro x h pos
      obtain ⟨q,hq,hit⟩ := pos
      by_cases eq : q=(f,false)
      · exact h.2 (eq ▸ hit)
      · exact hx x h.1 ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩),hit⟩
    · apply ir
      intro x h pos
      obtain ⟨q,hq,hit⟩ := pos
      by_cases eq : q=(f,true)
      · exact h.2 (eq ▸ hit)
      · exact hx x h.1 ⟨q,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq,hq⟩),hit⟩

theorem no_unary_atom {F : Set (LinClause V)} {P : Set (Finset V)} {C n u}
    (prog : Tree F P C n u) {f : Finset V} (absent : ∀ A ∈ F, ∀ b : Bool, (f,b) ∉ A) :
    ∀ b : Bool, (f,b) ∈ C → 1 ≤ u := by
  induction prog with
  | leaf h => intro b hb; exact False.elim (absent _ h b hb)
  | weak h ent ih => intro b hb; omega
  | split visible left right a b il ir =>
    intro sign h
    rcases Finset.mem_union.mp h with ha | hb
    · have := il sign (Finset.mem_of_mem_erase ha)
      omega
    · have := ir sign (Finset.mem_of_mem_erase hb)
      omega

theorem two_unaries_at_pivot {F : Set (LinClause V)} {P : Set (Finset V)}
    {A B : LinClause V} {f : Finset V} {i j u v : Nat}
    (left : Tree F P A i u) (right : Tree F P B j v) (a : (f,false) ∈ A) (b : (f,true) ∈ B)
    (absent : ∀ C ∈ F, ∀ sign : Bool, (f,sign) ∉ C) : 2 ≤ u+v := by
  have h := no_unary_atom left absent false a
  have k := no_unary_atom right absent true b
  omega
end PEqualNP.Outside.L_pcx_121.AffineTrees

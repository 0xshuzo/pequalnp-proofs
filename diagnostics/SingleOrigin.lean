import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121.SingleOrigin
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

/-- A resolution cone can read the same marked external row any number of times. -/
inductive Cone (F : Set (LinClause V)) (W : LinClause V) : LinClause V → Bool → Prop where
  | raw {C} (mem : C ∈ F) : Cone F W C false
  | extra : Cone F W W true
  | join {A B f u v} (left : Cone F W A u) (right : Cone F W B v)
      (first : (f,false) ∈ A) (second : (f,true) ∈ B) :
      Cone F W (A.erase (f,false) ∪ B.erase (f,true)) (u || v)

theorem profile {F : Set (LinClause V)} {W C : LinClause V} {used : Bool} {f : Finset V}
    (emptyRaw : ∀ D ∈ F, ∀ s : Bool, (f,s) ∉ D) (prog : Cone F W C used) :
    ∀ s : Bool, (f,s) ∈ C ↔ used = true ∧ (f,s) ∈ W := by
  induction prog with
  | raw mem =>
    intro s
    simp [emptyRaw _ mem s]
  | extra => intro s; simp
  | @join A B g u v left right first second il ir =>
    intro s
    by_cases e : f = g
    · subst g
      obtain ⟨hu, hw₀⟩ := (il false).mp first
      obtain ⟨hv, hw₁⟩ := (ir true).mp second
      subst u
      subst v
      cases s with
      | false =>
        have ha := (ir false).mpr ⟨rfl,hw₀⟩
        simp [Finset.mem_union,Finset.mem_erase,ha,hw₀]
      | true =>
        have hb := (il true).mpr ⟨rfl,hw₁⟩
        simp [Finset.mem_union,Finset.mem_erase,hb,hw₁]
    · have e₀ : (f,s) ≠ (g,false) := fun k => e (congrArg Prod.fst k)
      have e₁ : (f,s) ≠ (g,true) := fun k => e (congrArg Prod.fst k)
      simp only [Finset.mem_union,Finset.mem_erase,e₀,e₁,not_false_eq_true,true_and,
        il s,ir s,Bool.or_eq_true]
      tauto

theorem impossible {F : Set (LinClause V)} {W : LinClause V} {f : Finset V} {s : Bool}
    (emptyRaw : ∀ D ∈ F, ∀ t : Bool, (f,t) ∉ D) (introduced : (f,s) ∈ W) :
    ¬Cone F W ∅ true := by
  intro p
  have h := (profile emptyRaw p s).mpr ⟨rfl,introduced⟩
  simpa using h

end PEqualNP.Outside.L_pcx_121.SingleOrigin

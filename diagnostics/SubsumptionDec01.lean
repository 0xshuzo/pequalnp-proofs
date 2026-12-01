import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_subsumption
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

/-- At each marked line a syntactically stronger clause is already available. -/
inductive Marked (F : Set (LinClause V)) : List (LinClause V) → ℕ → Prop
  | start : Marked F [] 0
  | ax {pi n C} : Marked F pi n → C∈F → Marked F (C::pi) n
  | res {pi n C D R} : Marked F pi n → C∈pi → D∈pi →
      IsLinResolvent C D R → Marked F (R::pi) n
  | weak {pi n C D} : Marked F pi n → C∈pi →
      (∀ a, LinClauseSat a C → LinClauseSat a D) → Marked F (D::pi) n
  | sub {pi n C D} : Marked F pi n → C∈pi → C⊆D → Marked F (D::pi) (n+1)

theorem shrink_res {C D R C' D' : LinClause V} (hr : IsLinResolvent C D R)
    (hc : C'⊆C) (hd : D'⊆D) :
    C'⊆R ∨ D'⊆R ∨ ∃ T, IsLinResolvent C' D' T ∧ T⊆R := by
  obtain ⟨f,_,_,rfl⟩ := hr
  by_cases a : (f,false)∈C'
  · by_cases b : (f,true)∈D'
    · right;right
      refine ⟨_,⟨f,a,b,rfl⟩,?_⟩
      intro q m
      rcases Finset.mem_union.mp m with ml | mr
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ml
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hc mem⟩)
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp mr
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hd mem⟩)
    · right;left;intro q mq
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun eq => b (eq ▸ mq),hd mq⟩)
  · left;intro q mq
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun eq => a (eq ▸ mq),hc mq⟩)

structure Reduced (F : Set (LinClause V)) (pi rho : List (LinClause V)) (n : ℕ) : Prop where
  deriv : IsLinDerivation F rho
  bound : rho.length+n≤pi.length
  cover : ∀ C∈pi, ∃ t∈rho, t⊆C

theorem retain {F : Set (LinClause V)} {pi rho n C T} (r : Reduced F pi rho n)
    (newLine : IsLinDerivation F (T::rho)) (sub : T⊆C) : Reduced F (C::pi) (T::rho) n := by
  refine ⟨newLine,by have := r.bound;simp only [List.length_cons];omega,?_⟩
  intro u m
  rcases List.mem_cons.mp m with rfl | inOld
  · exact ⟨_,List.mem_cons_self,sub⟩
  · obtain ⟨v,mv,sv⟩ := r.cover _ inOld
    exact ⟨_,List.mem_cons_of_mem _ mv,sv⟩

theorem skipLine {F : Set (LinClause V)} {pi rho n C T n'} (r : Reduced F pi rho n)
    (mem : T∈rho) (sub : T⊆C) (bound : rho.length+n'≤(C::pi).length) :
    Reduced F (C::pi) rho n' := by
  refine ⟨r.deriv,bound,?_⟩
  intro u m
  rcases List.mem_cons.mp m with rfl | inOld
  · exact ⟨_,mem,sub⟩
  · exact r.cover _ inOld

theorem reduce {F : Set (LinClause V)} {pi n} (d : Marked F pi n) :
    ∃ rho, Reduced F pi rho n := by
  induction d with
  | start => exact ⟨[],.mk .nil (by simp) (by simp)⟩
  | ax _ rule ih =>
    obtain ⟨rho,r⟩ := ih
    exact ⟨_,retain r (.ax r.deriv rule) (Finset.Subset.refl _)⟩
  | weak _ m w ih =>
    obtain ⟨rho,r⟩ := ih
    obtain ⟨t,mt,sub⟩ := r.cover _ m
    exact ⟨_,retain r (.weak r.deriv mt (fun a ⟨v,mv,sv⟩ => w a ⟨v,sub mv,sv⟩)) (Finset.Subset.refl _)⟩
  | sub _ m incl ih =>
    obtain ⟨rho,r⟩ := ih
    obtain ⟨t,mt,sub⟩ := r.cover _ m
    exact ⟨_,skipLine r mt (sub.trans incl) (by have := r.bound;simp only [List.length_cons];omega)⟩
  | res _ a b hr ih =>
    obtain ⟨rho,r⟩ := ih
    obtain ⟨x,mx,hx⟩ := r.cover _ a
    obtain ⟨y,my,hy⟩ := r.cover _ b
    rcases shrink_res hr hx hy with sx | sy | ⟨t,rt,st⟩
    · exact ⟨_,skipLine r mx sx (by have := r.bound;simp only [List.length_cons];omega)⟩
    · exact ⟨_,skipLine r my sy (by have := r.bound;simp only [List.length_cons];omega)⟩
    · exact ⟨_,retain r (.res r.deriv mx my rt) st⟩

theorem shortest_has_no_redundant_line (F : Set (LinClause V)) {pi n} (d : Marked F pi n)
    (root : (∅ : LinClause V)∈pi)
    (shortest : ∀ rho, IsLinDerivation F rho → (∅ : LinClause V)∈rho → pi.length≤rho.length) :
    n=0 := by
  obtain ⟨rho,r⟩ := reduce d
  obtain ⟨t,mt,sub⟩ := r.cover _ root
  have eq : t=∅ := Finset.Subset.antisymm sub (Finset.empty_subset _)
  have := shortest rho r.deriv (eq ▸ mt)
  have := r.bound
  omega
end PEqualNP.Outside.L_pcx_134_subsumption

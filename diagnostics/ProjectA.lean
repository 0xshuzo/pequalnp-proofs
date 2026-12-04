import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121_aux.Project
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev ClauseV (V : Type) := PEqualNP.ProofComplexity.Clause V
def foreign (f : Finset V) := ¬ ∃ x : V, f = {x}
def hot (v : Finset V → Bool) (C : LinClause V) := ∃ f, foreign f ∧ (f,v f) ∈ C
def fits (A : ClauseV V) (C : LinClause V) := ∀ l ∈ A, (({l.1} : Finset V),l.2) ∈ C

inductive Trace (F : Set (ClauseV V)) (v : Finset V → Bool) : List (LinClause V) → ℕ → Prop where
 | nil : Trace F v [] 0
 | ax {t n} (prev : Trace F v t n) {C} (raw : C ∈ F) : Trace F v (linOfClause C :: t) n
 | weak {t n C D} (prev : Trace F v t n) (mem : C ∈ t) (w : ∀ a, LinClauseSat a C → LinClauseSat a D)
     (visible : hot v D) : Trace F v (D :: t) (n+1)
 | coord {t n A B} (prev : Trace F v t n) (a : A ∈ t) (b : B ∈ t) (x : V)
     (pa : (({x} : Finset V),false) ∈ A) (pb : (({x} : Finset V),true) ∈ B) :
     Trace F v ((A.erase ({x},false) ∪ B.erase ({x},true)) :: t) n
 | parity {t n A B} (prev : Trace F v t n) (a : A ∈ t) (b : B ∈ t) (f : Finset V)
     (oddForm : foreign f) (pa : (f,false) ∈ A) (pb : (f,true) ∈ B) :
     Trace F v ((A.erase (f,false) ∪ B.erase (f,true)) :: t) (n+1)

theorem sound {F : Set (ClauseV V)} {v t n} (h : Trace F v t n) :
    IsLinDerivation ((fun C => linOfClause C) '' F) t := by
  induction h with
  | nil => exact .nil
  | ax prev raw ih => exact .ax ih ⟨_,raw,rfl⟩
  | weak prev mem w visible ih => exact .weak ih mem w
  | coord prev a b x pa pb ih => exact .res ih a b ⟨_,pa,pb,rfl⟩
  | parity prev a b f oddForm pa pb ih => exact .res ih a b ⟨_,pa,pb,rfl⟩

private theorem coldParent {v : Finset V → Bool} {A B : LinClause V} {f : Finset V} {s : Bool}
    (cold : ¬hot v (A.erase (f,s) ∪ B))
    (safe : ¬(foreign f ∧ v f = s)) : ¬hot v A := by
  rintro ⟨g,fg,mem⟩
  apply cold
  refine ⟨g,fg,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_,mem⟩)⟩
  intro e
  have eg := congrArg Prod.fst e
  change g = f at eg
  subst g
  exact safe ⟨fg,congrArg Prod.snd e⟩

private theorem keep {A : ClauseV V} {C : LinClause V} {f : Finset V} {s : Bool}
    (h : fits A C) (ok : ∀ l ∈ A, (({l.1} : Finset V),l.2) ≠ (f,s)) :
    fits A (C.erase (f,s)) := fun l hl => Finset.mem_erase.mpr ⟨ok l hl,h l hl⟩

private theorem co {x : V} {s : Bool} {A : ClauseV V} {C : LinClause V}
    (z : fits A C) : fits (A.erase (x,s)) (C.erase ({x},s)) := by
  intro l mem
  obtain ⟨hne,ha⟩ := Finset.mem_erase.mp mem
  refine Finset.mem_erase.mpr ⟨?_,z _ ha⟩
  rcases l with ⟨y,b⟩
  intro eq
  have hf := congrArg Prod.fst eq
  have hs := congrArg Prod.snd eq
  change ({y} : Finset V) = {x} at hf
  have : y = x := Finset.singleton_inj.mp hf
  exact hne (Prod.ext this hs)

private theorem capture {A : ClauseV V} {C : LinClause V} {x : V} {s : Bool}
    (z : fits A C) (miss : (x,s) ∉ A) : fits A (C.erase ({x},s)) := by
  have e : A.erase (x,s) = A := Finset.erase_eq_of_notMem miss
  simpa only [e] using (co (x:=x) (s:=s) z)

private theorem merged {A B : ClauseV V} {C D : LinClause V} (a : fits A C) (b : fits B D) :
    fits (A ∪ B) (C ∪ D) := by
  intro l h
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.mem_union_left _ (a _ h)
  · exact Finset.mem_union_right _ (b _ h)

def covers (v : Finset V → Bool) (u : List (ClauseV V)) (t : List (LinClause V)) :=
  ∀ C ∈ t, ¬hot v C → ∃ A ∈ u, fits A C

private theorem next {v : Finset V → Bool} {u u' : List (ClauseV V)} {t : List (LinClause V)}
    {C : LinClause V} (h : covers v u t) (incl : ∀ A ∈ u, A ∈ u')
    (front : ¬hot v C → ∃ A ∈ u', fits A C) : covers v u' (C::t) := by
  intro D hd cold
  rcases List.mem_cons.mp hd with e | e
  · subst D; exact front cold
  · obtain ⟨A,ha,fit⟩ := h _ e cold
    exact ⟨A,incl A ha,fit⟩

theorem project {F : Set (ClauseV V)} {v t n} (h : Trace F v t n) :
    ∃ u, IsDerivation F u ∧ u.length+n ≤ t.length ∧ covers v u t := by
  classical
  induction h with
  | nil => exact ⟨[],.nil,by simp,by simp [covers]⟩
  | @ax t n prev C raw ih =>
    obtain ⟨u,good,hlen,cover⟩ := ih
    refine ⟨C::u,.ax good raw,by simp_all only [List.length_cons]; omega,
      next cover (fun A ha => List.mem_cons_of_mem _ ha) ?_⟩
    exact fun _ => ⟨C,List.mem_cons_self,fun l hl => Finset.mem_image.mpr ⟨l,hl,rfl⟩⟩
  | weak prev mem w visible ih =>
    obtain ⟨u,good,hlen,cover⟩ := ih
    exact ⟨u,good,by simp only [List.length_cons]; omega,
      next cover (fun _ z => z) (fun cold => False.elim (cold visible))⟩
  | @parity t n A B prev ma mb f ff pa pb ih =>
    obtain ⟨u,good,hlen,cover⟩ := ih
    refine ⟨u,good,by simp only [List.length_cons]; omega,next cover (fun _ z => z) ?_⟩
    intro cold
    have escape (x : V) (s d : Bool) : (({x} : Finset V),s) ≠ (f,d) := by
      intro e
      exact ff ⟨x,(congrArg Prod.fst e).symm⟩
    cases hv : v f with
    | false =>
      have cb : ¬hot v B := coldParent (by simpa only [Finset.union_comm] using cold)
        (fun z => by simp [hv] at z)
      obtain ⟨P,hp,fit⟩ := cover B mb cb
      exact ⟨P,hp,fun l hl => Finset.mem_union_right _ (keep fit (fun j _ => escape j.1 j.2 true) l hl)⟩
    | true =>
      have ca : ¬hot v A := coldParent cold (fun z => by simp [hv] at z)
      obtain ⟨P,hp,fit⟩ := cover A ma ca
      exact ⟨P,hp,fun l hl => Finset.mem_union_left _ (keep fit (fun j _ => escape j.1 j.2 false) l hl)⟩
  | @coord t n A B prev ma mb x pa pb ih =>
    obtain ⟨u,good,hlen,cover⟩ := ih
    let R := A.erase ({x},false) ∪ B.erase ({x},true)
    by_cases hits : hot v R
    · exact ⟨u,good,by simp only [List.length_cons]; omega,
        next cover (fun _ z => z) (fun cold => False.elim (cold hits))⟩
    have ff : ¬foreign ({x} : Finset V) := fun h => h ⟨x,rfl⟩
    have ca : ¬hot v A := coldParent hits (fun z => ff z.1)
    have cb : ¬hot v B := coldParent (by simpa only [R,Finset.union_comm] using hits) (fun z => ff z.1)
    obtain ⟨P,hp,fa⟩ := cover _ ma ca
    obtain ⟨Q,hq,fb⟩ := cover _ mb cb
    by_cases h₁ : (x,false) ∈ P
    · by_cases h₂ : (x,true) ∈ Q
      · let Z := Q.erase (x,true) ∪ P.erase (x,false)
        have zr : IsResolvent Q P Z := ⟨x,h₂,h₁,rfl⟩
        refine ⟨Z::u,.res good hq hp zr,by simp only [List.length_cons]; omega,
          next cover (fun _ z => List.mem_cons_of_mem _ z) (fun _ => ⟨Z,List.mem_cons_self,?_⟩)⟩
        simpa only [Z,Finset.union_comm] using merged (co (x:=x) (s:=true) fb) (co (x:=x) (s:=false) fa)
      · exact ⟨u,good,by simp only [List.length_cons]; omega,
          next cover (fun _ z => z) (fun _ => ⟨Q,hq,fun l hl => Finset.mem_union_right _ (capture fb h₂ l hl)⟩)⟩
    · exact ⟨u,good,by simp only [List.length_cons]; omega,
        next cover (fun _ z => z) (fun _ => ⟨P,hp,fun l hl => Finset.mem_union_left _ (capture fa h₁ l hl)⟩)⟩

theorem refute {F : Set (ClauseV V)} {v t n} (h : Trace F v t n) (endLine : ∅ ∈ t) :
    ∃ u, IsRefutation F u ∧ u.length+n ≤ t.length := by
  obtain ⟨u,der,len,cover⟩ := project h
  obtain ⟨C,hC,hfit⟩ := cover _ endLine (by simp [hot])
  have e : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun l hl => Finset.notMem_empty _ (hfit l hl))
  exact ⟨u,⟨der,e ▸ hC⟩,len⟩

end PEqualNP.Outside.L_pcx_121_aux.Project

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

inductive Ledger (F : Set (ClauseV V)) :
    List (LinClause V) → List (LinClause V) → List (Finset V) → Prop where
 | nil : Ledger F [] [] []
 | ax {t ws qs} (prev : Ledger F t ws qs) {C} (raw : C ∈ F) : Ledger F (linOfClause C :: t) ws qs
 | weak {t ws qs C D} (prev : Ledger F t ws qs) (mem : C ∈ t) (w : ∀ a, LinClauseSat a C → LinClauseSat a D) :
     Ledger F (D :: t) (D::ws) qs
 | coord {t ws qs A B} (prev : Ledger F t ws qs) (a : A ∈ t) (b : B ∈ t) (x : V)
     (pa : (({x} : Finset V),false) ∈ A) (pb : (({x} : Finset V),true) ∈ B) :
     Ledger F ((A.erase ({x},false) ∪ B.erase ({x},true)) :: t) ws qs
 | parity {t ws qs A B} (prev : Ledger F t ws qs) (a : A ∈ t) (b : B ∈ t) (f : Finset V)
     (ff : foreign f) (pa : (f,false) ∈ A) (pb : (f,true) ∈ B) :
     Ledger F ((A.erase (f,false) ∪ B.erase (f,true)) :: t) ws (f::qs)

theorem annotate {F : Set (ClauseV V)} {t} (h : IsLinDerivation ((fun C => linOfClause C) '' F) t) :
    ∃ ws qs, Ledger F t ws qs := by
  classical
  induction h with
  | nil => exact ⟨[],[],.nil⟩
  | ax prev raw ih =>
    obtain ⟨ws,qs,ledger⟩ := ih
    obtain ⟨C,hC,rfl⟩ := raw
    exact ⟨_,_,.ax ledger hC⟩
  | weak prev mem w ih =>
    obtain ⟨ws,qs,ledger⟩ := ih
    exact ⟨_,_,.weak ledger mem w⟩
  | res prev ma mb r ih =>
    obtain ⟨ws,qs,ledger⟩ := ih
    obtain ⟨f,pa,pb,rfl⟩ := r
    by_cases isCoord : ∃ x, f = {x}
    · obtain ⟨x,rfl⟩ := isCoord
      exact ⟨_,_,.coord ledger ma mb x pa pb⟩
    · exact ⟨_,_,.parity ledger ma mb f isCoord pa pb⟩

theorem activated {F : Set (ClauseV V)} {t ws qs} (h : Ledger F t ws qs) (v : Finset V → Bool)
    (visible : ∀ W ∈ ws, hot v W) : Trace F v t (ws.length + qs.length) := by
  induction h with
  | nil => exact .nil
  | ax prev raw ih => exact .ax (ih visible) raw
  | weak prev mem w ih =>
    have p := Trace.weak (ih (fun W h => visible W (List.mem_cons_of_mem _ h))) mem w
      (visible _ List.mem_cons_self)
    simpa only [List.length_cons,Nat.succ_add,Nat.add_one] using p
  | coord prev ma mb x pa pb ih => exact .coord (ih visible) ma mb x pa pb
  | parity prev ma mb f ff pa pb ih =>
    simpa only [List.length_cons,Nat.add_succ,Nat.add_one] using Trace.parity (ih visible) ma mb f ff pa pb

theorem coveredPrice {F : Set (ClauseV V)} {t ws qs} (h : Ledger F t ws qs)
    (bot : ∅ ∈ t) (w : ∃ v, ∀ W ∈ ws, hot v W) {k : ℕ}
    (floor : ∀ u, IsRefutation F u → k ≤ u.length) : k+ws.length+qs.length ≤ t.length := by
  obtain ⟨v,hv⟩ := w
  obtain ⟨u,pr,le⟩ := refute (activated h v hv) bot
  have := floor _ pr
  omega

def supported (W : LinClause V) (f : Finset V) := ∃ s : Bool, (f,s) ∈ W

theorem supportRows {F : Set (ClauseV V)} {t ws qs} (L : Ledger F t ws qs) :
    ∀ C ∈ t, ∀ f, foreign f → supported C f → ∃ W ∈ ws, supported W f := by
  induction L with
  | nil => simp
  | ax prev raw ih =>
    intro D hd f ff s
    rcases List.mem_cons.mp hd with e | e
    · subst D
      obtain ⟨b,hb⟩ := s
      obtain ⟨l,_,eq⟩ := Finset.mem_image.mp hb
      exact (ff ⟨l.1,(congrArg Prod.fst eq).symm⟩).elim
    · exact ih D e f ff s
  | weak prev mem w ih =>
    intro D hd f ff s
    rcases List.mem_cons.mp hd with e | e
    · subst D; exact ⟨_,List.mem_cons_self,s⟩
    · obtain ⟨W,hw,sw⟩ := ih D e f ff s
      exact ⟨W,List.mem_cons_of_mem _ hw,sw⟩
  | coord prev a b x pa pb ih =>
    intro D hd f ff s
    rcases List.mem_cons.mp hd with e | e
    · subst D
      obtain ⟨d,h⟩ := s
      rcases Finset.mem_union.mp h with e | e
      · exact ih _ a _ ff ⟨d,(Finset.mem_erase.mp e).2⟩
      · exact ih _ b _ ff ⟨d,(Finset.mem_erase.mp e).2⟩
    · exact ih D e f ff s
  | parity prev a b x xf pa pb ih =>
    intro D hd f ff s
    rcases List.mem_cons.mp hd with e | e
    · subst D
      obtain ⟨d,h⟩ := s
      rcases Finset.mem_union.mp h with e | e
      · exact ih _ a _ ff ⟨d,(Finset.mem_erase.mp e).2⟩
      · exact ih _ b _ ff ⟨d,(Finset.mem_erase.mp e).2⟩
    · exact ih D e f ff s

theorem supportPivots {F : Set (ClauseV V)} {t ws qs} (L : Ledger F t ws qs) :
    ∀ f ∈ qs, foreign f ∧ ∃ W ∈ ws, supported W f := by
  induction L with
  | nil => simp
  | ax prev raw ih => exact ih
  | weak prev mem w ih =>
    intro f hf
    obtain ⟨ff,W,hw,s⟩ := ih f hf
    exact ⟨ff,W,List.mem_cons_of_mem _ hw,s⟩
  | coord prev a b x pa pb ih => exact ih
  | parity prev a b x ff pa pb ih =>
    intro g hg
    rcases List.mem_cons.mp hg with e | e
    · subst g; exact ⟨ff,supportRows prev _ a _ ff ⟨false,pa⟩⟩
    · exact ih g e

private theorem hotPair {A B : LinClause V} {f g : Finset V} (nf : foreign f) (ng : foreign g)
    (h : f ≠ g) (a : supported A f) (b : supported B g) : ∃ v, hot v A ∧ hot v B := by
  classical
  obtain ⟨s,hs⟩ := a
  obtain ⟨d,hd⟩ := b
  let v (k : Finset V) := if k=f then s else d
  exact ⟨v,⟨f,nf,by simpa only [v,if_pos rfl] using hs⟩,⟨g,ng,by simpa [v,Ne.symm h] using hd⟩⟩

theorem twoTargets {A B : LinClause V} (a : ∃ f, foreign f ∧ supported A f)
    (b : ∃ g, foreign g ∧ supported B g) {x y : Finset V} (xy : x ≠ y)
    (sx : foreign x ∧ (supported A x ∨ supported B x))
    (sy : foreign y ∧ (supported A y ∨ supported B y)) : ∃ v, hot v A ∧ hot v B := by
  classical
  obtain ⟨f,nf,af⟩ := a
  obtain ⟨g,ng,bg⟩ := b
  by_cases fg : f=g
  · subst g
    have help (k : Finset V) (ne : k ≠ f) (sk : foreign k ∧ (supported A k ∨ supported B k)) :
        ∃ v, hot v A ∧ hot v B := by
      rcases sk.2 with ak | bk
      · exact hotPair sk.1 ng ne ak bg
      · exact hotPair nf sk.1 (Ne.symm ne) af bk
    by_cases e : x=f
    · exact help y (fun ey => xy (e.trans ey.symm)) sy
    · exact help x e sx
  · exact hotPair nf ng fg af bg

theorem twoDirectionPrice {F : Set (ClauseV V)} {t A B qs} (h : Ledger F t [A,B] qs)
    (bot : ∅ ∈ t) (a : ∃ f, foreign f ∧ supported A f) (b : ∃ f, foreign f ∧ supported B f)
    {x y} (hx : x ∈ qs) (hy : y ∈ qs) (ne : x ≠ y) {k : ℕ}
    (floor : ∀ u, IsRefutation F u → k ≤ u.length) : k+2+qs.length ≤ t.length := by
  have pr (f : Finset V) (hf : f ∈ qs) : foreign f ∧ (supported A f ∨ supported B f) := by
    obtain ⟨ff,W,hw,s⟩ := supportPivots h f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨ff,Or.inl s⟩
    · exact ⟨ff,Or.inr s⟩
  obtain ⟨v,ha,hb⟩ := twoTargets a b ne (pr _ hx) (pr _ hy)
  apply coveredPrice h bot _ floor
  refine ⟨v,?_⟩
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using
    (fun W (hw : W = A ∨ W = B) => hw.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb))
end PEqualNP.Outside.L_pcx_121_aux.Project

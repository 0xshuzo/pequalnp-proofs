import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32582.Writer
namespace Lib
abbrev CPTs (f:List Bool → List Bool):Prop:=PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f
end Lib
section
namespace Lib.Machines
open Turing
theorem d43 {σ : Type} (f : σ → Option σ) (n:ℕ) :
    (flip bind f)^[n] none=none:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply];exact ih
theorem d59 {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h:∀ c c',f c=some c' → g (emb c)=some (emb c')) :
    ∀ (n:ℕ) (a b : σ),(flip bind f)^[n] (some a)=some b →
      (flip bind g)^[n] (some (emb a))=some (emb b):=by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have:a=b:=Option.some.inj hab
    rw [this];rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa:f a with
    | none =>
      have e:flip bind f (some a)=none:=hfa
      rw [e,d43] at hab
      exact absurd hab (by simp)
    | some c =>
      have e:flip bind f (some a)=some c:=hfa
      have e':flip bind g (some (emb a))=some (emb c):=h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab
section pushes
variable {K:Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
def pushes:TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q=>pushes q+1
  | .peek _ _ q=>pushes q
  | .pop _ _ q=>pushes q
  | .load _ q=>pushes q
  | .branch _ q₁ q₂=>max (pushes q₁) (pushes q₂)
  | .goto _=>0
  | .halt=>0
theorem d58 (q:TM2.Stmt Γ Λ σ) (v : σ) (S:∀ k,List (Γ k)) (k:K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length+pushes q:=by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases h:k=k'
    · subst h
      rw [Function.update_self,List.length_cons];omega
    · rw [Function.update_of_ne h];omega
  | peek k' f q ih=>exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases h:k=k'
    · subst h
      rw [Function.update_self,List.length_tail];omega
    · rw [Function.update_of_ne h]
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux,pushes]
    cases f v
    · exact (ih₂ v S).trans (by have:=le_max_right (pushes q₁) (pushes q₂);omega)
    · exact (ih₁ v S).trans (by have:=le_max_left (pushes q₁) (pushes q₂);omega)
  | goto f=>simp [TM2.stepAux,pushes]
  | halt=>simp [TM2.stepAux,pushes]
end pushes
noncomputable def maxPush (tm:FinTM2):ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l=>pushes (tm.m l)
theorem d86 (tm:FinTM2) (c c':TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h:TM2.step tm.m c=some c') (k:tm.K) :
    (c'.stk k).length ≤ (c.stk k).length+maxPush tm:=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    refine (d58 _ _ _ _).trans ?_
    have:pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f:=fun l=>pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this
theorem d67 (tm:FinTM2) (k:tm.K) :
    ∀ (n:ℕ) (a b:TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a)=some b →
      (b.stk k).length ≤ (a.stk k).length+maxPush tm * n:=by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have:a=b:=Option.some.inj hab
    rw [this];simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa:TM2.step tm.m a with
    | none =>
      have e:flip bind (TM2.step tm.m) (some a)=none:=hfa
      rw [e,d43] at hab
      exact absurd hab (by simp)
    | some c =>
      have e:flip bind (TM2.step tm.m) (some a)=some c:=hfa
      rw [e] at hab
      have h1:=ih c b hab
      have h2:=d86 tm a c hfa k
      rw [Nat.mul_succ];omega
theorem d4 (tm:FinTM2) (s:List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main,tm.initialState,Function.update (fun _=>[]) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ):=by
  unfold initList
  congr 1
  funext k
  by_cases h:k=tm.k₀
  · subst h;simp
  · simp [h]
theorem d5 (tm:FinTM2) (s:List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none,tm.initialState,Function.update (fun _=>[]) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ):=by
  unfold haltList
  congr 1
  funext k
  by_cases h:k=tm.k₁
  · subst h;simp
  · simp [h]
theorem d37 (p:Polynomial ℕ) {x y:ℕ} (h:x ≤ y):p.eval x ≤ p.eval y:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add,Polynomial.eval_add];exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial,Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
def d60:List Bool → TM2.Stmt (fun _:Unit=>Bool) Unit Bool
  | [] => .halt
  | a :: l => .push () (fun _=>a) (d60 l)
def d3 (l:List Bool):Unit → TM2.Stmt (fun _:Unit=>Bool) Unit Bool :=
  fun _ => .pop () (fun _ o=>o.isSome)
    (.branch (fun s=>s)
      (.load (fun _=>false) (.goto fun _=>()))
      (d60 l.reverse))
def d20 (l:List Bool):FinTM2 where
  K:=Unit
  k₀:=()
  k₁:=()
  Γ _:=Bool
  Λ := Unit
  main:=()
  σ := Bool
  initialState:=false
  m:=d3 l
abbrev CLCfg:Type:=TM2.Cfg (fun _:Unit=>Bool) Unit Bool
theorem d17 (S T:List Bool) :
    Function.update (fun _:Unit=>S) () T=fun _=>T:=by
  funext k
  simp
theorem d42 (l:List Bool) (v:Bool) (S:List Bool) :
    TM2.stepAux (d60 l) v (fun _:Unit=>S) =
      (⟨none,v,fun _=>l.reverse++S⟩:CLCfg):=by
  induction l generalizing S with
  | nil=>rfl
  | cons a l ih =>
    simp only [d60,TM2.stepAux]
    rw [d17,ih]
    simp
theorem d64 (l:List Bool) (x:Bool) (a:List Bool) :
    TM2.step (d3 l) (⟨some (),false,fun _=>x :: a⟩:CLCfg) =
      some ⟨some (),false,fun _=>a⟩:=by
  simp only [TM2.step,d3,TM2.stepAux]
  rw [d17]
  simp
theorem d76 (l:List Bool) :
    TM2.step (d3 l) (⟨some (),false,fun _=>[]⟩:CLCfg) =
      some ⟨none,false,fun _=>l⟩:=by
  simp only [TM2.step,d3,TM2.stepAux]
  rw [d17]
  simp only [List.head?_nil,Option.isSome_none,Bool.cond_false,List.tail_nil]
  rw [d42]
  simp
theorem d63 (l:List Bool) (a:List Bool) :
    (flip bind (TM2.step (d3 l)))^[a.length+1]
        (some (⟨some (),false,fun _=>a⟩:CLCfg)) =
      some ⟨none,false,fun _=>l⟩:=by
  induction a with
  | nil=>exact d76 l
  | cons x a ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d3 l))
        (some (⟨some (),false,fun _=>x :: a⟩:CLCfg)) =
        some ⟨some (),false,fun _=>a⟩:=d64 l x a
    rw [e,ih]
theorem d75 (l:List Bool) (a:List Bool) :
    (flip bind (TM2.step (d3 l)))^[a.length+1]
        (some (initList (d20 l) a))=some (haltList (d20 l) l):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (d3 l)))^[a.length+1]
    (some c)) (d4 (d20 l) a)).trans
    (Eq.trans ?_ (congrArg some (d5 (d20 l) l)).symm)
  show (flip bind (TM2.step (d3 l)))^[a.length+1]
    (some (⟨some (),false,Function.update (fun _=>[]) () a⟩:CLCfg)) =
    some (⟨none,false,Function.update (fun _=>[]) () l⟩:CLCfg)
  rw [d17,d17]
  exact d63 l a
theorem d11 (l:List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x:List Bool=>x)
      (fun x:List Bool=>x) (fun _:List Bool=>l)) :=
  ⟨{
    tm:=d20 l
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.X+1
    outputsFun:=fun a =>
      { steps:=a.length+1
        evals_in_steps:=by
          have hm:∀ l:List Bool,List.map (Equiv.refl Bool).invFun l=l:=fun l=>by simp
          exact (congrArg (fun x=>(flip bind (TM2.step (d3 l)))^[a.length+1]
            (some (initList (d20 l) x))) (hm a)).trans
            ((d75 l a).trans
              (congrArg (fun x=>some (haltList (d20 l) x)) (hm l).symm))
        steps_le_m:=by simp } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
section update
variable {ι : Type} [DecidableEq ι] {β : ι → Type}
theorem d51 (E:∀ i,β i) {a b c : ι} (hab:a≠b) (hac:a≠c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z:=by
  rw [Function.update_comm hac.symm,Function.update_comm hab.symm,Function.update_idem]
theorem d50 (E:∀ i,β i) {a b c : ι} (hbc:b≠c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z:=by
  rw [Function.update_comm hbc.symm,Function.update_idem]
end update
variable (M1 M2:FinTM2)
abbrev CK:Type:=Option (M1.K ⊕ M2.K)
abbrev CΓ : CK M1 M2 → Type
  | none=>M2.Γ M2.k₀
  | some (Sum.inl k)=>M1.Γ k
  | some (Sum.inr k)=>M2.Γ k
abbrev CΛ : Type:=M1.Λ ⊕ M2.Λ ⊕ Bool
abbrev Cσ : Type:=M1.σ × M2.σ × Option (M2.Γ M2.k₀)
variable {M1 M2}
def tr1:TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s=>f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o=>(f s.1 o,s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o=>(f s.1 o,s.2)) (tr1 q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr (Sum.inr false))
def tr2:TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s=>f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o=>(s.1,f s.2.1 o,s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o=>(s.1,f s.2.1 o,s.2.2)) (tr2 q)
  | .load a q => .load (fun s=>(s.1,a s.2.1,s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s=>Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt
variable (M1 M2)
def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _=>Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o=>(s.1,s.2.1,o.map φ))
      (.branch (fun s=>s.2.2.isSome)
        (.push none (fun s=>s.2.2.getD d) (.goto fun _=>Sum.inr (Sum.inr false)))
        (.goto fun _=>Sum.inr (Sum.inr true)))
def tB:Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _=>Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o=>(s.1,s.2.1,o))
      (.branch (fun s=>s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s=>s.2.2.getD d)
          (.goto fun _=>Sum.inr (Sum.inr true)))
        (.goto fun _=>Sum.inr (Sum.inl M2.main)))
def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l=>tr1 (M1.m l)
  | Sum.inr (Sum.inl l)=>tr2 (M2.m l)
  | Sum.inr (Sum.inr false)=>tA M1 M2 φ d
  | Sum.inr (Sum.inr true)=>tB M1 M2 d
def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀)):FinTM2 :=
  haveI:=M1.kFin
  haveI:=M2.kFin
  haveI:=M1.ΛFin
  haveI:=M2.ΛFin
  haveI:=M1.σFin
  haveI:=M2.σFin
  haveI:=M2.Γk₀Fin
  { K:=CK M1 M2
    k₀:=some (Sum.inl M1.k₀)
    k₁:=some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main:=Sum.inl M1.main
    σ := Cσ M1 M2
    initialState:=(M1.initialState,M2.initialState,none)
    Γk₀Fin:=M1.Γk₀Fin
    m:=prog M1 M2 φ d }
variable {M1 M2}
def d49 (S:∀ k,List (M1.Γ k)):∀ k,List (CΓ M1 M2 k)
  | none=>[]
  | some (Sum.inl k)=>S k
  | some (Sum.inr _)=>[]
def d48 (S:∀ k,List (M2.Γ k)):∀ k,List (CΓ M1 M2 k)
  | none=>[]
  | some (Sum.inl _)=>[]
  | some (Sum.inr k)=>S k
theorem d13 (S:∀ k,List (M1.Γ k)) (k:M1.K) (x:List (M1.Γ k)) :
    (d49 (Function.update S k x):∀ k,List (CΓ M1 M2 k)) =
      Function.update (d49 S) (some (Sum.inl k)) x:=by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)];rfl
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j=x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j=S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];rfl
theorem d12 (S:∀ k,List (M2.Γ k)) (k:M2.K) (x:List (M2.Γ k)) :
    (d48 (Function.update S k x):∀ k,List (CΓ M1 M2 k)) =
      Function.update (d48 S) (some (Sum.inr k)) x:=by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j=x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j=S j
      rw [Function.update_of_ne h]
theorem d56 :
    (d49 (fun _=>[]):∀ k,List (CΓ M1 M2 k))=fun _=>[]:=by
  funext j;rcases j with _ | j | j <;> rfl
theorem d55 :
    (d48 (fun _=>[]):∀ k,List (CΓ M1 M2 k))=fun _=>[]:=by
  funext j;rcases j with _ | j | j <;> rfl
def emb1 (w:M2.σ × Option (M2.Γ M2.k₀)) (c:TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl),(c.var,w),d49 c.stk⟩
def emb2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (c:TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l=>Sum.inr (Sum.inl l)),(u,c.var,b),d48 c.stk⟩
theorem sim1 (w:M2.σ × Option (M2.Γ M2.k₀)) (q:TM2.Stmt M1.Γ M1.Λ M1.σ) (v:M1.σ)
    (S:∀ k,List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v,w):Cσ M1 M2) (d49 S)=emb1 w (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [d13] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [d13] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem sim2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (q:TM2.Stmt M2.Γ M2.Λ M2.σ) (v:M2.σ)
    (S:∀ k,List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u,v,b):Cσ M1 M2) (d48 S)=emb2 u b (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [d12] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [d12] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:Option (M2.Γ M2.k₀))
theorem step1 (w:M2.σ × Option (M2.Γ M2.k₀)) (c c':TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h:TM2.step M1.m c=some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c)=some (emb1 w c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)
theorem step2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (c c':TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h:TM2.step M2.m c=some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c)=some (emb2 u b c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)
def st (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)):∀ k,List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _=>[])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u
theorem st_fst (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁))=l:=by
  unfold st
  rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp),Function.update_self]
theorem st_snd (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) none=t:=by
  unfold st
  rw [Function.update_of_ne (by simp),Function.update_self]
theorem st_thd (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))=u:=by
  unfold st
  rw [Function.update_self]
theorem d66 (l l':List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l'=st l' t u :=
  d51 _ (by simp) (by simp) _ _ _ _
theorem d41 (l:List (M1.Γ M1.k₁)) (t t' u:List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) none t'=st l t' u :=
  d50 _ (by simp) _ _ _ _
theorem d90 (l:List (M1.Γ M1.k₁)) (t u u':List (M2.Γ M2.k₀)) :
    Function.update (st l t u:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u'=st l t u' :=
  Function.update_idem _ _ _
theorem d79 (l:List (M1.Γ M1.k₁)) :
    (st l [] []:∀ k,List (CΓ M1 M2 k)) =
      Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l:=by
  unfold st
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp)]
theorem st_end (u:List (M2.Γ M2.k₀)) :
    (st [] [] u:∀ k,List (CΓ M1 M2 k)) =
      Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u:=by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
variable {M1 M2:FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)
abbrev CCfg (M1 M2:FinTM2):Type:=TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
theorem d89 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (x:M1.Γ M1.k₁) (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st (x :: l) t u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)),(v1,v2,some (φ x)),st l (φ x :: t) u⟩:=by
  simp only [TM2.step,prog,tA,TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons,List.tail_cons,Option.map_some,Option.isSome_some,Bool.cond_true,
    Option.getD_some]
  rw [d66,st_snd,d41]
theorem d105 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st [] t u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,none),st [] t u⟩:=by
  simp only [TM2.step,prog,tA,TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil,List.tail_nil,Option.map_none,Option.isSome_none,Bool.cond_false]
  rw [d66]
theorem d88 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (x:M2.Γ M2.k₀) (t u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] (x :: t) u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,some x),st [] t (x :: u)⟩:=by
  simp only [TM2.step,prog,tB,TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.getD_some]
  rw [d41,st_thd,d90]
theorem d104 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:Option (M2.Γ M2.k₀))
    (u:List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] [] u⟩:CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),st [] [] u⟩:=by
  simp only [TM2.step,prog,tB,TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [d41]
theorem loopA (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (u:List (M2.Γ M2.k₀)) :
    ∀ (l:List (M1.Γ M1.k₁)) (t:List (M2.Γ M2.k₀)) (b:Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length+1]
          (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st l t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,none),st [] ((l.map φ).reverse++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t b;exact d105 φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,b),st (x :: l) t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)),(v1,v2,some (φ x)),st l (φ x :: t) u⟩ :=
      d89 φ dd v1 v2 b x l t u
    rw [e,ih]
    simp
theorem loopB (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) :
    ∀ (t u:List (M2.Γ M2.k₀)) (b:Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length+1]
          (some (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] t u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),st [] [] (t.reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u b;exact d104 φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)),(v1,v2,b),st [] (x :: t) u⟩:CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)),(v1,v2,some x),st [] t (x :: u)⟩ :=
      d88 φ dd v1 v2 b x t u
    rw [e,ih]
    simp
theorem d120 (d:Option (M2.Γ M2.k₀)) (hd:d=none → IsEmpty (M2.Γ M2.k₀))
    (v1:M1.σ) (v2:M2.σ) (o:List (M1.Γ M1.k₁)) :
    ∃ n,n ≤ 2 * o.length+2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)),(v1,v2,none),
            Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)),(v1,v2,none),
          Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩:=by
  cases d with
  | none =>
    have:=hd rfl
    have ho:o=[]:=by
      cases o with
      | nil=>rfl
      | cons x _=>exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1,by omega,?_⟩
    show some _=some _
    simp only [prog,tA,TM2.stepAux,List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl,Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse++[]).length+1+(o.length+1),by simp;omega,?_⟩
    rw [Function.iterate_add_apply,← d79,loopA,loopB,← st_end]
    simp
theorem d114 (d:Option (M2.Γ M2.k₀)) (i:List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState,none) (initList M1 i)=initList (comp M1 M2 φ d) i:=by
  rw [d4]
  refine Eq.trans ?_ (d4 (comp M1 M2 φ d) i).symm
  show (⟨_,_,d49 _⟩:CCfg M1 M2)=_
  rw [d13,d56]
  rfl
theorem d115 (w:M2.σ × Option (M2.Γ M2.k₀)) (o:List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)),(M1.initialState,w),
        Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2):=by
  rw [d5]
  show (⟨_,_,d49 _⟩:CCfg M1 M2)=_
  rw [d13,d56]
  rfl
theorem d112 (u:M1.σ) (i:List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)),(u,M2.initialState,none),
        Function.update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2):=by
  rw [d4]
  show (⟨_,_,d48 _⟩:CCfg M1 M2)=_
  rw [d12,d55]
  rfl
theorem d113 (d:Option (M2.Γ M2.k₀)) (o:List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o)=haltList (comp M1 M2 φ d) o:=by
  rw [d5]
  refine Eq.trans ?_ (d5 (comp M1 M2 φ d) o).symm
  show (⟨_,_,d48 _⟩:CCfg M1 M2)=_
  rw [d12,d55]
  rfl
theorem d136 (d:Option (M2.Γ M2.k₀)) (hd:d=none → IsEmpty (M2.Γ M2.k₀))
    (i:List (M1.Γ M1.k₀)) (o1:List (M1.Γ M1.k₁)) (o2:List (M2.Γ M2.k₁)) (s1 s2:ℕ)
    (h1:(flip bind (TM2.step M1.m))^[s1] (some (initList M1 i))=some (haltList M1 o1))
    (h2:(flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n,n ≤ s1+(2 * o1.length+2)+s2∧o1.length ≤ i.length+maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2):=by
  have p1:=d59 (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState,none)) (step1 φ d _) s1 _ _ h1
  rw [d114 φ d,d115] at p1
  obtain ⟨nt,hnt,pt⟩:=d120 φ d hd M1.initialState M2.initialState o1
  have p2:=d59 (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [d112,d113 φ d] at p2
  refine ⟨s2+(nt+s1),by omega,?_,?_⟩
  · have:=d67 M1 M1.k₁ s1 _ _ h1
    rw [d5,d4] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h:M1.k₁=M1.k₀
    · rw [h,Function.update_self]
    · rw [Function.update_of_ne h];simp
  · rw [Function.iterate_add_apply,Function.iterate_add_apply,p1,pt,p2]
    rfl
theorem d77 {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1:TM2ComputableInPolyTime ea eb f)
    (c2:TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a=>g (f a))):=by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x=>c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d:Option (c2.tm.Γ c2.tm.k₀) :=
    if h:Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd:d=none → IsEmpty (c2.tm.Γ c2.tm.k₀):=by
    intro h
    by_cases hn:Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d,hn] at h
    · exact not_nonempty_iff.mp hn
  let T:Polynomial ℕ :=
    c1.time+(Polynomial.C 2 * (Polynomial.X+Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X+Polynomial.C (maxPush c1.tm) * c1.time)
  have key:∀ a,∃ n,n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))):=by
    intro a
    have r1:=c1.outputsFun a
    have r2:=c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)):=by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y))=_
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2:(flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))):=by
      rw [hφ];exact r2.evals_in_steps
    obtain ⟨n,hn,hlen,hrun⟩:=d136 φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n,hn.trans ?_,hrun⟩
    have b1:=r1.steps_le_m
    have b2:=r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul:maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time:=Nat.mul_le_mul_left _ b1
    have b3:Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length+maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time:=d37 _ (by omega)
    simp only [T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,List.length_map]
    omega
  exact ⟨{
    tm:=comp c1.tm c2.tm φ d
    inputAlphabet:=c1.inputAlphabet
    outputAlphabet:=c2.outputAlphabet
    time:=T
    outputsFun:=fun a =>
      ⟨⟨Classical.choose (key a),(Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
variable {Γ₀ Γ₁:Type}
abbrev FΓ (Γ₀ Γ₁:Type):Option Bool → Type
  | some false => Γ₀
  | none=>Option Γ₀
  | some true => Γ₁
def fmProg (φ : Γ₀ → Option Γ₁) (d:Option Γ₁):Bool → TM2.Stmt (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
  | false =>
    .pop (some false) (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push none (fun s=>s) (.goto fun _=>false))
        (.goto fun _=>true))
  | true =>
    .pop none (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.branch (fun s=>(s.bind φ).isSome)
          (match d with
            | some dd => .push (some true) (fun s=>(s.bind φ).getD dd) (.goto fun _=>true)
            | none => .goto fun _=>true)
          (.goto fun _=>true))
        .halt)
def fm [Fintype Γ₀] (φ : Γ₀ → Option Γ₁) (d:Option Γ₁):FinTM2 where
  K:=Option Bool
  k₀:=some false
  k₁:=some true
  Γ := FΓ Γ₀ Γ₁
  Λ := Bool
  main:=false
  σ := Option Γ₀
  initialState:=none
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=fmProg φ d
def fst3 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁):∀ k,List (FΓ Γ₀ Γ₁ k) :=
  Function.update (Function.update (Function.update (fun _=>[])
    (some false) l) none t) (some true) u
theorem d99 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u (some false)=l:=by
  unfold fst3
  rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp),Function.update_self]
theorem d81 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u none=t:=by
  unfold fst3
  rw [Function.update_of_ne (by simp),Function.update_self]
theorem d131 (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    fst3 l t u (some true)=u:=by
  unfold fst3
  rw [Function.update_self]
theorem d47 (l l':List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (fst3 l t u) (some false) l'=fst3 l' t u :=
  d51 _ (by simp) (by simp) _ _ _ _
theorem d27 (l:List Γ₀) (t t':List (Option Γ₀)) (u:List Γ₁) :
    Function.update (fst3 l t u) none t'=fst3 l t' u :=
  d50 _ (by simp) _ _ _ _
theorem d82 (l:List Γ₀) (t:List (Option Γ₀)) (u u':List Γ₁) :
    Function.update (fst3 l t u) (some true) u'=fst3 l t u' :=
  Function.update_idem _ _ _
theorem d98 (l:List Γ₀) :
    (fst3 l [] []:∀ k,List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (FΓ Γ₀ Γ₁ k)) (some false) l:=by
  unfold fst3
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp),Function.update_of_ne (by simp)]
theorem d132 (u:List Γ₁) :
    (fst3 [] [] u:∀ k,List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (FΓ Γ₀ Γ₁ k)) (some true) u:=by
  unfold fst3
  congr 1
  rw [Function.update_eq_self_iff.mpr,Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]
abbrev FCfg (Γ₀ Γ₁:Type):Type:=TM2.Cfg (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
variable (φ : Γ₀ → Option Γ₁) (d:Option Γ₁)
theorem d134 (b:Option Γ₀) (x : Γ₀) (l:List Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false,b,fst3 (x :: l) t u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some false,some x,fst3 l (some x :: t) u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d99]
  simp only [List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rw [d47,d81,d27]
theorem d164 (b:Option Γ₀) (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false,b,fst3 [] t u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some true,none,fst3 [] t u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d99]
  simp only [List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rw [d47]
theorem d133 (hd:d=none → ∀ x,φ x=none) (b:Option Γ₀) (x : Γ₀)
    (t:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true,b,fst3 [] (some x :: t) u⟩:FCfg Γ₀ Γ₁) =
      some ⟨some true,some x,fst3 [] t ((φ x).toList++u)⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d81]
  simp only [List.head?_cons,List.tail_cons,Option.join_some,Option.isSome_some,
    Bool.cond_true,Option.bind_some]
  rw [d27]
  cases hφ : φ x with
  | none=>simp
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some,Bool.cond_true,TM2.stepAux,
        Option.toList_some,List.singleton_append]
      rw [d131,d82]
      simp [hφ]
theorem d163 (b:Option Γ₀) (u:List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true,b,fst3 [] [] u⟩:FCfg Γ₀ Γ₁) =
      some ⟨none,none,fst3 [] [] u⟩:=by
  simp only [TM2.step,fmProg,TM2.stepAux]
  rw [d81]
  simp only [List.head?_nil,List.tail_nil,Option.join_none,Option.isSome_none,
    Bool.cond_false]
  rw [d27]
theorem d162 (u:List Γ₁) :
    ∀ (l:List Γ₀) (t:List (Option Γ₀)) (b:Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[l.length+1]
          (some (⟨some false,b,fst3 l t u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some true,none,fst3 [] (l.reverse.map some++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t b;exact d164 φ d b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (fmProg φ d))
        (some (⟨some false,b,fst3 (x :: l) t u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some false,some x,fst3 l (some x :: t) u⟩:=d134 φ d b x l t u
    rw [e,ih]
    simp
theorem d161 (hd:d=none → ∀ x,φ x=none) :
    ∀ (t:List Γ₀) (u:List Γ₁) (b:Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[t.length+1]
          (some (⟨some true,b,fst3 [] (t.map some) u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨none,none,fst3 [] [] ((t.filterMap φ).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u b;exact d163 φ d b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (fmProg φ d))
        (some (⟨some true,b,fst3 [] ((x :: t).map some) u⟩:FCfg Γ₀ Γ₁)) =
        some ⟨some true,some x,fst3 [] (t.map some) ((φ x).toList++u)⟩ :=
      d133 φ d hd b x (t.map some) u
    rw [e,ih]
    cases hφ : φ x <;> simp [hφ]
theorem fm_run [Fintype Γ₀] (hd:d=none → ∀ x,φ x=none) (l:List Γ₀) :
    (flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
        (some (initList (fm φ d) l))=some (haltList (fm φ d) (l.filterMap φ)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
    (some c)) (d4 (fm φ d) l)).trans
    (Eq.trans ?_ (congrArg some (d5 (fm φ d) (l.filterMap φ))).symm)
  show (flip bind (TM2.step (fmProg φ d)))^[l.length+1+(l.length+1)]
    (some (⟨some false,none,Function.update (fun _=>[]) (some false) l⟩:FCfg Γ₀ Γ₁)) =
    some (⟨none,none,Function.update (fun _=>[]) (some true) (l.filterMap φ)⟩:FCfg Γ₀ Γ₁)
  rw [Function.iterate_add_apply,← d98,d162,← d132]
  have:=d161 φ d hd l.reverse [] none
  rw [List.length_reverse] at this
  simpa [List.filterMap_reverse] using this
theorem d7 {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h:∀ a,eb (f a)=(ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:d=none → ∀ x,φ x=none:=by
    intro hdn x
    by_cases hn:Nonempty βΓ
    · simp [d,hn] at hdn
    · cases hφ : φ x with
      | none=>rfl
      | some y=>exact absurd ⟨y⟩ hn
  exact ⟨{
    tm:=fm φ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 2 * Polynomial.X+Polynomial.C 2
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=fm_run φ d hd (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (fmProg φ d)))^[(ea a).length+1 +
            ((ea a).length+1)] (some (initList (fm φ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
inductive TPK:Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq
instance:Fintype TPK :=
  Fintype.ofList [.inp,.t1,.t2,.t3,.out] (fun x=>by cases x <;> simp)
inductive TPL:Type
  | a | b | c | e
  deriving DecidableEq
instance:Fintype TPL :=
  Fintype.ofList [.a,.b,.c,.e] (fun x=>by cases x <;> simp)
variable {Γ₀ Γ₁:Type}
abbrev TPΓ (Γ₀ Γ₁:Type):TPK → Type
  | .inp => Γ₀
  | .t1=>Option Γ₀
  | .t2=>Option Γ₀
  | .t3=>Option Γ₀
  | .out => Γ₁
def d52 (φ : Γ₀ → Option Γ₁) (d:Option Γ₁) (lbl:TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s=>(s.bind φ).isSome)
    (match d with
      | some dd => .push .out (fun s=>(s.bind φ).getD dd) (.goto fun _=>lbl)
      | none => .goto fun _=>lbl)
    (.goto fun _=>lbl)
def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | .a =>
    .pop .inp (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push .t1 (fun s=>s) (.goto fun _ => .a))
        (.goto fun _ => .b))
  | .b =>
    .pop .t1 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.push .t2 (fun s=>s) (d52 φ₂ d .b))
        (.goto fun _ => .c))
  | .c =>
    .pop .t2 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (.push .t3 (fun s=>s) (.goto fun _ => .c))
        (.goto fun _ => .e))
  | .e =>
    .pop .t3 (fun _ o=>o.join)
      (.branch (fun s=>s.isSome)
        (d52 φ₁ d .e)
        .halt)
def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁):FinTM2 where
  K:=TPK
  k₀ := .inp
  k₁ := .out
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := .a
  σ := Option Γ₀
  initialState:=none
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=tpProg φ₁ φ₂ d
def st5 (l:List Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁):∀ k,List (TPΓ Γ₀ Γ₁ k)
  | .inp=>l
  | .t1=>a
  | .t2=>b
  | .t3=>c
  | .out=>u
theorem d54 (l l':List Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .inp l'=st5 l' a b c u:=by
  funext k;cases k <;> simp [st5]
theorem d31 (l:List Γ₀) (a a' b c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t1 a'=st5 l a' b c u:=by
  funext k;cases k <;> simp [st5]
theorem d30 (l:List Γ₀) (a b b' c:List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t2 b'=st5 l a b' c u:=by
  funext k;cases k <;> simp [st5]
theorem d29 (l:List Γ₀) (a b c c':List (Option Γ₀)) (u:List Γ₁) :
    Function.update (st5 l a b c u) .t3 c'=st5 l a b c' u:=by
  funext k;cases k <;> simp [st5]
theorem d53 (l:List Γ₀) (a b c:List (Option Γ₀)) (u u':List Γ₁) :
    Function.update (st5 l a b c u) .out u'=st5 l a b c u':=by
  funext k;cases k <;> simp [st5]
theorem d106 (l:List Γ₀) :
    (st5 l [] [] [] []:∀ k,List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (TPΓ Γ₀ Γ₁ k)) .inp l:=by
  funext k;cases k <;> simp [st5]
theorem d151 (u:List Γ₁) :
    (st5 [] [] [] [] u:∀ k,List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _=>[]:∀ k,List (TPΓ Γ₀ Γ₁ k)) .out u:=by
  funext k;cases k <;> simp [st5]
abbrev TPCfg (Γ₀ Γ₁:Type):Type:=TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d:Option Γ₁)
theorem d127 (s:Option Γ₀) (x : Γ₀) (l:List Γ₀) (a b c:List (Option Γ₀))
    (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a,s,st5 (x :: l) a b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .a,some x,st5 l (some x :: a) b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d54,d31]
theorem d150 (s:Option Γ₀) (a b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a,s,st5 [] a b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .b,none,st5 [] a b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d54]
theorem d126 (hd:d=none → ∀ x,φ₂ x=none) (s:Option Γ₀) (x : Γ₀)
    (a b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b,s,st5 [] (some x :: a) b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .b,some x,st5 [] a (some x :: b) c ((φ₂ x).toList++u)⟩:=by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d31,d30,hφ]
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d31,d30,
        d53,hφ]
theorem d149 (s:Option Γ₀) (b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b,s,st5 [] [] b c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .c,none,st5 [] [] b c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d31]
theorem d125 (s:Option Γ₀) (x : Γ₀) (b c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c,s,st5 [] [] (some x :: b) c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .c,some x,st5 [] [] b (some x :: c) u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d30,d29]
theorem d148 (s:Option Γ₀) (c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c,s,st5 [] [] [] c u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .e,none,st5 [] [] [] c u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d30]
theorem d124 (hd:d=none → ∀ x,φ₁ x=none) (s:Option Γ₀) (x : Γ₀)
    (c:List (Option Γ₀)) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e,s,st5 [] [] [] (some x :: c) u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨some .e,some x,st5 [] [] [] c ((φ₁ x).toList++u)⟩:=by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d29,hφ]
  | some y =>
    cases d with
    | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step,tpProg,d52,TM2.stepAux,st5,d29,d53,hφ]
theorem d147 (s:Option Γ₀) (u:List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e,s,st5 [] [] [] [] u⟩:TPCfg Γ₀ Γ₁) =
      some ⟨none,none,st5 [] [] [] [] u⟩:=by
  simp [TM2.step,tpProg,TM2.stepAux,st5,d29]
theorem d146 (b c:List (Option Γ₀)) (u:List Γ₁) :
    ∀ (l:List Γ₀) (a:List (Option Γ₀)) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
          (some (⟨some .a,s,st5 l a b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .b,none,st5 [] (l.reverse.map some++a) b c u⟩:=by
  intro l
  induction l with
  | nil=>intro a s;exact d150 φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .a,s,st5 (x :: l) a b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .a,some x,st5 l (some x :: a) b c u⟩:=d127 φ₁ φ₂ d s x l a b c u
    rw [e,ih]
    simp
theorem d145 (hd:d=none → ∀ x,φ₂ x=none) (c:List (Option Γ₀)) :
    ∀ (t:List Γ₀) (b:List (Option Γ₀)) (u:List Γ₁) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .b,s,st5 [] (t.map some) b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .c,none,
          st5 [] [] (t.reverse.map some++b) c ((t.filterMap φ₂).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro b u s;exact d149 φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b,s,st5 [] ((x :: t).map some) b c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .b,some x,st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList++u)⟩ :=
      d126 φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e,ih]
    cases hφ : φ₂ x <;> simp [hφ]
theorem d144 (u:List Γ₁) :
    ∀ (t:List Γ₀) (c:List (Option Γ₀)) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .c,s,st5 [] [] (t.map some) c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .e,none,st5 [] [] [] (t.reverse.map some++c) u⟩:=by
  intro t
  induction t with
  | nil=>intro c s;exact d148 φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .c,s,st5 [] [] ((x :: t).map some) c u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .c,some x,st5 [] [] (t.map some) (some x :: c) u⟩ :=
      d125 φ₁ φ₂ d s x (t.map some) c u
    rw [e,ih]
    simp
theorem d143 (hd:d=none → ∀ x,φ₁ x=none) :
    ∀ (t:List Γ₀) (u:List Γ₁) (s:Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length+1]
          (some (⟨some .e,s,st5 [] [] [] (t.map some) u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨none,none,st5 [] [] [] [] ((t.filterMap φ₁).reverse++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u s;exact d147 φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .e,s,st5 [] [] [] ((x :: t).map some) u⟩:TPCfg Γ₀ Γ₁)) =
        some ⟨some .e,some x,st5 [] [] [] (t.map some) ((φ₁ x).toList++u)⟩ :=
      d124 φ₁ φ₂ d hd s x (t.map some) u
    rw [e,ih]
    cases hφ : φ₁ x <;> simp [hφ]
theorem tp_run [Fintype Γ₀] (hd₁:d=none → ∀ x,φ₁ x=none)
    (hd₂:d=none → ∀ x,φ₂ x=none) (l:List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1+(l.length+1)+(l.length+1) +
        (l.length+1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1 +
    (l.length+1)+(l.length+1)+(l.length+1)]
    (some c)) (d4 (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (d5 (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1+(l.length+1)+(l.length+1) +
      (l.length+1)]
    (some (⟨some .a,none,Function.update (fun _=>[]) .inp l⟩:TPCfg Γ₀ Γ₁)) =
    some (⟨none,none,Function.update (fun _=>[]) .out
      (l.filterMap φ₁++l.filterMap φ₂)⟩:TPCfg Γ₀ Γ₁)
  have hA:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .a,none,st5 l [] [] [] []⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .b,none,st5 [] (l.reverse.map some) [] [] []⟩:=by
    simpa using d146 φ₁ φ₂ d [] [] [] l [] none
  have hB:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .b,none,st5 [] (l.reverse.map some) [] [] []⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .c,none,st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩:=by
    have:=d145 φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .c,none,st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩:TPCfg Γ₀ Γ₁)) =
      some ⟨some .e,none,st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩:=by
    simpa using d144 φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE:(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length+1]
      (some (⟨some .e,none,st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none,none,st5 [] [] [] [] (l.filterMap φ₁++l.filterMap φ₂)⟩:=by
    have:=d143 φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    ← d106,hA,hB,hC,hE,d151]
theorem d10 {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h:∀ a,eb (f a)=(ea a).filterMap φ₁++(ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:∀ φ : αΓ → Option βΓ,d=none → ∀ x,φ x=none:=by
    intro φ hdn x
    by_cases hn:Nonempty βΓ
    · simp [d,hn] at hdn
    · cases hφ : φ x with
      | none=>rfl
      | some y=>exact absurd ⟨y⟩ hn
  exact ⟨{
    tm:=tp φ₁ φ₂ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 4 * Polynomial.X+Polynomial.C 4
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+((ea a).length+1)+((ea a).length+1) +
          ((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length+1 +
            ((ea a).length+1)+((ea a).length+1)+((ea a).length+1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
inductive FX
  | I | W | T | O
  deriving DecidableEq
instance:Fintype FX :=
  Fintype.ofList [FX.I,FX.W,FX.T,FX.O] (fun x=>by cases x <;> simp)
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq
instance:Fintype FL :=
  Fintype.ofList [FL.l1,FL.l2,FL.l3,FL.l4,FL.l5] (fun x=>by cases x <;> simp)
variable (M:FinTM2)
abbrev FstΓ : M.K ⊕ FX → Type
  | Sum.inl k=>M.Γ k
  | Sum.inr FX.I=>Bool ⊕ Bool
  | Sum.inr FX.W=>Bool
  | Sum.inr FX.T=>Bool
  | Sum.inr FX.O=>Bool ⊕ Bool
abbrev FstΛ : Type:=M.Λ ⊕ FL
abbrev Fstσ : Type:=M.σ × Option (Bool ⊕ Bool)
def bit:Option (Bool ⊕ Bool) → Bool
  | none=>false
  | some (Sum.inl b)=>b
  | some (Sum.inr b)=>b
def isFst:Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _)=>true
  | _=>false
variable {M}
def trF:TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s=>f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trF q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr FL.l3)
variable (M)
def d0 (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l=>trF (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o=>(s.1,o))
      (.branch (fun s=>s.2.isSome)
        (.branch (fun s=>isFst s.2)
          (.push (Sum.inr FX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l1)))
        (.goto fun _=>Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s=>e₀ (bit s.2)) (.goto fun _=>Sum.inr FL.l2))
        (.goto fun _=>Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.O) (fun s=>Sum.inr (bit s.2)) (.goto fun _=>Sum.inr FL.l3))
        (.goto fun _=>Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o=>(s.1,o.map fun y=>Sum.inl (e₁ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr FL.l4))
        (.goto fun _=>Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr FX.O) (fun s=>Sum.inl (bit s.2)) (.goto fun _=>Sum.inr FL.l5))
        .halt)
def firstM (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool):FinTM2 :=
  haveI:=M.kFin
  haveI:=M.ΛFin
  haveI:=M.σFin
  { K:=M.K ⊕ FX
    k₀:=Sum.inr FX.I
    k₁:=Sum.inr FX.O
    Γ := FstΓ M
    Λ := FstΛ M
    main:=Sum.inr FL.l1
    σ := Fstσ M
    initialState:=(M.initialState,none)
    Γk₀Fin:=inferInstanceAs (Fintype (Bool ⊕ Bool))
    m:=d0 M e₀ e₁ }
variable {M}
def fstk (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)):∀ k,List (FstΓ M k)
  | Sum.inl k=>S k
  | Sum.inr FX.I=>i
  | Sum.inr FX.W=>w
  | Sum.inr FX.T=>t
  | Sum.inr FX.O=>o
section fstk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
  (o:List (Bool ⊕ Bool))
theorem d23 (k:M.K) (x:List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x=fstk (Function.update S k x) i w t o:=by
  funext j
  rcases j with j | j
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show x=Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j=Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];cases j <;> rfl
theorem d33 (i':List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.I) i'=fstk S i' w t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d45 (w':List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.W) w'=fstk S i w' t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d18 (t':List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.T) t'=fstk S i w t' o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d46 (o':List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.O) o'=fstk S i w t o':=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
end fstk
abbrev FCfg1 (M:FinTM2):Type:=TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)
def embF (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (c:TM2.Cfg M.Γ M.Λ M.σ):FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl),(c.var,b),fstk c.stk i w t o⟩
theorem simF (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,List (M.Γ k)) :
    TM2.stepAux (trF q) ((v,b):Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [← d23] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← d23] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem stepF (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool) (b:Option (Bool ⊕ Bool))
    (i:List (Bool ⊕ Bool)) (w t:List Bool) (o:List (Bool ⊕ Bool))
    (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:TM2.step M.m c=some c') :
    TM2.step (d0 M e₀ e₁) (embF b i w t o c)=some (embF b i w t o c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
theorem d6 {σ : Type} (f : σ → Option σ) {a b:ℕ} {x y z : σ}
    (h₁:(flip bind f)^[a] (some x)=some y) (h₂:(flip bind f)^[b] (some y)=some z) :
    (flip bind f)^[b+a] (some x)=some z:=by
  rw [Function.iterate_add_apply,h₁,h₂]
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
section fstk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
  (o:List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k:M.K):fstk S i w t o (Sum.inl k)=S k:=rfl
@[simp] theorem fstk_I:fstk S i w t o (Sum.inr FX.I)=i:=rfl
@[simp] theorem fstk_W:fstk S i w t o (Sum.inr FX.W)=w:=rfl
@[simp] theorem fstk_T:fstk S i w t o (Sum.inr FX.T)=t:=rfl
@[simp] theorem fstk_O:fstk S i w t o (Sum.inr FX.O)=o:=rfl
end fstk
variable (v:M.σ) (S:∀ k,List (M.Γ k)) (w:List Bool) (o:List (Bool ⊕ Bool))
theorem f1_inl (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inl a :: i) w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l1),(v,some (Sum.inl a)),fstk S i w (a :: t) o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33,d18,isFst,bit]
theorem f1_inr (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inr a :: i) w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l1),(v,some (Sum.inr a)),fstk S i (a :: w) t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33,d45,isFst,bit]
theorem f1_nil (b:Option (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l1),(v,b),fstk S [] w t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l2),(v,none),fstk S [] w t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d33]
theorem loop1:∀ (i:List (Bool ⊕ Bool)) (w t:List Bool) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[i.length+1]
        (some (⟨some (Sum.inr FL.l1),(v,b),fstk S i w t o⟩:FCfg1 M)) =
      some ⟨some (Sum.inr FL.l2),(v,none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse++w)
          ((i.filterMap Sum.getLeft?).reverse++t) o⟩:=by
  intro i
  induction i with
  | nil=>intro w t b;exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons,Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e:flip bind (TM2.step (d0 M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inl a :: i) w t o⟩:FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1),(v,some (Sum.inl a)),fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e,ih];simp [List.filterMap_cons]
    | inr a =>
      have e:flip bind (TM2.step (d0 M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1),(v,b),fstk S (Sum.inr a :: i) w t o⟩:FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1),(v,some (Sum.inr a)),fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e,ih];simp [List.filterMap_cons]
theorem d168 (b:Option (Bool ⊕ Bool)) (a:Bool) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w (a :: t) o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l2),(v,some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d23,bit]
theorem f2_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inl M.main),(v,none),fstk S [] w [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18]
theorem loop2:∀ (t:List Bool) (S:∀ k,List (M.Γ k)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[t.length+1]
        (some (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w t o⟩:FCfg1 M)) =
      some ⟨some (Sum.inl M.main),(v,none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀++S M.k₀)) [] w [] o⟩:=by
  intro t
  induction t with
  | nil =>
    intro S b
    have:Function.update S M.k₀ (([]:List Bool).reverse.map e₀++S M.k₀)=S:=by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l2),(v,b),fstk S [] w (a :: t) o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l2),(v,some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩:=d168 e₀ e₁ v S w o b a t
    rw [e,ih];simp
theorem d167 (b:Option (Bool ⊕ Bool)) (a:Bool) (w:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l3),(v,b),fstk S [] (a :: w) [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l3),(v,some (Sum.inl a)),fstk S [] w [] (Sum.inr a :: o)⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d45,d46,bit]
theorem f3_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l3),(v,b),fstk S [] [] [] o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l4),(v,none),fstk S [] [] [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d45]
theorem loop3:∀ (w:List Bool) (o:List (Bool ⊕ Bool)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[w.length+1]
        (some (⟨some (Sum.inr FL.l3),(v,b),fstk S [] w [] o⟩:FCfg1 M)) =
      some ⟨some (Sum.inr FL.l4),(v,none),fstk S [] [] [] (w.reverse.map Sum.inr++o)⟩:=by
  intro w
  induction w with
  | nil=>intro o b;exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l3),(v,b),fstk S [] (a :: w) [] o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l3),(v,some (Sum.inl a)),fstk S [] w [] (Sum.inr a :: o)⟩ :=
      d167 e₀ e₁ v S o b a w
    rw [e,ih];simp
theorem d166 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₁) (m:List (M.Γ M.k₁)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr FL.l4),(v,some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d23,bit]
theorem f4_nil (b:Option (Bool ⊕ Bool)) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ []) [] [] t o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l5),(v,none),fstk (Function.update S M.k₁ []) [] [] t o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d23]
theorem loop4:∀ (m:List (M.Γ M.k₁)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[m.length+1]
        (some (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr FL.l5),(v,none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l4),(v,b),fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr FL.l4),(v,some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩:=d166 e₀ e₁ v S o b y m t
    rw [e,ih];simp
theorem d165 (b:Option (Bool ⊕ Bool)) (a:Bool) (t:List Bool) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] (a :: t) o⟩:FCfg1 M) =
      some ⟨some (Sum.inr FL.l5),(v,some (Sum.inl a)),fstk S [] [] t (Sum.inl a :: o)⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18,d46,bit]
theorem f5_nil (b:Option (Bool ⊕ Bool)) :
    TM2.step (d0 M e₀ e₁)
        (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] [] o⟩:FCfg1 M) =
      some ⟨none,(v,none),fstk S [] [] [] o⟩:=by
  simp [TM2.step,d0,TM2.stepAux,d18]
theorem loop5:∀ (t:List Bool) (o:List (Bool ⊕ Bool)) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (d0 M e₀ e₁)))^[t.length+1]
        (some (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] t o⟩:FCfg1 M)) =
      some ⟨none,(v,none),fstk S [] [] [] (t.reverse.map Sum.inl++o)⟩:=by
  intro t
  induction t with
  | nil=>intro o b;exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (d0 M e₀ e₁))
        (some (⟨some (Sum.inr FL.l5),(v,b),fstk S [] [] (a :: t) o⟩:FCfg1 M)) =
        some ⟨some (Sum.inr FL.l5),(v,some (Sum.inl a)),fstk S [] [] t (Sum.inl a :: o)⟩ :=
      d165 e₀ e₁ v S o b a t
    rw [e,ih];simp
end Lib.Machines
end
section
namespace Lib.Machines
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
theorem d97:(fstk (fun _=>[]) [] [] [] []:∀ k,List (FstΓ M k))=fun _=>[]:=by
  funext j;rcases j with j | (_ | _ | _ | _) <;> rfl
theorem d96 (i:List (Bool ⊕ Bool)) :
    (fstk (fun _=>[]) i [] [] []:∀ k,List (FstΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (FstΓ M k)) (Sum.inr FX.I) i :=
  (d33 (fun _=>[]) [] [] [] [] i).symm.trans (by rw [d97])
theorem d95 (o:List (Bool ⊕ Bool)) :
    (fstk (fun _=>[]) [] [] [] o:∀ k,List (FstΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (FstΓ M k)) (Sum.inr FX.O) o :=
  (d46 (fun _=>[]) [] [] [] [] o).symm.trans (by rw [d97])
theorem d110 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (l:List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main),(M.initialState,b),
        fstk (Function.update (fun _=>[]) M.k₀ l) i w t o⟩:FCfg1 M):=by
  rw [d4];rfl
theorem d111 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (w t:List Bool)
    (o:List (Bool ⊕ Bool)) (m:List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr FL.l3),(M.initialState,b),
        fstk (Function.update (fun _=>[]) M.k₁ m) i w t o⟩:FCfg1 M):=by
  rw [d5];rfl
theorem d16 {γ δ : Type} (l:List γ) :
    l.filterMap (fun _=>(none:Option δ))=[]:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp
theorem d26 (x w:List Bool) :
    (encodePair (x,w)).filterMap Sum.getLeft? = x:=by
  have h1:(Sum.getLeft? ∘ (Sum.inl:Bool → Bool ⊕ Bool):Bool → Option Bool)=some:=rfl
  have h2:(Sum.getLeft? ∘ (Sum.inr:Bool → Bool ⊕ Bool):Bool → Option Bool)=fun _=>none:=rfl
  simp only [encodePair,List.filterMap_append,List.filterMap_map,h1,h2,
    List.filterMap_some,d16,List.append_nil]
theorem d24 (x w:List Bool) :
    (encodePair (x,w)).filterMap Sum.getRight? = w:=by
  have h1:(Sum.getRight? ∘ (Sum.inl:Bool → Bool ⊕ Bool):Bool → Option Bool)=fun _=>none:=rfl
  have h2:(Sum.getRight? ∘ (Sum.inr:Bool → Bool ⊕ Bool):Bool → Option Bool)=some:=rfl
  simp only [encodePair,List.filterMap_append,List.filterMap_map,h1,h2,
    List.filterMap_some,d16,List.nil_append]
theorem d9 (x w:List Bool) :
    (encodePair (x,w)).length=x.length+w.length:=by
  simp [encodePair]
theorem d107 (x w0:List Bool) (m:List (M.Γ M.k₁)) (s:ℕ)
    (h:(flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀)))=some (haltList M m)) :
    ∃ n,n ≤ s+2 * x.length+2 * w0.length+2 * m.length+5 ∧
      (flip bind (TM2.step (d0 M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x,w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁,w0))):=by
  have q1:(flip bind (TM2.step (d0 M e₀ e₁)))^[(encodePair (x,w0)).length+1]
      (some (initList (firstM M e₀ e₁) (encodePair (x,w0)))) =
      some (⟨some (Sum.inr FL.l2),(M.initialState,none),
        fstk (fun _=>[]) [] w0.reverse x.reverse []⟩:FCfg1 M):=by
    have:=loop1 e₀ e₁ M.initialState (fun _=>[]) [] (encodePair (x,w0)) [] [] none
    rw [d26,d24,List.append_nil,List.append_nil,d96] at this
    exact (congrArg (fun c=>(flip bind (TM2.step (d0 M e₀ e₁)))^[
      (encodePair (x,w0)).length+1] (some c))
      (d4 (firstM M e₀ e₁) (encodePair (x,w0)))).trans this
  have q2:(flip bind (TM2.step (d0 M e₀ e₁)))^[x.reverse.length+1]
      (some (⟨some (Sum.inr FL.l2),(M.initialState,none),
        fstk (fun _=>[]) [] w0.reverse x.reverse []⟩:FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))):=by
    have:=loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _=>[]) none
    rw [d110]
    simpa using this
  have q3:=d59 (TM2.step M.m) (TM2.step (d0 M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [d111] at q3
  have q4:(flip bind (TM2.step (d0 M e₀ e₁)))^[w0.reverse.length+1]
      (some (⟨some (Sum.inr FL.l3),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] w0.reverse [] []⟩:FCfg1 M)) =
      some (⟨some (Sum.inr FL.l4),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩:FCfg1 M):=by
    have:=loop3 e₀ e₁ M.initialState (Function.update (fun _=>[]) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5:(flip bind (TM2.step (d0 M e₀ e₁)))^[m.length+1]
      (some (⟨some (Sum.inr FL.l4),(M.initialState,none),
        fstk (Function.update (fun _=>[]) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩:FCfg1 M)) =
      some (⟨some (Sum.inr FL.l5),(M.initialState,none),
        fstk (fun _=>[]) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩:FCfg1 M):=by
    have:=loop4 e₀ e₁ M.initialState (fun _=>[]) (w0.map Sum.inr) m [] none
    simpa using this
  have q6:(flip bind (TM2.step (d0 M e₀ e₁)))^[(m.reverse.map e₁).length+1]
      (some (⟨some (Sum.inr FL.l5),(M.initialState,none),
        fstk (fun _=>[]) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩:FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁,w0))):=by
    have:=loop5 e₀ e₁ M.initialState (fun _=>[]) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [d95] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (d5 (firstM M e₀ e₁) (encodePair (m.map e₁,w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [d9,List.length_reverse,List.length_map]
  omega
theorem d61 (f:List Bool → List Bool)
    (c:TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p:List Bool × List Bool=>(f p.1,p.2))):=by
  let e₀:Bool → c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun
  let e₁:c.tm.Γ c.tm.k₁ → Bool:=c.outputAlphabet
  let T:Polynomial ℕ :=
    c.time+Polynomial.C 2 * (Polynomial.X+Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X+Polynomial.C 5
  have key:∀ p:List Bool × List Bool,∃ n,n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (d0 c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1,p.2))):=by
    rintro ⟨x,w⟩
    have hs:∃ s,s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps,(c.outputsFun x).steps_le_m,(c.outputsFun x).evals_in_steps⟩
    obtain ⟨s,b1,h⟩:=hs
    obtain ⟨n,hn,hrun⟩:=d107 e₀ e₁ x w _ s h
    have hm:(List.map c.outputAlphabet.invFun (f x)).map e₁=f x:=by
      rw [List.map_map]
      conv_rhs=>rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _=>c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n,hn.trans ?_,hrun⟩
    have h':=h
    rw [d5,d4] at h'
    have hlen:=d67 c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self,List.length_map] at hlen
    have hin:((Function.update (fun _=>[]:∀ k,List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length:=by
      by_cases hk:c.tm.k₁=c.tm.k₀
      · rw [hk,Function.update_self,List.length_map]
      · rw [Function.update_of_ne hk];simp
    have b2:Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length+w.length) c.time :=
      d37 _ (by omega)
    have hmul:maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length+w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,d9,List.length_map]
    omega
  exact ⟨{
    tm:=firstM c.tm e₀ e₁
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=T
    outputsFun:=fun p =>
      { steps:=Classical.choose (key p)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          exact (congrArg (fun l=>(flip bind (TM2.step (d0 c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l=>some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1,p.2))).symm))
        steps_le_m:=(Classical.choose_spec (key p)).1 } }⟩
end Lib.Machines
end
section
namespace Lib.Machines.Iter
open Turing
inductive IX
  | I | C | T | O
  deriving DecidableEq
instance:Fintype IX :=
  Fintype.ofList [IX.I,IX.C,IX.T,IX.O] (fun x=>by cases x <;> simp)
inductive IL
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq
instance:Fintype IL :=
  Fintype.ofList [IL.l1,IL.l2,IL.l3,IL.l4,IL.l5,IL.l6] (fun x=>by cases x <;> simp)
variable (M:FinTM2)
abbrev ItΓ : M.K ⊕ IX → Type
  | Sum.inl k=>M.Γ k
  | Sum.inr IX.I=>Bool ⊕ Bool
  | Sum.inr IX.C=>Bool
  | Sum.inr IX.T=>Bool
  | Sum.inr IX.O=>Bool
abbrev ItΛ : Type:=M.Λ ⊕ IL
abbrev Itσ : Type:=M.σ × Option (Bool ⊕ Bool)
variable {M}
def trI:TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | .push k f q => .push (Sum.inl k) (fun s=>f s.1) (trI q)
  | .peek k f q => .peek (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trI q)
  | .pop k f q => .pop (Sum.inl k) (fun s o=>(f s.1 o,s.2)) (trI q)
  | .load a q => .load (fun s=>(a s.1,s.2)) (trI q)
  | .branch f q₁ q₂ => .branch (fun s=>f s.1) (trI q₁) (trI q₂)
  | .goto f => .goto (fun s=>Sum.inl (f s.1))
  | .halt => .goto (fun _=>Sum.inr IL.l4)
variable (M)
def d1 (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool) :
    ItΛ M → TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | Sum.inl l=>trI (M.m l)
  | Sum.inr IL.l1 =>
    .pop (Sum.inr IX.I) (fun s o=>(s.1,o))
      (.branch (fun s=>s.2.isSome)
        (.branch (fun s=>isFst s.2)
          (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l1))
          (.push (Sum.inr IX.C) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l1)))
        (.goto fun _=>Sum.inr IL.l2))
  | Sum.inr IL.l2 =>
    .pop (Sum.inr IX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s=>e₀ (bit s.2)) (.goto fun _=>Sum.inr IL.l2))
        (.goto fun _=>Sum.inr IL.l3))
  | Sum.inr IL.l3 =>
    .pop (Sum.inr IX.C) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.goto fun _=>Sum.inl M.main)
        (.goto fun _=>Sum.inr IL.l5))
  | Sum.inr IL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o=>(s.1,o.map fun y=>Sum.inl (e₁ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l4))
        (.goto fun _=>Sum.inr IL.l2))
  | Sum.inr IL.l5 =>
    .pop (Sum.inl M.k₀) (fun s o=>(s.1,o.map fun y=>Sum.inl (d₀ y)))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.T) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l5))
        (.goto fun _=>Sum.inr IL.l6))
  | Sum.inr IL.l6 =>
    .pop (Sum.inr IX.T) (fun s o=>(s.1,o.map Sum.inl))
      (.branch (fun s=>s.2.isSome)
        (.push (Sum.inr IX.O) (fun s=>bit s.2) (.goto fun _=>Sum.inr IL.l6))
        .halt)
def iterM (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool):FinTM2 :=
  haveI:=M.kFin
  haveI:=M.ΛFin
  haveI:=M.σFin
  { K:=M.K ⊕ IX
    k₀:=Sum.inr IX.I
    k₁:=Sum.inr IX.O
    Γ := ItΓ M
    Λ := ItΛ M
    main:=Sum.inr IL.l1
    σ := Itσ M
    initialState:=(M.initialState,none)
    Γk₀Fin:=inferInstanceAs (Fintype (Bool ⊕ Bool))
    m:=d1 M e₀ d₀ e₁ }
variable {M}
def istk (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    ∀ k,List (ItΓ M k)
  | Sum.inl k=>S k
  | Sum.inr IX.I=>i
  | Sum.inr IX.C=>cn
  | Sum.inr IX.T=>t
  | Sum.inr IX.O=>o
section istk
variable (S:∀ k,List (M.Γ k)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
@[simp] theorem istk_M (k:M.K):istk S i cn t o (Sum.inl k)=S k:=rfl
@[simp] theorem istk_I:istk S i cn t o (Sum.inr IX.I)=i:=rfl
@[simp] theorem istk_C:istk S i cn t o (Sum.inr IX.C)=cn:=rfl
@[simp] theorem istk_T:istk S i cn t o (Sum.inr IX.T)=t:=rfl
@[simp] theorem istk_O:istk S i cn t o (Sum.inr IX.O)=o:=rfl
theorem d15 (k:M.K) (x:List (M.Γ k)) :
    Function.update (istk S i cn t o) (Sum.inl k) x=istk (Function.update S k x) i cn t o:=by
  funext j
  rcases j with j | j
  · by_cases h:j=k
    · subst h
      rw [Function.update_self]
      show x=Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j=Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)];cases j <;> rfl
theorem d32 (i':List (Bool ⊕ Bool)) :
    Function.update (istk S i cn t o) (Sum.inr IX.I) i'=istk S i' cn t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d44 (cn':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.C) cn'=istk S i cn' t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d14 (t':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.T) t'=istk S i cn t' o:=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
  · rw [Function.update_of_ne (by simp)];rfl
theorem d72 (o':List Bool) :
    Function.update (istk S i cn t o) (Sum.inr IX.O) o'=istk S i cn t o':=by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_of_ne (by simp)];rfl
  · rw [Function.update_self];rfl
end istk
abbrev ICfg (M:FinTM2):Type:=TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)
def embI (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (c:TM2.Cfg M.Γ M.Λ M.σ):ICfg M :=
  ⟨some (c.l.elim (Sum.inr IL.l4) Sum.inl),(c.var,b),istk c.stk i cn t o⟩
theorem simI (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,List (M.Γ k)) :
    TM2.stepAux (trI q) ((v,b):Itσ M) (istk S i cn t o) =
      embI b i cn t o (TM2.stepAux q v S):=by
  induction q generalizing v S with
  | push k f q ih =>
    have:=ih v (Function.update S k (f v :: S k))
    rw [← d15] at this
    exact this
  | peek k f q ih=>exact ih _ _
  | pop k f q ih =>
    have:=ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← d15] at this
    exact this
  | load a q ih=>exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trI,TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f=>rfl
  | halt=>rfl
theorem stepI (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
    (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:TM2.step M.m c=some c') :
    TM2.step (d1 M e₀ d₀ e₁) (embI b i cn t o c)=some (embI b i cn t o c'):=by
  obtain ⟨l,v,S⟩:=c
  cases l with
  | none=>simp [TM2.step] at h
  | some l =>
    simp only [TM2.step,Option.some.injEq] at h
    subst h
    exact congrArg some (simI b i cn t o (M.m l) v S)
theorem d108 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (l:List (M.Γ M.k₀)) :
    embI b i cn t o (initList M l) =
      (⟨some (Sum.inl M.main),(M.initialState,b),
        istk (Function.update (fun _=>[]) M.k₀ l) i cn t o⟩:ICfg M):=by
  rw [d4];rfl
theorem d109 (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool)
    (m:List (M.Γ M.k₁)) :
    embI b i cn t o (haltList M m) =
      (⟨some (Sum.inr IL.l4),(M.initialState,b),
        istk (Function.update (fun _=>[]) M.k₁ m) i cn t o⟩:ICfg M):=by
  rw [d5];rfl
theorem d94:(istk (fun _=>[]) [] [] [] []:∀ k,List (ItΓ M k))=fun _=>[]:=by
  funext j;rcases j with j | (_ | _ | _ | _) <;> rfl
theorem d93 (i:List (Bool ⊕ Bool)) :
    (istk (fun _=>[]) i [] [] []:∀ k,List (ItΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (ItΓ M k)) (Sum.inr IX.I) i :=
  (d32 (fun _=>[]) [] [] [] [] i).symm.trans (by rw [d94])
theorem d92 (o:List Bool) :
    (istk (fun _=>[]) [] [] [] o:∀ k,List (ItΓ M k)) =
      Function.update (fun _=>[]:∀ k,List (ItΓ M k)) (Sum.inr IX.O) o :=
  (d72 (fun _=>[]) [] [] [] [] o).symm.trans (by rw [d94])
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
variable (v:M.σ) (S:∀ k,List (M.Γ k))
theorem i1_inl (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inl a :: i) cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l1),(v,some (Sum.inl a)),istk S i cn (a :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32,d14,isFst,bit]
theorem i1_inr (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inr a :: i) cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l1),(v,some (Sum.inr a)),istk S i (a :: cn) t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32,d44,isFst,bit]
theorem i1_nil (b:Option (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l1),(v,b),istk S [] cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,none),istk S [] cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d32]
theorem iloop1 (o:List Bool) :
    ∀ (i:List (Bool ⊕ Bool)) (cn t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[i.length+1]
        (some (⟨some (Sum.inr IL.l1),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨some (Sum.inr IL.l2),(v,none),
        istk S [] ((i.filterMap Sum.getRight?).reverse++cn)
          ((i.filterMap Sum.getLeft?).reverse++t) o⟩:=by
  intro i
  induction i with
  | nil=>intro cn t b;exact i1_nil e₀ d₀ e₁ v S b cn t o
  | cons x i ih =>
    intro cn t b
    rw [List.length_cons,Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inl a :: i) cn t o⟩:ICfg M)) =
          some ⟨some (Sum.inr IL.l1),(v,some (Sum.inl a)),istk S i cn (a :: t) o⟩ :=
        i1_inl e₀ d₀ e₁ v S b a i cn t o
      rw [e,ih];simp [List.filterMap_cons]
    | inr a =>
      have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
          (some (⟨some (Sum.inr IL.l1),(v,b),istk S (Sum.inr a :: i) cn t o⟩:ICfg M)) =
          some ⟨some (Sum.inr IL.l1),(v,some (Sum.inr a)),istk S i (a :: cn) t o⟩ :=
        i1_inr e₀ d₀ e₁ v S b a i cn t o
      rw [e,ih];simp [List.filterMap_cons]
theorem d158 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2),(v,b),istk S i cn (a :: t) o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,some (Sum.inl a)),
        istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i2_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l2),(v,b),istk S i cn [] o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l3),(v,none),istk S i cn [] o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14]
theorem iloop2 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (t:List Bool) (S:∀ k,List (M.Γ k)) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[t.length+1]
        (some (⟨some (Sum.inr IL.l2),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨some (Sum.inr IL.l3),(v,none),
        istk (Function.update S M.k₀ (t.reverse.map e₀++S M.k₀)) i cn [] o⟩:=by
  intro t
  induction t with
  | nil =>
    intro S b
    have:Function.update S M.k₀ (([]:List Bool).reverse.map e₀++S M.k₀)=S:=by simp
    rw [this]
    exact i2_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro S b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l2),(v,b),istk S i cn (a :: t) o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l2),(v,some (Sum.inl a)),
          istk (Function.update S M.k₀ (e₀ a :: S M.k₀)) i cn t o⟩ :=
      d158 e₀ d₀ e₁ v S b a i cn t o
    rw [e,ih];simp
theorem d157 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3),(v,b),istk S i (a :: cn) t o⟩:ICfg M) =
      some ⟨some (Sum.inl M.main),(v,some (Sum.inl a)),istk S i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d44]
theorem i3_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l3),(v,b),istk S i [] t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l5),(v,none),istk S i [] t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d44]
theorem d156 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₁) (m:List (M.Γ M.k₁))
    (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l4),(v,some (Sum.inl (e₁ y))),
        istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i4_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ []) i cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l2),(v,none),istk (Function.update S M.k₁ []) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d15]
theorem iloop4 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (m:List (M.Γ M.k₁)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[m.length+1]
        (some (⟨some (Sum.inr IL.l4),(v,b),istk (Function.update S M.k₁ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l2),(v,none),
        istk (Function.update S M.k₁ []) i cn (m.reverse.map e₁++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact i4_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l4),(v,b),
          istk (Function.update S M.k₁ (y :: m)) i cn t o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l4),(v,some (Sum.inl (e₁ y))),
          istk (Function.update S M.k₁ m) i cn (e₁ y :: t) o⟩ :=
      d156 e₀ d₀ e₁ v S b y m i cn t o
    rw [e,ih];simp
theorem d155 (b:Option (Bool ⊕ Bool)) (y:M.Γ M.k₀) (m:List (M.Γ M.k₀))
    (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ (y :: m)) i cn t o⟩ :
          ICfg M) =
      some ⟨some (Sum.inr IL.l5),(v,some (Sum.inl (d₀ y))),
        istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d15,bit]
theorem i5_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ []) i cn t o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l6),(v,none),istk (Function.update S M.k₀ []) i cn t o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d15]
theorem iloop5 (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    ∀ (m:List (M.Γ M.k₀)) (t:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[m.length+1]
        (some (⟨some (Sum.inr IL.l5),(v,b),istk (Function.update S M.k₀ m) i cn t o⟩ :
          ICfg M)) =
      some ⟨some (Sum.inr IL.l6),(v,none),
        istk (Function.update S M.k₀ []) i cn (m.reverse.map d₀++t) o⟩:=by
  intro m
  induction m with
  | nil=>intro t b;exact i5_nil e₀ d₀ e₁ v S b i cn t o
  | cons y m ih =>
    intro t b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l5),(v,b),
          istk (Function.update S M.k₀ (y :: m)) i cn t o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l5),(v,some (Sum.inl (d₀ y))),
          istk (Function.update S M.k₀ m) i cn (d₀ y :: t) o⟩ :=
      d155 e₀ d₀ e₁ v S b y m i cn t o
    rw [e,ih];simp
theorem d154 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:List (Bool ⊕ Bool))
    (cn t o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6),(v,b),istk S i cn (a :: t) o⟩:ICfg M) =
      some ⟨some (Sum.inr IL.l6),(v,some (Sum.inl a)),istk S i cn t (a :: o)⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14,d72,bit]
theorem i6_nil (b:Option (Bool ⊕ Bool)) (i:List (Bool ⊕ Bool)) (cn o:List Bool) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (Sum.inr IL.l6),(v,b),istk S i cn [] o⟩:ICfg M) =
      some ⟨none,(v,none),istk S i cn [] o⟩:=by
  simp [TM2.step,d1,TM2.stepAux,d14]
theorem iloop6 (i:List (Bool ⊕ Bool)) (cn:List Bool) :
    ∀ (t o:List Bool) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[t.length+1]
        (some (⟨some (Sum.inr IL.l6),(v,b),istk S i cn t o⟩:ICfg M)) =
      some ⟨none,(v,none),istk S i cn [] (t.reverse++o)⟩:=by
  intro t
  induction t with
  | nil=>intro o b;exact i6_nil e₀ d₀ e₁ v S b i cn o
  | cons a t ih =>
    intro o b
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:(flip bind (TM2.step (d1 M e₀ d₀ e₁)))
        (some (⟨some (Sum.inr IL.l6),(v,b),istk S i cn (a :: t) o⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l6),(v,some (Sum.inl a)),istk S i cn t (a :: o)⟩ :=
      d154 e₀ d₀ e₁ v S b a i cn t o
    rw [e,ih];simp
theorem d28 (k:M.K) :
    Function.update (fun _=>[]:∀ k,List (M.Γ k)) k []=fun _=>[] :=
  Function.update_eq_self k (fun _=>[]:∀ k,List (M.Γ k))
end Lib.Machines.Iter
end
section
namespace Lib.Machines.Iter
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
theorem d71 (g:List Bool → List Bool) (p:Polynomial ℕ)
    (hd:∀ a,d₀ (e₀ a)=a)
    (hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (M.Γ M.k₁)),s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀)))=some (haltList M m) ∧
        m.map e₁=g z) :
    ∀ (cn z:List Bool) (L:ℕ) (b:Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length,(g^[j] z).length ≤ L) →
      ∃ n,n ≤ cn.length * (p.eval L+2 * L+3)+2 * L+3 ∧
        ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n]
            (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
              istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] cn [] []⟩:ICfg M)) =
          some ⟨none,(M.initialState,none),
            istk (fun _=>[]) [] [] [] (g^[cn.length] z)⟩:=by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz:((z.map e₀).reverse.map d₀).reverse=z:=by
      rw [List.map_reverse,List.reverse_reverse,List.map_map]
      conv_rhs=>rw [← List.map_id z]
      exact List.map_congr_left fun a _=>hd a
    have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:ICfg M)) =
        some ⟨some (Sum.inr IL.l5),(M.initialState,none),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩ :=
      i3_nil e₀ d₀ e₁ M.initialState _ b [] [] []
    have q2:=iloop5 e₀ d₀ e₁ M.initialState (fun _=>[]) [] [] [] (z.map e₀) [] none
    rw [d28,List.append_nil] at q2
    have q3:=iloop6 e₀ d₀ e₁ M.initialState (fun _=>[]) [] []
      ((z.map e₀).reverse.map d₀) [] none
    rw [List.append_nil,hz] at q3
    refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3⟩
    have hz0:z.length ≤ L:=hL 0 (Nat.zero_le _)
    simp only [List.length_reverse,List.length_map,List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s,m,hs,hm,hmg⟩:=hrun z
    rw [List.length_cons] at hL
    have hz0:z.length ≤ L:=hL 0 (Nat.zero_le _)
    have hgz:(g z).length ≤ L:=hL 1 (by omega)
    have hml:m.length=(g z).length:=by rw [← hmg,List.length_map]
    have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[1]
        (some (⟨some (Sum.inr IL.l3),(M.initialState,b),
          istk (Function.update (fun _=>[]) M.k₀ (z.map e₀)) [] (a :: cn) [] []⟩:ICfg M)) =
        some (embI (some (Sum.inl a)) [] cn [] [] (initList M (z.map e₀))):=by
      rw [d108]
      exact d157 e₀ d₀ e₁ M.initialState _ b a [] cn [] []
    have q2:=d59 (TM2.step M.m) (TM2.step (d1 M e₀ d₀ e₁))
      (embI (some (Sum.inl a)) [] cn [] []) (stepI e₀ d₀ e₁ (some (Sum.inl a)) [] cn [] [])
      s _ _ hm
    rw [d109] at q2
    have q3:=iloop4 e₀ d₀ e₁ M.initialState (fun _=>[]) [] cn [] m [] (some (Sum.inl a))
    rw [d28,List.append_nil,List.map_reverse,hmg] at q3
    have q4:=iloop2 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _=>[]) none
    rw [List.append_nil,List.reverse_reverse] at q4
    obtain ⟨n,hn,q5⟩:=ih (g z) L none (fun j hj=>by
      have:=hL (j+1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have e:g^[(a :: cn).length] z=g^[cn.length] (g z):=Function.iterate_succ_apply g _ z
    rw [e]
    refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3) q4) q5⟩
    have hp:p.eval z.length ≤ p.eval L:=d37 p (by omega)
    rw [List.length_reverse,List.length_cons,Nat.succ_mul]
    generalize cn.length * (p.eval L+2 * L+3)=A at hn ⊢
    omega
theorem d80 (g:List Bool → List Bool) (p:Polynomial ℕ)
    (hd:∀ a,d₀ (e₀ a)=a)
    (hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (M.Γ M.k₁)),s ≤ p.eval z.length ∧
      (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀)))=some (haltList M m) ∧
        m.map e₁=g z)
    (y u:List Bool) (L:ℕ) (hL:∀ j ≤ u.length,(g^[j] y).length ≤ L) :
    ∃ n,n ≤ u.length * (p.eval L+2 * L+3)+2 * L+2 * y.length+u.length+5 ∧
      ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y,u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)):=by
  have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y,u)))) =
      some (⟨some (Sum.inr IL.l2),(M.initialState,none),
        istk (fun _=>[]) [] u.reverse y.reverse []⟩:ICfg M):=by
    have:=iloop1 e₀ d₀ e₁ M.initialState (fun _=>[]) [] (encodePair (y,u)) [] [] none
    rw [d26,d24,List.append_nil,List.append_nil,d93] at this
    exact (congrArg (fun c=>((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1] (some c))
      (d4 (iterM M e₀ d₀ e₁) (encodePair (y,u)))).trans this
  have q2:=iloop2 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _=>[]) none
  rw [List.append_nil,List.reverse_reverse] at q2
  obtain ⟨n,hn,q3⟩:=d71 e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [List.length_reverse];exact hL)
  rw [List.length_reverse] at hn q3
  rw [d92] at q3
  have q3':((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n]
      (some (⟨some (Sum.inr IL.l3),(M.initialState,none),
        istk (Function.update (fun _=>[]) M.k₀ (y.map e₀)) [] u.reverse [] []⟩:ICfg M)) =
      some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)) :=
    q3.trans (congrArg some (d5 (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3'⟩
  rw [d9,List.length_reverse]
  omega
theorem d22 (g:List Bool → List Bool) (m:List Bool → ℕ)
    (hm:∀ y:List Bool,m (g y) ≤ m y)
    (hg:∀ y:List Bool,(g y).length ≤ y.length+m y) (y:List Bool) :
    ∀ j:ℕ,m (g^[j] y) ≤ m y∧(g^[j] y).length ≤ y.length+j * m y:=by
  intro j
  induction j with
  | zero=>simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have h1:=hm (g^[j] y)
    have h2:=hg (g^[j] y)
    obtain ⟨i1,i2⟩:=ih
    generalize j * m y=A at i2 ⊢
    exact ⟨by omega,by omega⟩
theorem d70 (A B L V y u:ℕ) (hLV:L ≤ V) (hAB:A ≤ B) :
    A+2 * L+2 * y+u+5 ≤ B+2 * V+3 * (y+u)+5:=by
  omega
theorem iter_polyTime_measure (g:List Bool → List Bool)
    (c:Turing.TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) g)
    (m:List Bool → ℕ) (a:ℕ)
    (hm:∀ y:List Bool,m (g y) ≤ m y)
    (hg:∀ y:List Bool,(g y).length ≤ y.length+m y)
    (ha:∀ y:List Bool,m y ≤ a * y.length+a) :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>g^[p.2.length] p.1)):=by
  let e₀:Bool → c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun
  let d₀:c.tm.Γ c.tm.k₀ → Bool:=c.inputAlphabet
  let e₁:c.tm.Γ c.tm.k₁ → Bool:=c.outputAlphabet
  let W:Polynomial ℕ :=
    Polynomial.X+Polynomial.X * (Polynomial.C a * Polynomial.X+Polynomial.C a)
  let T:Polynomial ℕ :=
    Polynomial.X * (c.time.comp W+Polynomial.C 2 * W+Polynomial.C 3) +
      Polynomial.C 2 * W+Polynomial.C 3 * Polynomial.X+Polynomial.C 5
  have hd:∀ a,d₀ (e₀ a)=a:=fun a=>c.inputAlphabet.right_inv a
  have hrun:∀ z:List Bool,∃ (s:ℕ) (m:List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m)∧m.map e₁=g z:=by
    intro z
    refine ⟨(c.outputsFun z).steps,List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m,(c.outputsFun z).evals_in_steps,?_⟩
    rw [List.map_map]
    conv_rhs=>rw [← List.map_id (g z)]
    exact List.map_congr_left fun y _=>c.outputAlphabet.right_inv y
  have key:∀ q:List Bool × List Bool,∃ n,n ≤ T.eval (encodePair q).length ∧
      (flip bind (TM2.step (d1 c.tm e₀ d₀ e₁)))^[n]
          (some (initList (iterM c.tm e₀ d₀ e₁) (encodePair q))) =
        some (haltList (iterM c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)):=by
    rintro ⟨y,u⟩
    have hL:∀ j ≤ u.length,
        (g^[j] y).length ≤ y.length+u.length * (a * y.length+a):=by
      intro j hj
      have h1:=(d22 g m hm hg y j).2
      have h2:j * m y ≤ u.length * (a * y.length+a):=Nat.mul_le_mul hj (ha y)
      omega
    obtain ⟨n,hn,hr⟩:=d80 e₀ d₀ e₁ g c.time hd hrun y u
      (y.length+u.length * (a * y.length+a)) hL
    have hLV:y.length+u.length * (a * y.length+a) ≤
        (y.length+u.length)+(y.length+u.length) * (a * (y.length+u.length)+a) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _))
    have hp:=d37 c.time hLV
    have hmul:u.length * (Polynomial.eval (y.length+u.length * (a * y.length+a)) c.time +
          2 * (y.length+u.length * (a * y.length+a))+3) ≤
        (y.length+u.length) * (Polynomial.eval
          ((y.length+u.length)+(y.length+u.length) * (a * (y.length+u.length)+a))
            c.time +
            2 * ((y.length+u.length) +
              (y.length+u.length) * (a * (y.length+u.length)+a))+3) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨n,hn.trans ?_,hr⟩
    simp only [T,W,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,d9]
    exact d70 _ _ _ _ _ _ hLV hmul
  exact ⟨{
    tm:=iterM c.tm e₀ d₀ e₁
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=T
    outputsFun:=fun q =>
      { steps:=Classical.choose (key q)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          exact (congrArg (fun l=>(flip bind (TM2.step (d1 c.tm e₀ d₀ e₁)))^[
            Classical.choose (key q)] (some (initList (iterM c.tm e₀ d₀ e₁) l)))
            (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
            (congrArg (fun l=>some (haltList (iterM c.tm e₀ d₀ e₁) l))
              (hm _ (g^[q.2.length] q.1)).symm))
        steps_le_m:=(Classical.choose_spec (key q)).1 } }⟩
theorem iter_polyTime (g:List Bool → List Bool)
    (c:TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) g)
    (k:ℕ) (hk:∀ y:List Bool,(g y).length ≤ y.length+k) :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
  iter_polyTime_measure g c (fun _=>k) k (fun _=>le_rfl) hk (fun _=>Nat.le_add_left k _)
end Lib.Machines.Iter
end
section
namespace Lib.Machines
open PEqualNP.Library
theorem d2 {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a,φ (h a)=some (g a)) (l:List α):(l.map h).filterMap φ = l.map g:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [hφ,ih]
theorem d8 {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a,φ (h a)=none) (l:List α):(l.map h).filterMap φ = []:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [hφ,ih]
theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf:PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg:PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a=>g (f a)):=by
  obtain ⟨c1⟩:=hf
  obtain ⟨c2⟩:=hg
  exact d77 ea eb ec f g c1 c2
theorem d84 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(p.2,p.1)):=by
  refine d10 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun _=>none) (fun b=>some (Sum.inl b)) s)
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some (Sum.inr b)) (fun _=>none) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d8 Sum.inl _ (fun _=>rfl) x,
    d2 Sum.inr _ Sum.inl (fun _=>rfl) w,
    d2 Sum.inl _ Sum.inr (fun _=>rfl) x,
    d8 Sum.inr _ (fun _=>rfl) w]
  simp
theorem d171 :
    PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x)
      PEqualNP.Library.encodePair (fun x:List Bool=>(x,x)):=by
  refine d10 _ _ _
    (fun b:Bool=>some (Sum.inl b)) (fun b:Bool=>some (Sum.inr b)) ?_
  intro x
  have h1:=d2 (fun b:Bool=>b) (fun b:Bool=>some (Sum.inl (β := Bool) b))
    Sum.inl (fun _=>rfl) x
  have h2:=d2 (fun b:Bool=>b) (fun b:Bool=>some (Sum.inr (α := Bool) b))
    Sum.inr (fun _=>rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair,h1,h2]
theorem d170 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.1):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some b) (fun _=>none) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d2 Sum.inl _ (fun b=>b) (fun _=>rfl) x,
    d8 Sum.inr _ (fun _=>rfl) w]
  simp
theorem d169 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.2):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun _=>none) (fun b=>some b) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d8 Sum.inl _ (fun _=>rfl) x,
    d2 Sum.inr _ (fun b=>b) (fun _=>rfl) w]
  simp
theorem d74 :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x:List Bool=>x) (fun p:List Bool × List Bool=>p.1++p.2):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some b) (fun b=>some b) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,List.filterMap_append]
  rw [d2 Sum.inl _ (fun b=>b) (fun _=>rfl) x,
    d2 Sum.inr _ (fun b=>b) (fun _=>rfl) w]
  simp
theorem d38 {f:List Bool → List Bool}
    (hf:Lib.CPTs f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(f p.1,p.2)):=by
  obtain ⟨c⟩:=hf
  exact d61 f c
theorem d101 {g:List Bool → List Bool}
    (hg:Lib.CPTs g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:List Bool × List Bool=>(p.1,g p.2)) :=
  cpt_comp (cpt_comp d84 (d38 hg)) d84
theorem cpt_pair {f g:List Bool → List Bool}
    (hf:Lib.CPTs f)
    (hg:Lib.CPTs g) :
    PEqualNP.Library.ComputableInPolyTime (fun x:List Bool=>x)
      PEqualNP.Library.encodePair (fun x:List Bool=>(f x,g x)) :=
  cpt_comp (cpt_comp d171 (d101 hg)) (d38 hf)
theorem cpt_id :
    Lib.CPTs (fun x:List Bool=>x):=by
  refine d7 _ _ _ (fun b:Bool=>some b) ?_
  intro x
  have h:=d2 (fun b:Bool=>b) (fun b:Bool=>some b) (fun b=>b)
    (fun _=>rfl) x
  simp only [List.map_id'] at h
  exact h.symm
end Lib.Machines
end
section
namespace Lib.Machines
open Turing
def fstRun {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin:Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q,[]=>(fin q).toList
  | q,a :: l=>(δ q a).2.toList++fstRun δ fin (δ q a).1 l
def fstRun2 {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q,[]=>(fin q).toList
  | q,a :: l=>(δ q a).2.1.toList++(δ q a).2.2.toList++fstRun2 δ fin (δ q a).1 l
theorem d36 {Γ₀ Γ₁ Q:Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin:Q → Option Γ₁)
    (q:Q) (l:List Γ₀) :
    fstRun δ fin q l=fstRun2 (fun q a=>((δ q a).1,(δ q a).2,none)) fin q l:=by
  induction l generalizing q with
  | nil=>rfl
  | cons a l ih=>simp [fstRun,fstRun2,ih]
inductive TrK:Type
  | inp | tmp | out
  deriving DecidableEq
instance:Fintype TrK :=
  Fintype.ofList [.inp,.tmp,.out] (fun x=>by cases x <;> simp)
variable {Γ₀ Γ₁ Q:Type}
abbrev TrΓ (Γ₀ Γ₁ Q:Type):TrK → Type
  | .inp => Γ₀
  | .tmp=>Q × Option Γ₀
  | .out => Γ₁
abbrev TrS (Γ₀ Q:Type):Type:=Q × Option Γ₀ × Bool
def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q,some a)=>(δ q a).2.1
  | (q,none)=>fin q
def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁):Q × Option Γ₀ → Option Γ₁
  | (q,some a)=>(δ q a).2.2
  | (_,none)=>none
def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁)
    (e:Q × Option Γ₀):List Γ₁ :=
  (trO1 δ fin e).toList++(trO2 δ e).toList
def d21 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁):Q → List Γ₀ → List (Q × Option Γ₀)
  | q,[]=>[(q,none)]
  | q,a :: l=>(q,some a) :: d21 δ (δ q a).1 l
theorem d57 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q:Q) (l:List Γ₀) :
    (d21 δ q l).length=l.length+1:=by
  induction l generalizing q with
  | nil=>rfl
  | cons a l ih=>simp [d21,ih]
theorem d85 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q:Q)
    (l:List Γ₀):(d21 δ q l).flatMap (trOut δ fin)=fstRun2 δ fin q l:=by
  induction l generalizing q with
  | nil=>simp [d21,trOut,trO1,trO2,fstRun2]
  | cons a l ih=>simp [d21,trOut,trO1,trO2,fstRun2,ih]
def d65 (o:TrS Γ₀ Q → Option Γ₁) (d:Option Γ₁)
    (next:TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s=>(o s).isSome)
    (match d with
      | some dd => .push .out (fun s=>(o s).getD dd) next
      | none=>next)
    next
def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q₀:Q)
    (d:Option Γ₁):Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop .inp (fun s o=>(s.1,o,o.isSome))
      (.branch (fun s=>s.2.2)
        (.push .tmp (fun s=>(s.1,s.2.1))
          (.load (fun s=>(match s.2.1 with
              | some a=>(δ s.1 a).1
              | none=>s.1,none,false))
            (.goto fun _=>false)))
        (.push .tmp (fun s=>(s.1,none))
          (.load (fun _=>(q₀,none,false)) (.goto fun _=>true))))
  | true =>
    .pop .tmp (fun _ o=>match o with
        | some e=>(e.1,e.2,true)
        | none=>(q₀,none,false))
      (.branch (fun s=>s.2.2)
        (d65 (fun s=>trO2 δ (s.1,s.2.1)) d
          (d65 (fun s=>trO1 δ fin (s.1,s.2.1)) d (.goto fun _=>true)))
        .halt)
def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin:Q → Option Γ₁) (q₀:Q) (d:Option Γ₁):FinTM2 where
  K:=TrK
  k₀ := .inp
  k₁ := .out
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main:=false
  σ := TrS Γ₀ Q
  initialState:=(q₀,none,false)
  Γk₀Fin:=inferInstanceAs (Fintype Γ₀)
  m:=trProg δ fin q₀ d
def trSt (l:List Γ₀) (t:List (Q × Option Γ₀)) (u:List Γ₁):∀ k,List (TrΓ Γ₀ Γ₁ Q k)
  | .inp=>l
  | .tmp=>t
  | .out=>u
theorem d40 (l l':List Γ₀) (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    Function.update (trSt l t u) .inp l'=trSt l' t u:=by
  funext k;cases k <;> simp [trSt]
theorem d19 (l:List Γ₀) (t t':List (Q × Option Γ₀)) (u:List Γ₁) :
    Function.update (trSt l t u) .tmp t'=trSt l t' u:=by
  funext k;cases k <;> simp [trSt]
theorem d78 (l:List Γ₀) (t:List (Q × Option Γ₀)) (u u':List Γ₁) :
    Function.update (trSt l t u) .out u'=trSt l t u':=by
  funext k;cases k <;> simp [trSt]
theorem d87 (l:List Γ₀) :
    (trSt l [] []:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _=>[]:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .inp l:=by
  funext k;cases k <;> simp [trSt]
theorem d121 (u:List Γ₁) :
    (trSt [] [] u:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _=>[]:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .out u:=by
  funext k;cases k <;> simp [trSt]
abbrev TrCfg (Γ₀ Γ₁ Q:Type):Type:=TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
theorem d25 (o:TrS Γ₀ Q → Option Γ₁) (d:Option Γ₁) (hd:∀ _ : Γ₁,d≠none)
    (next:TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s:TrS Γ₀ Q) (l:List Γ₀)
    (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.stepAux (d65 o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList++u)):=by
  cases ho:o s with
  | none=>cases d <;> simp [d65,TM2.stepAux,ho]
  | some y =>
    cases d with
    | none=>exact absurd rfl (hd y)
    | some dd=>simp [d65,TM2.stepAux,ho,trSt,d78]
variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q₀:Q)
  (d:Option Γ₁)
theorem d123 (s:TrS Γ₀ Q) (a : Γ₀) (l:List Γ₀) (t:List (Q × Option Γ₀))
    (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false,s,trSt (a :: l) t u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false,((δ s.1 a).1,none,false),trSt l ((s.1,some a) :: t) u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d40,d19]
theorem d142 (s:TrS Γ₀ Q) (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false,s,trSt [] t u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true,(q₀,none,false),trSt [] ((s.1,none) :: t) u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d40,d19]
theorem d122 (hd:∀ _ : Γ₁,d≠none) (s:TrS Γ₀ Q) (e:Q × Option Γ₀)
    (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true,s,trSt [] (e :: t) u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true,(e.1,e.2,true),trSt [] t (trOut δ fin e++u)⟩:=by
  simp only [TM2.step,trProg,TM2.stepAux]
  have e1:(trSt [] (e :: t) u:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .tmp=e :: t:=rfl
  rw [e1]
  simp only [List.head?_cons,List.tail_cons,Bool.cond_true]
  rw [d19,d25 _ _ hd,d25 _ _ hd]
  simp [TM2.stepAux,trOut]
theorem d141 (s:TrS Γ₀ Q) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true,s,trSt [] [] u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨none,(q₀,none,false),trSt [] [] u⟩:=by
  simp [TM2.step,trProg,TM2.stepAux,trSt,d19]
theorem d140 (u:List Γ₁) :
    ∀ (l:List Γ₀) (t:List (Q × Option Γ₀)) (s:TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1]
          (some (⟨some false,s,trSt l t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true,(q₀,none,false),trSt [] ((d21 δ s.1 l).reverse++t) u⟩:=by
  intro l
  induction l with
  | nil=>intro t s;exact d142 δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false,s,trSt (a :: l) t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false,((δ s.1 a).1,none,false),trSt l ((s.1,some a) :: t) u⟩ :=
      d123 δ fin q₀ d s a l t u
    rw [e,ih]
    simp [d21]
theorem d139 (hd:∀ _ : Γ₁,d≠none) :
    ∀ (t:List (Q × Option Γ₀)) (u:List Γ₁) (s:TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length+1]
          (some (⟨some true,s,trSt [] t u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none,(q₀,none,false),trSt [] [] (t.reverse.flatMap (trOut δ fin)++u)⟩:=by
  intro t
  induction t with
  | nil=>intro u s;exact d141 δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons,Function.iterate_succ_apply]
    have e':flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true,s,trSt [] (e :: t) u⟩:TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true,(e.1,e.2,true),trSt [] t (trOut δ fin e++u)⟩ :=
      d122 δ fin q₀ d hd s e t u
    rw [e',ih]
    simp [List.flatMap_append]
theorem d138 [Fintype Γ₀] [Fintype Q] (hd:∀ _ : Γ₁,d≠none) (l:List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1+(l.length+1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)):=by
  refine (congrArg (fun c=>(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1 +
    (l.length+1)] (some c)) (d4 (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (d5 (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1+(l.length+1)]
    (some (⟨some false,(q₀,none,false),Function.update (fun _=>[]) .inp l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none,(q₀,none,false),Function.update (fun _=>[]) .out (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA:(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1]
      (some (⟨some false,(q₀,none,false),trSt l [] []⟩:TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true,(q₀,none,false),trSt [] (d21 δ q₀ l).reverse []⟩:=by
    have:=d140 δ fin q₀ d [] l [] (q₀,none,false)
    rw [List.append_nil] at this
    exact this
  have hB:(flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length+1+1]
      (some (⟨some true,(q₀,none,false),trSt [] (d21 δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none,(q₀,none,false),trSt [] [] (fstRun2 δ fin q₀ l)⟩:=by
    have:=d139 δ fin q₀ d hd (d21 δ q₀ l).reverse [] (q₀,none,false)
    rw [List.length_reverse,d57,List.reverse_reverse,d85,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply,← d87,hA,hB,d121]
theorem fst2_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin:Q → Option βΓ) (q₀:Q) (h:∀ a,eb (f a)=fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=by
  classical
  let d:Option βΓ := if h:Nonempty βΓ then some (Classical.choice h) else none
  have hd:∀ _ : βΓ,d≠none:=by
    intro y
    have hn:Nonempty βΓ := ⟨y⟩
    simp [d,hn]
  exact ⟨{
    tm:=trM δ fin q₀ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 2 * Polynomial.X+Polynomial.C 3
    outputsFun:=fun a =>
      { steps:=(ea a).length+1+1+((ea a).length+1)
        evals_in_steps:=by
          have hm:∀ (γ : Type) (l:List γ),List.map (Equiv.refl γ).invFun l=l :=
            fun γ l=>by simp
          have:=d138 δ fin q₀ d hd (ea a)
          exact (congrArg (fun l=>(flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1+1+((ea a).length+1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l=>some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m:=by
          simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩
theorem fst_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin:Q → Option βΓ) (q₀:Q)
    (h:∀ a,eb (f a)=fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a=>((δ q a).1,(δ q a).2,none)) fin q₀
    (fun a=>(h a).trans (d36 δ fin q₀ (ea a)))
end Lib.Machines
end
section
namespace Lib.Machines.Rev
open Turing PEqualNP.Library Lib.Machines
def prog:Unit → TM2.Stmt (fun _:Bool=>Bool) Unit (Option Bool)
  | () =>
    .pop false (fun _ o=>o)
      (.branch (fun s=>s.isSome)
        (.push true (fun s=>s.getD false) (.load (fun _=>none) (.goto fun _=>())))
        .halt)
def tm:FinTM2 where
  K:=Bool
  k₀:=false
  k₁:=true
  Γ _:=Bool
  Λ := Unit
  main:=()
  σ := Option Bool
  initialState:=none
  m:=prog
abbrev RCfg:Type:=TM2.Cfg (fun _:Bool=>Bool) Unit (Option Bool)
def st (l u:List Bool):Bool → List Bool:=fun k=>cond k u l
theorem d79 (l:List Bool) :
    st l []=Function.update (fun _=>([]:List Bool)) false l:=by
  funext k;cases k <;> simp [st]
theorem st_end (u:List Bool) :
    st [] u=Function.update (fun _=>([]:List Bool)) true u:=by
  funext k;cases k <;> simp [st]
theorem d103 (x:Bool) (l u:List Bool) :
    TM2.step prog (⟨some (),none,st (x :: l) u⟩:RCfg) =
      some ⟨some (),none,st l (x :: u)⟩:=by
  simp only [TM2.step,prog,TM2.stepAux]
  simp only [st,Bool.cond_false,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
    Option.getD_some,Option.some.injEq,TM2.Cfg.mk.injEq,true_and]
  funext k;cases k <;> simp [st]
theorem d129 (u:List Bool) :
    TM2.step prog (⟨some (),none,st [] u⟩:RCfg)=some ⟨none,none,st [] u⟩:=by
  simp only [TM2.step,prog,TM2.stepAux]
  simp only [st,Bool.cond_false,List.head?_nil,List.tail_nil,Option.isSome_none,
    Option.some.injEq,TM2.Cfg.mk.injEq,true_and]
  funext k;cases k <;> simp [st]
theorem loop:∀ (l u:List Bool),
    (flip bind (TM2.step prog))^[l.length+1] (some (⟨some (),none,st l u⟩:RCfg)) =
      some ⟨none,none,st [] (l.reverse++u)⟩:=by
  intro l
  induction l with
  | nil=>intro u;exact d129 u
  | cons x l ih =>
    intro u
    rw [List.length_cons,Function.iterate_succ_apply]
    have e:flip bind (TM2.step prog) (some (⟨some (),none,st (x :: l) u⟩:RCfg)) =
        some ⟨some (),none,st l (x :: u)⟩:=d103 x l u
    rw [e,ih]
    simp
theorem run (l:List Bool) :
    (flip bind (TM2.step prog))^[l.length+1] (some (initList tm l)) =
      some (haltList tm l.reverse):=by
  refine (congrArg (fun c=>(flip bind (TM2.step prog))^[l.length+1] (some c))
    (d4 tm l)).trans (Eq.trans ?_ (congrArg some (d5 tm l.reverse)).symm)
  show (flip bind (TM2.step prog))^[l.length+1]
    (some (⟨some (),none,Function.update (fun _=>[]) false l⟩:RCfg)) =
    some (⟨none,none,Function.update (fun _=>[]) true l.reverse⟩:RCfg)
  rw [← d79,loop,← st_end]
  simp
end Lib.Machines.Rev
end
section
namespace Lib.Universal
def un (n:ℕ):List Bool:=List.replicate n true
def pairB (a b:List Bool):List Bool:=un a.length++false :: (a++b)
def unpairB (s:List Bool):List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b:List Bool):unpairB (pairB a b)=(a,b):=by
  have h1:(pairB a b).takeWhile id=un a.length:=by
    simp [pairB,un]
  have h2:(pairB a b).dropWhile id=false :: (a++b):=by
    simp [pairB,un]
  simp [unpairB,h1,h2,un]
end Lib.Universal
end
section
namespace Lib.Universal
@[simp] theorem un_zero:un 0=[]:=rfl
@[simp] theorem un_length (n:ℕ):(un n).length=n:=List.length_replicate
theorem un_succ (n:ℕ):un (n+1)=true :: un n:=rfl
def hd (s:List Bool):List Bool:=s.takeWhile id
def dropN (s:List Bool):List Bool:=(s.dropWhile id).tail
def sel (f a b:List Bool):List Bool:=if f=[] then a else b
def mulU (u v:List Bool):List Bool:=un (u.length * v.length)
def blank (s:List Bool):List Bool:=s.map fun _=>false
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
theorem d39 {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h:ComputableInPolyTime ea eb f) (e:∀ a,f a=f' a) :
    ComputableInPolyTime ea eb f':=by
  obtain rfl:f=f':=funext e
  exact h
theorem d119 {A B C:Type} (φl:A → Option C) (φr:B → Option C) (x:List A)
    (w:List B) :
    (x.map Sum.inl++w.map Sum.inr).filterMap (Sum.elim φl φr) =
      x.filterMap φl++w.filterMap φr:=by
  have h1:∀ x:List A,(x.map Sum.inl).filterMap (Sum.elim φl φr)=x.filterMap φl:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>simp [List.filterMap_cons,ih]
  have h2:∀ w:List B,(w.map Sum.inr).filterMap (Sum.elim φl φr)=w.filterMap φr:=by
    intro w;induction w with
    | nil=>rfl
    | cons a l ih=>simp [List.filterMap_cons,ih]
  rw [List.filterMap_append,h1,h2]
theorem d100 {A C:Type} (g:A → C) (l:List A) :
    l.filterMap (fun a=>some (g a))=l.map g:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [ih]
theorem d160 {A C:Type} (l:List A) :
    l.filterMap (fun _:A=>(none:Option C))=[]:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp
theorem d117 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>pairB p.1 p.2):=by
  have hA:ComputableInPolyTime encodePair encodePair
      (fun p:List Bool × List Bool=>(p.1,p.1++p.2)):=by
    refine d10 _ _ _
      (Sum.elim (fun b:Bool=>some (Sum.inl b)) (fun _:Bool=>none))
      (Sum.elim (fun b:Bool=>some (Sum.inr b)) (fun b:Bool=>some (Sum.inr b))) ?_
    rintro ⟨x,w⟩
    simp only [encodePair]
    rw [d119,d119,d100,d100,d100,d160]
    simp
  have hU:Lib.CPTs
      (fun a:List Bool=>a.map (fun _=>true)++[false]):=by
    refine fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some true))
      (fun _=>some false) () ?_
    intro a
    induction a with
    | nil=>rfl
    | cons b l ih =>
      simp only [fstRun,List.map_cons,List.cons_append,Option.toList_some] at ih ⊢
      rw [← ih];rfl
  refine d39 (cpt_comp (cpt_comp hA (d38 hU)) d74) ?_
  rintro ⟨x,w⟩
  simp [pairB,un]
theorem d35 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>if p.1=[] then p.2 else []):=by
  obtain ⟨c⟩:=d11 []
  have hI:=Iter.iter_polyTime (fun _:List Bool=>([]:List Bool)) c 0 (by simp)
  refine d39 (cpt_comp d84 hI) ?_
  rintro ⟨x,w⟩
  cases x with
  | nil=>simp
  | cons b l=>simp [Function.iterate_succ_apply']
theorem d62 :
    ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>if p.1=[] then [] else p.2):=by
  have hneg:Lib.CPTs
      (fun x:List Bool=>if x=[] then [true] else []) :=
    cpt_comp (cpt_pair cpt_id (d11 [true])) d35
  refine d39 (cpt_comp (d38 hneg) d35) ?_
  rintro ⟨x,w⟩
  cases x with
  | nil=>simp
  | cons b l=>simp
def encT (u:List Bool):List Bool:=u.flatMap (fun b=>[true,b])
def encF (v:List Bool):List Bool:=v.flatMap (fun b=>[false,b])
def twD:Bool → Bool → Bool × Option Bool
  | true,true=>(true,some true)
  | _,_=>(false,none)
theorem d137 (l:List Bool) :
    fstRun twD (fun _=>none) false l=[] ∧
      fstRun twD (fun _=>none) true l=l.takeWhile id:=by
  induction l with
  | nil=>exact ⟨rfl,rfl⟩
  | cons b l ih=>cases b <;> simp [fstRun,twD,ih.1,ih.2]
def e0D:Bool → Bool → Bool × Option Bool × Option Bool
  | false,true=>(false,none,none)
  | false,false=>(true,none,none)
  | true,b=>(true,some false,some b)
theorem d83 (l:List Bool) :
    fstRun2 e0D (fun _=>none) true l=encF l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun2,e0D,encF,ih]
theorem d73 (l:List Bool) :
    fstRun2 e0D (fun _=>none) false l=encF (l.dropWhile id).tail:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases b <;> simp [fstRun2,e0D,ih,d83]
def mkD:Bool × Bool → Bool → (Bool × Bool) × Option Bool
  | (d,false),t=>((d || !t,true),some (t || !d))
  | (d,true),b=>((d,false),some b)
def mk (l:List Bool):List Bool:=fstRun mkD (fun _=>none) (false,false) l
theorem d91 (q:Bool × Bool) (l:List Bool) :
    (fstRun mkD (fun _=>none) q l).length=l.length:=by
  induction l generalizing q with
  | nil=>rfl
  | cons b l ih=>obtain ⟨d,ph⟩:=q;cases ph <;> simp [fstRun,mkD,ih]
theorem d130 (v:List Bool) :
    fstRun mkD (fun _=>none) (true,false) (encF v)=encF v:=by
  induction v with
  | nil=>rfl
  | cons b v ih=>simp [fstRun,mkD,encF] at ih ⊢;exact ih
theorem d69 (u r:List Bool) :
    fstRun mkD (fun _=>none) (false,false) (encT u++r) =
      encT u++fstRun mkD (fun _=>none) (false,false) r:=by
  induction u with
  | nil=>rfl
  | cons b u ih=>simp [fstRun,mkD,encT] at ih ⊢;exact ih
theorem mk_nil (u:List Bool):mk (encT u++encF [])=encT u++encF []:=by
  unfold mk;rw [d69];rfl
theorem d153 (u:List Bool) (b:Bool) (v:List Bool) :
    mk (encT u++encF (b :: v))=encT (u++[b])++encF v:=by
  unfold mk
  rw [d69]
  have h:fstRun mkD (fun _=>none) (false,false) (encF (b :: v)) =
      true :: b :: encF v:=by
    have h':=d130 v
    simp [fstRun,mkD,encF] at h' ⊢
    exact h'
  rw [h]
  simp [encT]
theorem d152 (k:ℕ):∀ u t:List Bool,
    mk^[k] (encT u++encF t)=encT (u++t.take k)++encF (t.drop k):=by
  induction k with
  | zero=>intro u t;simp
  | succ k ih =>
    intro u t
    rw [Function.iterate_succ_apply]
    cases t with
    | nil=>rw [mk_nil,ih];simp
    | cons b t=>rw [d153,ih];simp
def dcD:Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | none,t=>(some t,none)
  | some t,b=>(none,some (if t then Sum.inl b else Sum.inr b))
theorem dcD_F (v:List Bool) :
    fstRun dcD (fun _=>none) none (encF v)=v.map Sum.inr:=by
  induction v with
  | nil=>rfl
  | cons b v ih=>simp [fstRun,dcD,encF] at ih ⊢;exact ih
theorem dcD_T (u r:List Bool) :
    fstRun dcD (fun _=>none) none (encT u++r) =
      u.map Sum.inl++fstRun dcD (fun _=>none) none r:=by
  induction u with
  | nil=>rfl
  | cons b u ih=>simp [fstRun,dcD,encT] at ih ⊢;exact ih
def rawDec (l:List (Bool ⊕ Bool)):List Bool × List Bool :=
  (l.filterMap Sum.getLeft?,l.filterMap Sum.getRight?)
theorem d68 (u v:List Bool) :
    rawDec (u.map Sum.inl++v.map Sum.inr)=(u,v):=by
  have h1:∀ x:List Bool,(x.map (Sum.inl (β := Bool))).filterMap Sum.getLeft? = x:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact congrArg (a :: ·) ih
  have h2:∀ x:List Bool,(x.map (Sum.inr (α := Bool))).filterMap Sum.getLeft? = []:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact ih
  have h3:∀ x:List Bool,(x.map (Sum.inl (β := Bool))).filterMap Sum.getRight? = []:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact ih
  have h4:∀ x:List Bool,(x.map (Sum.inr (α := Bool))).filterMap Sum.getRight? = x:=by
    intro x;induction x with
    | nil=>rfl
    | cons a l ih=>exact congrArg (a :: ·) ih
  simp only [rawDec,List.filterMap_append,h1,h2,h3,h4,List.append_nil,List.nil_append]
theorem d34 :
    ComputableInPolyTime (fun x:List Bool=>x) encodePair unpairB:=by
  have hTw:Lib.CPTs
      (fun s:List Bool=>s.takeWhile id) :=
    fst_polyTime _ _ _ twD (fun _=>none) true (fun s=>(d137 s).2.symm)
  have hE0:Lib.CPTs
      (fun s:List Bool=>encF (s.dropWhile id).tail) :=
    fst2_polyTime _ _ _ e0D (fun _=>none) false (fun s=>(d73 s).symm)
  have hMk:Lib.CPTs mk :=
    fst_polyTime _ _ _ mkD (fun _=>none) (false,false) (fun _=>rfl)
  obtain ⟨cMk⟩:=hMk
  have hIt:=Iter.iter_polyTime mk cMk 0 (fun y=>by simp [mk,d91])
  have hDc:ComputableInPolyTime (fun x:List Bool=>x) (fun l:List (Bool ⊕ Bool)=>l)
      (fun l:List Bool=>fstRun dcD (fun _=>none) none l) :=
    fst_polyTime _ _ _ dcD (fun _=>none) none (fun _=>rfl)
  have hRaw:ComputableInPolyTime (fun l:List (Bool ⊕ Bool)=>l) encodePair rawDec:=by
    refine d10 _ _ _
      (fun s:Bool ⊕ Bool=>(Sum.getLeft? s).map Sum.inl)
      (fun s:Bool ⊕ Bool=>(Sum.getRight? s).map Sum.inr) ?_
    intro l
    simp only [rawDec,encodePair,List.map_filterMap]
  refine d39 (cpt_comp (cpt_comp (cpt_comp (cpt_pair hE0 hTw) hIt) hDc) hRaw) ?_
  intro s
  have h:=d152 (s.takeWhile id).length [] (s.dropWhile id).tail
  have e:encT []++encF (s.dropWhile id).tail=encF (s.dropWhile id).tail:=rfl
  rw [e] at h
  simp only [h,List.nil_append]
  rw [dcD_T,dcD_F,d68]
  rfl
end Lib.Universal
end
section
namespace Lib.Universal
open PEqualNP.Library Lib.Machines
theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h:ComputableInPolyTime ea eb f) (e:∀ a,f a=f' a) :
    ComputableInPolyTime ea eb f':=by
  obtain rfl:f=f':=funext e
  exact h
def hdD:Bool → Bool → Bool × Option Bool
  | true,true=>(true,some true)
  | _,_=>(false,none)
theorem d159 (l:List Bool) :
    fstRun hdD (fun _=>none) false l=[] ∧
      fstRun hdD (fun _=>none) true l=l.takeWhile id:=by
  induction l with
  | nil=>exact ⟨rfl,rfl⟩
  | cons b l ih=>cases b <;> simp [fstRun,hdD,ih.1,ih.2]
theorem cpt_hd :
    Lib.CPTs hd :=
  fst_polyTime _ _ _ hdD (fun _=>none) true (fun s=>(d159 s).2.symm)
def dnD:Bool → Bool → Bool × Option Bool
  | false,true=>(false,none)
  | false,false=>(true,none)
  | true,b=>(true,some b)
theorem d135 (l:List Bool):fstRun dnD (fun _=>none) true l=l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun,dnD,ih]
theorem d116 (l:List Bool) :
    fstRun dnD (fun _=>none) false l=(l.dropWhile id).tail:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>cases b <;> simp [fstRun,dnD,ih,d135]
theorem cpt_dropN :
    Lib.CPTs dropN :=
  fst_polyTime _ _ _ dnD (fun _=>none) false (fun s=>(d116 s).symm)
theorem d118 (l:List Bool) :
    fstRun (fun (_:Unit) (_:Bool)=>((),some false)) (fun _=>none) () l=blank l:=by
  induction l with
  | nil=>rfl
  | cons b l ih=>simp [fstRun,blank] at ih ⊢;exact ih
theorem cpt_blank :
    Lib.CPTs blank :=
  fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some false)) (fun _=>none) ()
    (fun s=>(d118 s).symm)
theorem cpt_const (l:List Bool) :
    Lib.CPTs
      (fun _:List Bool=>l) :=
  d11 l
theorem cpt_unpairB1 :
    Lib.CPTs
      (fun s:List Bool=>(unpairB s).1) :=
  cptc (cpt_comp d34 d170) (fun _=>rfl)
theorem cpt_unpairB2 :
    Lib.CPTs
      (fun s:List Bool=>(unpairB s).2) :=
  cptc (cpt_comp d34 d169) (fun _=>rfl)
theorem cpt_app2 {u v:List Bool → List Bool}
    (hu:Lib.CPTs u)
    (hv:Lib.CPTs v) :
    Lib.CPTs
      (fun s=>u s++v s) :=
  cptc (cpt_comp (cpt_pair hu hv) d74) (fun _=>rfl)
theorem cpt_pairB2 {u v:List Bool → List Bool}
    (hu:Lib.CPTs u)
    (hv:Lib.CPTs v) :
    Lib.CPTs
      (fun s=>pairB (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) d117) (fun _=>rfl)
theorem cpt_sel {f a b:List Bool → List Bool}
    (hf:Lib.CPTs f)
    (ha:Lib.CPTs a)
    (hb:Lib.CPTs b) :
    Lib.CPTs
      (fun s=>sel (f s) (a s) (b s)):=by
  have h1:=cpt_comp (cpt_pair hf ha) d35
  have h2:=cpt_comp (cpt_pair hf hb) d62
  refine cptc (cpt_app2 h1 h2) ?_
  intro s
  by_cases h:f s=[] <;> simp [sel,h]
end Lib.Universal
end
open Classical
open PEqualNP.Library Lib.Machines Lib.Universal Lib.Machines.Rev
abbrev CPTs (f:List Bool → List Bool):Prop :=
  ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f
def q22 {K:Type} {Γ : K → Type} {Λ σ : Type}:Turing.TM2.Stmt Γ Λ σ → Set (Σ k,Γ k)
  | .push k g q=>Set.range (fun v=>(⟨k,g v⟩ : Σ k,Γ k)) ∪ q22 q
  | .peek _ _ q=>q22 q
  | .pop _ _ q=>q22 q
  | .load _ q=>q22 q
  | .branch _ q₁ q₂=>q22 q₁ ∪ q22 q₂
  | .goto _ => ∅
  | .halt => ∅
lemma q110 {K:Type} {Γ : K → Type} {Λ σ : Type} [Finite σ]
    (q:Turing.TM2.Stmt Γ Λ σ):(q22 q).Finite:=by
  induction q with
  | push _ _ _ ih=>exact (Set.finite_range _).union ih
  | peek _ _ _ ih=>exact ih
  | pop _ _ _ ih=>exact ih
  | load _ _ ih=>exact ih
  | branch _ _ _ ih₁ ih₂=>exact ih₁.union ih₂
  | goto _=>exact Set.finite_empty
  | halt=>exact Set.finite_empty
def q29 {K:Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (T:∀ k,Set (Γ k)) :
    ∀ (q:Turing.TM2.Stmt Γ Λ σ),(∀ k s,(⟨k,s⟩ : Σ j,Γ j) ∈ q22 q → s ∈ T k) →
    Turing.TM2.Stmt (fun k=>{s : Γ k // s ∈ T k}) Λ σ
  | .push k g q,h => .push k (fun v=>⟨g v,h k (g v) (Or.inl ⟨v,rfl⟩)⟩)
      (q29 T q (fun j s hs=>h j s (Or.inr hs)))
  | .peek k f q,h => .peek k (fun v o=>f v (o.map Subtype.val)) (q29 T q h)
  | .pop k f q,h => .pop k (fun v o=>f v (o.map Subtype.val)) (q29 T q h)
  | .load a q,h => .load a (q29 T q h)
  | .branch f q₁ q₂,h => .branch f
      (q29 T q₁ (fun j s hs=>h j s (Or.inl hs)))
      (q29 T q₂ (fun j s hs=>h j s (Or.inr hs)))
  | .goto f,_ => .goto f
  | .halt,_ => .halt
def q67 {K:Type} {Γ : K → Type} {Λ σ : Type} (T:∀ k,Set (Γ k))
    (cfg:Turing.TM2.Cfg (fun k=>{s : Γ k // s ∈ T k}) Λ σ):Turing.TM2.Cfg Γ Λ σ :=
  ⟨cfg.l,cfg.var,fun k=>(cfg.stk k).map Subtype.val⟩
lemma q181 {K:Type} {Γ : K → Type} {Λ σ : Type} (T:∀ k,Set (Γ k)) :
    Function.Injective (q67 (Λ := Λ) (σ := σ) T):=by
  rintro ⟨l₁,v₁,S₁⟩ ⟨l₂,v₂,S₂⟩ h
  simp only [q67,Turing.TM2.Cfg.mk.injEq] at h
  obtain ⟨rfl,rfl,hS⟩:=h
  congr 1
  funext k
  exact List.map_injective_iff.mpr Subtype.val_injective (congrFun hS k)
lemma q84 {K:Type} [DecidableEq K] {Γ : K → Type} (T:∀ k,Set (Γ k))
    (S:∀ k,List {s : Γ k // s ∈ T k}) (k:K) (l:List {s : Γ k // s ∈ T k}) :
    (fun j=>(Function.update S k l j).map Subtype.val) =
      Function.update (fun j=>(S j).map Subtype.val) k (l.map Subtype.val):=by
  funext j
  by_cases h:j=k
  · subst h;simp
  · simp [h]
lemma q125 {K:Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (T:∀ k,Set (Γ k)) (q:Turing.TM2.Stmt Γ Λ σ)
    (hq:∀ k s,(⟨k,s⟩ : Σ j,Γ j) ∈ q22 q → s ∈ T k)
    (v : σ) (S:∀ k,List {s : Γ k // s ∈ T k}) :
    q67 T (Turing.TM2.stepAux (q29 T q hq) v S) =
      Turing.TM2.stepAux q v (fun k=>(S k).map Subtype.val):=by
  induction q generalizing v S with
  | push k g q ih =>
    simp only [q29,Turing.TM2.stepAux]
    rw [ih,q84];rfl
  | peek k f q ih =>
    simp only [q29,Turing.TM2.stepAux]
    exact (ih hq _ _).trans (by rw [List.head?_map])
  | pop k f q ih =>
    simp only [q29,Turing.TM2.stepAux]
    exact (ih hq _ _).trans (by rw [q84,List.head?_map,List.map_tail])
  | load a q ih =>
    simp only [q29,Turing.TM2.stepAux]
    exact ih hq (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [q29,Turing.TM2.stepAux]
    cases f v
    · exact ih₂ _ v S
    · exact ih₁ _ v S
  | goto f=>rfl
  | halt=>rfl
lemma cpt_to_fast {f:List Bool → List Bool} (hf:CPTs f) :
    ∃ M:Turing.TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f,
      ∀ i,Finite (M.tm.Γ i):=by
  classical
  obtain ⟨c⟩:=hf
  let _:DecidableEq c.tm.K:=c.tm.kDecidableEq
  let _:Fintype c.tm.K:=c.tm.kFin
  let _:Fintype c.tm.Λ := c.tm.ΛFin
  let _:Fintype c.tm.σ := c.tm.σFin
  let _:Fintype (c.tm.Γ c.tm.k₀):=c.tm.Γk₀Fin
  let T:∀ k:c.tm.K,Set (c.tm.Γ k):=fun k =>
    {s | k=c.tm.k₀∨k=c.tm.k₁∨(⟨k,s⟩ : Σ j,c.tm.Γ j) ∈ ⋃ l:c.tm.Λ,q22 (c.tm.m l)}
  let e₀:{s:c.tm.Γ c.tm.k₀ // s ∈ T c.tm.k₀} ≃ c.tm.Γ c.tm.k₀ :=
    { toFun:=Subtype.val
      invFun:=fun s=>⟨s,Or.inl rfl⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  let e₁:{s:c.tm.Γ c.tm.k₁ // s ∈ T c.tm.k₁} ≃ c.tm.Γ c.tm.k₁ :=
    { toFun:=Subtype.val
      invFun:=fun s=>⟨s,Or.inr (Or.inl rfl)⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  let hΓ0Fin:Fintype {s:c.tm.Γ c.tm.k₀ // s ∈ T c.tm.k₀}:=Fintype.ofEquiv _ e₀.symm
  let tm':Turing.FinTM2 :=
    { K:=c.tm.K
      kDecidableEq:=c.tm.kDecidableEq
      kFin:=c.tm.kFin
      k₀:=c.tm.k₀
      k₁:=c.tm.k₁
      Γ := fun k=>{s:c.tm.Γ k // s ∈ T k}
      Λ := c.tm.Λ
      main:=c.tm.main
      ΛFin:=c.tm.ΛFin
      σ := c.tm.σ
      initialState:=c.tm.initialState
      σFin:=c.tm.σFin
      Γk₀Fin:=hΓ0Fin
      m:=fun l=>q29 T (c.tm.m l) (fun k s hs=>Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l,hs⟩))) }
  have hFin:∀ j:tm'.K,Finite (tm'.Γ j):=by
    intro j
    by_cases h0:j=c.tm.k₀
    · subst h0;exact Finite.of_fintype _
    · by_cases h1:j=c.tm.k₁
      · subst h1
        have:Finite (c.tm.Γ c.tm.k₁):=Finite.of_equiv Bool c.outputAlphabet.symm
        exact Finite.of_equiv _ e₁.symm
      · have hUfin:(⋃ l:c.tm.Λ,q22 (c.tm.m l)).Finite :=
          Set.finite_iUnion fun l=>q110 (c.tm.m l)
        have:Finite ↥(⋃ l:c.tm.Λ,q22 (c.tm.m l)):=hUfin.to_subtype
        refine Finite.of_injective (f:=fun x:tm'.Γ j =>
            (⟨⟨j,x.1⟩,by
              rcases x.2 with h | h | h
              · exact (h0 h).elim
              · exact (h1 h).elim
              · exact h⟩ : ↥(⋃ l:c.tm.Λ,q22 (c.tm.m l)))) ?_
        intro x y hxy
        have h1':=congrArg (fun z=>z.1) hxy
        exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h1').2)
  have hstep:∀ cfg:tm'.Cfg,Option.map (q67 T) (tm'.step cfg)=c.tm.step (q67 T cfg):=by
    rintro ⟨l,v,S⟩
    cases l with
    | none=>rfl
    | some l =>
      change some (q67 T (Turing.TM2.stepAux (q29 T (c.tm.m l) _) v S)) =
        some (Turing.TM2.stepAux (c.tm.m l) v (fun k=>(S k).map Subtype.val))
      exact congrArg some (q125 T (c.tm.m l) _ v S)
  have hiter:∀ (steps:ℕ) (cfg:tm'.Cfg),
      Option.map (q67 T) ((flip bind tm'.step)^[steps] (some cfg)) =
        (flip bind c.tm.step)^[steps] (some (q67 T cfg)):=by
    intro steps
    induction steps with
    | zero=>intro cfg;rfl
    | succ steps ih =>
      intro cfg
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      cases hcur:(flip bind tm'.step)^[steps] (some cfg) with
      | none =>
        have hih:=ih cfg
        rw [hcur] at hih
        rw [← hih];rfl
      | some cfg' =>
        have hih:=ih cfg
        rw [hcur] at hih
        rw [← hih]
        exact hstep cfg'
  let M:Turing.TM2ComputableInPolyTime (fun x:List Bool=>x) (fun x:List Bool=>x) f :=
    { tm:=tm'
      inputAlphabet:=e₀.trans c.inputAlphabet
      outputAlphabet:=e₁.trans c.outputAlphabet
      time:=c.time
      outputsFun:=fun a =>
        { steps:=(c.outputsFun a).steps
          evals_in_steps:=by
            have horig:=(c.outputsFun a).evals_in_steps
            have hinit:q67 T (Turing.initList tm' (a.map (e₀.trans c.inputAlphabet).invFun)) =
                Turing.initList c.tm (a.map c.inputAlphabet.invFun):=by
              simp only [q67,Turing.initList]
              congr 1;funext k
              by_cases hk:k=c.tm.k₀
              · subst hk;dsimp only [tm']
                simp only [↓reduceDIte,eq_mpr_eq_cast,cast_eq,List.map_map];rfl
              · dsimp only [tm']
                simp only [hk,↓reduceDIte,List.map_nil]
            have hhalt:q67 T (Turing.haltList tm' ((f a).map (e₁.trans c.outputAlphabet).invFun)) =
                Turing.haltList c.tm ((f a).map c.outputAlphabet.invFun):=by
              simp only [q67,Turing.haltList]
              congr 1;funext k
              by_cases hk:k=c.tm.k₁
              · subst hk;dsimp only [tm']
                simp only [↓reduceDIte,eq_mpr_eq_cast,cast_eq,List.map_map];rfl
              · dsimp only [tm']
                simp only [hk,↓reduceDIte,List.map_nil]
            apply Option.map_injective (q181 T)
            rw [hiter,hinit,horig]
            exact (congrArg some hhalt).symm
          steps_le_m:=(c.outputsFun a).steps_le_m } }
  exact ⟨M,hFin⟩
lemma q39 {f g:List Bool → List Bool} (hf:CPTs f) (h:∀ x,f x=g x):CPTs g:=by
  have:f=g:=funext h
  rwa [← this]
lemma q121 {g cnt arg:List Bool → List Bool} (k:ℕ)
    (hg:CPTs g) (hgl:∀ s,(g s).length ≤ s.length+k)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI:ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
    Iter.iter_polyTime g c k hgl
  exact q39 (cpt_comp (cpt_pair harg hcnt) hI) (fun _=>rfl)
lemma q213 {g cnt arg:List Bool → List Bool}
    (m:List Bool → ℕ) (a:ℕ)
    (hg:CPTs g)
    (hm:∀ y,m (g y) ≤ m y)
    (hgl:∀ y,(g y).length ≤ y.length+m y)
    (ha:∀ y,m y ≤ a * y.length+a)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI:ComputableInPolyTime encodePair (fun x:List Bool=>x)
      (fun p:List Bool × List Bool=>g^[p.2.length] p.1) :=
    Iter.iter_polyTime_measure g c m a hm hgl ha
  exact q39 (cpt_comp (cpt_pair harg hcnt) hI) (fun _=>rfl)
lemma q7 (a b:List Bool):(pairB a b).length=2 * a.length+b.length+1:=by
  simp [pairB,un];omega
lemma q0 (y:List Bool) :
    2 * (unpairB y).1.length+(unpairB y).2.length ≤ y.length:=by
  dsimp only [unpairB]
  have hsplit:y=y.takeWhile id++y.dropWhile id:=(List.takeWhile_append_dropWhile (p:=id) (l:=y)).symm
  have hylen:y.length=(y.takeWhile id).length+(y.dropWhile id).length:=by
    conv_lhs=>rw [hsplit]
    exact List.length_append
  set a:=(y.takeWhile id).length
  set t:=(y.dropWhile id).tail
  have htlen:t.length ≤ (y.dropWhile id).length:=by
    dsimp only [t];cases y.dropWhile id <;> simp
  have htake:(t.take a).length=min a t.length:=List.length_take
  have hdrop:(t.drop a).length=t.length - a:=List.length_drop
  omega
lemma q18 {g cnt arg:List Bool → List Bool} (c:ℕ)
    (hg:CPTs g)
    (hw:∀ y,(unpairB (g y)).1=(unpairB y).1)
    (hgl:∀ y,(g y).length ≤ y.length+c * (unpairB y).1.length+c)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  refine q213 (fun y=>c * (unpairB y).1.length+c) c hg
    (fun y=>by rw [hw y])
    (fun y=>by have:=hgl y;omega)
    (fun y=>by
      have h1:(unpairB y).1.length ≤ y.length:=by have:=q0 y;omega
      have h2:=Nat.mul_le_mul_left c h1
      omega)
    hcnt harg
def q47 (s:List Bool):List Bool:=List.replicate s.length true
lemma q152 (s:List Bool):(q47 s).length=s.length:=List.length_replicate
lemma q89:CPTs q47 :=
  fst_polyTime _ _ _ (fun (_:Unit) (_:Bool)=>((),some true)) (fun _=>none) () (fun s=>by
    induction s with
    | nil=>rfl
    | cons b l ih=>simp only [fstRun,q47,List.length_cons,List.replicate_succ];exact congrArg (true :: ·) ih)
def q79 (s:List Bool):List Bool :=
  pairB (unpairB s).1 ((unpairB s).2++(unpairB s).1)
lemma q169:CPTs q79 :=
  cpt_pairB2 cpt_unpairB1 (cpt_app2 cpt_unpairB2 cpt_unpairB1)
lemma q99 (a:List Bool):∀ k b,q79^[k] (pairB (q47 a) b)=pairB (q47 a) (b++un (k * a.length))
  | 0,b=>by simp [un]
  | k+1,b=>by
    rw [Function.iterate_succ_apply,q79,unpairB_pairB,q99 a k (b++q47 a)]
    congr 1
    simp [q47,un,List.append_assoc,← List.replicate_add,Nat.succ_mul,Nat.add_comm]
lemma q42 {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>mulU (u s) (v s)):=by
  have h1:CPTs (fun s=>q79^[(u s).length] (pairB (q47 (v s)) [])) :=
    q18 1 q169 (fun y=>by rw [q79,unpairB_pairB])
      (fun y=>by
        rw [q79,q7,List.length_append]
        have:=q0 y
        omega)
      hu (cpt_pairB2 (cpt_comp hv q89) (cpt_const []))
  have h2:=cpt_comp h1 cpt_unpairB2
  have heq:(fun s=>(unpairB (q79^[(u s).length] (pairB (q47 (v s)) []))).2)=(fun s=>mulU (u s) (v s)):=by
    funext s
    rw [q99,unpairB_pairB,List.nil_append];rfl
  rwa [heq] at h2
def q17 (s:List Bool):List Bool :=
  match s with
  | true :: _=>[true]
  | _=>[]
lemma q35:CPTs q17 :=
  fst_polyTime _ _ _
    (fun (st:Bool) (b:Bool)=>if st then (false,if b then some true else none) else (false,none))
    (fun _=>none) true (fun s=>by
      have hfalse:∀ l,fstRun (fun (st:Bool) (b:Bool) =>
          if st then (false,if b then some true else none) else (false,none))
          (fun _=>none) false l=[]:=by
        intro l;induction l with | nil=>rfl | cons b l ih=>simp [fstRun,ih]
      cases s with
      | nil=>rfl
      | cons b l=>cases b <;> simp [fstRun,q17,hfalse])
def q133 (s:List Bool):List Bool:=sel s [true] []
lemma q138:CPTs q133 :=
  cpt_sel cpt_id (cpt_const [true]) (cpt_const [])
def takeN (lenU xs:List Bool):List Bool :=
  (unpairB (q47 lenU++false :: xs)).1
def dropN' (lenU xs:List Bool):List Bool :=
  (unpairB (q47 lenU++false :: xs)).2
lemma q12 (lenU xs:List Bool):takeN lenU xs=xs.take lenU.length:=by
  have h1:(q47 lenU++false :: xs).takeWhile id=q47 lenU:=by
    simp [q47]
  have h2:(q47 lenU++false :: xs).dropWhile id=false :: xs:=by
    simp [q47]
  simp [takeN,unpairB,h1,h2,q152]
lemma q40 (lenU xs:List Bool):dropN' lenU xs=xs.drop lenU.length:=by
  have h1:(q47 lenU++false :: xs).takeWhile id=q47 lenU:=by
    simp [q47]
  have h2:(q47 lenU++false :: xs).dropWhile id=false :: xs:=by
    simp [q47]
  simp [dropN',unpairB,h1,h2,q152]
lemma q24 {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>takeN (u s) (v s)) :=
  q39 (cpt_comp (cpt_app2 (cpt_comp hu q89) (cpt_app2 (cpt_const [false]) hv)) cpt_unpairB1) (fun _=>rfl)
lemma cpt_dropN' {u v:List Bool → List Bool} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>dropN' (u s) (v s)) :=
  q39 (cpt_comp (cpt_app2 (cpt_comp hu q89) (cpt_app2 (cpt_const [false]) hv)) cpt_unpairB2) (fun _=>rfl)

def val:List Bool → ℕ
  | []=>0
  | b :: l=>b.toNat+2 * val l
lemma q175 (k:ℕ) (hk:0 < k):k.bits.length=k.log2+1:=by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h2:k < 2
    · have hk1:k=1:=by omega
      subst hk1;decide
    · have hdiv_pos:0 < k / 2:=by omega
      have hdiv_lt:k / 2 < k:=Nat.div_lt_self hk (by omega)
      have hlog:k.log2=(k / 2).log2+1:=by
        rw [Nat.log2_def];simp [show 2 ≤ k by omega]
      have hbits:k.bits=(decide (k % 2=1)) :: (k / 2).bits:=by
        have hdecomp:k=Nat.bit (decide (k % 2=1)) (k / 2):=by
          cases hmod:k % 2 with
          | zero=>simp [Nat.bit];omega
          | succ r =>
            have hr:r=0:=by omega
            subst hr;simp [Nat.bit];omega
        conv_lhs=>rw [hdecomp]
        rw [Nat.bits_append_bit (k / 2) (decide (k % 2=1)) (fun h0=>by omega)]
      rw [hbits,List.length_cons,ih (k / 2) hdiv_lt hdiv_pos,hlog]
lemma q78 (z h:ℕ):z.testBit h=z.bits.getD h false:=by
  induction h generalizing z with
  | zero =>
    by_cases hz:z=0
    · subst hz;simp
    · have hdecomp:z=Nat.bit (decide (z % 2=1)) (z / 2):=by
        cases hmod:z % 2 with
        | zero=>simp [Nat.bit];omega
        | succ r =>
          have hr:r=0:=by omega
          subst hr;simp [Nat.bit];omega
      have hbits:z.bits=(decide (z % 2=1)) :: (z / 2).bits:=by
        conv_lhs=>rw [hdecomp]
        refine Nat.bits_append_bit (z / 2) (decide (z % 2=1)) fun h0 => ?_
        have hmod1:z % 2=1:=by omega
        simp [hmod1]
      rw [hbits]
      simp [Nat.testBit_zero]
  | succ h ih =>
    by_cases hz:z=0
    · subst hz;simp
    · have hdecomp:z=Nat.bit (decide (z % 2=1)) (z / 2):=by
        cases hmod:z % 2 with
        | zero=>simp [Nat.bit];omega
        | succ r =>
          have hr:r=0:=by omega
          subst hr;simp [Nat.bit];omega
      have hbits:z.bits=(decide (z % 2=1)) :: (z / 2).bits:=by
        conv_lhs=>rw [hdecomp]
        refine Nat.bits_append_bit (z / 2) (decide (z % 2=1)) fun h0 => ?_
        have hmod1:z % 2=1:=by omega
        simp [hmod1]
      rw [hbits,List.getD_cons_succ,← ih (z / 2),Nat.testBit_succ]
def q28:List Bool → List Bool
  | []=>[true]
  | false :: l=>true :: l
  | true :: l=>false :: q28 l
lemma q183 (l:List Bool):(q28 l).length ≤ l.length+1:=by
  induction l with
  | nil=>simp [q28]
  | cons b l ih=>cases b <;> simp [q28] <;> omega
lemma q163 (n:ℕ):q28 n.bits=(n+1).bits:=by
  induction n using Nat.binaryRec with
  | zero=>decide
  | bit b m ih =>
    cases b with
    | false =>
      by_cases hm:m=0
      · subst hm;decide
      · have h1:(Nat.bit false m).bits=false :: m.bits :=
          Nat.bits_append_bit m false (fun h=>(hm h).elim)
        have h2:Nat.bit false m+1=Nat.bit true m:=by simp [Nat.bit]
        have h3:(Nat.bit true m).bits=true :: m.bits :=
          Nat.bits_append_bit m true (fun _=>by simp)
        rw [h1,h2,h3,q28]
    | true =>
      have h1:(Nat.bit true m).bits=true :: m.bits :=
        Nat.bits_append_bit m true (fun _=>by simp)
      have h2:Nat.bit true m+1=Nat.bit false (m+1):=by simp [Nat.bit];omega
      have h3:(Nat.bit false (m+1)).bits=false :: (m+1).bits :=
        Nat.bits_append_bit (m+1) false (fun h=>by omega)
      rw [h1,h2,h3,q28,ih]
lemma q139:CPTs q28:=by
  let δ : Bool → Bool → Bool × Option Bool:=fun c b =>
    match c,b with
    | false,b=>(false,some b)
    | true,false=>(false,some true)
    | true,true=>(true,some false)
  let fin:Bool → Option Bool:=fun c=>if c then some true else none
  refine fst_polyTime _ _ _ δ fin true fun s => ?_
  have hfalse:∀ l,fstRun δ fin false l=l:=by
    intro l;induction l with | nil=>rfl | cons b r ih=>simp [fstRun,δ,fin,ih]
  have htrue:∀ l,fstRun δ fin true l=q28 l:=by
    intro l
    induction l with
    | nil=>rfl
    | cons b r ih=>cases b <;> simp [fstRun,δ,fin,q28,hfalse,ih]
  exact (htrue s).symm
def q48 (u:List Bool):List Bool:=q28^[u.length] []
lemma q71 (u:List Bool):q48 u=u.length.bits:=by
  dsimp only [q48]
  have h:∀ k,q28^[k] []=k.bits:=by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply',ih,q163]
  exact h u.length
lemma q41:CPTs q48 :=
  q121 1 q139 q183 cpt_id (cpt_const [])
def padW (wU x:List Bool):List Bool:=takeN wU (x++blank wU)
lemma q13 {uw ux:List Bool → List Bool} (hw:CPTs uw) (hx:CPTs ux) :
    CPTs (fun s=>padW (uw s) (ux s)) :=
  q24 hw (cpt_app2 hx (cpt_comp hw cpt_blank))
def natW (wU u:List Bool):List Bool:=padW wU (q48 u)
lemma q50 {uw uu:List Bool → List Bool} (hw:CPTs uw) (hu:CPTs uu) :
    CPTs (fun s=>natW (uw s) (uu s)) :=
  q13 hw (cpt_comp hu q41)
open PEqualNP.Library Lib.Machines Lib.Universal

def loopStep (f : List Bool → List Bool) (z : List Bool) : List Bool :=
  let a := unpairB z
  let b := unpairB a.2
  let c := unpairB b.2
  pairB a.1 (pairB b.1 (pairB (true :: c.1) (c.2 ++ takeN a.1 (f (pairB b.1 c.1)))))

def boundedMap (f : List Bool → List Bool) (cap env cnt : List Bool) : List Bool :=
  let z := (loopStep f)^[cnt.length] (pairB cap (pairB env (pairB [] [])))
  (unpairB (unpairB (unpairB z).2).2).2

theorem boundedMap_cpt {f cap env cnt : List Bool → List Bool}
    (hf : CPTs f) (hc : CPTs cap) (he : CPTs env) (hn : CPTs cnt) :
    CPTs (fun s => boundedMap f (cap s) (env s) (cnt s)) := by
  have h1 := cpt_unpairB1
  have h2 := cpt_unpairB2
  have he' := cpt_comp h2 h1
  have hb := cpt_comp h2 h2
  have hi := cpt_comp hb h1
  have ha := cpt_comp hb h2
  have step : CPTs (loopStep f) :=
    cpt_pairB2 h1 (cpt_pairB2 he' (cpt_pairB2 (cpt_app2 (cpt_const [true]) hi)
      (cpt_app2 ha (q24 h1 (cpt_comp (cpt_pairB2 he' hi) hf)))))
  have go := q18 5 step
    (fun s => by simp only [loopStep, unpairB_pairB]) (fun s => by
      dsimp only [loopStep]
      generalize ha : unpairB s = a
      generalize hb : unpairB a.2 = b
      generalize hc : unpairB b.2 = c
      have h1 := q0 s
      have h2 := q0 a.2
      have h3 := q0 b.2
      rw [ha] at h1
      rw [hb] at h2
      rw [hc] at h3
      have h4 : (takeN a.1 (f (pairB b.1 c.1))).length ≤ a.1.length := by
        rw [q12, List.length_take]
        exact Nat.min_le_left _ _
      rw [q7, q7, q7, List.length_cons, List.length_append]
      omega) hn (cpt_pairB2 hc (cpt_pairB2 he (cpt_const (pairB [] []))))
  exact cpt_comp (cpt_comp (cpt_comp go h2) h2) h2

theorem boundedMap_spec (f : List Bool → List Bool) (cap env cnt : List Bool) :
    boundedMap f cap env cnt = (List.range cnt.length).flatMap
      (fun i => takeN cap (f (pairB env (un i)))) := by
  have run (k : ℕ) : (loopStep f)^[k] (pairB cap (pairB env (pairB [] []))) =
      pairB cap (pairB env (pairB (un k)
        ((List.range k).flatMap (fun i => takeN cap (f (pairB env (un i))))))) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [loopStep, unpairB_pairB, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, un_succ]
  simp only [boundedMap, run, unpairB_pairB]

abbrev Bits := List Bool
abbrev cpt₂ (f : Bits → Bits → Bits) :=
  CPTs (fun z => f (unpairB z).1 (unpairB z).2)

theorem call₂ {f : Bits → Bits → Bits} {a b : Bits → Bits}
    (hf : cpt₂ f) (ha : CPTs a) (hb : CPTs b) : CPTs (fun z => f (a z) (b z)) :=
  q39 (cpt_comp (cpt_pairB2 ha hb) hf) (fun z => by simp [unpairB_pairB])

def flag (b : Bool) : Bits := if b then [true] else []

theorem flag_cases (b : Bool) : flag b = [] ↔ b = false := by
  cases b <;> decide

def flagOr (a b : Bits) : Bits := sel a (sel b [] [true]) [true]
def flagAnd (a b : Bits) : Bits := sel a [] (sel b [] [true])
def flagNot (a : Bits) : Bits := sel a [true] []
def flagLt (a b : Bits) : Bits := flagNot (flagNot (dropN' a b))
def bitAt (a b : Bits) : Bits := q17 (dropN' a b)

theorem flagOr_cpt : cpt₂ flagOr :=
  cpt_sel cpt_unpairB1 (cpt_sel cpt_unpairB2 (cpt_const []) (cpt_const [true])) (cpt_const [true])
theorem flagAnd_cpt : cpt₂ flagAnd :=
  cpt_sel cpt_unpairB1 (cpt_const []) (cpt_sel cpt_unpairB2 (cpt_const []) (cpt_const [true]))
theorem flagLt_cpt : cpt₂ flagLt :=
  cpt_comp (cpt_comp (cpt_dropN' cpt_unpairB1 cpt_unpairB2) q138) q138
theorem bitAt_cpt : cpt₂ bitAt :=
  cpt_comp (cpt_dropN' cpt_unpairB1 cpt_unpairB2) q35

theorem flagOr_spec (a b : Bool) : flagOr (flag a) (flag b) = flag (a || b) := by
  cases a <;> cases b <;> decide
theorem flagLt_spec (a b : Bits) : flagLt a b = flag (decide (a.length < b.length)) := by
  by_cases h : a.length < b.length
  · have ne : dropN' a b ≠ [] := by simpa [q40, List.drop_eq_nil_iff] using h
    simp [flagLt, flagNot, sel, ne, flag, h]
  · have eq : dropN' a b = [] := by simpa [q40, List.drop_eq_nil_iff] using Nat.le_of_not_gt h
    simp [flagLt, flagNot, sel, eq, flag, h]

theorem bitAt_spec (a b : Bits) : bitAt a b = flag (b.getD a.length false) := by
  rw [show b.getD a.length false = (b.drop a.length).getD 0 false by simp]
  unfold bitAt
  rw [q40]
  cases b.drop a.length with
  | nil => rfl
  | cons v l => cases v <;> rfl

def flagAny (f : Bits → Bits) (env cnt : Bits) : Bits :=
  flagNot (flagNot (boundedMap f [true] env cnt))

theorem flagAny_cpt {f env cnt : Bits → Bits}
    (hf : CPTs f) (he : CPTs env) (hn : CPTs cnt) :
    CPTs (fun z => flagAny f (env z) (cnt z)) :=
  cpt_comp (cpt_comp (boundedMap_cpt hf (cpt_const [true]) he hn) q138) q138

inductive Expr
  | lit : Bits → Expr
  | arg : Expr
  | outer : Expr → Expr
  | head : Expr → Expr
  | strip : Expr → Expr
  | append : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | drop : Expr → Expr → Expr
  | get : Expr → Expr → Expr
  | lt : Expr → Expr → Expr
  | bor : Expr → Expr → Expr
  | band : Expr → Expr → Expr
  | bnot : Expr → Expr
  | select : Expr → Expr → Expr → Expr
  | map : Expr → Expr → Expr → Expr
  | any : Expr → Expr → Expr
  | nbits : Expr → Expr
  | bin : Expr → Expr → Expr

def Expr.run : Expr → Bits → Bits
  | .lit b, _ => b
  | .arg, env => (unpairB env).2
  | .outer e, env => e.run (unpairB env).1
  | .head e, env => hd (e.run env)
  | .strip e, env => dropN (e.run env)
  | .append a b, env => a.run env ++ b.run env
  | .mul a b, env => mulU (a.run env) (b.run env)
  | .drop a b, env => dropN' (a.run env) (b.run env)
  | .get a b, env => bitAt (a.run env) (b.run env)
  | .lt a b, env => flagLt (a.run env) (b.run env)
  | .bor a b, env => flagOr (a.run env) (b.run env)
  | .band a b, env => flagAnd (a.run env) (b.run env)
  | .bnot a, env => flagNot (a.run env)
  | .select a b c, env => sel (a.run env) (b.run env) (c.run env)
  | .map cap cnt body, env => boundedMap body.run (cap.run env) env (cnt.run env)
  | .any cnt body, env => flagAny body.run env (cnt.run env)
  | .nbits a, env => q48 (a.run env)
  | .bin a b, env => natW (a.run env) (b.run env)

theorem Expr.fast (e : Expr) : CPTs e.run := by
  induction e with
  | lit b => exact cpt_const b
  | arg => exact cpt_unpairB2
  | outer _ h => simpa only [Expr.run] using cpt_comp cpt_unpairB1 h
  | head _ h => simpa only [Expr.run] using cpt_comp h cpt_hd
  | strip _ h => simpa only [Expr.run] using cpt_comp h cpt_dropN
  | append _ _ ha hb => exact cpt_app2 ha hb
  | mul _ _ ha hb => exact q42 ha hb
  | drop _ _ ha hb => exact cpt_dropN' ha hb
  | get _ _ ha hb => exact call₂ bitAt_cpt ha hb
  | lt _ _ ha hb => exact call₂ flagLt_cpt ha hb
  | bor _ _ ha hb => exact call₂ flagOr_cpt ha hb
  | band _ _ ha hb => exact call₂ flagAnd_cpt ha hb
  | bnot _ ha => simpa only [Expr.run, flagNot, q133] using cpt_comp ha q138
  | select _ _ _ ha hb hc => exact cpt_sel ha hb hc
  | map _ _ _ hc hn hb => exact boundedMap_cpt hb hc cpt_id hn
  | any _ _ hn hb => exact flagAny_cpt hb cpt_id hn
  | nbits _ ha => simpa only [Expr.run] using cpt_comp ha q41
  | bin _ _ ha hb => exact q50 ha hb

def readS (input : Expr) := input.head
def readN (input : Expr) := input.strip.head
def readP (input : Expr) := input.strip.strip.head
def readPB (input : Expr) := input.strip.strip.strip
def negHeader (input : Expr) := ((readP input).mul (readN input)).drop (readPB input)
def readQ (input : Expr) := (negHeader input).head
def readQB (input : Expr) := (negHeader input).strip
def afterRows (input : Expr) :=
  ((readQ input).mul ((readN input).append (readN input))).drop (readQB input)

def negA (input index : Expr) :=
  (index.mul ((readN input).append (readN input))).drop (readQB input)
def negB (input index : Expr) := (readN input).drop (negA input index)
def posBank (input row : Expr) := (row.mul (readN input)).drop (readPB input)
def inside (input row i j : Expr) := (i.get (posBank input row)).band (j.get (posBank input row))
def rawHeader (n : ℕ) := un n ++ [false]

theorem hd_header (n : ℕ) (tail : Bits) : hd (rawHeader n ++ tail) = un n := by
  simp [hd, rawHeader, un]

theorem strip_header (n : ℕ) (tail : Bits) : dropN (rawHeader n ++ tail) = tail := by
  simp [dropN, rawHeader, un]

end PEqualNP.Outside.L_meta_32582.Writer

namespace PEqualNP.Outside.L_meta_32582.Writer
namespace Walk
open Lib.Universal

def widthN : Expr := .outer (.outer .arg)
def matrix : Expr := .outer .arg
def bits : Expr := .arg
def tape : Expr := widthN.drop bits
def slotWidth : Expr := .nbits widthN
def xorE (x y : Expr) : Expr := (x.band y.bnot).bor (x.bnot.band y)

def chosen (w t i : Expr) : Expr :=
  let address := Expr.bin w i
  let mismatch := xorE (Expr.arg.get address.outer) ((Expr.arg.append (.lit [true])).get t.outer)
  ((Expr.lit []).get t).band ((w.any mismatch).bnot)

def clash (m adj act i : Expr) : Expr :=
  m.any ((Expr.arg.get act.outer).band (((i.outer.mul m.outer).append Expr.arg).get adj.outer))

def outputBit (m adj act t w i : Expr) : Expr :=
  let bit := i.get act
  let flip := (chosen w t i).band (bit.bor (clash m adj act i).bnot)
  (xorE bit flip).select (.lit [false]) (.lit [true])

def next : Expr :=
  .map (.lit [true]) widthN
    (outputBit widthN.outer matrix.outer bits.outer tape.outer slotWidth.outer .arg)
def rest : Expr := (slotWidth.append (.lit [true])).drop tape
def step (env : Bits) : Bits :=
  pairB (unpairB env).1 (next.run env ++ rest.run env)

theorem step_cpt : CPTs step :=
  cpt_pairB2 cpt_unpairB1 (cpt_app2 next.fast rest.fast)

theorem flatLength {α : Type} (xs : List α) (f : α → Bits)
    (hf : ∀ i, (f i).length ≤ 1) : (xs.flatMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hf a
    omega

theorem nextLength (e : Bits) : (next.run e).length ≤ (widthN.run e).length := by
  unfold next
  rw [Expr.run,boundedMap_spec]
  apply (flatLength _ _ ?_).trans_eq List.length_range
  intro i
  simp only [q12,List.length_take,Expr.run,List.length_cons,List.length_nil]
  omega

theorem step_growth (z : Bits) :
    (step z).length ≤ z.length + 1 * (unpairB z).1.length + 1 := by
  have hm := nextLength z
  have h0 := q0 z
  have h1 := q0 (unpairB z).1
  have h2 := q0 (unpairB (unpairB z).1).1
  change (next.run z).length ≤ (unpairB (unpairB (unpairB z).1).1).2.length at hm
  have hr : (rest.run z).length ≤ (unpairB z).2.length := by
    unfold rest tape bits
    simp only [Expr.run,q40,List.length_drop]
    omega
  rw [step,q7,List.length_append]
  omega

/-- For arbitrary words initialize from a polynomial map and run a polynomial
unary number of steps, retaining a genuine finite-alphabet TM2. -/
theorem physicalLoop {fuel initial : Bits → Bits} (cf : CPTs fuel) (ci : CPTs initial) :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x)
      (fun x => step^[(fuel x).length] (initial x)), ∀ j, Finite (M.tm.Γ j) := by
  apply cpt_to_fast
  exact q18 1 step_cpt (fun z => by simp [step,unpairB_pairB]) step_growth cf ci

end Walk
end PEqualNP.Outside.L_meta_32582.Writer

namespace PEqualNP.Outside.L_meta_32582.Writer
open Lib.Universal
def truth (e : Expr) (env : Bits) : Prop := e.run env ≠ []
instance (a : Expr) (e : Bits) : Decidable (truth a e) :=
  inferInstanceAs (Decidable (a.run e ≠ []))

theorem truth_any (k f : Expr) (env : Bits) :
    truth (k.any f) env ↔ ∃ i < (k.run env).length, truth f (pairB env (un i)) := by
  simp only [truth, Expr.run, flagAny, boundedMap_spec, flagNot, sel, ne_eq]
  set xs := (List.range (k.run env).length).flatMap _
  have empty : xs = [] ↔ ∀ i < (k.run env).length, f.run (pairB env (un i)) = [] := by
    dsimp only [xs]
    rw [List.flatMap_eq_nil_iff]
    simp only [List.mem_range, q12]
    apply forall_congr' fun i => forall_congr' fun _ => ?_
    cases f.run (pairB env (un i)) <;> simp
  constructor
  · intro h
    by_contra none
    have xnil : xs = [] := empty.mpr (fun i hi => by
      by_contra ne
      exact none ⟨i,hi,ne⟩)
    simp [xnil] at h
  · rintro ⟨i,hi,h⟩
    have hx : xs ≠ [] := fun eq => h (empty.mp eq i hi)
    simp [hx]

theorem truth_or (a b : Expr) (env : Bits) :
    truth (a.bor b) env ↔ truth a env ∨ truth b env := by
  unfold truth
  simp only [Expr.run, flagOr, sel]
  split_ifs <;> simp_all

theorem truth_and (a b : Expr) (env : Bits) :
    truth (a.band b) env ↔ truth a env ∧ truth b env := by
  unfold truth
  simp only [Expr.run, flagAnd, sel]
  split_ifs <;> simp_all

theorem truth_not (a : Expr) (env : Bits) :
    truth a.bnot env ↔ ¬ truth a env := by
  unfold truth
  simp only [Expr.run, flagNot, sel]
  split_ifs <;> simp_all

theorem truth_lt (a b : Expr) (env : Bits) :
    truth (a.lt b) env ↔ (a.run env).length < (b.run env).length := by
  simp only [truth, Expr.run, flagLt_spec, ne_eq, flag_cases, decide_eq_false_iff_not, not_not]

theorem truth_get (a b : Expr) (env : Bits) :
    truth (a.get b) env ↔ (b.run env).getD (a.run env).length false = true := by
  simp only [truth, Expr.run, bitAt_spec, ne_eq, flag_cases, Bool.not_eq_false]

theorem run_select (a b c : Expr) (env : Bits) :
    (a.select b c).run env = if truth a env then c.run env else b.run env := by
  by_cases h : a.run env = [] <;> simp [Expr.run, sel, truth, h]

theorem outer_run (e : Expr) (env extra : Bits) : e.outer.run (pairB env extra) = e.run env := by
  simp only [Expr.run, unpairB_pairB]
theorem arg_run (env extra : Bits) : Expr.arg.run (pairB env extra) = extra := by
  simp only [Expr.run, unpairB_pairB]


end PEqualNP.Outside.L_meta_32582.Writer
namespace PEqualNP.Outside.L_meta_32582.Writer.Walk
open Lib.Universal

theorem xor_iff (a b : Expr) (env : Bits) :
    truth (xorE a b) env ↔ (truth a env ∧ ¬truth b env) ∨ (¬truth a env ∧ truth b env) := by
  simp only [xorE,truth_or,truth_and,truth_not]

def addressOK (address tape : Bits) (width : Nat) : Prop :=
  tape.getD 0 false=true ∧ ∀ j<width, address.getD j false=tape.getD (j+1) false

theorem choose_iff (w t i : Expr) (e : Bits) : truth (chosen w t i) e ↔
    addressOK (natW (w.run e) (i.run e)) (t.run e) (w.run e).length := by
  simp only [chosen,truth_and,truth_not,truth_any,xor_iff,truth_get,Expr.run,
    unpairB_pairB,un_length,List.length_append,List.length_nil,List.length_cons]
  unfold addressOK
  apply and_congr_right
  intro _
  constructor
  · intro h k hk
    by_contra ne
    apply h
    refine ⟨k,hk,?_⟩
    cases x : (natW (w.run e) (i.run e)).getD k false <;>
      cases y : (t.run e).getD (k+1) false <;> simp_all
  · rintro h ⟨k,hk,hd⟩
    rw [h k hk] at hd
    tauto

def blocked (m i : Nat) (adj act : Bits) : Prop :=
  ∃ j<m, act.getD j false=true ∧ adj.getD (i*m+j) false=true

theorem clash_iff (m adj act i : Expr) (e : Bits) : truth (clash m adj act i) e ↔
    blocked (m.run e).length (i.run e).length (adj.run e) (act.run e) := by
  simp only [clash,truth_any,truth_and,truth_get,Expr.run,unpairB_pairB,un_length,
    mulU,List.length_append,blocked]

noncomputable def stepBit (m : Nat) (adj act tape width index : Bits) : Bool := by
  classical
  let on := act.getD index.length false
  let flip := addressOK (natW width index) tape width.length ∧
    (on=true ∨ ¬ blocked m index.length adj act)
  exact decide ((on=true ∧ ¬flip) ∨ (on≠true ∧ flip))

theorem outputBit_spec (m adj act t w i : Expr) (e : Bits) :
    (outputBit m adj act t w i).run e =
    [stepBit (m.run e).length (adj.run e) (act.run e) (t.run e) (w.run e) (i.run e)] := by
  classical
  simp only [outputBit,run_select,xor_iff,truth_and,truth_or,truth_not,truth_get,choose_iff,
    clash_iff,Expr.run,stepBit]
  split <;> simp_all

theorem next_spec (e : Bits) :
    next.run e = (List.range (widthN.run e).length).map (fun j =>
      stepBit (widthN.run e).length (matrix.run e) (bits.run e) (tape.run e) (slotWidth.run e) (un j)) := by
  unfold next
  rw [Expr.run,boundedMap_spec]
  simp only [outputBit_spec,outer_run,arg_run,Expr.run,q12,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero]
  induction List.range (widthN.run e).length with
  | nil => rfl
  | cons a l ih =>
    simp only [unpairB_pairB] at ih
    simp only [List.flatMap_cons,List.map_cons,List.singleton_append,unpairB_pairB,ih]

theorem encodedStep (m : Nat) (adj act t : Bits) (sized : act.length=m) :
    let st := pairB (pairB [] (un m)) adj
    let z := pairB st (act++t)
    step z = pairB st (((List.range m).map (fun j =>
      stepBit m adj (act++t) t (q48 (un m)) (un j))) ++ t.drop ((q48 (un m)).length+1)) := by
  dsimp only
  rw [step,next_spec]
  simp only [widthN,matrix,bits,tape,slotWidth,rest,Expr.run,unpairB_pairB,q40,un_length,
    List.length_append,List.length_cons,List.length_nil]
  simp [← sized]

end PEqualNP.Outside.L_meta_32582.Writer.Walk
namespace PEqualNP.Outside.L_meta_32582.Writer.Walk
open Lib.Universal

theorem readTake (s : Bits) (k j : Nat) (h : j<k) :
    (s.take k).getD j false=s.getD j false := by
  induction k generalizing s j with
  | zero => omega
  | succ k ih =>
    cases s with
    | nil => simp
    | cons b s => cases j with
      | zero => rfl
      | succ j => exact ih s j (by omega)

theorem readBlank (s : Bits) (j : Nat) : (blank s).getD j false=false := by
  induction s generalizing j with
  | nil => simp [blank]
  | cons b s ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem readAppendBlank (s w : Bits) (j : Nat) :
    (s++blank w).getD j false=s.getD j false := by
  induction s generalizing j with
  | nil => exact readBlank w j
  | cons b s ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem index_bit (w : Bits) (i j : Nat) (hj : j<w.length) :
    (natW w (un i)).getD j false=i.testBit j := by
  rw [natW,padW,q12,readTake _ _ _ hj,readAppendBlank,q71,un_length,←q78]

def physicalWidth (m : Nat) := (q48 (un m)).length

theorem width_bounds (m : Nat) (hm : 0<m) : m<2^physicalWidth m ∧
    2^physicalWidth m≤2*(m+1) ∧ physicalWidth m ≤ m+1 := by
  rw [physicalWidth,q71,un_length,q175 _ hm,Nat.log2_eq_log_two]
  have lo := Nat.lt_pow_succ_log_self Nat.one_lt_two m
  have hi := Nat.pow_log_le_self 2 hm.ne'
  have log := Nat.log_le_self 2 m
  exact ⟨lo,by rw [pow_succ']; omega,by omega⟩

def binaryTag (m : Nat) : Fin m ↪ (Fin (physicalWidth m)→Bool) where
  toFun e j := e.val.testBit j.val
  inj' := by
    intro i j eq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : k<physicalWidth m
    · exact congrFun eq ⟨k,h⟩
    · have b := (width_bounds m (Nat.zero_lt_of_lt i.isLt)).1
      have le : 2^physicalWidth m ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_trans i.isLt b) le),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_trans j.isLt b) le)]

theorem validAddress (m : Nat) (i : Fin m) (lazy : Bool)
    (bits : Fin (physicalWidth m)→Bool) (tail : Bits) :
    addressOK (natW (q48 (un m)) (un i.val)) (lazy::(List.ofFn bits++tail)) (physicalWidth m) ↔
    lazy=true ∧ binaryTag m i=bits := by
  unfold addressOK
  constructor
  · rintro ⟨h,rest⟩
    refine ⟨h,?_⟩
    funext j
    have h' := rest j.val j.isLt
    rw [index_bit _ _ _ j.isLt] at h'
    change _=(List.ofFn bits++tail).getD j.val false at h'
    rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left
      (by simpa using j.isLt),List.getElem_ofFn] at h'
    exact h'
  · rintro ⟨h,rfl⟩
    refine ⟨h,?_⟩
    intro j hj
    rw [index_bit _ _ _ hj]
    change _=(List.ofFn (binaryTag m i)++tail).getD j false
    rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left (by simpa using hj),
      List.getElem_ofFn]
    rfl
end PEqualNP.Outside.L_meta_32582.Writer.Walk
namespace PEqualNP.Outside.Sweep32577
open Finset
variable {E : Type*} [DecidableEq E]

def frontier (N : E → Finset E) (U T : Finset E) : Finset E :=
  (U \ T) ∩ T.biUnion N

theorem mem_front {N : E → Finset E} {U T : Finset E} {x : E} :
    x∈frontier N U T ↔ x∈U ∧ x∉T ∧ ∃ y∈T,x∈N y := by
  simp [frontier,and_assoc]

theorem front_insert (N : E → Finset E) (U T : Finset E) (x : E) :
    frontier N U (insert x T) ⊆ (frontier N U T).erase x ∪ ((N x∩U) \ T) := by
  intro j hj
  obtain ⟨ju,jout,y,yt,jy⟩ := mem_front.mp hj
  have ne : j≠x := fun eq => jout (eq ▸ Finset.mem_insert_self _ _)
  have jt : j∉T := fun t => jout (Finset.mem_insert_of_mem t)
  rcases Finset.mem_insert.mp yt with eq|old
  · subst y
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨jy,ju⟩,jt⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨ne,mem_front.mpr ⟨ju,jt,y,old,jy⟩⟩))

noncomputable def pick (N : E→Finset E) (U T : Finset E) : Option E :=
  if h : (frontier N U T).Nonempty then some h.choose else
  if h : (U \ T).Nonempty then some h.choose else none

noncomputable def sweepSet (N : E→Finset E) (U : Finset E) : Nat → Finset E
  | 0 => ∅
  | k+1 => match pick N U (sweepSet N U k) with
    | none => sweepSet N U k
    | some x => insert x (sweepSet N U k)

theorem picked {N : E→Finset E} {U T : Finset E} {x : E} (h : pick N U T=some x) :
    x∈U \ T ∧ (x∈frontier N U T ∨ frontier N U T=∅) := by
  classical
  by_cases a : (frontier N U T).Nonempty
  · have eq : a.choose=x := Option.some.inj (by simpa [pick,a] using h)
    subst x
    have m := a.choose_spec
    exact ⟨(Finset.mem_inter.mp m).1,Or.inl m⟩
  · by_cases b : (U \ T).Nonempty
    · have eq : b.choose=x := Option.some.inj (by simpa [pick,a,b] using h)
      subst x
      exact ⟨b.choose_spec,Or.inr (Finset.not_nonempty_iff_eq_empty.mp a)⟩
    · simp [pick,a,b] at h

theorem stopped {N : E→Finset E} {U T : Finset E} (h : pick N U T=none) : U⊆T := by
  intro j ju
  by_contra jt
  have b : (U \ T).Nonempty := ⟨j,Finset.mem_sdiff.mpr ⟨ju,jt⟩⟩
  by_cases a : (frontier N U T).Nonempty <;> simp [pick,a,b] at h

theorem prefix_count (N : E→Finset E) (U : Finset E) (k : Nat) :
    sweepSet N U k ⊆ U ∧ (sweepSet N U k).card=min k U.card := by
  induction k with
  | zero => simp [sweepSet]
  | succ k ih =>
    cases h : pick N U (sweepSet N U k) with
    | none =>
      have eq := Finset.Subset.antisymm ih.1 (stopped h)
      rw [sweepSet,h,eq]
      change U⊆U ∧ U.card=min (k+1) U.card
      have len := ih.2
      rw [eq] at len
      exact ⟨Finset.Subset.rfl,by omega⟩
    | some x =>
      obtain ⟨xu,xt⟩ := Finset.mem_sdiff.mp (picked h).1
      have more := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨ih.1,fun eq => xt (by rw [eq]; exact xu)⟩)
      rw [sweepSet,h]
      change insert x (sweepSet N U k)⊆U ∧ (insert x (sweepSet N U k)).card=min (k+1) U.card
      rw [Finset.card_insert_of_notMem xt]
      exact ⟨Finset.insert_subset_iff.mpr ⟨xu,ih.1⟩,by have := ih.2; omega⟩

theorem finish (N : E→Finset E) (U : Finset E) : sweepSet N U U.card=U := by
  have p := prefix_count N U U.card
  exact Finset.eq_of_subset_of_card_le p.1 (by rw [p.2, Nat.min_self])

theorem prefix_front (N : E→Finset E) (U : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (degree : ∀ j∈U,(N j∩U).card≤2) (k : Nat) :
    (frontier N U (sweepSet N U k)).card≤2 := by
  classical
  induction k with
  | zero => simp [sweepSet,frontier]
  | succ k ih =>
    let T := sweepSet N U k
    change (frontier N U T).card≤2 at ih
    cases h : pick N U T with
    | none =>
      change (frontier N U (match pick N U T with | none => T | some y => insert y T)).card≤2
      rw [h]
      exact ih
    | some x =>
      change (frontier N U (match pick N U T with | none => T | some y => insert y T)).card≤2
      rw [h]
      change (frontier N U (insert x T)).card≤2
      have f := picked h
      have xu := (Finset.mem_sdiff.mp f.1).1
      have cap := (Finset.card_le_card (front_insert N U T x)).trans (Finset.card_union_le _ _)
      rcases f.2 with active|empty
      · obtain ⟨_,_,y,yt,hxy⟩ := mem_front.mp active
        have yu := (prefix_count N U k).1 yt
        have yn : y∈N x∩U := Finset.mem_inter.mpr ⟨sym x y hxy,yu⟩
        have sub : (N x∩U)\T ⊆ (N x∩U).erase y := by
          intro v hv
          obtain ⟨vm,vt⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_erase.mpr ⟨fun eq => vt (eq ▸ yt),vm⟩
        have sz := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem yn] at sz
        rw [Finset.card_erase_of_mem active] at cap
        have deg := degree x xu
        omega
      · rw [empty] at cap
        have sz := Finset.card_le_card (Finset.sdiff_subset : (N x∩U)\T⊆N x∩U)
        have deg := degree x xu
        simpa using (show (frontier N U (insert x T)).card≤2 by simp at cap; omega)

def legal (N : E→Finset E) (A : Finset E) : Prop := ∀ i∈A,∀j∈A,j∉N i
def xorSet (I F : Finset E) : Finset E := (I\F)∪(F\I)
theorem mem_xor {I F : Finset E} {e : E} :
    e∈xorSet I F ↔ (e∈I ∧ e∉F) ∨ (e∈F ∧ e∉I) := by simp [xorSet]
def base (N : E→Finset E) (I F T : Finset E) : Finset E :=
  (F∩T) ∪ (I \ (T∪frontier N (xorSet I F) T))
def frame (N : E→Finset E) (U T : Finset E) (x : E) : Finset E :=
  insert x (frontier N U (insert x T))

theorem old_inside {N : E→Finset E} {U T : Finset E} {x : E} :
    frontier N U T ⊆ frame N U T x := by
  intro j hj
  by_cases eq : j=x
  · exact Finset.mem_insert.mpr (Or.inl eq)
  · obtain ⟨ju,jt,y,yt,jy⟩ := mem_front.mp hj
    exact Finset.mem_insert.mpr (Or.inr (mem_front.mpr ⟨ju,by simpa [eq] using jt,
      y,Finset.mem_insert_of_mem yt,jy⟩))

theorem legal_sub {N : E→Finset E} {A B : Finset E} (h : legal N A) (s : B⊆A) : legal N B :=
  fun i hi j hj => h i (s hi) j (s hj)

theorem legal_base (N : E→Finset E) (I F T : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F) : legal N (base N I F T) := by
  have cross (i j : E) (ift : i∈F∩T) (jr : j∈I\(T∪frontier N (xorSet I F) T)) :
      j∉N i := by
    intro ji
    obtain ⟨jf,jout⟩ := Finset.mem_sdiff.mp jr
    obtain ⟨ifin,it⟩ := Finset.mem_inter.mp ift
    have jnf : j∉F := fun m => hf i ifin j m ji
    have jt : j∉T := fun t => jout (Finset.mem_union.mpr (Or.inl t))
    exact jout (Finset.mem_union.mpr (Or.inr (mem_front.mpr
      ⟨mem_xor.mpr (Or.inl ⟨jf,jnf⟩),jt,i,it,ji⟩)))
  intro i ib j jb
  rcases Finset.mem_union.mp ib with a|a <;> rcases Finset.mem_union.mp jb with b|b
  · exact hf i (Finset.mem_inter.mp a).1 j (Finset.mem_inter.mp b).1
  · exact cross i j a b
  · exact fun ji => cross j i b a (sym j i ji)
  · exact hi i (Finset.mem_sdiff.mp a).1 j (Finset.mem_sdiff.mp b).1

theorem base_empty (N : E→Finset E) (I F : Finset E) : base N I F ∅=I := by
  simp [base,frontier]

theorem base_done (N : E→Finset E) (I F : Finset E) : base N I F (xorSet I F)=F := by
  ext e
  simp [base,frontier,xorSet]
  tauto

def middle (I F T B M : Finset E) : Prop :=
  (∀j∈T,j∈M ↔ j∈F) ∧ (∀j,j∉T → j∉B → (j∈M ↔ j∈I))

theorem segment (N : E→Finset E) (I F T : Finset E) (x : E) :
    let U := xorSet I F
    let B := frame N U T x
    let A := base N I F T
    let Z := base N I F (insert x T)
    middle I F T B A ∧ middle I F T B Z ∧ xorSet A Z ⊆ B := by
  dsimp only
  let U := xorSet I F
  let B := frame N U T x
  have old (j : E) (jb : j∉B) : j∉frontier N U T := fun jf => jb (old_inside jf)
  have nx (j : E) (jb : j∉B) : j≠x ∧ j∉frontier N U (insert x T) :=
    ⟨fun eq => jb (Finset.mem_insert.mpr (Or.inl eq)),
      fun m => jb (Finset.mem_insert.mpr (Or.inr m))⟩
  have first : middle I F T B (base N I F T) := by
    constructor
    · intro j jt
      simp [base,jt]
    · intro j jt jb
      simpa [base,jt,U] using (show (j∈I ∧ j∉frontier N U T) ↔ j∈I by simp [old j jb])
  have last : middle I F T B (base N I F (insert x T)) := by
    constructor
    · intro j jt
      simp [base,jt]
    · intro j jt jb
      obtain ⟨ne,out⟩ := nx j jb
      simp [base,ne,jt,out,U] at *
  refine ⟨first,last,?_⟩
  intro j hj
  by_contra jb
  have eq : j∈base N I F T ↔ j∈base N I F (insert x T) := by
    by_cases jt : j∈T
    · exact (first.1 j jt).trans (last.1 j jt).symm
    · exact (first.2 j jt jb).trans (last.2 j jt jb).symm
  rcases mem_xor.mp hj with h|h <;> tauto

def single (A Z : Finset E) : Prop := ∃e,(e∉A ∧ Z=insert e A) ∨ (e∉Z ∧ A=insert e Z)

inductive Walk (P : Finset E→Prop) :
    Finset E → Finset E → List (Finset E × Finset E) → Prop
  | nil {A} (h : P A) : Walk P A A []
  | cons {A X Z L} (h : P A) (s : single A X) (t : Walk P X Z L) :
      Walk P A Z ((A,X)::L)

theorem join {P : Finset E→Prop} {A X Z : Finset E} {L R}
    (l : Walk P A X L) (r : Walk P X Z R) : Walk P A Z (L++R) := by
  induction l with
  | nil h => exact r
  | cons h s t ih => exact .cons h s (ih r)

theorem endpoints {P : Finset E→Prop} {A Z : Finset E} {L} (h : Walk P A Z L) :
    P A ∧ P Z := by
  induction h with
  | nil h => exact ⟨h,h⟩
  | cons h s t ih => exact ⟨h,ih.2⟩

theorem states {P : Finset E→Prop} {A Z : Finset E} {L} (h : Walk P A Z L) :
    ∀ q∈L,P q.1 ∧ single q.1 q.2 ∧ P q.2 := by
  induction h with
  | nil _ => simp
  | cons h s t ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl|u
    · exact ⟨h,s,(endpoints t).1⟩
    · exact ih q u

theorem arm (P : Finset E→Prop) (K J : Finset E)
    (all : ∀ M, K⊆M → M⊆J → P M) (kj : K⊆J) :
    ∀ R : Finset E, R⊆J → (∀e∈R,e∉K) →
      ∃ L L', Walk P K (K∪R) L ∧ Walk P (K∪R) K L' ∧ L.length=R.card ∧ L'.length=R.card := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.union_empty,Finset.card_empty]
    exact ⟨[],[],.nil (all _ Finset.Subset.rfl kj),.nil (all _ Finset.Subset.rfl kj),rfl,rfl⟩
  | @insert e R er ih =>
    intro rj rk
    have rr : R⊆insert e R := Finset.subset_insert _ _
    obtain ⟨L,Q,walk,back,len,qlen⟩ := ih (rr.trans rj) (fun i hi => rk i (rr hi))
    have ek := rk e (Finset.mem_insert_self _ _)
    have fresh : e∉K∪R := by simp [ek,er]
    have eq : K ∪ insert e R = insert e (K∪R) := by ext i; simp <;> tauto
    have cur := (endpoints walk).2
    have nxt := all (K∪insert e R) Finset.subset_union_left (Finset.union_subset kj rj)
    have add : single (K∪R) (K∪insert e R) := ⟨e, Or.inl ⟨fresh,eq⟩⟩
    have rem : single (K∪insert e R) (K∪R) := ⟨e, Or.inr ⟨fresh,eq⟩⟩
    exact ⟨L++[(K∪R,K∪insert e R)],(K∪insert e R,K∪R)::Q,
      join walk (.cons cur add (.nil nxt)),.cons nxt rem back,
      by simp [len,er],by simp [qlen,er]⟩

theorem local_walk {N : E→Finset E} {I F T B A Z : Finset E}
    (a : legal N A) (z : legal N Z)
    (ma : middle I F T B A) (mz : middle I F T B Z) :
    ∃ L, Walk (fun M => legal N M ∧ middle I F T B M) A Z L ∧
      L.length=(xorSet A Z).card := by
  let K := A∩Z
  let P := fun M => legal N M ∧ middle I F T B M
  have mid (M : Finset E) (km : K⊆M) (mu : M⊆A∪Z) : middle I F T B M := by
    have agree (j : E) (p : Prop) (h : j∈A ↔ p) (h' : j∈Z ↔ p) : j∈M ↔ p := by
      constructor
      · intro jm
        exact (Finset.mem_union.mp (mu jm)).elim h.mp h'.mp
      · intro hp
        exact km (Finset.mem_inter.mpr ⟨h.mpr hp,h'.mpr hp⟩)
    exact ⟨fun j jt => agree j _ (ma.1 j jt) (mz.1 j jt),
      fun j jt jb => agree j _ (ma.2 j jt jb) (mz.2 j jt jb)⟩
  have low (J : Finset E) (jleg : legal N J) (ju : J⊆A∪Z) :
      ∀ M,K⊆M → M⊆J → P M := by
    intro M km mj
    exact ⟨fun i hi j hj => jleg i (mj hi) j (mj hj),mid M km (mj.trans ju)⟩
  have ka : K⊆A := Finset.inter_subset_left
  have kz : K⊆Z := Finset.inter_subset_right
  obtain ⟨_,L,_,l,_,ll⟩ := arm P K A (low A a Finset.subset_union_left) ka
    (A\Z) Finset.sdiff_subset (fun e he k => (Finset.mem_sdiff.mp he).2 (kz k))
  obtain ⟨R,_,r,_,rr,_⟩ := arm P K Z (low Z z Finset.subset_union_right) kz
    (Z\A) Finset.sdiff_subset (fun e he k => (Finset.mem_sdiff.mp he).2 (ka k))
  have lhs : K∪(A\Z)=A := by ext e; simp [K] <;> tauto
  have rhs : K∪(Z\A)=Z := by ext e; simp [K] <;> tauto
  rw [lhs] at l
  rw [rhs] at r
  refine ⟨L++R,join l r,?_⟩
  have dis : Disjoint (A\Z) (Z\A) := by
    apply Finset.disjoint_left.mpr
    intro i p q
    exact (Finset.mem_sdiff.mp p).2 (Finset.mem_sdiff.mp q).1
  simp [ll,rr,xorSet,Finset.card_union_of_disjoint dis]
theorem weaken {P Q : Finset E→Prop} {A Z : Finset E} {L}
    (pq : ∀M,P M → Q M) (h : Walk P A Z L) : Walk Q A Z L := by
  induction h with
  | nil p => exact .nil (pq _ p)
  | cons p s t ih => exact .cons (pq _ p) s ih

noncomputable def boundary (N : E→Finset E) (U : Finset E) (n : Nat) : Finset E :=
  let T := sweepSet N U n
  match pick N U T with
  | some x => frame N U T x
  | none => ∅

theorem global_trace (N : E→Finset E) (I F : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F)
    (deg : ∀ j∈xorSet I F,(N j∩xorSet I F).card≤2) :
    let U := xorSet I F
    ∃ L, Walk (legal N) I F L ∧ L.length≤3*U.card ∧
      ∀q∈L,∃k<U.card,
        let T := sweepSet N U k
        let B := boundary N U k
        frontier N U T⊆B ∧ B.card≤3 ∧ middle I F T B q.1 := by
  let U := xorSet I F
  let good (q : Finset E × Finset E) (k : Nat) :=
    let T := sweepSet N U k
    let B := boundary N U k
    frontier N U T⊆B ∧ B.card≤3 ∧ middle I F T B q.1
  have build (n : Nat) : ∃ L, Walk (legal N) I (base N I F (sweepSet N U n)) L ∧
      L.length≤3*n ∧ ∀q∈L,∃k<n,good q k := by
    induction n with
    | zero =>
      rw [sweepSet,base_empty]
      exact ⟨[],.nil hi,by simp,by simp⟩
    | succ n ih =>
      let T := sweepSet N U n
      obtain ⟨L,hL,len,occ⟩ := ih
      cases h : pick N U T with
      | none =>
        have step : sweepSet N U (n+1)=T := by change (match pick N U T with | none => T | some x => insert x T)=T; rw [h]
        rw [step]
        exact ⟨L,hL,by omega,fun q hq => by
          obtain ⟨k,kn,m⟩ := occ q hq
          exact ⟨k,by omega,m⟩⟩
      | some x =>
        have step : sweepSet N U (n+1)=insert x T := by
          change (match pick N U T with | none => T | some x => insert x T)=insert x T
          rw [h]
        let B := frame N U T x
        have bEq : boundary N U n=B := by change (match pick N U T with | some x => frame N U T x | none => ∅)=B; rw [h]
        have seg := segment N I F T x
        obtain ⟨R,walk,count⟩ := local_walk (legal_base N I F T sym hi hf)
          (legal_base N I F (insert x T) sym hi hf) seg.1 seg.2.1
        have lim := prefix_front N U sym deg (n+1)
        rw [step] at lim
        have small : B.card≤3 := by
          have ins := Finset.card_insert_le x (frontier N U (insert x T))
          change (insert x (frontier N U (insert x T))).card≤3
          omega
        have rc : R.length≤3 := calc
          R.length = _ := count
          _ ≤ B.card := Finset.card_le_card seg.2.2
          _ ≤ 3 := small
        rw [step]
        refine ⟨L++R,join hL (weaken (fun _ m => m.1) walk),by simp only [List.length_append]; omega,?_⟩
        intro q hq
        rcases List.mem_append.mp hq with u|u
        · obtain ⟨k,kn,m⟩ := occ q u
          exact ⟨k,by omega,m⟩
        · refine ⟨n,by omega,?_⟩
          change frontier N U T ⊆ boundary N U n ∧ (boundary N U n).card≤3 ∧ middle I F T (boundary N U n) q.1
          rw [bEq]
          exact ⟨old_inside,small,(states walk q u).1.2⟩
  obtain ⟨L,p,s,t⟩ := build U.card
  rw [finish] at p
  change Walk (legal N) I (base N I F (xorSet I F)) L at p
  rw [base_done] at p
  exact ⟨L,p,s,t⟩


section Physical
variable {V : Type*} [Fintype E] [DecidableEq V]
def atPort (d : E→V×V) (u : V) (x : E) : Prop := (d x).1=u ∨ (d x).2=u
instance (d : E→V×V) (u : V) : DecidablePred (atPort d u) := fun x => by
  unfold atPort
  infer_instance
def adjacent (d : E→V×V) (x : E) : Finset E :=
  Finset.univ.filter fun y => y≠x ∧ (atPort d (d x).1 y ∨ atPort d (d x).2 y)
theorem at_adj {d : E→V×V} {x y : E} :
    y∈adjacent d x ↔ y≠x ∧ (atPort d (d x).1 y ∨ atPort d (d x).2 y) := by
  simp [adjacent]
theorem adj_sym (d : E→V×V) (i j : E) (h : i∈adjacent d j) : j∈adjacent d i := by
  obtain ⟨ne,s⟩ := at_adj.mp h
  apply at_adj.mpr
  refine ⟨ne.symm,?_⟩
  unfold atPort at *
  rcases s with (a|a)|(a|a) <;> simp [a]
theorem port_one (d : E→V×V) (A : Finset E) (h : legal (adjacent d) A) (v : V) :
    (A.filter (atPort d v)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨ia,ip⟩ := Finset.mem_filter.mp hi
  obtain ⟨ja,jp⟩ := Finset.mem_filter.mp hj
  by_contra ne
  apply h i ia j ja
  apply at_adj.mpr
  refine ⟨Ne.symm ne,?_⟩
  rcases ip with a|a <;> rw [a] <;> tauto
theorem degree (d : E→V×V) (I F : Finset E) (hi : legal (adjacent d) I)
    (hf : legal (adjacent d) F) : ∀j∈xorSet I F,(adjacent d j∩xorSet I F).card≤2 := by
  intro j hj
  have one (A C : Finset E) (ha : legal (adjacent d) A) (hc : legal (adjacent d) C)
      (ja : j∈A) (inc : xorSet I F⊆A∪C) : (adjacent d j∩xorSet I F).card≤2 := by
    let a := C.filter (atPort d (d j).1)
    let b := C.filter (atPort d (d j).2)
    have sub : adjacent d j∩xorSet I F ⊆ a∪b := by
      intro i h
      obtain ⟨ij,ix⟩ := Finset.mem_inter.mp h
      have ic : i∈C := (Finset.mem_union.mp (inc ix)).resolve_left (fun ia => ha j ja i ia ij)
      rcases (at_adj.mp ij).2 with p|p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ic,p⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ic,p⟩)
    have q := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have c0 : a.card≤1 := port_one d C hc _
    have c1 : b.card≤1 := port_one d C hc _
    omega
  rcases mem_xor.mp hj with h|h
  · apply one I F hi hf h.1
    intro i p
    rcases mem_xor.mp p with q|q
    · exact Finset.mem_union_left _ q.1
    · exact Finset.mem_union_right _ q.1
  · apply one F I hf hi h.1
    intro i p
    rcases mem_xor.mp p with q|q
    · exact Finset.mem_union_right _ q.1
    · exact Finset.mem_union_left _ q.1

end Physical
theorem flip (I F M : Finset E) {j : E} (same : j∈M ↔ j∈I) :
    j∈xorSet (xorSet I F) M ↔ j∈F := by
  simp only [mem_xor]
  tauto

theorem flip' (I F M : Finset E) {j : E} (same : j∈M ↔ j∈F) :
    j∈xorSet (xorSet I F) M ↔ j∈I := by
  simp only [mem_xor]
  tauto

theorem cleaned {N : E→Finset E} {I F T B M : Finset E}
    (sym : ∀ i j,i∈N j → j∈N i) (hi : legal N I) (hf : legal N F)
    (fr : frontier N (xorSet I F) T ⊆ B) (mid : middle I F T B M) :
    legal N ((xorSet (xorSet I F) M)\B) := by
  let H := xorSet (xorSet I F) M
  have typ (j : E) (hj : j∈H\B) :
      (j∈T → j∈I) ∧ (j∉T → j∈F) := by
    obtain ⟨hm,jb⟩ := Finset.mem_sdiff.mp hj
    exact ⟨fun jt => (flip' I F M (mid.1 j jt)).mp hm,
      fun jt => (flip I F M (mid.2 j jt jb)).mp hm⟩
  have cross (i j : E) (ih : i∈H\B) (jh : j∈H\B) (it : i∈T) (jt : j∉T) :
      j∉N i := by
    intro edge
    have ji := (typ i ih).1 it
    have jf := (typ j jh).2 jt
    have notI : j∉I := fun his => hi i ji j his edge
    exact (Finset.mem_sdiff.mp jh).2 (fr (mem_front.mpr
      ⟨mem_xor.mpr (Or.inr ⟨jf,notI⟩),jt,i,it,edge⟩))
  intro i ih j jh
  by_cases it : i∈T <;> by_cases jt : j∈T
  · exact hi i ((typ i ih).1 it) j ((typ j jh).1 jt)
  · exact cross i j ih jh it jt
  · exact fun edge => cross j i jh ih jt it (sym j i edge)
  · exact hf i ((typ i ih).2 it) j ((typ j jh).2 jt)

theorem restore {U V M B C : Finset E}
    (outside : (xorSet U M)\B=(xorSet V M)\C)
    (inside : (xorSet U M)∩B=(xorSet V M)∩C) : U=V := by
  ext j
  have out := Finset.ext_iff.mp outside j
  have inc := Finset.ext_iff.mp inside j
  simp only [Finset.mem_sdiff,Finset.mem_inter,mem_xor] at out inc
  tauto

theorem recover {I F L G T B M : Finset E} (same : xorSet I F=xorSet L G)
    (first : middle I F T B M) (second : middle L G T B M)
    (tags : I∩B=L∩B) : I=L ∧ F=G := by
  have src : I=L := by
    ext j
    by_cases jb : j∈B
    · simpa [jb] using Finset.ext_iff.mp tags j
    · by_cases jt : j∈T
      · have d := Finset.ext_iff.mp same j
        have dst := (first.1 j jt).symm.trans (second.1 j jt)
        simp only [mem_xor] at d
        tauto
      · exact (first.2 j jt jb).symm.trans (second.2 j jt jb)
  subst L
  refine ⟨rfl,?_⟩
  ext j
  have d := Finset.ext_iff.mp same j
  simp only [mem_xor] at d
  tauto

theorem small_tag (S : Finset E) (k : Nat) (bound : S.card≤k) :
    ∃ tags : Fin k → Option E,∀e,e∈S ↔ ∃j,tags j=some e := by
  classical
  let f := Fintype.equivFin (↥S)
  let tag (j : Fin k) : Option E :=
    if h : j.val<Fintype.card (↥S) then some ((f.symm ⟨j.val,h⟩).val) else none
  refine ⟨tag,?_⟩
  intro e
  constructor
  · intro he
    let x : ↥S := ⟨e,he⟩
    let t := f x
    have hk : t.val<k := lt_of_lt_of_le t.isLt (by simpa using bound)
    refine ⟨⟨t.val,hk⟩,?_⟩
    have ht : t.val<Fintype.card (↥S) := t.isLt
    dsimp only [tag]
    rw [dif_pos ht]
    change some (f.symm (f x)).val=some x.val
    rw [Equiv.symm_apply_apply]
  · rintro ⟨j,jm⟩
    dsimp only [tag] at jm
    split at jm
    next h =>
      have eq := Option.some.inj jm
      exact eq ▸ (f.symm ⟨j.val,h⟩).property
    next => contradiction

theorem load [Fintype E] {K : Type*} [Fintype K] (N : E→Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (M : Finset E)
    (T B : Finset E→K→Finset E) (D : Finset (Finset E × Finset E))
    (cover : ∀p∈D, legal N p.1 ∧ legal N p.2 ∧ ∃ k : K,
      let U := xorSet p.1 p.2
      frontier N U (T U k) ⊆ B U k ∧ (B U k).card≤3 ∧ middle p.1 p.2 (T U k) (B U k) M) :
    D.card≤(Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)).card *
      Fintype.card K * (Fintype.card E+1)^6 := by
  classical
  let valid := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  let src (p : ↥D) := p.val.1
  let dst (p : ↥D) := p.val.2
  let U (p : ↥D) := xorSet (src p) (dst p)
  let a (p : ↥D) := (cover p.val p.property).2.2.choose
  let box (p : ↥D) := B (U p) (a p)
  let pre (p : ↥D) := T (U p) (a p)
  have spec (p : ↥D) :
      frontier N (U p) (pre p) ⊆ box p ∧ (box p).card≤3 ∧ middle (src p) (dst p) (pre p) (box p) M :=
    (cover p.val p.property).2.2.choose_spec
  let H (p : ↥D) := xorSet (U p) M
  let clean (p : ↥D) : ↥valid :=
    ⟨H p\box p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cleaned sym
      (cover p.val p.property).1 (cover p.val p.property).2.1 (spec p).1 (spec p).2.2⟩⟩
  let tags (S : Finset E) (h : S.card≤3) := (small_tag S 3 h).choose
  have tags_inj {S R : Finset E} {h : S.card≤3} {g : R.card≤3} (eq : tags S h=tags R g) : S=R := by
    ext e
    rw [(small_tag S 3 h).choose_spec e,(small_tag R 3 g).choose_spec e]
    change (∃i,tags S h i=some e) ↔ ∃i,tags R g i=some e
    rw [eq]
  let w (p : ↥D) := H p∩box p
  let v (p : ↥D) := src p∩box p
  have wsmall (p : ↥D) : (w p).card≤3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (spec p).2.1
  have vsmall (p : ↥D) : (v p).card≤3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (spec p).2.1
  let enc (p : ↥D) : ↥valid × K × (Fin 3→Option E) × (Fin 3→Option E) :=
    (clean p,a p,tags (w p) (wsmall p),tags (v p) (vsmall p))
  have inj : Function.Injective enc := by
    intro p q eq
    have hc : clean p=clean q := congrArg Prod.fst eq
    have hk : a p=a q := congrArg (fun z => z.2.1) eq
    have hw : w p=w q := tags_inj (h := wsmall p) (g := wsmall q) (congrArg (fun z => z.2.2.1) eq)
    have hv : v p=v q := tags_inj (h := vsmall p) (g := vsmall q) (congrArg (fun z => z.2.2.2) eq)
    have hu : U p=U q := restore (congrArg Subtype.val hc) hw
    have boxes : box p=box q := by simp only [box,hu,hk]
    have pres : pre p=pre q := by simp only [pre,hu,hk]
    have mq := (spec q).2.2
    rw [←boxes,←pres] at mq
    change src p∩box p=src q∩box q at hv
    rw [←boxes] at hv
    have ends := recover hu (spec p).2.2 mq hv
    exact Subtype.ext (Prod.ext ends.1 ends.2)
  have sz := Fintype.card_le_of_injective enc inj
  change D.card≤valid.card * Fintype.card K * (Fintype.card E+1)^6
  simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using sz


theorem matching_routes [Fintype E] {V : Type*} [DecidableEq V] (d : E→V×V) :
    let N := adjacent d
    let m := Fintype.card E
    let valids := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    ∃ paths : (Finset E × Finset E) → List (Finset E × Finset E),
      (∀I∈valids,∀F∈valids,Walk (legal N) I F (paths (I,F)) ∧ (paths (I,F)).length≤3*m) ∧
      ∀q : Finset E × Finset E,
        ((valids.product valids).filter (fun p => q∈paths p)).card ≤ valids.card*(m+1)^7 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  have sm := adj_sym d
  have gv (I F : Finset E) (i : legal N I) (f : legal N F) :=
    global_trace N I F sm i f (degree d I F i f)
  let paths (p : Finset E × Finset E) := if h : legal N p.1 ∧ legal N p.2 then
    (gv p.1 p.2 h.1 h.2).choose else []
  have route (I F : Finset E) (i : legal N I) (f : legal N F) :
      Walk (legal N) I F (paths (I,F)) ∧ (paths (I,F)).length≤3*(xorSet I F).card ∧
      ∀q∈paths (I,F),∃k<(xorSet I F).card,
        frontier N (xorSet I F) (sweepSet N (xorSet I F) k) ⊆ boundary N (xorSet I F) k ∧
        (boundary N (xorSet I F) k).card≤3 ∧
        middle I F (sweepSet N (xorSet I F) k) (boundary N (xorSet I F) k) q.1 := by
    simpa [paths,i,f] using (gv I F i f).choose_spec
  refine ⟨paths,?_,?_⟩
  · intro I hi F hf
    have r := route I F (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hf).2
    exact ⟨r.1,r.2.1.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))⟩
  · intro q
    let D := (vals.product vals).filter (fun p => q∈paths p)
    have h := load (K := Fin (m+1)) N sm q.1 (fun U k => sweepSet N U k.val)
      (fun U k => boundary N U k.val) D (by
        intro p hp
        obtain ⟨hv,occ⟩ := Finset.mem_filter.mp hp
        obtain ⟨il,fl⟩ := Finset.mem_product.mp hv
        have i : legal N p.1 := (Finset.mem_filter.mp il).2
        have f : legal N p.2 := (Finset.mem_filter.mp fl).2
        obtain ⟨k,kl,r⟩ := (route p.1 p.2 i f).2.2 q occ
        have le : (xorSet p.1 p.2).card≤m := Finset.card_le_univ _
        exact ⟨i,f,⟨k,by omega⟩,r⟩)
    change D.card≤vals.card*(m+1)^7
    simpa [vals,m,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h


namespace Energy

open scoped BigOperators

theorem list_sq {B : Type*} [DecidableEq B] (L : List B) (d : B→ℝ) :
    (L.map d).sum^2 ≤ (L.length:ℝ)^2 * ∑b∈L.toFinset,(d b)^2 := by
  classical
  have one (i : Fin L.length) :
      (d (L.get i))^2 ≤ ∑b∈L.toFinset,(d b)^2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (d b)) (List.mem_toFinset.mpr (List.get_mem L i))
  have a := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L.length))
    (fun _ => (1:ℝ)) (fun i => d (L.get i))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have e : (L.map d).sum=∑i:Fin L.length,d (L.get i) := by
    conv_lhs => rw [←List.ofFn_get L,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [e]
  calc
    _ ≤ _ := a
    _ ≤ (L.length:ℝ) * ((L.length:ℝ) * ∑b∈L.toFinset,(d b)^2) :=
      mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
    _ = _ := by ring

theorem sum_load {A B : Type*} [DecidableEq A] [DecidableEq B]
    (pairs : Finset A) (edges : Finset B) (paths : A→List B) (length load : Nat)
    (len : ∀p∈pairs,(paths p).length≤length)
    (use : ∀p∈pairs,∀b∈paths p,b∈edges)
    (traffic : ∀b∈edges,(pairs.filter (fun p => b∈paths p)).card≤load) (d : B→ℝ) :
    (∑p∈pairs,((paths p).map d).sum^2) ≤ (length:ℝ)^2 * load * (∑b∈edges,(d b)^2) := by
  classical
  have lift (p : A) (hp : p∈pairs) :
      (∑b∈(paths p).toFinset,(d b)^2)=∑b∈edges,if b∈paths p then (d b)^2 else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext b
    simp only [List.mem_toFinset,Finset.mem_filter]
    exact ⟨fun h => ⟨use p hp b h,h⟩,And.right⟩
  have gather (b : B) : (∑p∈pairs,if b∈paths p then (d b)^2 else 0) =
      ((pairs.filter (fun p => b∈paths p)).card:ℝ)*(d b)^2 := by
    rw [←Finset.sum_filter]
    simp
  calc
    _ ≤ ∑p∈pairs,(length:ℝ)^2*(∑b∈(paths p).toFinset,(d b)^2) := by
      apply Finset.sum_le_sum
      intro p hp
      apply (list_sq (paths p) d).trans
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      gcongr
      exact_mod_cast len p hp
    _ = (length:ℝ)^2*(∑b∈edges, ((pairs.filter (fun p => b∈paths p)).card:ℝ)*(d b)^2) := by
      rw [←Finset.mul_sum]
      congr 1
      calc
        _ = ∑p∈pairs,∑b∈edges,if b∈paths p then (d b)^2 else 0 :=
          Finset.sum_congr rfl lift
        _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun b _ => gather b)
    _ ≤ (length:ℝ)^2*(∑b∈edges,(load:ℝ)*(d b)^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast traffic b hb) (sq_nonneg _)
    _ = _ := by rw [←Finset.mul_sum,mul_assoc]

end Energy
theorem telescope {P : Finset E→Prop} {A Z : Finset E} {L}
    (h : Walk P A Z L) (f : Finset E→ℝ) :
    (L.map (fun q => f q.1-f q.2)).sum=f A-f Z := by
  induction h with
  | nil _ => simp
  | cons _ _ _ ih => simp [ih]

noncomputable def moveSet [Fintype E] (N : E→Finset E) : Finset (Finset E×Finset E) := by
  classical
  exact Finset.univ.filter fun q => legal N q.1 ∧ single q.1 q.2 ∧ legal N q.2

theorem poincare [Fintype E] {V : Type*} [DecidableEq V] (d : E→V×V) (f : Finset E→ℝ) :
    let N := adjacent d
    let m := Fintype.card E
    let valids := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑q∈valids.product valids,(f q.1-f q.2)^2) ≤ (3*(m:ℝ))^2 *
      (valids.card*(m+1)^7:Nat) * ∑q∈moveSet N,(f q.1-f q.2)^2 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  obtain ⟨paths,good,hits⟩ := matching_routes d
  let P := vals.product vals
  have ends (q : Finset E × Finset E) (hq : q∈P) :
      Walk (legal N) q.1 q.2 (paths q) ∧ (paths q).length≤3*m :=
    good q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2
  have energy := Energy.sum_load P (moveSet N) paths (3*m) (vals.card*(m+1)^7)
    (fun p hp => (ends p hp).2) (fun p hp q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,states (ends p hp).1 q hq⟩)
    (fun q _ => hits q) (fun q => f q.1-f q.2)
  have e : (∑q∈P,(f q.1-f q.2)^2)=(∑q∈P,((paths q).map (fun q => f q.1-f q.2)).sum^2) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [telescope (ends _ hq).1]
  exact_mod_cast e.le.trans energy

noncomputable def toggleLabel (N : E→Finset E) (S : Finset E) (x : E) : Finset E := by
  classical
  exact if x∈S then S.erase x else if legal N (insert x S) then insert x S else S

theorem toggle_legal {N : E→Finset E} {S : Finset E} (s : legal N S) (x : E) :
    legal N (toggleLabel N S x) := by
  classical
  by_cases u : x∈S
  · simpa [toggleLabel,u] using legal_sub s (Finset.erase_subset x S)
  · by_cases v : legal N (insert x S) <;> simp [toggleLabel,u,v,s]

theorem toggle_twice {N : E→Finset E} {S : Finset E} (s : legal N S) (x : E) :
    toggleLabel N (toggleLabel N S x) x=S := by
  classical
  by_cases u : x∈S
  · simp [toggleLabel,u,Finset.insert_erase u,s]
  · by_cases v : legal N (insert x S) <;> simp [toggleLabel,u,v]

theorem single_toggle {N : E→Finset E} {A Z : Finset E} (z : legal N Z)
    (s : single A Z) : ∃e,toggleLabel N A e=Z := by
  classical
  obtain ⟨e,forward|back⟩ := s
  · obtain ⟨out,rfl⟩ := forward
    exact ⟨e,by simp [toggleLabel,out,z]⟩
  · obtain ⟨out,rfl⟩ := back
    exact ⟨e,by simp [toggleLabel,out]⟩

theorem move_energy [Fintype E] [Nonempty E] (N : E→Finset E) (f : Finset E→ℝ) :
    let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑q∈moveSet N,(f q.1-f q.2)^2) ≤
      ∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2 := by
  classical
  let slot (q : Finset E × Finset E) := if h : ∃e,toggleLabel N q.1 e=q.2 then h.choose else Classical.choice inferInstance
  have flips (q : Finset E × Finset E) (h : q∈moveSet N) : toggleLabel N q.1 (slot q)=q.2 := by
    obtain ⟨_,s,z⟩ := (Finset.mem_filter.mp h).2
    have ok := single_toggle z s
    simpa [slot,ok] using ok.choose_spec
  let enc (q : Finset E×Finset E) := (q.1,slot q)
  apply Finset.sum_le_sum_of_injOn enc
  · intro j hj k hk eq
    have sa : j.1=k.1 := congrArg (fun z : Finset E × E => z.1) eq
    have sl : slot j=slot k := congrArg (fun z : Finset E × E => z.2) eq
    apply Prod.ext sa
    rw [←flips j hj,←flips k hk,sa,sl]
  · rintro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2.1⟩,Finset.mem_univ _⟩
  · intro p hp
    change (f p.1-f p.2)^2≤(f p.1-f (toggleLabel N p.1 (slot p)))^2
    rw [flips p hp]
  · intro p _ _
    exact sq_nonneg _
theorem pair_square {S : Type*} [DecidableEq S] (T : Finset S) (f : S→ℝ)
    (centered : ∑x∈T,f x=0) :
    (∑q∈T.product T,(f q.1-f q.2)^2)=2*(T.card:ℝ)*∑x∈T,(f x)^2 := by
  classical
  have ep (s t : S) : (f s-f t)^2=f s^2+f t^2-(2*f s)*f t := by ring
  have row (s : S) : (∑t∈T,(f s-f t)^2)=(T.card:ℝ)*(f s)^2+∑t∈T,(f t)^2 := by
    calc
      _ = ∑t∈T,(f s^2+f t^2-(2*f s)*f t) := Finset.sum_congr rfl (fun t _ => ep s t)
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,centered]
        simp [nsmul_eq_mul]
  change (∑q∈T ×ˢ T,(f q.1-f q.2)^2) = _
  rw [Finset.sum_product' T T (fun x y => (f x-f y)^2)]
  simp_rw [row]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp [nsmul_eq_mul] <;> ring

theorem matching_gap [Fintype E] [Nonempty E] {V : Type*} [DecidableEq V]
    (d : E→V×V) (f : Finset E→ℝ) :
    let N := adjacent d
    let m := Fintype.card E
    let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
    (∑S∈vals,f S=0) → 2*(∑S∈vals,(f S)^2) ≤ (3*(m:ℝ))^2*(m+1:ℝ)^7*
      ∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2 := by
  classical
  let N := adjacent d
  let m := Fintype.card E
  let vals := Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉N i)
  dsimp only
  intro ctr
  have one : (∅ : Finset E)∈vals := by simp [vals]
  have vn : 0<(vals.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,one⟩
  let S := (∑j∈vals,(f j)^2)
  let A := (∑q∈vals.product (Finset.univ : Finset E),(f q.1-f (toggleLabel N q.1 q.2))^2)
  have p := poincare d f
  change (∑q∈vals.product vals,(f q.1-f q.2)^2) ≤ (3*(m:ℝ))^2 *
    ((vals.card*(m+1)^7:Nat):ℝ) * ∑q∈moveSet N,(f q.1-f q.2)^2 at p
  rw [pair_square vals f ctr] at p
  have t := move_energy N f
  change (∑q∈moveSet N,(f q.1-f q.2)^2)≤A at t
  change 2*S≤(3*(m:ℝ))^2*(m+1:ℝ)^7*A
  apply le_of_mul_le_mul_left _ vn
  calc
    (vals.card:ℝ)*(2*S)=2*(vals.card:ℝ)*S := by ring
    _ ≤ _ := p
    _ ≤ (3*(m:ℝ))^2*((vals.card*(m+1)^7:Nat):ℝ)*A :=
      mul_le_mul_of_nonneg_left t (by positivity)
    _ = _ := by push_cast; ring

end PEqualNP.Outside.Sweep32577
namespace PEqualNP.Outside.Matching32582
open PEqualNP.Outside.Sweep32577
variable {E V A : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def boards (d : E→V×V) : Finset (Finset E) :=
  Finset.univ.filter (fun S : Finset E => ∀i∈S,∀j∈S,j∉adjacent d i)
abbrev State (d : E→V×V) := ↥(boards d)
theorem board_legal {d : E→V×V} {s : Finset E} :
    s∈boards d ↔ legal (adjacent d) s := by simp [boards,legal]

def zero (d : E→V×V) : State d := ⟨∅,board_legal.mpr (by simp [legal])⟩
instance (d : E→V×V) : Nonempty (State d) := ⟨zero d⟩

noncomputable def flip (d : E→V×V) (e : E) (s : State d) : State d :=
  ⟨toggleLabel (adjacent d) s.1 e,board_legal.mpr (toggle_legal (board_legal.mp s.2) e)⟩
noncomputable def act (d : E→V×V) (e : E) : Equiv.Perm (State d) where
  toFun := flip d e
  invFun := flip d e
  left_inv s := Subtype.ext (toggle_twice (board_legal.mp s.2) e)
  right_inv s := Subtype.ext (toggle_twice (board_legal.mp s.2) e)

theorem stateCount (d : E→V×V) : Fintype.card (State d) ≤ 2^Fintype.card E := by
  classical
  simpa only [Fintype.card_coe,Fintype.card_finset] using
    (Finset.card_le_univ (boards d))

theorem sumState {α : Type*} (T : Finset α) (g : α→ℝ) :
    (∑ x∈T,g x) = ∑x:T,g x.val := by
  classical
  change _ = ∑x∈T.attach,g x.val
  exact (Finset.sum_attach T g).symm

noncomputable def extend (d : E→V×V) (f : State d→ℝ) (s : Finset E) : ℝ := by
  classical
  exact if h : s∈boards d then f ⟨s,h⟩ else 0
theorem extend_eq (d : E→V×V) (f : State d→ℝ) (s : State d) :
    extend d f s.val=f s := by classical simp [extend,s.property]

def charge (m : Nat) := (3*m)^2*(m+1)^7

theorem restrictedGap [Nonempty E] (d : E→V×V) (f : State d→ℝ)
    (center : ∑s,f s=0) :
    (∑s,(f s)^2) ≤ (charge (Fintype.card E):ℝ)*∑s,∑e,(f s-f (act d e s))^2 := by
  classical
  let T := boards d
  let ff := extend d f
  have ex (s : State d) : ff s.val=f s := extend_eq d f s
  have ey (s : State d) (e : E) :
      ff (toggleLabel (adjacent d) s.val e)=f (act d e s) := ex (act d e s)
  have c : ∑s∈T,ff s=0 := by rw [sumState]; simpa only [ex] using center
  have raw := matching_gap d ff c
  change 2*(∑s∈T,(ff s)^2) ≤ (3*(Fintype.card E:ℝ))^2*
    ((Fintype.card E:ℝ)+1)^7*∑q∈T ×ˢ (Finset.univ : Finset E),
    (ff q.1-ff (toggleLabel (adjacent d) q.1 q.2))^2 at raw
  rw [Finset.sum_product' T Finset.univ (fun x e =>
    (ff x-ff (toggleLabel (adjacent d) x e))^2),
    sumState T (fun s => (ff s)^2), sumState T (fun x => ∑e:E,
      (ff x-ff (toggleLabel (adjacent d) x e))^2)] at raw
  simp only [ex,ey] at raw
  unfold charge
  push_cast
  have z : 0≤∑s,(f s)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

noncomputable def slot (d : E→V×V) (tag : E ↪ A) (a : A) : Equiv.Perm (State d) := by
  classical
  exact if h : ∃e,tag e=a then act d h.choose else Equiv.refl _
theorem slot_eq (d : E→V×V) (tag : E ↪ A) (e : E) :
    slot d tag (tag e)=act d e := by
  classical
  have h : ∃x,tag x=tag e := ⟨e,rfl⟩
  simp only [slot,dif_pos h,tag.injective h.choose_spec]

theorem slot_rev (d : E→V×V) (tag : E ↪ A) (a : A) (s : State d) :
    (slot d tag a).symm s=slot d tag a s := by
  classical
  unfold slot
  split <;> rfl

theorem slotGap [Nonempty E] [Fintype A] (d : E→V×V) (tag : E ↪ A)
    (f : State d→ℝ) (center : ∑s,f s=0) :
    (∑s,(f s)^2) ≤ (charge (Fintype.card E):ℝ)*∑s,∑a,(f s-f (slot d tag a s))^2 := by
  classical
  apply (restrictedGap d f center).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  let price := fun a => (f s-f (slot d tag a s))^2
  calc
    _ = ∑a∈(Finset.univ : Finset E).map tag,price a := by
      rw [Finset.sum_map]; simp only [price,slot_eq]
    _ ≤ ∑a,price a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
end PEqualNP.Outside.Matching32582
namespace PEqualNP.Outside.Step32582
open PEqualNP.Outside.Sweep32577 PEqualNP.Outside.Matching32582
open PEqualNP.Outside.L_meta_32582.Writer
open PEqualNP.Outside.L_meta_32582.Writer.Walk
open PEqualNP.Outside.L_meta_32582.Writer.Lib.Universal

variable {m : Nat} {V : Type*} [DecidableEq V]
theorem add_iff (d : Fin m→V×V) (s : State d) (i : Fin m) :
    legal (adjacent d) (insert i s.val) ↔ ¬∃j∈s.val,j∈adjacent d i := by
  constructor
  · rintro ok ⟨j,hj,bad⟩
    exact ok i (by simp) j (Finset.mem_insert_of_mem hj) bad
  · intro no x hx y hy bad
    rcases Finset.mem_insert.mp hx with ex|x0 <;> rcases Finset.mem_insert.mp hy with ey|y0
    · subst x; subst y; exact (at_adj.mp bad).1 rfl
    · subst x; exact no ⟨y,y0,bad⟩
    · subst y; exact no ⟨x,x0,adj_sym d _ _ bad⟩
    · exact (board_legal.mp s.property) x x0 y y0 bad

theorem tag_idle (d : Fin m→V×V) (s : State d) (i : Fin m)
    (adj act tape : Bits) (on : act.getD i.val false=decide (i∈s.val))
    (idle : ¬ addressOK (natW (q48 (un m)) (un i.val)) tape (physicalWidth m)) :
    stepBit m adj act tape (q48 (un m)) (un i.val) = decide (i∈s.val) := by
  classical
  simp only [stepBit,un_length,on]
  by_cases inside : i∈s.val <;> simp [inside,physicalWidth] at idle ⊢ <;> tauto

theorem tag_hit (d : Fin m→V×V) (s : State d) (i : Fin m)
    (adj act tape : Bits) (on : act.getD i.val false=decide (i∈s.val))
    (mat : blocked m i.val adj act ↔ ∃j∈s.val,j∈adjacent d i)
    (hit : addressOK (natW (q48 (un m)) (un i.val)) tape (physicalWidth m)) :
    stepBit m adj act tape (q48 (un m)) (un i.val) = decide (i∈(PEqualNP.Outside.Matching32582.act d i s).val) := by
  classical
  change _=decide (i∈toggleLabel (adjacent d) s.val i)
  change addressOK _ _ (q48 (un m)).length at hit
  simp only [stepBit,un_length,on]
  by_cases ins : i∈s.val
  · simp [hit,toggleLabel,ins]
  · by_cases deny : ∃j∈s.val,j∈adjacent d i
    · have b := mat.mpr deny
      have bad : ¬legal (adjacent d) (insert i s.val) := fun h => (add_iff d s i).mp h deny
      simp [hit,toggleLabel,ins,b,bad]
    · have b := mt mat.mp deny
      have ok := (add_iff d s i).mpr deny
      simp [hit,toggleLabel,ins,b,ok]

theorem matrix_read (d : Fin m→V×V) (s : State d) (i : Fin m) (adj act : Bits)
    (on : ∀j : Fin m,act.getD j.val false=decide (j∈s.val))
    (stored : ∀j : Fin m,adj.getD (i.val*m+j.val) false=decide (j∈adjacent d i)) :
    blocked m i.val adj act ↔ ∃j∈s.val,j∈adjacent d i := by
  constructor
  · rintro ⟨j,hj,read,left⟩
    exact ⟨⟨j,hj⟩,of_decide_eq_true ((on ⟨j,hj⟩).symm.trans read),
      of_decide_eq_true ((stored ⟨j,hj⟩).symm.trans left)⟩
  · rintro ⟨j,hj,hit⟩
    exact ⟨j.val,j.isLt,(on j).trans (decide_eq_true hj),(stored j).trans (decide_eq_true hit)⟩

theorem restore_other (d : Fin m→V×V) (s : State d) {i e : Fin m} (other : i≠e) :
    i∈(PEqualNP.Outside.Matching32582.act d e s).val ↔ i∈s.val := by
  classical
  change i∈toggleLabel (adjacent d) s.val e ↔ _
  unfold toggleLabel
  by_cases h : e∈s.val
  · simp [h,other]
  · by_cases g : legal (adjacent d) (insert e s.val) <;> simp [h,g,other]

theorem physicalMove (d : Fin m→V×V) (s : State d) (i : Fin m) (coin : Bool)
    (addr : Fin (physicalWidth m)→Bool) (tail adj active : Bits)
    (on : ∀j : Fin m,active.getD j.val false=decide (j∈s.val))
    (stored : ∀j : Fin m,adj.getD (i.val*m+j.val) false=decide (j∈adjacent d i)) :
    let tape := coin::(List.ofFn addr++tail)
    let next := if coin then slot d (binaryTag m) addr s else s
    stepBit m adj active tape (q48 (un m)) (un i.val)=decide (i∈next.val) := by
  classical
  dsimp only
  have spec := validAddress m i coin addr tail
  by_cases fire : coin=true
  · simp only [fire,ite_true,true_and] at spec ⊢
    by_cases has : ∃e,binaryTag m e=addr
    · obtain ⟨e,rfl⟩ := has
      rw [slot_eq]
      by_cases same : i=e
      · subst i
        exact tag_hit d s e adj active _ (on e) (matrix_read d s e adj active on stored)
          (spec.2 (by simp))
      · have idle : ¬addressOK (natW (q48 (un m)) (un i.val))
          (true::(List.ofFn (binaryTag m e)++tail)) (physicalWidth m) := by
          intro h
          exact same ((binaryTag m).injective ((by simpa using spec.mp h)))
        rw [tag_idle d s i adj active _ (on i) idle]
        simp only [restore_other d s same]
    · have idle : ¬addressOK (natW (q48 (un m)) (un i.val))
          (true::(List.ofFn addr++tail)) (physicalWidth m) := by
        intro h
        exact has ⟨i,by simpa using spec.mp h⟩
      rw [tag_idle d s i adj active _ (on i) idle]
      simp [slot,has]
  · have idle := fun h => fire ((spec.mp h).1)
    simpa [fire] using tag_idle d s i adj active _ (on i) idle

end PEqualNP.Outside.Step32582
namespace PEqualNP.Outside.L_meta_32582.TapeStep
open scoped BigOperators

variable {S A T : Type*}

def grouped (p : A → Equiv.Perm S) (s : T → S) (y : S) :
    {q : A×T // p q.1 (s q.2) = y} ≃
      Σ a : A, {t : T // s t = (p a).symm y} where
  toFun q := ⟨q.val.1,q.val.2, (p q.val.1).eq_symm_apply.mpr q.property⟩
  invFun q := ⟨(q.1,q.2.val), (p q.1).eq_symm_apply.mp q.2.property⟩
  left_inv := by rintro ⟨⟨a,t⟩,h⟩; rfl
  right_inv := by rintro ⟨a,t,h⟩; rfl

theorem recurrence [Fintype A] [Finite T] (p : A → Equiv.Perm S) (s : T → S) (y : S) :
    Nat.card {q : A×T // p q.1 (s q.2)=y} =
      ∑ a : A, Nat.card {t : T // s t=(p a).symm y} := by
  classical
  rw [Nat.card_congr (grouped p s y),Nat.card_sigma]

def lazyAction (p : A → Equiv.Perm S) (a : Bool × A) : Equiv.Perm S :=
  if a.1 then p a.2 else Equiv.refl S

theorem lazy_recurrence [Fintype A] [Finite T] (p : A → Equiv.Perm S)
    (s : T → S) (y : S) (rev : ∀ a, (p a).symm y = p a y) :
    Nat.card {q : (Bool×A)×T // lazyAction p q.1 (s q.2)=y} =
      ∑ a : A, (Nat.card {t : T // s t=y} + Nat.card {t : T // s t=p a y}) := by
  classical
  rw [recurrence, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [lazyAction, if_neg (by decide : ¬(false = true)), ↓reduceIte, Equiv.refl_symm, Equiv.refl_apply, rev]
  rw [Finset.sum_add_distrib]
  omega

/-- Exact normalized relative discrepancies obey the arithmetic averaging
operation. The idle and active alternatives each consume equally many tapes. -/
theorem normalized [Fintype A] [Nonempty A] (N n : ℝ) (hn : n≠0)
    (m : S → ℝ) (p : A → S → S) (y : S) (m' : ℝ)
    (h : m' = ∑ a : A, (m y + m (p a y))) :
    N*m' / (2*(Fintype.card A:ℝ)*n) - 1 =
      (∑ a : A, ((N*m y/n-1)+(N*m (p a y)/n-1))) / (2*(Fintype.card A:ℝ)) := by
  classical
  have hp : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h]
  have lin (a:A) : (N*m y/n-1)+(N*m (p a y)/n-1) =
      (N/n)*(m y+m (p a y))-2 := by ring
  simp_rw [lin]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  <;> ring

end PEqualNP.Outside.L_meta_32582.TapeStep

namespace PEqualNP.Outside.L_meta_32582.Pointwise

/-- A reciprocal-polynomial one-step energy loss halves the energy in D steps.
The proof telescopes the losses and uses no real logarithms. -/
theorem block (E : ℕ → ℝ) (D : ℕ) (hD : 0<D)
    (nn : ∀ t, 0≤E t)
    (loss : ∀ t, E (t+1) + D * E (t+1) ≤ D * E t) (t : ℕ) :
    2 * E (t+D) ≤ E t := by
  have dr : (0:ℝ)<D := by exact_mod_cast hD
  have mono : Antitone E := antitone_nat_of_succ_le (fun j => by
    have h := loss j
    exact le_of_mul_le_mul_left (by linarith [nn (j+1)] : (D:ℝ)*E (j+1)≤D*E j) dr)
  have accum : ∀ j, j≤D → j * E (t+D) + D * E (t+j) ≤ D * E t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h := ih (by omega)
      have hl := loss (t+j)
      have ht : E (t+D) ≤ E (t+j+1) := mono (by omega)
      simp only [Nat.cast_succ, add_mul, one_mul, Nat.add_succ]
      linarith
  have h := accum D le_rfl
  exact le_of_mul_le_mul_left (by linarith : (D:ℝ) * (2*E (t+D)) ≤ D * E t) dr

theorem blocks (E : ℕ → ℝ) (D : ℕ) (half : ∀ t, 2*E (t+D) ≤ E t) (j : ℕ) :
    (2:ℝ)^j * E (D*j) ≤ E 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (half (D*j)) (by positivity)).trans ih

/-- The exact two-sided natural-number inequalities used in the posting follow
from a squared mass discrepancy bounded by 1, including tapes outside a prefix. -/
theorem integerWindow (b Z tapes mass : ℕ) (hb : 1 ≤ b)
    (h : ((b:ℝ)*((Z:ℝ)*mass-tapes))^2 ≤ (tapes:ℝ)^2) :
    (b-1)*tapes ≤ b*Z*mass ∧ b*Z*mass ≤ (b+1)*tapes := by
  let d : ℝ := (b:ℝ)*((Z:ℝ)*mass-tapes)
  change d^2≤(tapes:ℝ)^2 at h
  have t0 : (0:ℝ)≤tapes := by positivity
  have low : -(tapes:ℝ) ≤ d := by
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < (tapes:ℝ)-d by linarith)]
  have high : d ≤ (tapes:ℝ) := by
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < d + (tapes:ℝ) by linarith)]
  dsimp [d] at low high
  constructor
  · have hc : (((b-1:ℕ):ℝ)) = (b:ℝ)-1 := by rw [Nat.cast_sub hb]; norm_num
    exact_mod_cast (show (((b-1:ℕ):ℝ)) * tapes ≤ (b:ℝ)*Z*mass by rw [hc]; linarith)
  · exact_mod_cast (show (b:ℝ)*Z*mass ≤ ((b:ℝ)+1)*tapes by linarith)

end PEqualNP.Outside.L_meta_32582.Pointwise
namespace PEqualNP.Outside.L_meta_32582.Pointwise

theorem small_energy (m b D : Nat) (E : Nat → ℝ) (nn : ∀ t, 0≤E t)
    (half : ∀ t, 2*E (t+D) ≤ E t) (start : E 0 ≤ (2:ℝ)^(2*m)) :
    (b:ℝ)^2 * E (D*(2*m+2*b)) ≤ 1 := by
  let t := D*(2*m+2*b)
  have h := (blocks E D half (2*m+2*b)).trans start
  rw [pow_add] at h
  have h1 : (2:ℝ)^(2*b) * E t ≤ 1 := by
    have hmul : (2:ℝ)^(2*m) * ((2:ℝ)^(2*b) * E t) ≤ (2:ℝ)^(2*m) * 1 := by
      simpa [t,mul_assoc] using h
    exact le_of_mul_le_mul_left hmul (by positivity)
  have base : (b:ℝ) ≤ 2^b := by
    exact_mod_cast (Nat.le_of_lt (show b<2^b from Nat.lt_two_pow_self))
  have sq : (b:ℝ)^2 ≤ (2:ℝ)^(2*b) := by
    rw [Nat.mul_comm 2 b,pow_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr base) (show 0 ≤ (b:ℝ)+2^b by positivity)]
  exact (mul_le_mul_of_nonneg_right sq (nn t)).trans h1

/-- A fixed polynomial walk length suffices uniformly for every fiber.
Here E is the sum of squares of the normalized relative discrepancies. -/
theorem profile_window (m b D Z tapes mass : Nat) (E : Nat → ℝ)
    (hb : 1≤b) (hD : 0<D) (nn : ∀t, 0≤E t)
    (loss : ∀ t, E (t+1) + D*E (t+1) ≤ D*E t)
    (start : E 0 ≤ (2:ℝ)^(2*m))
    (point : ((Z:ℝ)*mass-tapes)^2 ≤ (tapes:ℝ)^2 * E (D*(2*m+2*b))) :
    (b-1)*tapes ≤ b*Z*mass ∧ b*Z*mass ≤ (b+1)*tapes := by
  apply integerWindow _ _ _ _ hb
  have small := small_energy m b D E nn (block E D hD nn loss) start
  calc
    _ = (b:ℝ)^2 * ((Z:ℝ)*mass-tapes)^2 := mul_pow _ _ _
    _ ≤ (b:ℝ)^2 * ((tapes:ℝ)^2 * E (D*(2*m+2*b))) :=
      mul_le_mul_of_nonneg_left point (sq_nonneg _)
    _ = (tapes:ℝ)^2 * ((b:ℝ)^2 * E (D*(2*m+2*b))) := by ring
    _ ≤ (tapes:ℝ)^2 * 1 := mul_le_mul_of_nonneg_left small (sq_nonneg _)
    _ = _ := mul_one _

end PEqualNP.Outside.L_meta_32582.Pointwise


namespace PEqualNP.Outside.L_meta_32577.Variance
open scoped BigOperators

theorem total_pair_variance {S : Type*} [Fintype S] (f : S → ℝ)
    (centered : ∑ s, f s = 0) :
    ∑ s : S, ∑ t : S, (f s-f t)^2 = 2*(Fintype.card S : ℝ)*∑ s, (f s)^2 := by
  classical
  have ep (s t : S) : (f s-f t)^2 = f s^2 + f t^2 - (2*f s)*f t := by ring
  have row (s : S) : (∑ t : S, (f s-f t)^2) =
      (Fintype.card S : ℝ) * (f s)^2 + ∑ t : S, (f t)^2 := by
    calc
      _ = ∑ t : S, (f s^2 + f t^2 - (2*f s)*f t) :=
        Finset.sum_congr rfl (fun t _ => ep s t)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, centered]
        simp [nsmul_eq_mul]
  simp_rw [row]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [nsmul_eq_mul] <;> ring

theorem sum_permuted_square {S : Type*} [Fintype S] (p : Equiv.Perm S) (f : S → ℝ) :
    ∑ s : S, f (p s)^2 = ∑ s : S, f s^2 :=
  Equiv.sum_comp p (fun s => f s^2)

noncomputable def meanStep {S A : Type*} [Fintype A] (p : A → Equiv.Perm S) (f : S → ℝ) (s : S) : ℝ :=
  (∑ a : A, (f s + f (p a s))) / (2*(Fintype.card A : ℝ))

theorem local_jensen {S A : Type*} [Fintype A] [Nonempty A]
    (p : A → Equiv.Perm S) (f : S → ℝ) (s : S) :
    4*(Fintype.card A : ℝ)*(meanStep p f s)^2 ≤ ∑ a : A, (f s+f (p a s))^2 := by
  have hp : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun _ => (1:ℝ)) (fun a => f s+f (p a s))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  unfold meanStep
  rw [div_pow]
  field_simp [ne_of_gt hp]
  nlinarith [mul_nonneg (le_of_lt hp) (sub_nonneg.mpr hs)]

set_option maxHeartbeats 1500000 in
theorem energy_step {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (p : A → Equiv.Perm S) (f : S → ℝ) :
    (4*(Fintype.card A : ℝ)) * (∑ s : S, (meanStep p f s)^2) +
    (∑ s : S, ∑ a : A, (f s-f (p a s))^2) ≤
    (4*(Fintype.card A : ℝ)) * ∑ s : S, (f s)^2 := by
  classical
  have loc (s : S) :
      4*(Fintype.card A : ℝ)*(meanStep p f s)^2 + (∑ a : A, (f s-f (p a s))^2) ≤
        ∑ a : A, (2*f s^2+2*f (p a s)^2) := by
    calc
      _ ≤ (∑ a : A, (f s+f (p a s))^2) + ∑ a : A, (f s-f (p a s))^2 :=
        add_le_add (local_jensen p f s) (le_refl (∑ a : A, (f s-f (p a s))^2))
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
  have summ := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => loc s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at summ
  refine summ.trans_eq ?_
  rw [Finset.sum_comm]
  have fixed (a : A) : (∑ s : S, (2*f s^2+2*f (p a s)^2)) = 4 * ∑ s : S, f s^2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_permuted_square]
    ring
  simp_rw [fixed]
  simp [nsmul_eq_mul]
  <;> ring

end PEqualNP.Outside.L_meta_32577.Variance

namespace PEqualNP.Outside.Sampler32582
open scoped BigOperators
open PEqualNP.Outside.L_meta_32582 PEqualNP.Outside.L_meta_32577

universe u
def Tape (A : Type u) : Nat → Type u
  | 0 => PUnit
  | t+1 => (Bool × A) × Tape A t

instance [Finite A] (t : Nat) : Finite (Tape A t) := by
  induction t with
  | zero => unfold Tape; infer_instance
  | succ t ih => letI := ih; exact (inferInstance : Finite ((Bool × A) × Tape A t))

instance [Nonempty A] (t : Nat) : Nonempty (Tape A t) := by
  induction t with
  | zero => exact ⟨PUnit.unit⟩
  | succ t ih => letI := ih; exact (inferInstance : Nonempty ((Bool × A) × Tape A t))

def draw {S A : Type*} (p : A → Equiv.Perm S) (initial : S) :
    (t : Nat) → Tape A t → S
  | 0, _ => initial
  | t+1, q => TapeStep.lazyAction p q.1 (draw p initial t q.2)

noncomputable def mass {S A : Type*} (p : A → Equiv.Perm S) (start : S)
    (t : Nat) (y : S) := Nat.card {q : Tape A t // draw p start t q = y}

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

theorem normalize (p : A → Equiv.Perm S) (start : S) (t : Nat) :
    ∑ y, mass p start t y = Nat.card (Tape A t) := by
  classical
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (draw p start t))
  rwa [Nat.card_sigma] at h

noncomputable def density (p : A → Equiv.Perm S) (start : S) (t : Nat) (y : S) : ℝ :=
  (Fintype.card S : ℝ) * mass p start t y / Nat.card (Tape A t) - 1

theorem center (p : A → Equiv.Perm S) (start : S) (t : Nat) :
    ∑ y, density p start t y = 0 := by
  classical
  have ht : (Nat.card (Tape A t) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hs : (∑ y, (mass p start t y : ℝ)) = Nat.card (Tape A t) := by
    exact_mod_cast normalize p start t
  have form (y : S) : density p start t y =
      ((Fintype.card S : ℝ)/Nat.card (Tape A t))*mass p start t y-1 := by unfold density; ring
  simp_rw [form]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,hs]
  simp [ht]

set_option maxHeartbeats 1400000 in
theorem next (p : A → Equiv.Perm S) (start : S)
    (rev : ∀ a y, (p a).symm y=p a y) (t : Nat) (y : S) :
    density p start (t+1) y = Variance.meanStep p (density p start t) y := by
  classical
  have hs : mass p start (t+1) y = ∑ a, (mass p start t y+mass p start t (p a y)) :=
    TapeStep.lazy_recurrence p (draw p start t) y (fun a => rev a y)
  have ht : Nat.card (Tape A (t+1)) = 2*Fintype.card A*Nat.card (Tape A t) := by
    change Nat.card ((Bool × A) × Tape A t) = _
    rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool,
      Nat.card_eq_fintype_card (α:=A)]
  have hn : (Nat.card (Tape A t) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold density Variance.meanStep
  rw [ht]
  push_cast
  have hr : (mass p start (t+1) y : ℝ)=∑a,((mass p start t y:ℝ)+mass p start t (p a y)) := by
    exact_mod_cast hs
  exact TapeStep.normalized (Fintype.card S) (Nat.card (Tape A t)) hn
    (fun s => (mass p start t s:ℝ)) (fun a s => p a s) y (mass p start (t+1) y) hr

noncomputable def energy (p : A → Equiv.Perm S) (start : S) (t : Nat) : ℝ :=
  ∑ y, (density p start t y)^2

theorem energyNN (p : A → Equiv.Perm S) (start : S) (t : Nat) : 0 ≤ energy p start t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem energyStart (p : A → Equiv.Perm S) (start : S) (m : Nat)
    (hs : Fintype.card S ≤ 2^m) : energy p start 0 ≤ (2:ℝ)^(2*(2*m)) := by
  classical
  letI : Nonempty S := ⟨start⟩
  have hc : 1 ≤ Fintype.card S := Fintype.card_pos
  have ht : Nat.card (Tape A 0)=1 := by change Nat.card PUnit=1; simp
  have each (y : S) : (density p start 0 y)^2 ≤ (Fintype.card S : ℝ)^2 := by
    have hm : mass p start 0 y ≤ 1 := by
      rw [←ht]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hr : (mass p start 0 y : ℝ)≤1 := by exact_mod_cast hm
    have hz : (0:ℝ)≤mass p start 0 y := by positivity
    have hc' : (1:ℝ)≤Fintype.card S := by exact_mod_cast hc
    have h1 : 0 ≤ (Fintype.card S:ℝ)*mass p start 0 y := by positivity
    have h2 := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤Fintype.card S by positivity)
    simp [density,ht]
    nlinarith [mul_nonneg (show 0≤(Fintype.card S:ℝ) - ((Fintype.card S:ℝ)*mass p start 0 y-1) by linarith)
      (show 0≤(Fintype.card S:ℝ) + ((Fintype.card S:ℝ)*mass p start 0 y-1) by linarith)]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => each y)
  have hp : (Fintype.card S : ℝ)≤(2:ℝ)^m := by exact_mod_cast hs
  calc
    energy p start 0 ≤ ∑ _ : S, (Fintype.card S : ℝ)^2 := sum
    _ = (Fintype.card S : ℝ)^3 := by simp [nsmul_eq_mul]; ring
    _ ≤ ((2:ℝ)^m)^3 := by gcongr
    _ ≤ (2:ℝ)^(2*(2*m)) := by
      rw [←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem energyPoint (p : A → Equiv.Perm S) (start : S) (t : Nat) (y : S) :
    ((Fintype.card S:ℝ)*mass p start t y-Nat.card (Tape A t))^2 ≤
      (Nat.card (Tape A t):ℝ)^2*energy p start t := by
  classical
  have one := Finset.single_le_sum (s:=Finset.univ) (f:=fun s => (density p start t s)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  have ht : (Nat.card (Tape A t) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have he : (Fintype.card S:ℝ)*mass p start t y-Nat.card (Tape A t) =
      (Nat.card (Tape A t):ℝ)*density p start t y := by unfold density; field_simp
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left one (sq_nonneg _)

theorem walkWindow (p : A → Equiv.Perm S) (start : S)
    (rev : ∀ a y, (p a).symm y=p a y) (m b G : Nat)
    (size : Fintype.card S ≤ 2^m) (hb : 1≤b) (hg : 0<G)
    (gap : ∀ f : S→ℝ, (∑ s, f s=0) →
      (∑s,(f s)^2) ≤ G*∑s,∑a,(f s-f (p a s))^2) (y : S) :
    let D := 4*Fintype.card A*G
    let t := D*(2*(2*m)+2*b)
    (b-1)*Nat.card (Tape A t) ≤ b*Fintype.card S*mass p start t y ∧
    b*Fintype.card S*mass p start t y ≤ (b+1)*Nat.card (Tape A t) := by
  classical
  let D := 4*Fintype.card A*G
  have hd : 0<D := by dsimp [D]; positivity
  apply Pointwise.profile_window (2*m) b D _ _ _ (energy p start)
    hb hd (energyNN p start) _ (energyStart p start m size) (energyPoint p start _ y)
  intro t
  have nv := Variance.energy_step p (density p start t)
  simp_rw [←next p start rev t] at nv
  have charge := gap _ (center p start t)
  have nn : 0 ≤ ∑s,∑a,(density p start t s-density p start t (p a s))^2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  change 4*(Fintype.card A:ℝ)*energy p start (t+1) + _ ≤ 4*(Fintype.card A:ℝ)*energy p start t at nv
  change energy p start t ≤ _ at charge
  have slots : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  have mono : energy p start (t+1) ≤ energy p start t :=
    le_of_mul_le_mul_left (by linarith : (4*(Fintype.card A:ℝ))*energy p start (t+1)≤
      (4*(Fintype.card A:ℝ))*energy p start t) (by positivity)
  have use := mul_le_mul_of_nonneg_left nv (show (0:ℝ)≤G by positivity)
  dsimp [D]
  push_cast
  nlinarith

end PEqualNP.Outside.Sampler32582

namespace PEqualNP.Outside.L_meta_32577.Words

abbrev Bits (l : Nat) := Fin l → Bool

def split (l r : Nat) : Bits (l+r) ≃ Bits l × Bits r :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin l) (Fin r) Bool)

def castBits {l r : Nat} (h : l=r) : Bits l ≃ Bits r :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)

def blockCount : Nat → Nat
  | 0 => 1
  | k+1 => blockCount k + (blockCount k + blockCount k)

theorem blockCount_eq (k : Nat) : blockCount k = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blockCount,ih,pow_succ]; omega

def Branches (l : Nat) : Nat → Type
  | 0 => Bits l
  | k+1 => Branches l k × Branches l k × Branches l k

def unpack (l : Nat) : (k : Nat) → Bits (blockCount k*l) ≃ Branches l k
  | 0 => castBits (by simp [blockCount])
  | k+1 => by
    let s := blockCount k*l
    let e := unpack l k
    have h : blockCount (k+1)*l = s+(s+s) := by simp [blockCount,s,Nat.add_mul]
    exact (castBits h).trans ((split s (s+s)).trans
      (Equiv.prodCongr e ((split s s).trans (Equiv.prodCongr e e))))

def padded (k l p : Nat) : Bits (blockCount k*l+p) ≃ Branches l k × Bits p :=
  (split (blockCount k*l) p).trans (Equiv.prodCongr (unpack l k) (Equiv.refl _))

def goodEquiv {A B C : Type} (e : A ≃ B × C) (G : B → Prop) :
    {a : A // G (e a).1} ≃ {b : B // G b} × C where
  toFun a := (⟨(e a.val).1,a.property⟩,(e a.val).2)
  invFun q := ⟨e.symm (q.1.val,q.2),by simp [q.1.property]⟩
  left_inv := by rintro ⟨a,ha⟩; apply Subtype.ext; simp
  right_inv := by rintro ⟨⟨b,hb⟩,c⟩; simp

theorem finite_good {B : Type} [Finite B] (l p : Nat) (e : Bits (l+p) ≃ B × Bits p)
    (G : B → Prop) :
    Nat.card {s : Bits (l+p) // G (e s).1} = Nat.card {b : B // G b} * 2^p := by
  rw [Nat.card_congr (goodEquiv e G),Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

theorem padded_bound {B : Type} [Finite B] (l p a : Nat) (e : Bits (l+p) ≃ B × Bits p)
    (G : B → Prop) (h : (2^a-1)*2^l ≤ 2^a*Nat.card {b : B // G b}) :
    (2^a-1)*2^(l+p) ≤ 2^a*Nat.card {s : Bits (l+p) // G (e s).1} := by
  rw [finite_good l p e G,pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

end PEqualNP.Outside.L_meta_32577.Words
namespace PEqualNP.Outside.L_meta_32582.LiftMass

variable {S U T F W : Type*}
def emit (draw : T → S) (lift : S × U ≃ F) (code : F → W) (t : T×U) : W :=
  code (lift (draw t.1,t.2))

/-- A source tape reaching the first component extends in exactly one way
through the independent fair lift to reach the prescribed final witness. -/
def fiber (draw : T → S) (lift : S × U ≃ F) (code : F → W) (inj : Function.Injective code) (f : F) :
    {t : T×U // emit draw lift code t = code f} ≃
      {t : T // draw t = (lift.symm f).1} where
  toFun t := ⟨t.val.1, by
    have h : (draw t.val.1,t.val.2) = lift.symm f := (lift.eq_symm_apply).2 (inj t.property)
    exact congrArg Prod.fst h⟩
  invFun a := ⟨(a.val,(lift.symm f).2),by
    change code (lift (draw a.val,(lift.symm f).2)) = code f
    rw [a.property]
    exact congrArg code (lift.apply_symm_apply f)⟩
  left_inv a := by
    have h : (draw a.val.1,a.val.2) = lift.symm f := (lift.eq_symm_apply).2 (inj a.property)
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Prod.snd h).symm
  right_inv a := by apply Subtype.ext; rfl

theorem window (draw : T → S) (lift : S × U ≃ F) (code : F → W) (inj : Function.Injective code)
    (b : Nat) (base : ∀ s : S,
      (b-1)*Nat.card T ≤ b*Nat.card S*Nat.card {t : T // draw t=s} ∧
      b*Nat.card S*Nat.card {t : T // draw t=s} ≤ (b+1)*Nat.card T) (f : F) :
    (b-1)*Nat.card (T×U) ≤ b*Nat.card F*Nat.card {t : T×U // emit draw lift code t=code f} ∧
    b*Nat.card F*Nat.card {t : T×U // emit draw lift code t=code f} ≤ (b+1)*Nat.card (T×U) := by
  have size : Nat.card F = Nat.card S * Nat.card U := by
    rw [← Nat.card_prod]
    exact Nat.card_congr lift.symm
  have count := Nat.card_congr (fiber draw lift code inj f)
  rw [count,size,Nat.card_prod]
  obtain ⟨lo,hi⟩ := base (lift.symm f).1
  constructor
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (Nat.card U) lo
  · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (Nat.card U) hi

end PEqualNP.Outside.L_meta_32582.LiftMass
namespace PEqualNP.Outside.Flat32582
open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.L_meta_32577.Words
open PEqualNP.Outside.L_meta_32582

def headBit : Bits 1 ≃ Bool where
  toFun f := f 0
  invFun b := fun _ => b
  left_inv f := by funext i; exact congrArg f (Subsingleton.elim _ _)
  right_inv _ := rfl

def block (w : Nat) : Bits (w+1) ≃ Bool × Bits w :=
  (castBits (Nat.add_comm w 1)).trans ((split 1 w).trans
    (Equiv.prodCongr headBit (Equiv.refl _)))

def unpackWalk (w : Nat) : (t : Nat) → Bits (t*(w+1)) ≃ Tape (Bits w) t
  | 0 => {
      toFun := fun _ => PUnit.unit
      invFun := fun _ i => Fin.elim0 (Fin.cast (by simp) i)
      left_inv := fun f => by funext i; exact Fin.elim0 (Fin.cast (by simp) i)
      right_inv := fun _ => rfl }
  | t+1 => (castBits (Nat.succ_mul t (w+1))).trans
      ((split (t*(w+1)) (w+1)).trans ((Equiv.prodCongr (unpackWalk w t) (block w)).trans
        (Equiv.prodComm _ _)))

def unpackLift (w t k p : Nat) :
    Bits (t*(w+1)+k+p) ≃ (Tape (Bits w) t × Bits k) × Bits p :=
  (split (t*(w+1)+k) p).trans (Equiv.prodCongr ((split (t*(w+1)) k).trans
    (Equiv.prodCongr (unpackWalk w t) (Equiv.refl _))) (Equiv.refl _))

theorem whole {S F W : Type} [Finite S] [Finite F] (w t k p b : Nat)
    (draw : Tape (Bits w) t → S) (lift : S × Bits k ≃ F)
    (code : F → W) (inj : Function.Injective code)
    (base : ∀ s, (b-1)*Nat.card (Tape (Bits w) t) ≤
       b*Nat.card S*Nat.card {q // draw q=s} ∧
       b*Nat.card S*Nat.card {q // draw q=s} ≤ (b+1)*Nat.card (Tape (Bits w) t)) (f : F) :
    let ell := t*(w+1)+k+p
    let emit := fun q => LiftMass.emit draw lift code ((unpackLift w t k p) q).1
    (b-1)*2^ell ≤ b*Nat.card F*Nat.card {q : Bits ell // emit q=code f} ∧
      b*Nat.card F*Nat.card {q : Bits ell // emit q=code f} ≤ (b+1)*2^ell := by
  dsimp only
  let s := t*(w+1)+k
  let R := Tape (Bits w) t × Bits k
  let G := fun q : R => LiftMass.emit draw lift code q=code f
  have count := finite_good s p (unpackLift w t k p) G
  have cardR : Nat.card R=2^s := by
    have e : Bits s ≃ R := (split (t*(w+1)) k).trans
      (Equiv.prodCongr (unpackWalk w t) (Equiv.refl _))
    rw [Nat.card_congr e.symm]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨lo,hi⟩ := LiftMass.window draw lift code inj b base f
  change (b-1)*Nat.card R ≤ b*Nat.card F*Nat.card {q : R // G q} at lo
  change b*Nat.card F*Nat.card {q : R // G q} ≤ (b+1)*Nat.card R at hi
  rw [cardR] at lo hi
  change (b-1)*2^(s+p)≤b*Nat.card F*Nat.card {q : Bits (s+p) // G ((unpackLift w t k p) q).1} ∧ _
  rw [count,pow_add]
  constructor
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^p) lo
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^p) hi

theorem degree (P m b w d k : Nat) (hp : 4≤P) (hm : m+1≤P^2)
    (hb : b≤P) (hw : w≤m+1) (hd : d≤2*(m+1)) (hk : k≤P) :
    (4*d*((3*m)^2*(m+1)^7)*(2*(2*m)+2*b))*(w+1)+k ≤ P^29 := by
  have sq : P≤P^2 := by nlinarith
  have m2 : m≤P^2 := by omega
  have d2 : d≤2*P^2 := by omega
  have w2 : w+1≤2*P^2 := by omega
  have b2 : 2*(2*m)+2*b≤6*P^2 := by omega
  have up : (4*d*((3*m)^2*(m+1)^7)*(2*(2*m)+2*b))*(w+1) ≤
      (4*(2*P^2)*((3*P^2)^2*(P^2)^7)*(6*P^2))*(2*P^2) := by gcongr
  have eq : (4*(2*P^2)*((3*P^2)^2*(P^2)^7)*(6*P^2))*(2*P^2)=864*P^24 := by ring
  rw [eq] at up
  have pk : P≤P^24 := by
    calc P=P^1 := by simp
         _ ≤ P^24 := Nat.pow_le_pow_right (by omega) (by omega)
  have mult : 865≤P^5 := by
    have h := Nat.pow_le_pow_left hp 5
    norm_num at h
    omega
  calc
    _ ≤ 865*P^24 := by omega
    _ ≤ P^5*P^24 := Nat.mul_le_mul_right _ mult
    _ = P^29 := by ring
end PEqualNP.Outside.Flat32582
namespace PEqualNP.Outside.Flat32582
open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.L_meta_32577.Words

theorem originalCast {r s : Nat} (eq : r=s) (word : Bits r) :
    List.ofFn (castBits eq word)=List.ofFn word := by cases eq; rfl

theorem splitChronological (r s : Nat) (word : Bits (r+s)) :
    List.ofFn (split r s word).1 ++ List.ofFn (split r s word).2=List.ofFn word := by
  rw [←List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

theorem blockChronological (w : Nat) (word : Bits (w+1)) :
    (block w word).1 :: List.ofFn (block w word).2=List.ofFn word := by
  let q := castBits (Nat.add_comm w 1) word
  have h := splitChronological 1 w q
  have one (u : Bits 1) : List.ofFn u=[u 0] := by simp [List.ofFn_succ]
  rw [one,List.singleton_append] at h
  exact h.trans (originalCast _ _)

def flatten (w : Nat) : (t : Nat) → Tape (Bits w) t → List Bool
  | 0,_ => []
  | t+1,q => flatten w t q.2 ++ q.1.1::List.ofFn q.1.2

theorem physicalOrder (w t : Nat) (word : Bits (t*(w+1))) :
    flatten w t (unpackWalk w t word)=List.ofFn word := by
  induction t with
  | zero => simp [flatten]
  | succ t ih =>
    let q := castBits (Nat.succ_mul t (w+1)) word
    let p := split (t*(w+1)) (w+1) q
    change flatten w t (unpackWalk w t p.1) ++ (block w p.2).1::List.ofFn (block w p.2).2=_
    rw [ih,blockChronological]
    exact (splitChronological _ _ q).trans (originalCast _ _)
end PEqualNP.Outside.Flat32582
namespace PEqualNP.Outside.Register32582
open PEqualNP.Outside.Step32582 PEqualNP.Outside.Sweep32577 PEqualNP.Outside.Matching32582
open PEqualNP.Outside.L_meta_32582.Writer PEqualNP.Outside.L_meta_32582.Writer.Walk
open PEqualNP.Outside.L_meta_32582.Writer.Lib.Universal
open PEqualNP.Outside.Sampler32582 PEqualNP.Outside.Flat32582
open PEqualNP.Outside.L_meta_32582
variable {m : Nat} {V : Type} [DecidableEq V]

def flags (d : Fin m→V×V) (s : State d) : List Bool :=
  List.ofFn fun i : Fin m => decide (i∈s.val)

def packed (m : Nat) (adj current rest : List Bool) : List Bool :=
  pairB (pairB (pairB [] (un m)) adj) (current++rest)

def actualMatrix (d : Fin m→V×V) : List Bool :=
  List.ofFn fun k : Fin (m*m) =>
    if h : k.val/m<m ∧ k.val%m<m then
      decide ((⟨k.val%m,h.2⟩ : Fin m)∈adjacent d ⟨k.val/m,h.1⟩) else false

theorem actualRead (d : Fin m→V×V) (i j : Fin m) :
    (actualMatrix d).getD (i.val*m+j.val) false=decide (j∈adjacent d i) := by
  have hm : 0<m := Nat.zero_lt_of_lt i.isLt
  have h : i.val*m+j.val < m*m := by
    calc
      i.val*m+j.val < i.val*m+m := Nat.add_lt_add_left j.isLt _
      _ = (i.val+1)*m := by ring
      _ ≤ m*m := Nat.mul_le_mul_right m i.isLt
  have a : (i.val*m+j.val)/m=i.val := by
    rw [Nat.mul_comm i.val m,Nat.mul_add_div hm,Nat.div_eq_of_lt j.isLt,add_zero]
  have b : (i.val*m+j.val)%m=j.val := by
    rw [Nat.mul_comm i.val m,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  rw [actualMatrix,List.getD_eq_getElem _ _ (by simpa using h),List.getElem_ofFn]
  simp only [a,b,i.isLt,j.isLt,and_self,dif_pos]

theorem oneWord (d : Fin m→V×V) (s : State d) (coin : Bool)
    (addr : Fin (physicalWidth m)→Bool) (tail : List Bool) :
    step (packed m (actualMatrix d) (flags d s) (coin::(List.ofFn addr++tail))) =
    packed m (actualMatrix d)
      (flags d (TapeStep.lazyAction (slot d (binaryTag m)) (coin,addr) s)) tail := by
  classical
  let word := coin::(List.ofFn addr++tail)
  have l : (flags d s).length=m := by simp [flags]
  have A (i : Fin m) : (flags d s++word).getD i.val false = decide (i∈s.val) := by
    rw [List.getD_eq_getElem _ _ (by simp [l]; omega),
      List.getElem_append_left (by simpa only [l] using i.isLt)]
    simp [flags]
  have result := encodedStep m (actualMatrix d) (flags d s) word l
  have doneTail : word.drop ((q48 (un m)).length+1)=tail := by
    change (List.ofFn addr++tail).drop (physicalWidth m)=tail
    simpa using List.drop_left (List.ofFn addr) tail
  have doneFlags : (List.range m).map (fun j =>
      stepBit m (actualMatrix d) (flags d s++word) word (q48 (un m)) (un j)) =
      flags d (TapeStep.lazyAction (slot d (binaryTag m)) (coin,addr) s) := by
    apply List.ext_getElem
    · simp [flags]
    · intro j hj hk
      have idx : j<m := by simpa using hj
      simp only [List.getElem_map,List.getElem_range,flags,List.getElem_ofFn]
      have z := physicalMove d s ⟨j,idx⟩ coin addr tail
        (actualMatrix d) (flags d s++word) A (actualRead d ⟨j,idx⟩)
      cases coin <;> simpa only [TapeStep.lazyAction,Equiv.refl_apply,ite_false,ite_true,
        Bool.false_eq_true,reduceCtorEq,flags] using z
  change step (packed m (actualMatrix d) (flags d s) word)=_
  rw [packed,result,doneTail,doneFlags]
  rfl

theorem runWords (d : Fin m→V×V) (s : State d) (t : Nat)
    (q : Tape (Fin (physicalWidth m)→Bool) t) (tail : List Bool) :
    step^[t] (packed m (actualMatrix d) (flags d s) (flatten (physicalWidth m) t q++tail)) =
      packed m (actualMatrix d) (flags d (draw (slot d (binaryTag m)) s t q)) tail := by
  induction t generalizing tail with
  | zero => simp [draw,flatten]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    change step (step^[t] (packed m (actualMatrix d) (flags d s)
      ((flatten (physicalWidth m) t q.2 ++ q.1.1::List.ofFn q.1.2)++tail)))=_
    rw [List.append_assoc,ih]
    exact oneWord d _ _ _ tail

end PEqualNP.Outside.Register32582
namespace PEqualNP.Outside.Accept32577
open PEqualNP.Outside.L_meta_32582.Writer PEqualNP.Outside.L_meta_32582.Writer.Walk
open PEqualNP.Outside.L_meta_32582.Writer.Lib.Universal PEqualNP.Outside.L_meta_32582.Writer.Lib.Machines
open PEqualNP.Outside.Register32582 PEqualNP.Outside.Matching32582 PEqualNP.Outside.Sampler32582
open PEqualNP.Outside.Flat32582

def frame (m t : Nat) (adj : Bits) := pairB (un t) (pairB (pairB [] (un m)) adj)
def fuel (z : Bits) := (unpairB (unpairB z).1).1
def ctx (z : Bits) := (unpairB (unpairB z).1).2
def width (z : Bits) := (unpairB (unpairB (ctx z)).1).2
def initial (z : Bits) := pairB (ctx z) (blank (width z) ++ (unpairB z).2)
def answer (z : Bits) := flagNot (bitAt [] (unpairB z).2)
def accept (z : Bits) := answer (step^[(fuel z).length] (initial z))

theorem accept_cpt : CPTs accept := by
  have f := cpt_comp cpt_unpairB1 cpt_unpairB1
  have c := cpt_comp cpt_unpairB1 cpt_unpairB2
  have w := cpt_comp (cpt_comp c cpt_unpairB1) cpt_unpairB2
  have ini := cpt_pairB2 c (cpt_app2 (cpt_comp w cpt_blank) cpt_unpairB2)
  have run := q18 1 step_cpt (fun z => by simp [step,unpairB_pairB]) step_growth f ini
  have ender := cpt_comp (call₂ bitAt_cpt (cpt_const []) cpt_unpairB2) q138
  have complete := cpt_comp run ender
  exact complete

theorem initial_law {m : Nat} {V : Type} [DecidableEq V] (d : Fin m→V×V) (t : Nat) (word : Bits) :
    initial (pairB (frame m t (actualMatrix d)) word) = packed m (actualMatrix d) (flags d (zero d)) word := by
  have b : blank (un m) = flags d (zero d) := by
    apply List.ext_getElem
    · simp [blank,flags]
    · intro i hi hj
      simp [blank,un,flags,zero]
  simp [initial,ctx,width,frame,unpairB_pairB,packed,b]

theorem first_law {m : Nat} (hm : 0<m) {V : Type} [DecidableEq V]
    (d : Fin m→V×V) (s : State d) (tail : Bits) :
    answer (packed m (actualMatrix d) (flags d s) tail) ≠ [] ↔ (⟨0,hm⟩:Fin m) ∉ s.val := by
  have read : ((flags d s)++tail)[0]?.getD false = decide ((⟨0,hm⟩:Fin m) ∈ s.val) := by
    simp [flags,List.getD_eq_getElem?_getD, List.getElem?_append_left,hm]
  simp [answer,packed,unpairB_pairB,bitAt_spec,read,flagNot,flag,sel]

theorem actual {m : Nat} (hm : 0<m) {V : Type} [DecidableEq V]
    (d : Fin m→V×V) (t : Nat) (q : Tape (Fin (physicalWidth m)→Bool) t) :
    accept (pairB (frame m t (actualMatrix d)) (flatten (physicalWidth m) t q)) ≠ [] ↔
      (⟨0,hm⟩:Fin m) ∉ (draw (slot d (binaryTag m)) (zero d) t q).val := by
  have count : (fuel (pairB (frame m t (actualMatrix d)) (flatten (physicalWidth m) t q))).length=t := by
    simp [fuel,frame,unpairB_pairB]
  unfold accept
  rw [count,initial_law]
  simpa only [List.append_nil,runWords] using
    (show answer (step^[t] (packed m (actualMatrix d) (flags d (zero d)) (flatten (physicalWidth m) t q++[]))) ≠ [] ↔ _ by
      rw [runWords]; exact first_law hm d _ [])
end PEqualNP.Outside.Accept32577

namespace PEqualNP.Outside.Trials32577
open PEqualNP.Outside.L_meta_32582.Writer.Lib.Machines
open PEqualNP.Outside.L_meta_32582.Writer
open PEqualNP.Outside.L_meta_32582.Writer.Lib.Universal

def packet (width tape : Bits → Bits) (z : Bits) :=
  let input := (unpairB z).1
  let i := (unpairB z).2
  pairB input (takeN (width input) (dropN' (mulU i (width input)) (tape input)))

theorem packet_cpt {width tape : Bits→Bits} (w : CPTs width) (t : CPTs tape) :
    CPTs (packet width tape) :=
  cpt_pairB2 cpt_unpairB1 (q24 (cpt_comp cpt_unpairB1 w)
    (cpt_dropN' (q42 cpt_unpairB2 (cpt_comp cpt_unpairB1 w)) (cpt_comp cpt_unpairB1 t)))

def hitWord (width tape rolls accept : Bits→Bits) (x : Bits) : Bits :=
  boundedMap (fun z => sel (accept (packet width tape z)) [] [true]) [true] x (rolls x)

theorem hitFast {width tape rolls accept : Bits→Bits}
    (w : CPTs width) (t : CPTs tape) (r : CPTs rolls) (a : CPTs accept) : CPTs (hitWord width tape rolls accept) :=
  boundedMap_cpt (cpt_sel (cpt_comp (packet_cpt w t) a) (cpt_const []) (cpt_const [true]))
    (cpt_const [true]) cpt_id r

theorem hitEq (width tape rolls accept : Bits→Bits) (x : Bits) :
    hitWord width tape rolls accept x =
     (List.range (rolls x).length).flatMap (fun i =>
       if accept (pairB x (((tape x).drop (i*(width x).length)).take (width x).length))=[] then [] else [true]) := by
  unfold hitWord
  rw [boundedMap_spec]
  apply congrArg (List.flatMap · (List.range (rolls x).length))
  funext i
  simp only [packet,unpairB_pairB,q12,q40,mulU,un_length,sel]
  split <;> rfl

def clipWord (rolls hits : Bits → Bits) (x : Bits) : Bits :=
  let four := mulU (un 4) (hits x)
  sel (flagLt (rolls x) four) (rolls x) four

theorem clipFast {rolls hits : Bits→Bits} (r : CPTs rolls) (h : CPTs hits) : CPTs (clipWord rolls hits) :=
  cpt_sel (call₂ flagLt_cpt r (q42 (cpt_const _) h)) r (q42 (cpt_const _) h)

theorem clipSize (rolls hits : Bits → Bits) (x : Bits) :
    (clipWord rolls hits x).length = max (rolls x).length (4*(hits x).length) := by
  dsimp only [clipWord]
  rw [flagLt_spec]
  simp only [mulU,un_length]
  by_cases cmp : (rolls x).length < 4*(hits x).length
  · simp [cmp,flag,sel,max_eq_right (Nat.le_of_lt cmp),un_length]
  · simp [cmp,flag,sel,max_eq_left (Nat.le_of_not_gt cmp),un_length]

theorem physical {width tape rolls accept : Bits→Bits}
    (w : CPTs width) (t : CPTs tape) (r : CPTs rolls) (a : CPTs accept) :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x)
      (clipWord rolls (hitWord width tape rolls accept)), ∀ i, Finite (M.tm.Γ i) :=
  cpt_to_fast (clipFast r (hitFast w t r a))
end PEqualNP.Outside.Trials32577

namespace PEqualNP.Outside.Accept32577
open PEqualNP.Outside.L_meta_32582.Writer PEqualNP.Outside.Trials32577
open PEqualNP.Outside.L_meta_32582.Writer.Lib.Universal

theorem physicalTrials {width tape rolls : Bits→Bits}
    (w : CPTs width) (t : CPTs tape) (r : CPTs rolls) :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x)
      (clipWord rolls (hitWord width tape rolls accept)), ∀ i, Finite (M.tm.Γ i) :=
  physical w t r accept_cpt
end PEqualNP.Outside.Accept32577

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

namespace PEqualNP.Outside.L_meta_32582.Core

theorem bank_length {α β : Type*} (rows : List α) (bank : α → List β) (width : ℕ)
    (h : ∀ a ∈ rows, (bank a).length = width) : (rows.flatMap bank).length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, h a (by simp), ih (fun b hb => h b (by simp [hb])),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem bank_skip {α β : Type*} (rows : List α) (bank : α → List β) (width : ℕ)
    (h : ∀ a ∈ rows, (bank a).length = width) (tail : List β) :
    (rows.flatMap bank ++ tail).drop (rows.length * width) = tail := by
  rw [← bank_length rows bank width h]
  simp

theorem bank_access {α β : Type*} (rows : List α) (bank : α → List β) (width : ℕ)
    (h : ∀ a ∈ rows, (bank a).length = width) (tail : List β) (z : β) :
    ∀ (i j : ℕ) (hi : i < rows.length), j < width →
      (rows.flatMap bank ++ tail).getD (i * width + j) z = (bank rows[i]).getD j z := by
  induction rows with
  | nil => intro i j hi hj; simp at hi
  | cons a as ih =>
    intro i j hi hj
    have ha : (bank a).length = width := h a (by simp)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.append_assoc, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by omega)
    | succ i =>
      have bound : i < as.length := by simpa using hi
      have cut : (i+1)*width + j - (bank a).length = i*width+j := by rw [Nat.succ_mul, ha]; omega
      simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [Nat.succ_mul, ha]; omega), cut]
      exact ih (fun b hb => h b (by simp [hb])) i j bound hj

def bankBits {n : ℕ} (R : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun i => decide (i ∈ R)

theorem bankBits_get {n : ℕ} (R : Finset (Fin n)) (i : Fin n) :
    (bankBits R).getD i false = decide (i ∈ R) := by
  simp [bankBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i.isLt]

end PEqualNP.Outside.L_meta_32582.Core
namespace PEqualNP.Outside.L_meta_32582.Writer

open Lib.Universal
open PEqualNP.Outside.L_meta_32582.Core
open scoped Classical

def negativeBank {n : ℕ} (z : Finset (Fin n) × Finset (Fin n)) : Bits :=
  bankBits z.1 ++ bankBits z.2

def endBanks {n : ℕ} (X : Finset (Fin n)) (side : Fin n → Bool) (Y : Finset (Fin n)) : Bits :=
  bankBits X ++ List.ofFn side ++ bankBits Y

def packedNegative {n : ℕ} (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits) : Bits :=
  rawHeader neg.length ++ (neg.flatMap negativeBank ++ tail)

def packedRows {n : ℕ} (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits) : Bits :=
  rawHeader pos.length ++ (pos.flatMap bankBits ++ packedNegative neg tail)

def packedInput {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits) : Bits :=
  rawHeader s ++ (rawHeader n ++ packedRows pos neg tail)

theorem bankBits_length {n : ℕ} (R : Finset (Fin n)) : (bankBits R).length = n := by
  simp [bankBits]

theorem negativeBank_length {n : ℕ} (z : Finset (Fin n) × Finset (Fin n)) :
    (negativeBank z).length = n+n := by simp [negativeBank, bankBits_length]

theorem parsedFields {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits) (input : Expr) (env : Bits)
    (eq : input.run env = packedInput s pos neg tail) :
    (readS input).run env = un s ∧ (readN input).run env = un n ∧
    (readP input).run env = un pos.length ∧
    (readPB input).run env = pos.flatMap bankBits ++ packedNegative neg tail ∧
    (readQ input).run env = un neg.length ∧ (readQB input).run env = neg.flatMap negativeBank ++ tail ∧
    (afterRows input).run env = tail := by
  have ns : (readS input).run env = un s := by
    simp only [readS, Expr.run, eq, packedInput, hd_header]
  have nn : (readN input).run env = un n := by
    simp only [readN, Expr.run, eq, packedInput, strip_header, hd_header]
  have np : (readP input).run env = un pos.length := by
    simp only [readP, Expr.run, eq, packedInput, strip_header, packedRows, hd_header]
  have bp : (readPB input).run env = pos.flatMap bankBits ++ packedNegative neg tail := by
    simp only [readPB, Expr.run, eq, packedInput, packedRows, strip_header]
  have nh : (negHeader input).run env = packedNegative neg tail := by
    simp only [negHeader, Expr.run, q40, np, nn, bp, mulU, un_length]
    exact bank_skip pos bankBits n (fun R _ => bankBits_length R) (packedNegative neg tail)
  have nq : (readQ input).run env = un neg.length := by
    simp only [readQ, Expr.run, nh, packedNegative, hd_header]
  have bq : (readQB input).run env = neg.flatMap negativeBank ++ tail := by
    simp only [readQB, Expr.run, nh, packedNegative, strip_header]
  have endEq : (afterRows input).run env = tail := by
    simp only [afterRows, Expr.run, q40, mulU, un_length, List.length_append, nq, nn, bq]
    exact bank_skip neg negativeBank (n+n) (fun z _ => negativeBank_length z) tail
  exact ⟨ns,nn,np,bp,nq,bq,endEq⟩

def truth (e : Expr) (env : Bits) : Prop := e.run env ≠ []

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

theorem getD_drop_index (l : Bits) (a b : ℕ) :
    (l.drop a).getD b false = l.getD (a+b) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

theorem posGet {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits)
    (input row idx : Expr) (env : Bits) (r : Fin pos.length) (i : Fin n)
    (word : input.run env = packedInput s pos neg tail)
    (rval : row.run env = un r) (ival : idx.run env = un i) :
    truth (idx.get (posBank input row)) env ↔ i ∈ pos[r] := by
  obtain ⟨_, nn, _, pb, _, _, _⟩ := parsedFields s pos neg tail input env word
  rw [truth_get]
  simp only [posBank, Expr.run, q40, getD_drop_index, mulU, rval, ival, nn, pb, un_length]
  rw [bank_access pos bankBits n (fun R _ => bankBits_length R) _ _ _ _ r.isLt i.isLt,
    bankBits_get, decide_eq_true_eq]
  rfl

theorem negGet {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) (tail : Bits)
    (input row idx : Expr) (env : Bits) (r : Fin neg.length) (i : Fin n)
    (word : input.run env = packedInput s pos neg tail)
    (rval : row.run env = un r) (ival : idx.run env = un i) :
    (truth (idx.get (negA input row)) env ↔ i ∈ neg[r].1) ∧
    (truth (idx.get (negB input row)) env ↔ i ∈ neg[r].2) := by
  obtain ⟨_, nn, _, _, _, qb, _⟩ := parsedFields s pos neg tail input env word
  have access (j : ℕ) (hj : j < n+n) :=
    bank_access neg negativeBank (n+n) (fun z _ => negativeBank_length z) tail false r j r.isLt hj
  constructor
  · rw [truth_get]
    simp only [negA, Expr.run, q40, getD_drop_index, mulU, rval, ival, nn, qb, List.length_append, un_length]
    rw [access _ (by omega), negativeBank, List.getD_append _ _ _ _ (by simpa [bankBits_length] using i.isLt),
      bankBits_get, decide_eq_true_eq]
    rfl
  · rw [truth_get]
    simp only [negB, negA, Expr.run, q40, getD_drop_index, mulU, rval, ival, nn, qb, List.length_append, un_length]
    rw [access _ (by omega), negativeBank,
      List.getD_append_right _ _ _ _ (by rw [bankBits_length]; omega), bankBits_length, Nat.add_sub_cancel_left,
      bankBits_get, decide_eq_true_eq]
    rfl

end PEqualNP.Outside.L_meta_32582.Writer
namespace PEqualNP.Outside.L_meta_32582.Writer

open Lib.Universal PEqualNP.Outside.L_meta_32582.Core
open scoped Classical
theorem outer_run (e : Expr) (env extra : Bits) : e.outer.run (pairB env extra) = e.run env := by
  simp only [Expr.run, unpairB_pairB]
theorem arg_run (env extra : Bits) : Expr.arg.run (pairB env extra) = extra := by
  simp only [Expr.run, unpairB_pairB]

end PEqualNP.Outside.L_meta_32582.Writer
namespace PEqualNP.Outside.L_meta_32582.Comb

open PEqualNP.Outside.L_meta_32582

def pairsL (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap (fun i =>
    ((List.finRange k).filter (fun j => decide (i < j))).map (fun j => (i,j)))

theorem mem_pairsL {k : ℕ} (z : Fin k × Fin k) : z ∈ pairsL k ↔ z.1 < z.2 := by
  rcases z with ⟨i, j⟩
  simp [pairsL]


end PEqualNP.Outside.L_meta_32582.Comb
namespace PEqualNP.Outside.L_meta_32582.Writer

open Lib.Universal

theorem takeN_short (cap x : Bits) (h : x.length ≤ cap.length) : takeN cap x = x := by
  rw [q12]; exact List.take_of_length_le h

theorem map_run (cap cnt body : Expr) (env : Bits) :
    (Expr.map cap cnt body).run env = (List.range (cnt.run env).length).flatMap
      (fun i => takeN (cap.run env) (body.run (pairB env (un i)))) := by
  simp only [Expr.run, boundedMap_spec]

def IsFlag (e : Expr) : Prop := ∀ env, e.run env = [] ∨ e.run env = [true]

theorem sel_cases (f a b : Bits) (ha : a = [] ∨ a = [true]) (hb : b = [] ∨ b = [true]) :
    sel f a b = [] ∨ sel f a b = [true] := by
  unfold sel; split_ifs <;> assumption

theorem isFlag_lt (a b : Expr) : IsFlag (a.lt b) := by
  intro env
  simp only [Expr.run, flagLt, flagNot]
  exact sel_cases _ _ _ (Or.inr rfl) (Or.inl rfl)

theorem isFlag_get (a b : Expr) : IsFlag (a.get b) := by
  intro env
  simp only [Expr.run, bitAt, q17]
  split <;> simp

theorem isFlag_and (a b : Expr) : IsFlag (a.band b) := by
  intro env
  simp only [Expr.run, flagAnd]
  exact sel_cases _ _ _ (Or.inl rfl) (sel_cases _ _ _ (Or.inl rfl) (Or.inr rfl))

theorem isFlag_run {e : Expr} (h : IsFlag e) (env : Bits) :
    e.run env = flag (decide (e.run env ≠ [])) := by
  rcases h env with h' | h' <;> rw [h'] <;> rfl

theorem flag_length_le (b : Bool) : (flag b).length ≤ 1 := by cases b <;> simp [flag]

theorem flatMap_flag {α : Type*} (l : List α) (g : α → Bool) :
    l.flatMap (fun a => flag (g a)) = un (l.filter g).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases g a <;> simp [flag, un, List.replicate_succ]

theorem map_flags (cnt body : Expr) (hb : IsFlag body) (env : Bits) :
    (Expr.map (.lit [true]) cnt body).run env =
      un ((List.range (cnt.run env).length).filter
        (fun i => decide (body.run (pairB env (un i)) ≠ []))).length := by
  rw [map_run, ← flatMap_flag]
  apply List.flatMap_congr
  intro i _
  have h := isFlag_run hb (pairB env (un i))
  rw [takeN_short _ _ (by rw [h]; exact flag_length_le _)]
  exact h

theorem run_eq_flag_of_truth {e : Expr} (hf : IsFlag e) (env : Bits) (P : Prop) [Decidable P]
    (h : truth e env ↔ P) : e.run env = flag (decide P) := by
  rcases hf env with h' | h'
  · have hP : ¬ P := fun hp => (h.mpr hp) h'
    rw [h', decide_eq_false hP]; rfl
  · have hP : P := h.mp (by unfold truth; rw [h']; simp)
    rw [h', decide_eq_true hP]; rfl

end PEqualNP.Outside.L_meta_32582.Writer
namespace PEqualNP.Outside.L_meta_32582.Comb

theorem count_range_lt (n m : ℕ) : ((List.range n).filter (fun i => decide (i < m))).length = min n m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < m
    · simp [h]; omega
    · simp [h]; omega

theorem flatMap_ite_nil {α β : Type*} (l : List α) (p : α → Bool) (G : α → List β) :
    l.flatMap (fun a => if p a then G a else []) = (l.filter p).flatMap G := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases p a <;> simp

theorem pairs_flatMap {β : Type*} (k : ℕ) (F : Fin k × Fin k → List β) :
    (List.finRange k).flatMap (fun i => (List.finRange k).flatMap (fun j => if i < j then F (i,j) else [])) =
      (pairsL k).flatMap F := by
  rw [pairsL, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  rw [List.flatMap_map, ← flatMap_ite_nil]
  apply List.flatMap_congr
  intro j _
  by_cases h : i < j <;> simp [h]

theorem flatMap_range_fin {β : Type*} (k : ℕ) (F : ℕ → List β) :
    (List.range k).flatMap F = (List.finRange k).flatMap (fun i => F i.val) := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (c : ℕ) (h : ∀ a ∈ l, (f a).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

end PEqualNP.Outside.L_meta_32582.Comb

namespace PEqualNP.Outside.L_meta_32582.Writer

open Lib.Universal Comb

theorem map2_run (Cout Cin cnt body : Expr) (env : Bits) (n : ℕ) (hcnt : cnt.run env = un n)
    (hin : ∀ i j, i < n → j < n →
      (body.run (pairB (pairB env (un i)) (un j))).length ≤ (Cin.run (pairB env (un i))).length)
    (hout : ∀ i, i < n → ((List.range n).flatMap
      (fun j => body.run (pairB (pairB env (un i)) (un j)))).length ≤ (Cout.run env).length) :
    (Expr.map Cout cnt (Expr.map Cin cnt.outer body)).run env =
      (List.range n).flatMap (fun i => (List.range n).flatMap
        (fun j => body.run (pairB (pairB env (un i)) (un j)))) := by
  rw [map_run, hcnt, un_length]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [map_run]
  have hc : (cnt.outer.run (pairB env (un i))) = un n := by
    simp only [Expr.run, unpairB_pairB, hcnt]
  rw [hc, un_length]
  have inner : (List.range n).flatMap (fun j => takeN (Cin.run (pairB env (un i)))
      (body.run (pairB (pairB env (un i)) (un j)))) =
      (List.range n).flatMap (fun j => body.run (pairB (pairB env (un i)) (un j))) := by
    apply List.flatMap_congr
    intro j hj
    rw [List.mem_range] at hj
    exact takeN_short _ _ (hin i j hi hj)
  rw [inner]
  exact takeN_short _ _ (hout i hi)

end PEqualNP.Outside.L_meta_32582.Writer
namespace PEqualNP.Outside.L_meta_32582.Gad

open PEqualNP.Outside.L_meta_32582 Comb

section defs

variable {n : ℕ} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

def allowed (i j : Fin n) : Prop := i ≠ j ∧ ∀ z ∈ neg, ¬ (i ∈ z.1 ∧ j ∈ z.1) ∧ ¬ (i ∈ z.2 ∧ j ∈ z.2)

def rank (S : Finset (Fin n)) (z : Fin n) : ℕ := (S.filter (· < z)).card

end defs
end PEqualNP.Outside.L_meta_32582.Gad
namespace PEqualNP.Outside.L_meta_32582.Fo

open PEqualNP.Outside.L_meta_32582 Writer Lib.Universal

inductive Bd | N | P | Q

inductive Fo
  | tt | ff
  | not : Fo → Fo
  | and : Fo → Fo → Fo
  | or : Fo → Fo → Fo
  | ex : Bd → ℕ → Fo → Fo
  | lt : ℕ → ℕ → Fo
  | ltLin : ℕ → ℕ → ℕ → ℕ → Fo
  | eqLin : ℕ → ℕ → ℕ → ℕ → ℕ → Fo
  | twoS : Fo
  | inP : ℕ → ℕ → Fo
  | inA : ℕ → ℕ → Fo
  | inB : ℕ → ℕ → Fo
  | cardP : ℕ → ℕ → Fo
  | cardPP : ℕ → ℕ → ℕ → Fo
  | rankP : ℕ → ℕ → ℕ → Fo
  | rankPP : ℕ → ℕ → ℕ → ℕ → Fo
  | eqRow : ℕ → ℕ → Fo

section sem

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

def bd : Bd → ℕ
  | .N => n
  | .P => pos.length
  | .Q => neg.length

def eval : (ℕ → ℕ) → Fo → Prop
  | _, .tt => True
  | _, .ff => False
  | ν, .not φ => ¬ eval ν φ
  | ν, .and φ ψ => eval ν φ ∧ eval ν ψ
  | ν, .or φ ψ => eval ν φ ∨ eval ν ψ
  | ν, .ex b x φ => ∃ v < bd pos neg b, eval (Function.update ν x v) φ
  | ν, .lt x y => ν x < ν y
  | ν, .ltLin x a b c => ν x < a * n + b * pos.length + c
  | ν, .eqLin x a b c y => ν x + (a * n + b * pos.length + c) = ν y
  | _, .twoS => 2 * s ≤ n
  | ν, .inP i r => ∃ hi : ν i < n, ∃ hr : ν r < pos.length, (⟨ν i, hi⟩ : Fin n) ∈ pos[ν r]
  | ν, .inA i q => ∃ hi : ν i < n, ∃ hq : ν q < neg.length, (⟨ν i, hi⟩ : Fin n) ∈ (neg[ν q]).1
  | ν, .inB i q => ∃ hi : ν i < n, ∃ hq : ν q < neg.length, (⟨ν i, hi⟩ : Fin n) ∈ (neg[ν q]).2
  | ν, .cardP r k => ∃ hr : ν r < pos.length, (pos[ν r]).card = k
  | ν, .cardPP r q k => ∃ hr : ν r < pos.length, ∃ hq : ν q < pos.length, (pos[ν r] ∩ pos[ν q]).card = k
  | ν, .rankP r z k => ∃ hr : ν r < pos.length, ∃ hz : ν z < n, Gad.rank pos[ν r] ⟨ν z, hz⟩ = k
  | ν, .rankPP r q z k => ∃ hr : ν r < pos.length, ∃ hq : ν q < pos.length, ∃ hz : ν z < n,
      Gad.rank (pos[ν r] ∩ pos[ν q]) ⟨ν z, hz⟩ = k
  | ν, .eqRow q r => ∃ hq : ν q < pos.length, ∃ hr : ν r < pos.length, pos[ν q] = pos[ν r]

end sem

def outerN : ℕ → Expr → Expr
  | 0, e => e
  | k+1, e => Expr.outer (outerN k e)

def envOf (input : Bits) : List ℕ → Bits
  | [] => pairB [] input
  | v :: vs => pairB (envOf input vs) (un v)

theorem outerN_run (input : Bits) (e : Expr) : ∀ (k : ℕ) (vs : List ℕ), k ≤ vs.length →
    (outerN k e).run (envOf input vs) = e.run (envOf input (vs.drop k)) := by
  intro k
  induction k with
  | zero => intro vs _; rfl
  | succ k ih =>
    intro vs hk
    cases vs with
    | nil => simp at hk
    | cons v vs =>
      simp only [outerN, Expr.run, envOf, unpairB_pairB, List.drop_succ_cons]
      exact ih vs (by simp at hk; omega)

theorem var_run (input : Bits) (vs : List ℕ) (k : ℕ) (hk : k < vs.length) :
    (outerN k Expr.arg).run (envOf input vs) = un vs[k] := by
  rw [outerN_run input _ k vs hk.le]
  rw [List.drop_eq_getElem_cons hk]
  simp only [envOf, Expr.run, unpairB_pairB]

theorem in_run (input : Bits) (vs : List ℕ) :
    (outerN vs.length Expr.arg).run (envOf input vs) = input := by
  rw [outerN_run input _ _ vs le_rfl, List.drop_length]
  simp only [envOf, Expr.run, unpairB_pairB]

def rep : ℕ → Expr → Expr
  | 0, _ => .lit []
  | k+1, e => (rep k e).append e

def lin (IN : Expr) (a b c : ℕ) : Expr := ((rep a (readN IN)).append (rep b (readP IN))).append (.lit (un c))

def eqE (a b : Expr) : Expr := (a.lt b).bnot.band (b.lt a).bnot

def xorE (a b : Expr) : Expr := (a.band b.bnot).bor (a.bnot.band b)

def bdE (IN : Expr) : Bd → Expr
  | .N => readN IN
  | .P => readP IN
  | .Q => readQ IN

def compile (ctx : List ℕ) : Fo → Expr
  | .tt => .lit [true]
  | .ff => .lit []
  | .not φ => (compile ctx φ).bnot
  | .and φ ψ => (compile ctx φ).band (compile ctx ψ)
  | .or φ ψ => (compile ctx φ).bor (compile ctx ψ)
  | .ex b x φ => (bdE (outerN ctx.length .arg) b).any (compile (x :: ctx) φ)
  | .lt x y => (outerN (ctx.idxOf x) .arg).lt (outerN (ctx.idxOf y) .arg)
  | .ltLin x a b c => (outerN (ctx.idxOf x) .arg).lt (lin (outerN ctx.length .arg) a b c)
  | .eqLin x a b c y =>
      eqE ((outerN (ctx.idxOf x) .arg).append (lin (outerN ctx.length .arg) a b c)) (outerN (ctx.idxOf y) .arg)
  | .twoS => ((readS (outerN ctx.length .arg)).append (readS (outerN ctx.length .arg))).lt
      ((readN (outerN ctx.length .arg)).append (.lit [true]))
  | .inP i r => ((outerN (ctx.idxOf i) .arg).lt (readN (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
        ((outerN (ctx.idxOf i) .arg).get (posBank (outerN ctx.length .arg) (outerN (ctx.idxOf r) .arg))))
  | .inA i q => ((outerN (ctx.idxOf i) .arg).lt (readN (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf q) .arg).lt (readQ (outerN ctx.length .arg))).band
        ((outerN (ctx.idxOf i) .arg).get (negA (outerN ctx.length .arg) (outerN (ctx.idxOf q) .arg))))
  | .inB i q => ((outerN (ctx.idxOf i) .arg).lt (readN (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf q) .arg).lt (readQ (outerN ctx.length .arg))).band
        ((outerN (ctx.idxOf i) .arg).get (negB (outerN ctx.length .arg) (outerN (ctx.idxOf q) .arg))))
  | .cardP r k => ((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      (eqE (.map (.lit [true]) (readN (outerN ctx.length .arg))
        (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg)))) (.lit (un k)))
  | .cardPP r q k => ((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf q) .arg).lt (readP (outerN ctx.length .arg))).band
      (eqE (.map (.lit [true]) (readN (outerN ctx.length .arg))
        ((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg))))) (.lit (un k))))
  | .rankP r z k => ((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf z) .arg).lt (readN (outerN ctx.length .arg))).band
      (eqE (.map (.lit [true]) (readN (outerN ctx.length .arg))
        ((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
          (Expr.arg.lt (outerN (ctx.idxOf z + 1) .arg)))) (.lit (un k))))
  | .rankPP r q z k => ((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf q) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf z) .arg).lt (readN (outerN ctx.length .arg))).band
      (eqE (.map (.lit [true]) (readN (outerN ctx.length .arg))
        (((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg)))).band
          (Expr.arg.lt (outerN (ctx.idxOf z + 1) .arg)))) (.lit (un k)))))
  | .eqRow q r => ((outerN (ctx.idxOf q) .arg).lt (readP (outerN ctx.length .arg))).band
      (((outerN (ctx.idxOf r) .arg).lt (readP (outerN ctx.length .arg))).band
      ((readN (outerN ctx.length .arg)).any
        (xorE (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg)))
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))))).bnot)

def wf : List ℕ → Fo → Bool
  | _, .tt | _, .ff | _, .twoS => true
  | ctx, .not φ => wf ctx φ
  | ctx, .and φ ψ | ctx, .or φ ψ => wf ctx φ && wf ctx ψ
  | ctx, .ex _ x φ => !(ctx.contains x) && wf (x :: ctx) φ
  | ctx, .lt x y | ctx, .eqLin x _ _ _ y | ctx, .inP x y | ctx, .inA x y | ctx, .inB x y
  | ctx, .cardPP x y _ | ctx, .rankP x y _ | ctx, .eqRow x y => ctx.contains x && ctx.contains y
  | ctx, .ltLin x _ _ _ | ctx, .cardP x _ => ctx.contains x
  | ctx, .rankPP x y z _ => ctx.contains x && ctx.contains y && ctx.contains z

end PEqualNP.Outside.L_meta_32582.Fo

namespace PEqualNP.Outside.L_meta_32582.Fo

open PEqualNP.Outside.L_meta_32582 Writer Lib.Universal

theorem rep_length (e : Expr) (env : Bits) : ∀ k, ((rep k e).run env).length = k * (e.run env).length
  | 0 => by simp [rep, Expr.run]
  | k+1 => by simp only [rep, Expr.run, List.length_append, rep_length e env k]; ring

theorem truth_eqE (a b : Expr) (env : Bits) : truth (eqE a b) env ↔ (a.run env).length = (b.run env).length := by
  rw [eqE, truth_and, truth_not, truth_not, truth_lt, truth_lt]; omega

theorem truth_xorE (a b : Expr) (env : Bits) : truth (xorE a b) env ↔ ¬ (truth a env ↔ truth b env) := by
  rw [xorE, truth_or, truth_and, truth_and, truth_not, truth_not]; tauto

theorem count_filter_fin {n : ℕ} (S : Finset (Fin n)) (p : ℕ → Bool)
    (hp : ∀ i (h : i < n), p i = decide ((⟨i, h⟩ : Fin n) ∈ S)) :
    ((List.range n).filter p).length = S.card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  refine Finset.card_bij (fun i hi => ⟨i, by simp at hi; exact hi.1⟩) ?_ ?_ ?_
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    have h2 := hi.2
    rw [hp i hi.1] at h2
    exact of_decide_eq_true h2
  · intro a _ b _ h; simpa using h
  · intro x hx
    refine ⟨x.val, ?_, rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨x.isLt, by rw [hp x.val x.isLt]; simpa using hx⟩

section ok

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
  (tail : Bits)

theorem var_ctx (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (x : ℕ) (hx : x ∈ ctx) :
    (outerN (ctx.idxOf x) Expr.arg).run (envOf input (ctx.map ν)) = un (ν x) := by
  have hl : ctx.idxOf x < (ctx.map ν).length := by simpa using List.idxOf_lt_length_of_mem hx
  rw [var_run input _ _ hl, List.getElem_map, List.getElem_idxOf]

theorem var_ctx1 (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (i x : ℕ) (hx : x ∈ ctx) :
    (outerN (ctx.idxOf x + 1) Expr.arg).run (envOf input (i :: ctx.map ν)) = un (ν x) := by
  have hl : ctx.idxOf x + 1 < (i :: ctx.map ν).length := by simpa using List.idxOf_lt_length_of_mem hx
  rw [var_run input _ _ hl]
  simp [List.getElem_idxOf]

theorem in_ctx (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) :
    (outerN ctx.length Expr.arg).run (envOf input (ctx.map ν)) = input := by
  have := in_run input (ctx.map ν)
  rwa [List.length_map] at this

theorem in_ctx1 (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (i : ℕ) :
    (outerN (ctx.length + 1) Expr.arg).run (envOf input (i :: ctx.map ν)) = input := by
  have := in_run input (i :: ctx.map ν)
  rwa [List.length_cons, List.length_map] at this

end ok

end PEqualNP.Outside.L_meta_32582.Fo

namespace PEqualNP.Outside.L_meta_32582.Fo

open PEqualNP.Outside.L_meta_32582 Writer Lib.Universal

section ok2

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
  (tail : Bits)

theorem contains_mem {ctx : List ℕ} {x : ℕ} (h : ctx.contains x = true) : x ∈ ctx := by
  simpa using h

theorem mem_body (input : Bits) (hin : input = packedInput s pos neg tail) (ctx : List ℕ) (ν : ℕ → ℕ)
    (r : ℕ) (hr : r ∈ ctx) (hrl : ν r < pos.length) (i : ℕ) (hi : i < n) :
    truth (Expr.arg.get (posBank (outerN (ctx.length+1) Expr.arg) (outerN (ctx.idxOf r + 1) Expr.arg)))
      (pairB (envOf input (ctx.map ν)) (un i)) ↔ (⟨i, hi⟩ : Fin n) ∈ pos[ν r] := by
  have e : pairB (envOf input (ctx.map ν)) (un i) = envOf input (i :: ctx.map ν) := rfl
  rw [e]
  exact posGet s pos neg tail _ _ _ _ ⟨ν r, hrl⟩ ⟨i, hi⟩ ((in_ctx1 input ctx ν i).trans hin)
    (var_ctx1 input ctx ν i r hr) (by rw [← e]; simp only [Expr.run, unpairB_pairB])

theorem lt_body (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (z : ℕ) (hz : z ∈ ctx) (i : ℕ) :
    truth (Expr.arg.lt (outerN (ctx.idxOf z + 1) Expr.arg)) (pairB (envOf input (ctx.map ν)) (un i)) ↔
      i < ν z := by
  have e : pairB (envOf input (ctx.map ν)) (un i) = envOf input (i :: ctx.map ν) := rfl
  rw [truth_lt, e, var_ctx1 input ctx ν i z hz]
  simp only [envOf, Expr.run, unpairB_pairB, un_length]

theorem count_body (input : Bits) (ctx : List ℕ) (ν : ℕ → ℕ) (body : Expr) (hb : IsFlag body)
    (cnt : Expr) (hc : cnt.run (envOf input (ctx.map ν)) = un n) (S : Finset (Fin n))
    (hS : ∀ i (hi : i < n), truth body (pairB (envOf input (ctx.map ν)) (un i)) ↔ (⟨i, hi⟩ : Fin n) ∈ S) :
    ((Expr.map (.lit [true]) cnt body).run (envOf input (ctx.map ν))).length = S.card := by
  rw [map_flags _ _ hb, un_length, hc, un_length]
  apply count_filter_fin
  intro i hi
  apply decide_eq_decide.mpr
  exact hS i hi

theorem compile_ok (input : Bits) (hin : input = packedInput s pos neg tail) :
    ∀ (φ : Fo) (ctx : List ℕ) (ν : ℕ → ℕ), wf ctx φ = true →
      (truth (compile ctx φ) (envOf input (ctx.map ν)) ↔ eval s pos neg ν φ) := by
  intro φ
  induction φ with
  | tt => intro ctx ν _; simp [compile, eval, truth, Expr.run]
  | ff => intro ctx ν _; simp [compile, eval, truth, Expr.run]
  | not φ ih =>
    intro ctx ν hw
    simp only [compile, eval, truth_not]
    rw [ih ctx ν hw]
  | and φ ψ ih1 ih2 =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    simp only [compile, eval, truth_and]
    rw [ih1 ctx ν hw.1, ih2 ctx ν hw.2]
  | or φ ψ ih1 ih2 =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    simp only [compile, eval, truth_or]
    rw [ih1 ctx ν hw.1, ih2 ctx ν hw.2]
  | ex b x φ ih =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true, Bool.not_eq_true'] at hw
    have hx : x ∉ ctx := fun h => by rw [List.contains_iff_mem.mpr h] at hw; exact Bool.noConfusion hw.1
    have hIN := in_ctx input ctx ν
    obtain ⟨hs, hn, hp, -, hq, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    simp only [compile, eval]
    rw [truth_any]
    have hb : ((bdE (outerN ctx.length Expr.arg) b).run (envOf input (ctx.map ν))).length = bd pos neg b := by
      cases b <;> simp [bdE, bd, hn, hp, hq]
    rw [hb]
    apply exists_congr; intro v; apply and_congr_right; intro _
    have he : pairB (envOf input (ctx.map ν)) (un v) =
        envOf input ((x :: ctx).map (Function.update ν x v)) := by
      simp only [List.map_cons, Function.update_self, envOf]
      congr 2
      apply List.map_congr_left
      intro y hy
      rw [Function.update_of_ne (fun (e : y = x) => hx (e ▸ hy))]
    rw [he]
    exact ih (x :: ctx) _ hw.2
  | lt x y =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    simp only [compile, eval, truth_lt, var_ctx input ctx ν x (contains_mem hw.1),
      var_ctx input ctx ν y (contains_mem hw.2), un_length]
  | ltLin x a b c =>
    intro ctx ν hw
    simp only [wf] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    simp only [compile, eval, truth_lt, var_ctx input ctx ν x (contains_mem hw), un_length, lin, Expr.run,
      List.length_append, rep_length, hn, hp]
  | eqLin x a b c y =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    simp only [compile, eval, truth_eqE, var_ctx input ctx ν x (contains_mem hw.1),
      var_ctx input ctx ν y (contains_mem hw.2), un_length, lin, Expr.run, List.length_append, rep_length,
      hn, hp]
  | twoS =>
    intro ctx ν _
    have hIN := in_ctx input ctx ν
    obtain ⟨hs, hn, -, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    simp only [compile, eval, truth_lt, Expr.run, List.length_append, hs, hn, un_length]
    simp; omega
  | inP i r =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vi := var_ctx input ctx ν i (contains_mem hw.1)
    have vr := var_ctx input ctx ν r (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, vi, vr, hn, hp, un_length]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (posGet s pos neg tail _ _ _ _ ⟨ν r, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vr vi).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (posGet s pos neg tail _ _ _ _ ⟨ν r, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vr vi).mpr h3⟩
  | inA i q =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, -, -, hq, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vi := var_ctx input ctx ν i (contains_mem hw.1)
    have vq := var_ctx input ctx ν q (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, vi, vq, hn, hq, un_length]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ((negGet s pos neg tail _ _ _ _ ⟨ν q, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vq vi).1).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ((negGet s pos neg tail _ _ _ _ ⟨ν q, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vq vi).1).mpr h3⟩
  | inB i q =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, -, -, hq, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vi := var_ctx input ctx ν i (contains_mem hw.1)
    have vq := var_ctx input ctx ν q (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, vi, vq, hn, hq, un_length]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ((negGet s pos neg tail _ _ _ _ ⟨ν q, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vq vi).2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, ((negGet s pos neg tail _ _ _ _ ⟨ν q, h2⟩ ⟨ν i, h1⟩ (hIN.trans hin) vq vi).2).mpr h3⟩
  | cardP r k =>
    intro ctx ν hw
    simp only [wf] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vr := var_ctx input ctx ν r (contains_mem hw)
    simp only [compile, eval, truth_and, truth_lt, truth_eqE, vr, hp, un_length]
    have key : ∀ (h1 : ν r < pos.length),
        ((Expr.map (.lit [true]) (readN (outerN ctx.length .arg))
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg)))).run
          (envOf input (ctx.map ν))).length = (pos[ν r]).card := by
      intro h1
      exact count_body input ctx ν _ (isFlag_get _ _) _ hn _
        (fun i hi => mem_body s pos neg tail input hin ctx ν r (contains_mem hw) h1 i hi)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [key h1] at h2; simpa [Expr.run] using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [key h1]; simpa [Expr.run] using h2⟩
  | cardPP r q k =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vr := var_ctx input ctx ν r (contains_mem hw.1)
    have vq := var_ctx input ctx ν q (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, truth_eqE, vr, vq, hp, un_length]
    have key : ∀ (h1 : ν r < pos.length) (h2 : ν q < pos.length),
        ((Expr.map (.lit [true]) (readN (outerN ctx.length .arg))
          ((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
            (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg))))).run
          (envOf input (ctx.map ν))).length = (pos[ν r] ∩ pos[ν q]).card := by
      intro h1 h2
      refine count_body input ctx ν _ (isFlag_and _ _) _ hn _ (fun i hi => ?_)
      rw [truth_and, mem_body s pos neg tail input hin ctx ν r (contains_mem hw.1) h1 i hi,
        mem_body s pos neg tail input hin ctx ν q (contains_mem hw.2) h2 i hi, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [key h1 h2] at h3; simpa [Expr.run] using h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [key h1 h2]; simpa [Expr.run] using h3⟩
  | rankP r z k =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vr := var_ctx input ctx ν r (contains_mem hw.1)
    have vz := var_ctx input ctx ν z (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, truth_eqE, vr, vz, hp, hn, un_length]
    have key : ∀ (h1 : ν r < pos.length) (h2 : ν z < n),
        ((Expr.map (.lit [true]) (readN (outerN ctx.length .arg))
          ((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
            (Expr.arg.lt (outerN (ctx.idxOf z + 1) .arg)))).run
          (envOf input (ctx.map ν))).length = Gad.rank pos[ν r] ⟨ν z, h2⟩ := by
      intro h1 h2
      refine count_body input ctx ν _ (isFlag_and _ _) _ hn _ (fun i hi => ?_)
      rw [truth_and, mem_body s pos neg tail input hin ctx ν r (contains_mem hw.1) h1 i hi,
        lt_body input ctx ν z (contains_mem hw.2) i, Finset.mem_filter]
      simp [Fin.lt_def]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [key h1 h2] at h3; simpa [Expr.run] using h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by rw [key h1 h2]; simpa [Expr.run] using h3⟩
  | rankPP r q z k =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vr := var_ctx input ctx ν r (contains_mem hw.1.1)
    have vq := var_ctx input ctx ν q (contains_mem hw.1.2)
    have vz := var_ctx input ctx ν z (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, truth_eqE, vr, vq, vz, hp, hn, un_length]
    have key : ∀ (h1 : ν r < pos.length) (h2 : ν q < pos.length) (h3 : ν z < n),
        ((Expr.map (.lit [true]) (readN (outerN ctx.length .arg))
          (((Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))).band
            (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg)))).band
            (Expr.arg.lt (outerN (ctx.idxOf z + 1) .arg)))).run
          (envOf input (ctx.map ν))).length = Gad.rank (pos[ν r] ∩ pos[ν q]) ⟨ν z, h3⟩ := by
      intro h1 h2 h3
      refine count_body input ctx ν _ (isFlag_and _ _) _ hn _ (fun i hi => ?_)
      rw [truth_and, truth_and, mem_body s pos neg tail input hin ctx ν r (contains_mem hw.1.1) h1 i hi,
        mem_body s pos neg tail input hin ctx ν q (contains_mem hw.1.2) h2 i hi,
        lt_body input ctx ν z (contains_mem hw.2) i, Finset.mem_filter, Finset.mem_inter]
      simp [Fin.lt_def]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by rw [key h1 h2 h3] at h4; simpa [Expr.run] using h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by rw [key h1 h2 h3]; simpa [Expr.run] using h4⟩
  | eqRow q r =>
    intro ctx ν hw
    simp only [wf, Bool.and_eq_true] at hw
    have hIN := in_ctx input ctx ν
    obtain ⟨_, hn, hp, -, -, -, -⟩ := parsedFields s pos neg tail _ _ (hIN.trans hin)
    have vq := var_ctx input ctx ν q (contains_mem hw.1)
    have vr := var_ctx input ctx ν r (contains_mem hw.2)
    simp only [compile, eval, truth_and, truth_lt, truth_not, vr, vq, hp, un_length]
    rw [truth_any, hn, un_length]
    have key : ∀ (h1 : ν q < pos.length) (h2 : ν r < pos.length),
        (¬ ∃ i < n, truth (xorE (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf q + 1) .arg)))
          (Expr.arg.get (posBank (outerN (ctx.length+1) .arg) (outerN (ctx.idxOf r + 1) .arg))))
          (pairB (envOf input (ctx.map ν)) (un i))) ↔ pos[ν q] = pos[ν r] := by
      intro h1 h2
      constructor
      · intro h
        ext a
        by_contra hne
        apply h
        refine ⟨a.val, a.isLt, ?_⟩
        rw [truth_xorE, mem_body s pos neg tail input hin ctx ν q (contains_mem hw.1) h1 a.val a.isLt,
          mem_body s pos neg tail input hin ctx ν r (contains_mem hw.2) h2 a.val a.isLt]
        exact hne
      · rintro he ⟨i, hi, hx⟩
        rw [truth_xorE, mem_body s pos neg tail input hin ctx ν q (contains_mem hw.1) h1 i hi,
          mem_body s pos neg tail input hin ctx ν r (contains_mem hw.2) h2 i hi, he] at hx
        exact hx Iff.rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (key h1 h2).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (key h1 h2).mpr h3⟩

end ok2

end PEqualNP.Outside.L_meta_32582.Fo

namespace PEqualNP.Outside.L_meta_32582.Fo

open PEqualNP.Outside.L_meta_32582 Writer Lib.Universal

end PEqualNP.Outside.L_meta_32582.Fo

namespace PEqualNP.Outside.L_meta_32582.Fo

open PEqualNP.Outside.L_meta_32582 Gad

def neF (x y : ℕ) : Fo := .or (.lt x y) (.lt y x)
def imp (a b : Fo) : Fo := .or (.not a) b
def inS (i r q : ℕ) : Fo := .and (.inP i r) (.inP i q)
def inX (j r q : ℕ) : Fo := .and (.or (.inP j r) (.inP j q)) (.not (inS j r q))

def allowedF (i j m : ℕ) : Fo :=
  .and (neF i j) (.not (.ex .Q m (.or (.and (.inA i m) (.inA j m)) (.and (.inB i m) (.inB j m)))))

section sem

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

theorem eval_neF (ν : ℕ → ℕ) (x y : ℕ) : eval s pos neg ν (neF x y) ↔ ν x ≠ ν y := by
  simp only [neF, eval]; omega

theorem eval_allowedF (ν : ℕ → ℕ) (i j m : ℕ) (hmi : m ≠ i) (hmj : m ≠ j) (hi : ν i < n) (hj : ν j < n) :
    eval s pos neg ν (allowedF i j m) ↔ allowed neg ⟨ν i, hi⟩ ⟨ν j, hj⟩ := by
  simp only [allowedF, eval, eval_neF, bd, Function.update_self, Function.update_of_ne hmi.symm,
    Function.update_of_ne hmj.symm]
  unfold allowed
  constructor
  · rintro ⟨hne, hno⟩
    refine ⟨fun e => hne (congrArg Fin.val e), fun z hz => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hz
    constructor
    · rintro ⟨h1, h2⟩
      exact hno ⟨q, hq, Or.inl ⟨⟨hi, hq, h1⟩, ⟨hj, hq, h2⟩⟩⟩
    · rintro ⟨h1, h2⟩
      exact hno ⟨q, hq, Or.inr ⟨⟨hi, hq, h1⟩, ⟨hj, hq, h2⟩⟩⟩
  · rintro ⟨hne, hall⟩
    refine ⟨fun e => hne (Fin.ext e), ?_⟩
    rintro ⟨q, hq, h | h⟩
    · obtain ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ := h
      exact (hall _ (List.getElem_mem hq)).1 ⟨h1, h2⟩
    · obtain ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ := h
      exact (hall _ (List.getElem_mem hq)).2 ⟨h1, h2⟩

end sem
end PEqualNP.Outside.L_meta_32582.Fo

namespace PEqualNP.Outside.L_meta_32582.Fo

open PEqualNP.Outside.L_meta_32582 Gad

section sem2

variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))

theorem upd_ne (ν : ℕ → ℕ) {x m : ℕ} (v : ℕ) (h : x < m) : Function.update ν m v x = ν x :=
  Function.update_of_ne (by omega) _ _

theorem eval_and (ν : ℕ → ℕ) (φ ψ : Fo) : eval s pos neg ν (.and φ ψ) ↔ eval s pos neg ν φ ∧ eval s pos neg ν ψ :=
  Iff.rfl
theorem eval_or (ν : ℕ → ℕ) (φ ψ : Fo) : eval s pos neg ν (.or φ ψ) ↔ eval s pos neg ν φ ∨ eval s pos neg ν ψ :=
  Iff.rfl
theorem eval_not (ν : ℕ → ℕ) (φ : Fo) : eval s pos neg ν (.not φ) ↔ ¬ eval s pos neg ν φ := Iff.rfl
theorem eval_ex (ν : ℕ → ℕ) (b : Bd) (x : ℕ) (φ : Fo) :
    eval s pos neg ν (.ex b x φ) ↔ ∃ v < bd pos neg b, eval s pos neg (Function.update ν x v) φ := Iff.rfl
theorem eval_lt (ν : ℕ → ℕ) (x y : ℕ) : eval s pos neg ν (.lt x y) ↔ ν x < ν y := Iff.rfl
theorem eval_imp (ν : ℕ → ℕ) (φ ψ : Fo) : eval s pos neg ν (imp φ ψ) ↔ (eval s pos neg ν φ → eval s pos neg ν ψ) := by
  simp only [imp, eval_or, eval_not]; tauto

theorem eval_inP (ν : ℕ → ℕ) (i r : ℕ) (x : Fin n) (R : Fin pos.length) (hx : ν i = x.val) (hR : ν r = R.val) :
    eval s pos neg ν (.inP i r) ↔ x ∈ pos[R] := by
  simp only [eval]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e1 : (⟨ν i, h1⟩ : Fin n) = x := Fin.ext hx
    have e2 : pos[ν r] = pos[R] := by simp [hR]
    rw [e1, e2] at h3; exact h3
  · intro h
    refine ⟨by rw [hx]; exact x.isLt, by rw [hR]; exact R.isLt, ?_⟩
    have e1 : (⟨ν i, by rw [hx]; exact x.isLt⟩ : Fin n) = x := Fin.ext hx
    have e2 : pos[ν r]'(by rw [hR]; exact R.isLt) = pos[R] := by simp [hR]
    rw [e1, e2]; exact h

end sem2
end PEqualNP.Outside.L_meta_32582.Fo
namespace PEqualNP.Outside.L_meta_32582.SparseProgram
open PEqualNP.Outside.L_meta_32582 Writer Lib.Universal Lib.Machines Comb Fo Gad

def activeF1 := Fo.ex .P 2 (.and (.inP 0 2) (.inP 1 2))
def allow1 := Fo.allowedF 0 1 3
def feasible1 := Fo.and (.not (.ex .Q 0 (.ex .N 1 (.and (.inA 1 0) (.inB 1 0)))))
  (.not (.ex .P 2 (.not (.ex .N 0 (.ex .N 1 (.and (.lt 0 1)
    (.and (.inP 0 2) (.and (.inP 1 2) allow1))))))))
def pass (s : ℕ) {n} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) :=
  eval s pos neg (fun _ => 0) feasible1
def nu (a b i : ℕ) := if i=0 then b else a
def observedForce (s : ℕ) {n} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) (a b : ℕ) :=
  eval s pos neg (nu a b) activeF1

def input0 : Expr := .outer (.outer .arg)
def rankE : Expr := (Expr.mul (.outer .arg) (readN input0)).append .arg
def randE : Expr := rankE.get (afterRows input0)
def selectE : Expr := (compile [0,1] allow1).band ((compile [0,1] activeF1).bor randE)
def cellE : Expr := .select ((Expr.arg.outer).lt .arg) (.lit []) (selectE.select (.lit [false]) (.lit [true]))
def matrixE : Expr := .map (readN .arg) (readN .arg) (.map (.lit [true]) (readN .arg).outer cellE)
def programE : Expr := .select (compile [] feasible1) (.lit []) matrixE
def program (w : Bits) := programE.run (pairB [] w)

theorem machine :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits => x) (fun x : Bits => x) program, ∀ i, Finite (M.tm.Γ i) :=
  cpt_to_fast (f := program) (show CPTs (fun x => programE.run (pairB [] x)) from
    cpt_comp (cpt_pairB2 (cpt_const []) cpt_id) programE.fast)

section
variable {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) (t : Bits)

theorem force_spec (a b : Fin n) :
    observedForce s pos neg a b ↔ ∃ R ∈ pos, a ∈ R ∧ b ∈ R := by
  unfold observedForce activeF1
  rw [eval_ex]
  constructor
  · rintro ⟨r,hr,h⟩
    change r < pos.length at hr
    rw [eval_and,eval_inP s pos neg _ 0 2 b ⟨r,hr⟩ (by simp [nu,Function.update]) (by simp),
      eval_inP s pos neg _ 1 2 a ⟨r,hr⟩ (by simp [nu,Function.update]) (by simp)] at h
    exact ⟨pos[r],List.getElem_mem hr,h.2,h.1⟩
  · rintro ⟨R,hR,ha,hb⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_iff_getElem.mp hR
    refine ⟨r,hr,?_⟩
    rw [eval_and,eval_inP s pos neg _ 0 2 b ⟨r,hr⟩ (by simp [nu,Function.update]) (by simp),
      eval_inP s pos neg _ 1 2 a ⟨r,hr⟩ (by simp [nu,Function.update]) (by simp)]
    exact ⟨hb,ha⟩

open Classical in
set_option maxHeartbeats 2000000 in
theorem cellEval (a b : Fin n) :
    cellE.run (pairB (pairB (envOf (packedInput s pos neg t) []) (un a)) (un b)) =
      if a<b then [decide (allowed neg b a ∧ ((∃ R∈pos, a∈R ∧ b∈R) ∨ t.getD (a.val*n+b.val) false=true))] else [] := by
  classical
  let w := packedInput s pos neg t
  let env := pairB (pairB (envOf w []) (un a)) (un b)
  have loc : env=envOf w ([0,1].map (nu a b)) := rfl
  have word : input0.run env = w := by simp [env,w,input0,envOf,Expr.run,unpairB_pairB]
  obtain ⟨_,hn,_,_,_,_,ht⟩ := parsedFields s pos neg t input0 env word
  have rank : (rankE.run env).length = a.val*n+b.val := by
    change ((mulU (Expr.arg.outer.run env) ((readN input0).run env)) ++ Expr.arg.run env).length = _
    rw [List.length_append,hn]
    simp only [mulU,un_length,env,Expr.run,unpairB_pairB]
  have rand : truth randE env ↔ t.getD (a.val*n+b.val) false=true := by rw [randE,truth_get,rank,ht]
  have allw : truth (compile [0,1] allow1) env ↔ allowed neg b a := by
    rw [loc,compile_ok s pos neg t w rfl allow1 [0,1] _ (by decide)]
    exact eval_allowedF s pos neg (nu a b) 0 1 3 (by decide) (by decide) b.isLt a.isLt
  have required : truth (compile [0,1] activeF1) env ↔ ∃ R∈pos, a∈R ∧ b∈R := by
    rw [loc,compile_ok s pos neg t w rfl activeF1 [0,1] _ (by decide)]
    exact force_spec s pos neg a b
  change cellE.run env = _
  have order : truth (Expr.arg.outer.lt .arg) env ↔ a<b := by
    rw [truth_lt]; simp [env,Expr.run,unpairB_pairB,un_length]
  rw [cellE,run_select,order]
  by_cases hab : a<b
  · rw [if_pos hab,if_pos hab,run_select,selectE,truth_and,truth_or,allw,required,rand]
    split_ifs <;> simp_all [Expr.run]
  · simp [hab,Expr.run]

open Classical in
set_option maxHeartbeats 3000000 in
theorem exact_output : program (packedInput s pos neg t) =
    if pass s pos neg then (pairsL n).map (fun z => decide (allowed neg z.2 z.1 ∧
      ((∃ R∈pos, z.1∈R ∧ z.2∈R) ∨ t.getD (z.1.val*n+z.2.val) false=true))) else [] := by
  classical
  let w := packedInput s pos neg t
  let E := envOf w []
  have N : (readN .arg).run E=un n := (parsedFields s pos neg t .arg E (arg_run _ _)).2.1
  have ch : truth (compile [] feasible1) E ↔ pass s pos neg := by
    exact compile_ok s pos neg t w rfl feasible1 [] (fun _ => 0) (by decide)
  change programE.run E = _
  rw [programE,run_select,ch]
  by_cases hp : pass s pos neg
  · rw [if_pos hp,if_pos hp]
    have len (a b : ℕ) (ha : a<n) (hb : b<n) :
        (cellE.run (pairB (pairB E (un a)) (un b))).length ≤ 1 := by
      rw [cellEval s pos neg t ⟨a,ha⟩ ⟨b,hb⟩]; split_ifs <;> simp
    rw [matrixE,map2_run _ _ (readN .arg) _ E n N (fun a b ha hb => len a b ha hb) (fun a ha => ?_)]
    · simp only [flatMap_range_fin,cellEval]
      rw [List.map_eq_flatMap,← pairs_flatMap n (fun z => [decide (allowed neg z.2 z.1 ∧
        ((∃ R∈pos, z.1∈R ∧ z.2∈R) ∨ t.getD (z.1.val*n+z.2.val) false=true))])]
      rfl
    · rw [N,un_length]
      calc ((List.range n).flatMap _).length ≤ (List.range n).length*1 :=
            length_flatMap_le _ _ 1 (fun b hb => len a b ha (List.mem_range.mp hb))
        _ = n := by simp
  · simp [hp,Expr.run]

end
end PEqualNP.Outside.L_meta_32582.SparseProgram

namespace PEqualNP.Outside.L_meta_32582.Cube

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open scoped Polynomial

private def IsMatching {α : Type*} [DecidableEq α] (V : Finset α) (M : Finset (Finset α)) : Prop :=
  (∀ e ∈ M, e.card = 2 ∧ e ⊆ V) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)

private instance {α : Type*} [DecidableEq α] (V : Finset α) (M : Finset (Finset α)) :
    Decidable (IsMatching V M) := by
  unfold IsMatching; infer_instance

private def matchFn {n : ℕ} (M : Finset (Finset (Fin n))) (x y : Fin n → Bool) : Bool :=
  decide ((∃ i : Fin n, x i = true ∧ y i = true) ∨
    (∃ e ∈ M, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true)))

private def matchFnOn {n : ℕ} (S : Finset (Fin n)) (M : Finset (Finset (Fin n)))
    (x y : Fin n → Bool) : Bool :=
  decide ((∃ i ∈ S, x i = true ∧ y i = true) ∨
    (∃ e ∈ M, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true)))

private lemma wires_append (g₁ g₂ : List Gate) (inp : List Bool) (o : ℕ) :
    (Circuit.mk (g₁ ++ g₂) o).wires inp = (Circuit.mk g₂ o).wires ((Circuit.mk g₁ o).wires inp) := by
  simp [Circuit.wires, List.foldl_append]

private lemma wires_length (gs : List Gate) (inp : List Bool) (o : ℕ) :
    ((Circuit.mk gs o).wires inp).length = inp.length + gs.length := by
  induction gs generalizing inp with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    simp only [Circuit.wires, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

private lemma wires_getD_prefix (gs : List Gate) (inp : List Bool) (o k : ℕ) (hk : k < inp.length) :
    ((Circuit.mk gs o).wires inp).getD k false = inp.getD k false := by
  induction gs generalizing inp with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    simp only [Circuit.wires, List.foldl_cons] at ih ⊢
    rw [ih (inp ++ [g.op.eval (g.inputs.map fun i => inp.getD i false)]) (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wires_getD_step (gs : List Gate) (g : Gate) (inp : List Bool) (o : ℕ) :
    ((Circuit.mk (gs ++ [g]) o).wires inp).getD (inp.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => ((Circuit.mk gs o).wires inp).getD i false) := by
  rw [wires_append]
  set w := (Circuit.mk gs o).wires inp
  have hw : w.length = inp.length + gs.length := wires_length gs inp o
  simp only [Circuit.wires, List.foldl_cons, List.foldl_nil]
  rw [← hw]
  simp [List.getD_eq_getElem?_getD]

private lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires inp).getD (inp.length + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i =>
        if i < inp.length + j then (C.wires inp).getD i false else false) := by
  have hsplit : C.gates = (C.gates.take j ++ [C.gates[j]]) ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [List.append_assoc, List.singleton_append, ← h2, h1]
  have hlen : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hstep : ((Circuit.mk (C.gates.take j ++ [C.gates[j]]) 0).wires inp).getD (inp.length + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i =>
        ((Circuit.mk (C.gates.take j) 0).wires inp).getD i false) := by
    have hs := wires_getD_step (C.gates.take j) C.gates[j] inp 0
    rw [hlen] at hs; exact hs
  have hpref1 : (C.wires inp).getD (inp.length + j) false =
      ((Circuit.mk (C.gates.take j ++ [C.gates[j]]) 0).wires inp).getD (inp.length + j) false := by
    have heq : C.wires inp = (Circuit.mk ((C.gates.take j ++ [C.gates[j]]) ++ C.gates.drop (j + 1)) 0).wires inp := by
      simp only [Circuit.wires, ← hsplit]
    rw [heq, wires_append]
    exact wires_getD_prefix _ _ 0 _ (by rw [wires_length]; simp; omega)
  rw [hpref1, hstep]
  congr 1
  refine List.map_congr_left (fun i _ => ?_)
  by_cases hi : i < inp.length + j
  · simp only [hi, ↓reduceIte]
    have hpref2 : (C.wires inp).getD i false =
        ((Circuit.mk (C.gates.take j) 0).wires inp).getD i false := by
      have heq : C.wires inp = (Circuit.mk (C.gates.take j ++ C.gates.drop j) 0).wires inp := by
        simp only [Circuit.wires, List.take_append_drop]
      rw [heq, wires_append]
      exact wires_getD_prefix _ _ 0 _ (by rw [wires_length, hlen]; exact hi)
    exact hpref2.symm
  · simp only [hi, ↓reduceIte]
    have hlen2 : ((Circuit.mk (C.gates.take j) 0).wires inp).length = inp.length + j := by
      rw [wires_length, hlen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private lemma wires_getD_oob (C : Circuit) (inp : List Bool) (w : ℕ)
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w false = false := by
  have hlen : (C.wires inp).length = inp.length + C.gates.length := wires_length C.gates inp C.output
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

private lemma gateOp_mono (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] ≤ l₂[i]) :
    op.eval l₁ ≤ op.eval l₂ := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval]
    cases h1 : l₁.all id
    · exact Bool.false_le _
    · have h2 : l₂.all id = true := by
        rw [List.all_eq_true] at h1 ⊢
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have h1i : l₁[i]'(by omega) = true := h1 _ (List.getElem_mem _)
        have hle_i := hle i (by omega) hi
        rw [h1i] at hle_i
        exact Bool.eq_true_of_true_le hle_i
      rw [h2]
  · simp only [GateOp.eval]
    cases h1 : l₁.any id
    · exact Bool.false_le _
    · have h2 : l₂.any id = true := by
        rw [List.any_eq_true] at h1 ⊢
        rcases h1 with ⟨a, ha, ha_t⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        refine ⟨l₂[i]'(by omega), List.getElem_mem _, ?_⟩
        have hle_i := hle i hi (by omega)
        simp only [id_eq] at ha_t ⊢
        rw [ha_t] at hle_i
        exact Bool.eq_true_of_true_le hle_i
      rw [h2]

private lemma monotone2_wires_mono (C : Circuit) (hM : Monotone2 C)
    {inp₁ inp₂ : List Bool} (hlen : inp₁.length = inp₂.length)
    (hle : ∀ i, inp₁.getD i false ≤ inp₂.getD i false) :
    ∀ w, (C.wires inp₁).getD w false ≤ (C.wires inp₂).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h1 : w < inp₁.length
    · have hp1 := wires_getD_prefix C.gates inp₁ C.output w h1
      have hp2 := wires_getD_prefix C.gates inp₂ C.output w (by omega)
      rw [hp1, hp2]
      exact hle w
    · by_cases h2 : w < inp₁.length + C.gates.length
      · set j := w - inp₁.length
        have hj : j < C.gates.length := by omega
        have hw1 : w = inp₁.length + j := by omega
        have hw2 : w = inp₂.length + j := by omega
        rw [hw1, wires_getD_gate C inp₁ j hj]
        rw [← hw1, hw2, wires_getD_gate C inp₂ j hj]
        refine gateOp_mono (C.gates[j]).op (hM _ (List.getElem_mem hj)).1 (by simp) ?_
        intro idx hidx1 hidx2
        have hidx : idx < (C.gates[j]).inputs.length := by simpa using hidx1
        simp only [List.getElem_map]
        by_cases hlt : (C.gates[j]).inputs[idx]'hidx < inp₁.length + j
        · have hlt2 : (C.gates[j]).inputs[idx]'hidx < inp₂.length + j := by omega
          simp only [hlt, hlt2, ↓reduceIte]
          exact ih _ (by omega)
        · have hlt2 : ¬ (C.gates[j]).inputs[idx]'hidx < inp₂.length + j := by omega
          simp only [hlt, hlt2, ↓reduceIte]
          exact le_refl false
      · rw [wires_getD_oob C inp₁ w (by omega), wires_getD_oob C inp₂ w (by omega)]

private def gateParents (C : Circuit) (m w : ℕ) : Finset ℕ :=
  if h : m ≤ w ∧ w - m < C.gates.length then
    ((C.gates[w - m]'(h.2)).inputs.filter (fun u => decide (u < w))).toFinset
  else ∅

private lemma mem_gateParents_lt (C : Circuit) (m w u : ℕ) (hu : u ∈ gateParents C m w) : u < w := by
  unfold gateParents at hu
  split_ifs at hu with h
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
    exact hu.2
  · simp at hu

private lemma gateParents_card_le (C : Circuit) (hM : Monotone2 C) (m w : ℕ) :
    (gateParents C m w).card ≤ 2 := by
  unfold gateParents
  split_ifs with h
  · have hlen := (hM _ (List.getElem_mem h.2)).2
    calc
      ((C.gates[w - m]'(h.2)).inputs.filter (fun u => decide (u < w))).toFinset.card
        ≤ ((C.gates[w - m]'(h.2)).inputs.filter (fun u => decide (u < w))).length := List.toFinset_card_le _
      _ ≤ (C.gates[w - m]'(h.2)).inputs.length := List.length_filter_le _ _
      _ ≤ 2 := hlen
  · simp

private def reach (C : Circuit) (m : ℕ) (w : ℕ) : Finset ℕ :=
  insert w ((gateParents C m w).attach.biUnion (fun u => reach C m u.1))
termination_by w
decreasing_by exact mem_gateParents_lt C m w u.1 u.2

private lemma reach_eq (C : Circuit) (m w : ℕ) :
    reach C m w = insert w ((gateParents C m w).biUnion (reach C m)) := by
  conv_lhs => rw [reach]
  ext x
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, exists_prop]

private lemma self_mem_reach (C : Circuit) (m w : ℕ) : w ∈ reach C m w := by
  rw [reach_eq]; exact Finset.mem_insert_self _ _

private lemma reach_subset_of_mem_gateParents (C : Circuit) (m w u : ℕ)
    (hu : u ∈ gateParents C m w) : reach C m u ⊆ reach C m w := by
  intro x hx
  rw [reach_eq]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, hx⟩)

private lemma mem_reach_le (C : Circuit) (m w x : ℕ) (hx : x ∈ reach C m w) : x ≤ w := by
  induction w using Nat.strong_induction_on generalizing x with
  | ind w ih =>
    rw [reach_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨u, hu, hxu⟩
    · exact le_refl _
    · exact le_trans (ih u (mem_gateParents_lt C m w u hu) x hxu) (Nat.le_of_lt (mem_gateParents_lt C m w u hu))

private lemma reach_eq_on_wires (C : Circuit) (m : ℕ) {inp₁ inp₂ : List Bool}
    (h1 : inp₁.length = m) (h2 : inp₂.length = m) (w : ℕ)
    (hagree : ∀ i < m, i ∈ reach C m w → inp₁.getD i false = inp₂.getD i false) :
    (C.wires inp₁).getD w false = (C.wires inp₂).getD w false := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w < m
    · rw [wires_getD_prefix C.gates inp₁ C.output w (by omega),
          wires_getD_prefix C.gates inp₂ C.output w (by omega)]
      exact hagree w hw (self_mem_reach C m w)
    · by_cases hw2 : w < m + C.gates.length
      · set j := w - m
        have hj : j < C.gates.length := by omega
        have hwm1 : w = inp₁.length + j := by omega
        have hwm2 : w = inp₂.length + j := by omega
        rw [hwm1, wires_getD_gate C inp₁ j hj]
        rw [← hwm1, hwm2, wires_getD_gate C inp₂ j hj]
        congr 1
        refine List.map_congr_left (fun u hu => ?_)
        by_cases hlt : u < w
        · have hlt1 : u < inp₁.length + j := by omega
          have hlt2 : u < inp₂.length + j := by omega
          simp only [hlt1, hlt2, ↓reduceIte]
          have hup : u ∈ gateParents C m w := by
            unfold gateParents
            have hcond : m ≤ w ∧ w - m < C.gates.length := ⟨by omega, hj⟩
            rw [dif_pos hcond]
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            exact ⟨hu, hlt⟩
          exact ih u hlt (fun i him hi => hagree i him (reach_subset_of_mem_gateParents C m w u hup hi))
        · have hlt1 : ¬ u < inp₁.length + j := by omega
          have hlt2 : ¬ u < inp₂.length + j := by omega
          simp only [hlt1, hlt2, ↓reduceIte]
      · rw [wires_getD_oob C inp₁ w (by omega), wires_getD_oob C inp₂ w (by omega)]

private lemma biUnion_card_eq_sum_iff_disjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion f).card = ∑ a ∈ s, (f a).card →
    ∀ a₁ ∈ s, ∀ a₂ ∈ s, a₁ ≠ a₂ → Disjoint (f a₁) (f a₂) := by
  intro heq a₁ ha₁ a₂ ha₂ hne
  by_contra hnd
  rw [Finset.not_disjoint_iff] at hnd
  rcases hnd with ⟨b, hb1, hb2⟩
  have hsub : s.biUnion f = (f a₁ ∪ f a₂) ∪ ((s.erase a₁).erase a₂).biUnion f := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨a, ha, hxa⟩
      by_cases h1 : a = a₁
      · left; left; rwa [← h1]
      · by_cases h2 : a = a₂
        · left; right; rwa [← h2]
        · right; exact ⟨a, ⟨h2, h1, ha⟩, hxa⟩
    · rintro ((hx | hx) | ⟨a, ⟨_, _, ha⟩, hxa⟩)
      · exact ⟨a₁, ha₁, hx⟩
      · exact ⟨a₂, ha₂, hx⟩
      · exact ⟨a, ha, hxa⟩
  have hlt : (f a₁ ∪ f a₂).card < (f a₁).card + (f a₂).card := by
    have hpos : 0 < (f a₁ ∩ f a₂).card := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hb1, hb2⟩⟩
    have hu := Finset.card_union_add_card_inter (f a₁) (f a₂)
    omega
  have hsum : ∑ a ∈ s, (f a).card =
      (f a₁).card + (f a₂).card + ∑ a ∈ (s.erase a₁).erase a₂, (f a).card := by
    have h1 := Finset.add_sum_erase s (fun a => (f a).card) ha₁
    have ha₂' : a₂ ∈ s.erase a₁ := Finset.mem_erase.mpr ⟨hne.symm, ha₂⟩
    have h2 := Finset.add_sum_erase (s.erase a₁) (fun a => (f a).card) ha₂'
    omega
  have hle : (s.biUnion f).card ≤ (f a₁ ∪ f a₂).card + ∑ a ∈ (s.erase a₁).erase a₂, (f a).card := by
    rw [hsub]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_biUnion_le) _)
  omega

private inductive MTree (n : ℕ) where
  | leafL (i : Fin n)
  | leafR (i : Fin n)
  | and (t₁ t₂ : MTree n)
  | or (t₁ t₂ : MTree n)

private def MTree.eval {n : ℕ} : MTree n → (Fin n → Bool) → (Fin n → Bool) → Bool
  | .leafL i, x, _ => x i
  | .leafR i, _, y => y i
  | .and t₁ t₂, x, y => t₁.eval x y && t₂.eval x y
  | .or t₁ t₂, x, y => t₁.eval x y || t₂.eval x y

private def MTree.vars {n : ℕ} : MTree n → Finset (Fin n ⊕ Fin n)
  | .leafL i => {Sum.inl i}
  | .leafR i => {Sum.inr i}
  | .and t₁ t₂ => t₁.vars ∪ t₂.vars
  | .or t₁ t₂ => t₁.vars ∪ t₂.vars

private def MTree.ReadOnce {n : ℕ} : MTree n → Prop
  | .leafL _ => True
  | .leafR _ => True
  | .and t₁ t₂ => t₁.ReadOnce ∧ t₂.ReadOnce ∧ Disjoint t₁.vars t₂.vars
  | .or t₁ t₂ => t₁.ReadOnce ∧ t₂.ReadOnce ∧ Disjoint t₁.vars t₂.vars

private lemma MTree.vars_nonempty {n : ℕ} (t : MTree n) : t.vars.Nonempty := by
  induction t with
  | leafL i => exact ⟨Sum.inl i, Finset.mem_singleton_self _⟩
  | leafR i => exact ⟨Sum.inr i, Finset.mem_singleton_self _⟩
  | and _ _ ih₁ _ => exact ih₁.mono Finset.subset_union_left
  | or _ _ ih₁ _ => exact ih₁.mono Finset.subset_union_left

private lemma MTree.eval_zero {n : ℕ} (t : MTree n) :
    t.eval (fun _ => false) (fun _ => false) = false := by
  induction t with
  | leafL _ => rfl
  | leafR _ => rfl
  | and _ _ ih₁ ih₂ => simp [MTree.eval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [MTree.eval, ih₁, ih₂]

private lemma MTree.eval_eq_of_eq_on_vars {n : ℕ} (t : MTree n) {x₁ x₂ y₁ y₂ : Fin n → Bool}
    (hx : ∀ i, Sum.inl i ∈ t.vars → x₁ i = x₂ i)
    (hy : ∀ i, Sum.inr i ∈ t.vars → y₁ i = y₂ i) :
    t.eval x₁ y₁ = t.eval x₂ y₂ := by
  induction t with
  | leafL i => exact hx i (Finset.mem_singleton_self _)
  | leafR i => exact hy i (Finset.mem_singleton_self _)
  | and t₁ t₂ ih₁ ih₂ =>
    simp only [MTree.eval]
    rw [ih₁ (fun i hi => hx i (Finset.mem_union_left _ hi))
            (fun i hi => hy i (Finset.mem_union_left _ hi)),
        ih₂ (fun i hi => hx i (Finset.mem_union_right _ hi))
            (fun i hi => hy i (Finset.mem_union_right _ hi))]
  | or t₁ t₂ ih₁ ih₂ =>
    simp only [MTree.eval]
    rw [ih₁ (fun i hi => hx i (Finset.mem_union_left _ hi))
            (fun i hi => hy i (Finset.mem_union_left _ hi)),
        ih₂ (fun i hi => hx i (Finset.mem_union_right _ hi))
            (fun i hi => hy i (Finset.mem_union_right _ hi))]

private lemma MTree.eval_mono {n : ℕ} (t : MTree n) {x₁ x₂ y₁ y₂ : Fin n → Bool}
    (hx : ∀ i, x₁ i ≤ x₂ i) (hy : ∀ i, y₁ i ≤ y₂ i) :
    t.eval x₁ y₁ ≤ t.eval x₂ y₂ := by
  induction t with
  | leafL i => exact hx i
  | leafR i => exact hy i
  | and t₁ t₂ ih₁ ih₂ =>
    simp only [MTree.eval]
    cases h1 : t₁.eval x₁ y₁ <;> cases h2 : t₂.eval x₁ y₁
    · simp
    · simp
    · simp
    · rw [h1] at ih₁; rw [h2] at ih₂
      rw [Bool.eq_true_of_true_le ih₁, Bool.eq_true_of_true_le ih₂]
  | or t₁ t₂ ih₁ ih₂ =>
    simp only [MTree.eval]
    cases h1 : t₁.eval x₁ y₁ <;> cases h2 : t₂.eval x₁ y₁
    · simp
    · rw [h2] at ih₂; rw [Bool.eq_true_of_true_le ih₂]; simp
    · rw [h1] at ih₁; rw [Bool.eq_true_of_true_le ih₁]; simp
    · rw [h1] at ih₁; rw [Bool.eq_true_of_true_le ih₁]; simp

private def unitVec {n : ℕ} (i : Fin n) : Fin n → Bool := fun k => decide (k = i)

private lemma MTree.all_unit_true_is_or {n : ℕ} (t : MTree n) (hro : t.ReadOnce)
    (hL : ∀ i, Sum.inl i ∈ t.vars → t.eval (unitVec i) (fun _ => false) = true)
    (hR : ∀ i, Sum.inr i ∈ t.vars → t.eval (fun _ => false) (unitVec i) = true) :
    ∀ x y, t.eval x y =
      decide ((∃ i, Sum.inl i ∈ t.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t.vars ∧ y i = true)) := by
  induction t with
  | leafL i =>
    intro x y
    simp only [MTree.eval, MTree.vars, Finset.mem_singleton, Sum.inl.injEq,
      exists_eq_left, reduceCtorEq, false_and, exists_false, or_false, decide_eq_true_iff]
    cases x i <;> decide
  | leafR i =>
    intro x y
    simp only [MTree.eval, MTree.vars, Finset.mem_singleton, reduceCtorEq, false_and,
      exists_false, Sum.inr.injEq, exists_eq_left, false_or, decide_eq_true_iff]
    cases y i <;> decide
  | and t₁ t₂ _ _ =>
    exfalso
    rcases t₁.vars_nonempty with ⟨v, hv⟩
    have hv2 : v ∉ t₂.vars := Finset.disjoint_left.mp hro.2.2 hv
    cases v with
    | inl i =>
      have ht := hL i (Finset.mem_union_left _ hv)
      simp only [MTree.eval, Bool.and_eq_true] at ht
      have h0 : t₂.eval (unitVec i) (fun _ => false) = t₂.eval (fun _ => false) (fun _ => false) := by
        refine t₂.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun _ _ => rfl)
        have hji : j ≠ i := fun h => hv2 (h ▸ hj)
        simp [unitVec, hji]
      rw [h0, t₂.eval_zero] at ht
      exact Bool.false_ne_true ht.2
    | inr i =>
      have ht := hR i (Finset.mem_union_left _ hv)
      simp only [MTree.eval, Bool.and_eq_true] at ht
      have h0 : t₂.eval (fun _ => false) (unitVec i) = t₂.eval (fun _ => false) (fun _ => false) := by
        refine t₂.eval_eq_of_eq_on_vars (fun _ _ => rfl) (fun j hj => ?_)
        have hji : j ≠ i := fun h => hv2 (h ▸ hj)
        simp [unitVec, hji]
      rw [h0, t₂.eval_zero] at ht
      exact Bool.false_ne_true ht.2
  | or t₁ t₂ ih₁ ih₂ =>
    have hL₁ : ∀ i, Sum.inl i ∈ t₁.vars → t₁.eval (unitVec i) (fun _ => false) = true := by
      intro i hi
      have ht := hL i (Finset.mem_union_left _ hi)
      have hi2 : Sum.inl i ∉ t₂.vars := Finset.disjoint_left.mp hro.2.2 hi
      have h0 : t₂.eval (unitVec i) (fun _ => false) = false := by
        refine (t₂.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun _ _ => rfl)).trans t₂.eval_zero
        have hji : j ≠ i := fun h => hi2 (h ▸ hj)
        simp [unitVec, hji]
      simp [MTree.eval, h0] at ht
      exact ht
    have hR₁ : ∀ i, Sum.inr i ∈ t₁.vars → t₁.eval (fun _ => false) (unitVec i) = true := by
      intro i hi
      have ht := hR i (Finset.mem_union_left _ hi)
      have hi2 : Sum.inr i ∉ t₂.vars := Finset.disjoint_left.mp hro.2.2 hi
      have h0 : t₂.eval (fun _ => false) (unitVec i) = false := by
        refine (t₂.eval_eq_of_eq_on_vars (fun _ _ => rfl) (fun j hj => ?_)).trans t₂.eval_zero
        have hji : j ≠ i := fun h => hi2 (h ▸ hj)
        simp [unitVec, hji]
      simp [MTree.eval, h0] at ht
      exact ht
    have hL₂ : ∀ i, Sum.inl i ∈ t₂.vars → t₂.eval (unitVec i) (fun _ => false) = true := by
      intro i hi
      have ht := hL i (Finset.mem_union_right _ hi)
      have hi1 : Sum.inl i ∉ t₁.vars := Finset.disjoint_right.mp hro.2.2 hi
      have h0 : t₁.eval (unitVec i) (fun _ => false) = false := by
        refine (t₁.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun _ _ => rfl)).trans t₁.eval_zero
        have hji : j ≠ i := fun h => hi1 (h ▸ hj)
        simp [unitVec, hji]
      simp [MTree.eval, h0] at ht
      exact ht
    have hR₂ : ∀ i, Sum.inr i ∈ t₂.vars → t₂.eval (fun _ => false) (unitVec i) = true := by
      intro i hi
      have ht := hR i (Finset.mem_union_right _ hi)
      have hi1 : Sum.inr i ∉ t₁.vars := Finset.disjoint_right.mp hro.2.2 hi
      have h0 : t₁.eval (fun _ => false) (unitVec i) = false := by
        refine (t₁.eval_eq_of_eq_on_vars (fun _ _ => rfl) (fun j hj => ?_)).trans t₁.eval_zero
        have hji : j ≠ i := fun h => hi1 (h ▸ hj)
        simp [unitVec, hji]
      simp [MTree.eval, h0] at ht
      exact ht
    intro x y
    simp only [MTree.eval, ih₁ hro.1 hL₁ hR₁ x y, ih₂ hro.2.1 hL₂ hR₂ x y, MTree.vars,
      Finset.mem_union]
    by_cases h : (∃ i, (Sum.inl i ∈ t₁.vars ∨ Sum.inl i ∈ t₂.vars) ∧ x i = true) ∨
        (∃ i, (Sum.inr i ∈ t₁.vars ∨ Sum.inr i ∈ t₂.vars) ∧ y i = true)
    · rw [decide_eq_true h]
      rcases h with ⟨i, hi | hi, hxi⟩ | ⟨i, hi | hi, hyi⟩
      · have : decide ((∃ i, Sum.inl i ∈ t₁.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t₁.vars ∧ y i = true)) = true :=
          decide_eq_true (Or.inl ⟨i, hi, hxi⟩)
        simp [this]
      · have : decide ((∃ i, Sum.inl i ∈ t₂.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t₂.vars ∧ y i = true)) = true :=
          decide_eq_true (Or.inl ⟨i, hi, hxi⟩)
        simp [this]
      · have : decide ((∃ i, Sum.inl i ∈ t₁.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t₁.vars ∧ y i = true)) = true :=
          decide_eq_true (Or.inr ⟨i, hi, hyi⟩)
        simp [this]
      · have : decide ((∃ i, Sum.inl i ∈ t₂.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t₂.vars ∧ y i = true)) = true :=
          decide_eq_true (Or.inr ⟨i, hi, hyi⟩)
        simp [this]
    · rw [decide_eq_false h]
      have h1 : ¬ ((∃ i, Sum.inl i ∈ t₁.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t₁.vars ∧ y i = true)) := by
        rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hyi⟩)
        · exact h (Or.inl ⟨i, Or.inl hi, hxi⟩)
        · exact h (Or.inr ⟨i, Or.inl hi, hyi⟩)
      have h2 : ¬ ((∃ i, Sum.inl i ∈ t₂.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t₂.vars ∧ y i = true)) := by
        rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hyi⟩)
        · exact h (Or.inl ⟨i, Or.inr hi, hxi⟩)
        · exact h (Or.inr ⟨i, Or.inr hi, hyi⟩)
      simp [decide_eq_false h1, decide_eq_false h2]

private lemma classify_mtree {n : ℕ} :
    ∀ (t : MTree n) (S : Finset (Fin n)),
      S.Nonempty →
      t.ReadOnce →
      (∀ i, Sum.inl i ∈ t.vars ↔ i ∈ S) →
      (∀ i, Sum.inr i ∈ t.vars ↔ i ∈ S) →
      (∀ i ∈ S, t.eval (unitVec i) (unitVec i) = true) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → t.eval (unitVec i) (unitVec j) = false) →
      (∀ i ∈ S, t.eval (unitVec i) (fun _ => false) = false ∧
                t.eval (fun _ => false) (unitVec i) = false) →
      ∃ M : Finset (Finset (Fin n)), IsMatching S M ∧
        ∀ x y, t.eval x y = matchFnOn S M x y := by
  intro t
  induction t with
  | leafL i =>
    intro S hS _ hL hR _ _ hzero
    have hi : i ∈ S := (hL i).mp (Finset.mem_singleton_self _)
    have h0 := (hzero i hi).1
    simp [MTree.eval, unitVec] at h0
  | leafR i =>
    intro S hS _ hL hR _ _ hzero
    have hi : i ∈ S := (hR i).mp (Finset.mem_singleton_self _)
    have h0 := (hzero i hi).2
    simp [MTree.eval, unitVec] at h0
  | or t₁ t₂ ih₁ ih₂ =>
    intro S hS hro hL hR hdiag hoff hzero
    have hsame : ∀ i ∈ S, Sum.inl i ∈ t₁.vars ↔ Sum.inr i ∈ t₁.vars := by
      intro i hi
      have hL_in : Sum.inl i ∈ t₁.vars ∨ Sum.inl i ∈ t₂.vars := Finset.mem_union.mp ((hL i).mpr hi)
      have hR_in : Sum.inr i ∈ t₁.vars ∨ Sum.inr i ∈ t₂.vars := Finset.mem_union.mp ((hR i).mpr hi)
      have h10 : t₁.eval (unitVec i) (fun _ => false) = false := by
        have h := (hzero i hi).1; simp [MTree.eval] at h; exact h.1
      have h01 : t₁.eval (fun _ => false) (unitVec i) = false := by
        have h := (hzero i hi).2; simp [MTree.eval] at h; exact h.1
      have h20 : t₂.eval (unitVec i) (fun _ => false) = false := by
        have h := (hzero i hi).1; simp [MTree.eval] at h; exact h.2
      have h02 : t₂.eval (fun _ => false) (unitVec i) = false := by
        have h := (hzero i hi).2; simp [MTree.eval] at h; exact h.2
      constructor
      · intro h1L
        by_contra h1R
        have h2L : Sum.inl i ∉ t₂.vars := Finset.disjoint_left.mp hro.2.2 h1L
        have he1 : t₁.eval (unitVec i) (unitVec i) = false := by
          rw [← h10]
          refine t₁.eval_eq_of_eq_on_vars (fun _ _ => rfl) (fun j hj => ?_)
          have hji : j ≠ i := fun h => h1R (h ▸ hj)
          simp [unitVec, hji]
        have he2 : t₂.eval (unitVec i) (unitVec i) = false := by
          rw [← h02]
          refine t₂.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun _ _ => rfl)
          have hji : j ≠ i := fun h => h2L (h ▸ hj)
          simp [unitVec, hji]
        have hd := hdiag i hi
        simp [MTree.eval, he1, he2] at hd
      · intro h1R
        by_contra h1L
        have h2R : Sum.inr i ∉ t₂.vars := Finset.disjoint_left.mp hro.2.2 h1R
        have he1 : t₁.eval (unitVec i) (unitVec i) = false := by
          rw [← h01]
          refine t₁.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun _ _ => rfl)
          have hji : j ≠ i := fun h => h1L (h ▸ hj)
          simp [unitVec, hji]
        have he2 : t₂.eval (unitVec i) (unitVec i) = false := by
          rw [← h20]
          refine t₂.eval_eq_of_eq_on_vars (fun _ _ => rfl) (fun j hj => ?_)
          have hji : j ≠ i := fun h => h2R (h ▸ hj)
          simp [unitVec, hji]
        have hd := hdiag i hi
        simp [MTree.eval, he1, he2] at hd
    let S₁ := S.filter (fun i => decide (Sum.inl i ∈ t₁.vars))
    let S₂ := S.filter (fun i => decide (Sum.inl i ∈ t₂.vars))
    have hL₁ : ∀ i, Sum.inl i ∈ t₁.vars ↔ i ∈ S₁ := by
      intro i
      simp only [S₁, Finset.mem_filter, decide_eq_true_eq]
      exact ⟨fun hi => ⟨(hL i).mp (Finset.mem_union_left _ hi), hi⟩, And.right⟩
    have hR₁ : ∀ i, Sum.inr i ∈ t₁.vars ↔ i ∈ S₁ := by
      intro i
      constructor
      · intro hi
        have hiS : i ∈ S := (hR i).mp (Finset.mem_union_left _ hi)
        exact (hL₁ i).mp ((hsame i hiS).mpr hi)
      · intro hi
        have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
        exact (hsame i hiS).mp ((hL₁ i).mpr hi)
    have hL₂ : ∀ i, Sum.inl i ∈ t₂.vars ↔ i ∈ S₂ := by
      intro i
      simp only [S₂, Finset.mem_filter, decide_eq_true_eq]
      exact ⟨fun hi => ⟨(hL i).mp (Finset.mem_union_right _ hi), hi⟩, And.right⟩
    have hR₂ : ∀ i, Sum.inr i ∈ t₂.vars ↔ i ∈ S₂ := by
      intro i
      constructor
      · intro hi
        have hiS : i ∈ S := (hR i).mp (Finset.mem_union_right _ hi)
        have h1R : Sum.inr i ∉ t₁.vars := Finset.disjoint_right.mp hro.2.2 hi
        have h1L : Sum.inl i ∉ t₁.vars := fun h => h1R ((hsame i hiS).mp h)
        have h2L : Sum.inl i ∈ t₂.vars := (Finset.mem_union.mp ((hL i).mpr hiS)).resolve_left h1L
        exact (hL₂ i).mp h2L
      · intro hi
        have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
        have h2L : Sum.inl i ∈ t₂.vars := (hL₂ i).mpr hi
        have h1L : Sum.inl i ∉ t₁.vars := Finset.disjoint_right.mp hro.2.2 h2L
        have h1R : Sum.inr i ∉ t₁.vars := fun h => h1L ((hsame i hiS).mpr h)
        exact (Finset.mem_union.mp ((hR i).mpr hiS)).resolve_left h1R
    have hS₁_ne : S₁.Nonempty := by
      rcases t₁.vars_nonempty with ⟨v, hv⟩
      cases v with
      | inl i => exact ⟨i, (hL₁ i).mp hv⟩
      | inr i => exact ⟨i, (hR₁ i).mp hv⟩
    have hS₂_ne : S₂.Nonempty := by
      rcases t₂.vars_nonempty with ⟨v, hv⟩
      cases v with
      | inl i => exact ⟨i, (hL₂ i).mp hv⟩
      | inr i => exact ⟨i, (hR₂ i).mp hv⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact Finset.disjoint_left.mp hro.2.2 ((hL₁ i).mpr h1) ((hL₂ i).mpr h2)
    have hunion : S₁ ∪ S₂ = S := by
      ext i
      rw [Finset.mem_union, ← hL₁, ← hL₂, ← Finset.mem_union, ← hL]
      rfl
    have hd₁ : ∀ i ∈ S₁, t₁.eval (unitVec i) (unitVec i) = true := by
      intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have h2L : Sum.inl i ∉ t₂.vars := Finset.disjoint_left.mp hro.2.2 ((hL₁ i).mpr hi)
      have h2R : Sum.inr i ∉ t₂.vars := Finset.disjoint_left.mp hro.2.2 ((hR₁ i).mpr hi)
      have he2 : t₂.eval (unitVec i) (unitVec i) = false := by
        rw [← t₂.eval_zero]
        refine t₂.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun j hj => ?_)
        · have hji : j ≠ i := fun h => h2L (h ▸ hj)
          simp [unitVec, hji]
        · have hji : j ≠ i := fun h => h2R (h ▸ hj)
          simp [unitVec, hji]
      have hd := hdiag i hiS
      simp [MTree.eval, he2] at hd
      exact hd
    have hd₂ : ∀ i ∈ S₂, t₂.eval (unitVec i) (unitVec i) = true := by
      intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have h1L : Sum.inl i ∉ t₁.vars := Finset.disjoint_right.mp hro.2.2 ((hL₂ i).mpr hi)
      have h1R : Sum.inr i ∉ t₁.vars := Finset.disjoint_right.mp hro.2.2 ((hR₂ i).mpr hi)
      have he1 : t₁.eval (unitVec i) (unitVec i) = false := by
        rw [← t₁.eval_zero]
        refine t₁.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun j hj => ?_)
        · have hji : j ≠ i := fun h => h1L (h ▸ hj)
          simp [unitVec, hji]
        · have hji : j ≠ i := fun h => h1R (h ▸ hj)
          simp [unitVec, hji]
      have hd := hdiag i hiS
      simp [MTree.eval, he1] at hd
      exact hd
    have ho₁ : ∀ i ∈ S₁, ∀ j ∈ S₁, i ≠ j → t₁.eval (unitVec i) (unitVec j) = false := by
      intro i hi j hj hne
      have h := hoff i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      simp [MTree.eval] at h; exact h.1
    have ho₂ : ∀ i ∈ S₂, ∀ j ∈ S₂, i ≠ j → t₂.eval (unitVec i) (unitVec j) = false := by
      intro i hi j hj hne
      have h := hoff i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      simp [MTree.eval] at h; exact h.2
    have hz₁ : ∀ i ∈ S₁, t₁.eval (unitVec i) (fun _ => false) = false ∧
        t₁.eval (fun _ => false) (unitVec i) = false := by
      intro i hi
      have h := hzero i (Finset.mem_filter.mp hi).1
      simp [MTree.eval] at h
      exact ⟨h.1.1, h.2.1⟩
    have hz₂ : ∀ i ∈ S₂, t₂.eval (unitVec i) (fun _ => false) = false ∧
        t₂.eval (fun _ => false) (unitVec i) = false := by
      intro i hi
      have h := hzero i (Finset.mem_filter.mp hi).1
      simp [MTree.eval] at h
      exact ⟨h.1.2, h.2.2⟩
    obtain ⟨M₁, hM₁, hev₁⟩ := ih₁ S₁ hS₁_ne hro.1 hL₁ hR₁ hd₁ ho₁ hz₁
    obtain ⟨M₂, hM₂, hev₂⟩ := ih₂ S₂ hS₂_ne hro.2.1 hL₂ hR₂ hd₂ ho₂ hz₂
    refine ⟨M₁ ∪ M₂, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with he1 | he2
        · exact ⟨(hM₁.1 e he1).1, (hM₁.1 e he1).2.trans (hunion ▸ Finset.subset_union_left)⟩
        · exact ⟨(hM₂.1 e he2).1, (hM₂.1 e he2).2.trans (hunion ▸ Finset.subset_union_right)⟩
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
        · exact hM₁.2 e₁ h1 e₂ h2 hne
        · exact Disjoint.mono (hM₁.1 e₁ h1).2 (hM₂.1 e₂ h2).2 hdisj
        · exact Disjoint.mono (hM₂.1 e₁ h1).2 (hM₁.1 e₂ h2).2 hdisj.symm
        · exact hM₂.2 e₁ h1 e₂ h2 hne
    · intro x y
      simp only [MTree.eval, hev₁ x y, hev₂ x y, matchFnOn]
      rw [← hunion]
      by_cases h : (∃ i ∈ S₁ ∪ S₂, x i = true ∧ y i = true) ∨
          (∃ e ∈ M₁ ∪ M₂, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))
      · rw [decide_eq_true h]
        rcases h with ⟨i, hi, hxi, hyi⟩ | ⟨e, he, hex⟩
        · rcases Finset.mem_union.mp hi with hi1 | hi2
          · have : decide ((∃ i ∈ S₁, x i = true ∧ y i = true) ∨
                (∃ e ∈ M₁, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) = true :=
              decide_eq_true (Or.inl ⟨i, hi1, hxi, hyi⟩)
            simp [this]
          · have : decide ((∃ i ∈ S₂, x i = true ∧ y i = true) ∨
                (∃ e ∈ M₂, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) = true :=
              decide_eq_true (Or.inl ⟨i, hi2, hxi, hyi⟩)
            simp [this]
        · rcases Finset.mem_union.mp he with he1 | he2
          · have : decide ((∃ i ∈ S₁, x i = true ∧ y i = true) ∨
                (∃ e ∈ M₁, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) = true :=
              decide_eq_true (Or.inr ⟨e, he1, hex⟩)
            simp [this]
          · have : decide ((∃ i ∈ S₂, x i = true ∧ y i = true) ∨
                (∃ e ∈ M₂, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) = true :=
              decide_eq_true (Or.inr ⟨e, he2, hex⟩)
            simp [this]
      · rw [decide_eq_false h]
        have h1 : ¬ ((∃ i ∈ S₁, x i = true ∧ y i = true) ∨
            (∃ e ∈ M₁, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) := by
          rintro (⟨i, hi, hxy⟩ | ⟨e, he, hex⟩)
          · exact h (Or.inl ⟨i, Finset.mem_union_left _ hi, hxy⟩)
          · exact h (Or.inr ⟨e, Finset.mem_union_left _ he, hex⟩)
        have h2 : ¬ ((∃ i ∈ S₂, x i = true ∧ y i = true) ∨
            (∃ e ∈ M₂, (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) := by
          rintro (⟨i, hi, hxy⟩ | ⟨e, he, hex⟩)
          · exact h (Or.inl ⟨i, Finset.mem_union_right _ hi, hxy⟩)
          · exact h (Or.inr ⟨e, Finset.mem_union_right _ he, hex⟩)
        simp [decide_eq_false h1, decide_eq_false h2]
  | and t₁ t₂ _ _ =>
    intro S hS hro hL hR hdiag hoff _
    have hboth : ∀ i ∈ S, (Sum.inl i ∈ t₁.vars ∨ Sum.inr i ∈ t₁.vars) ∧
        (Sum.inl i ∈ t₂.vars ∨ Sum.inr i ∈ t₂.vars) := by
      intro i hi
      have hd := hdiag i hi
      simp only [MTree.eval, Bool.and_eq_true] at hd
      constructor
      · by_contra hno
        push_neg at hno
        have h0 : t₁.eval (unitVec i) (unitVec i) = false := by
          rw [← t₁.eval_zero]
          refine t₁.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun j hj => ?_)
          · have hji : j ≠ i := fun h => hno.1 (h ▸ hj); simp [unitVec, hji]
          · have hji : j ≠ i := fun h => hno.2 (h ▸ hj); simp [unitVec, hji]
        exact Bool.false_ne_true (h0.symm.trans hd.1)
      · by_contra hno
        push_neg at hno
        have h0 : t₂.eval (unitVec i) (unitVec i) = false := by
          rw [← t₂.eval_zero]
          refine t₂.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun j hj => ?_)
          · have hji : j ≠ i := fun h => hno.1 (h ▸ hj); simp [unitVec, hji]
          · have hji : j ≠ i := fun h => hno.2 (h ▸ hj); simp [unitVec, hji]
        exact Bool.false_ne_true (h0.symm.trans hd.2)
    have hexact : ∀ i ∈ S,
        (Sum.inl i ∈ t₁.vars ∧ Sum.inr i ∉ t₁.vars ∧ Sum.inl i ∉ t₂.vars ∧ Sum.inr i ∈ t₂.vars) ∨
        (Sum.inl i ∉ t₁.vars ∧ Sum.inr i ∈ t₁.vars ∧ Sum.inl i ∈ t₂.vars ∧ Sum.inr i ∉ t₂.vars) := by
      intro i hi
      rcases hboth i hi with ⟨h1L | h1R, h2L | h2R⟩
      · exact absurd h2L (Finset.disjoint_left.mp hro.2.2 h1L)
      · left
        exact ⟨h1L, Finset.disjoint_right.mp hro.2.2 h2R, Finset.disjoint_left.mp hro.2.2 h1L, h2R⟩
      · right
        exact ⟨Finset.disjoint_right.mp hro.2.2 h2L, h1R, h2L, Finset.disjoint_left.mp hro.2.2 h1R⟩
      · exact absurd h2R (Finset.disjoint_left.mp hro.2.2 h1R)
    have ht₁_or : ∀ x y, t₁.eval x y =
        decide ((∃ i, Sum.inl i ∈ t₁.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t₁.vars ∧ y i = true)) := by
      refine t₁.all_unit_true_is_or hro.1 ?_ ?_
      · intro i hi
        have hiS : i ∈ S := (hL i).mp (Finset.mem_union_left _ hi)
        have h1R : Sum.inr i ∉ t₁.vars := by
          rcases hexact i hiS with ⟨_, h1R, _, _⟩ | ⟨h1L, _, _, _⟩
          · exact h1R
          · exact absurd hi h1L
        have hd := (Bool.and_eq_true _ _).mp (hdiag i hiS)
        rw [← hd.1]
        refine t₁.eval_eq_of_eq_on_vars (fun _ _ => rfl) (fun j hj => ?_)
        have hji : j ≠ i := fun h => h1R (h ▸ hj)
        simp [unitVec, hji]
      · intro i hi
        have hiS : i ∈ S := (hR i).mp (Finset.mem_union_left _ hi)
        have h1L : Sum.inl i ∉ t₁.vars := by
          rcases hexact i hiS with ⟨_, h1R, _, _⟩ | ⟨h1L, _, _, _⟩
          · exact absurd hi h1R
          · exact h1L
        have hd := (Bool.and_eq_true _ _).mp (hdiag i hiS)
        rw [← hd.1]
        refine t₁.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun _ _ => rfl)
        have hji : j ≠ i := fun h => h1L (h ▸ hj)
        simp [unitVec, hji]
    have ht₂_or : ∀ x y, t₂.eval x y =
        decide ((∃ i, Sum.inl i ∈ t₂.vars ∧ x i = true) ∨ (∃ i, Sum.inr i ∈ t₂.vars ∧ y i = true)) := by
      refine t₂.all_unit_true_is_or hro.2.1 ?_ ?_
      · intro i hi
        have hiS : i ∈ S := (hL i).mp (Finset.mem_union_right _ hi)
        have h2R : Sum.inr i ∉ t₂.vars := by
          rcases hexact i hiS with ⟨_, _, h2L, _⟩ | ⟨_, _, _, h2R⟩
          · exact absurd hi h2L
          · exact h2R
        have hd := (Bool.and_eq_true _ _).mp (hdiag i hiS)
        rw [← hd.2]
        refine t₂.eval_eq_of_eq_on_vars (fun _ _ => rfl) (fun j hj => ?_)
        have hji : j ≠ i := fun h => h2R (h ▸ hj)
        simp [unitVec, hji]
      · intro i hi
        have hiS : i ∈ S := (hR i).mp (Finset.mem_union_right _ hi)
        have h2L : Sum.inl i ∉ t₂.vars := by
          rcases hexact i hiS with ⟨_, _, h2L, _⟩ | ⟨_, _, _, h2R⟩
          · exact h2L
          · exact absurd hi h2R
        have hd := (Bool.and_eq_true _ _).mp (hdiag i hiS)
        rw [← hd.2]
        refine t₂.eval_eq_of_eq_on_vars (fun j hj => ?_) (fun _ _ => rfl)
        have hji : j ≠ i := fun h => h2L (h ▸ hj)
        simp [unitVec, hji]
    have huniqL : ∀ i ∈ S, ∀ j ∈ S, Sum.inl i ∈ t₁.vars → Sum.inl j ∈ t₁.vars → i = j := by
      intro i hi j hj hi1 hj1
      by_contra hne
      have hj2R : Sum.inr j ∈ t₂.vars := by
        rcases hexact j hj with ⟨_, _, _, h2R⟩ | ⟨h1L, _, _, _⟩
        · exact h2R
        · exact absurd hj1 h1L
      have h := hoff i hi j hj hne
      simp only [MTree.eval, ht₁_or, ht₂_or] at h
      have h1t : decide ((∃ k, Sum.inl k ∈ t₁.vars ∧ unitVec i k = true) ∨
          (∃ k, Sum.inr k ∈ t₁.vars ∧ unitVec j k = true)) = true :=
        decide_eq_true (Or.inl ⟨i, hi1, by simp [unitVec]⟩)
      have h2t : decide ((∃ k, Sum.inl k ∈ t₂.vars ∧ unitVec i k = true) ∨
          (∃ k, Sum.inr k ∈ t₂.vars ∧ unitVec j k = true)) = true :=
        decide_eq_true (Or.inr ⟨j, hj2R, by simp [unitVec]⟩)
      rw [h1t, h2t] at h
      exact Bool.false_ne_true.symm h
    have huniqR : ∀ i ∈ S, ∀ j ∈ S, Sum.inr i ∈ t₁.vars → Sum.inr j ∈ t₁.vars → i = j := by
      intro i hi j hj hi1 hj1
      by_contra hne
      have hj2L : Sum.inl j ∈ t₂.vars := by
        rcases hexact j hj with ⟨_, h1R, _, _⟩ | ⟨_, _, h2L, _⟩
        · exact absurd hj1 h1R
        · exact h2L
      have h := hoff j hj i hi (Ne.symm hne)
      simp only [MTree.eval, ht₁_or, ht₂_or] at h
      have h1t : decide ((∃ k, Sum.inl k ∈ t₁.vars ∧ unitVec j k = true) ∨
          (∃ k, Sum.inr k ∈ t₁.vars ∧ unitVec i k = true)) = true :=
        decide_eq_true (Or.inr ⟨i, hi1, by simp [unitVec]⟩)
      have h2t : decide ((∃ k, Sum.inl k ∈ t₂.vars ∧ unitVec j k = true) ∨
          (∃ k, Sum.inr k ∈ t₂.vars ∧ unitVec i k = true)) = true :=
        decide_eq_true (Or.inl ⟨j, hj2L, by simp [unitVec]⟩)
      rw [h1t, h2t] at h
      exact Bool.false_ne_true.symm h
    by_cases hcard : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
      intro x y
      simp only [MTree.eval, ht₁_or, ht₂_or, matchFnOn, Finset.mem_singleton, Finset.notMem_empty,
        false_and, exists_false, or_false]
      have ha_vars : ∀ k, Sum.inl k ∈ t₁.vars ∨ Sum.inr k ∈ t₁.vars → k = a := by
        intro k hk
        rcases hk with h1 | h1
        · exact Finset.mem_singleton.mp ((hL k).mp (Finset.mem_union_left _ h1))
        · exact Finset.mem_singleton.mp ((hR k).mp (Finset.mem_union_left _ h1))
      have ha_vars2 : ∀ k, Sum.inl k ∈ t₂.vars ∨ Sum.inr k ∈ t₂.vars → k = a := by
        intro k hk
        rcases hk with h1 | h1
        · exact Finset.mem_singleton.mp ((hL k).mp (Finset.mem_union_right _ h1))
        · exact Finset.mem_singleton.mp ((hR k).mp (Finset.mem_union_right _ h1))
      rcases hexact a (Finset.mem_singleton_self a) with ⟨h1L, h1R, h2L, h2R⟩ | ⟨h1L, h1R, h2L, h2R⟩
      · have he1 : ((∃ k, Sum.inl k ∈ t₁.vars ∧ x k = true) ∨ (∃ k, Sum.inr k ∈ t₁.vars ∧ y k = true)) ↔
            x a = true := by
          constructor
          · rintro (⟨k, hk, hxk⟩ | ⟨k, hk, _⟩)
            · rwa [← ha_vars k (Or.inl hk)]
            · exact absurd (ha_vars k (Or.inr hk) ▸ hk) h1R
          · intro hx; exact Or.inl ⟨a, h1L, hx⟩
        have he2 : ((∃ k, Sum.inl k ∈ t₂.vars ∧ x k = true) ∨ (∃ k, Sum.inr k ∈ t₂.vars ∧ y k = true)) ↔
            y a = true := by
          constructor
          · rintro (⟨k, hk, _⟩ | ⟨k, hk, hyk⟩)
            · exact absurd (ha_vars2 k (Or.inl hk) ▸ hk) h2L
            · rwa [← ha_vars2 k (Or.inr hk)]
          · intro hy; exact Or.inr ⟨a, h2R, hy⟩
        simp only [he1, he2, exists_eq_left]
        cases x a <;> cases y a <;> decide
      · have he1 : ((∃ k, Sum.inl k ∈ t₁.vars ∧ x k = true) ∨ (∃ k, Sum.inr k ∈ t₁.vars ∧ y k = true)) ↔
            y a = true := by
          constructor
          · rintro (⟨k, hk, _⟩ | ⟨k, hk, hyk⟩)
            · exact absurd (ha_vars k (Or.inl hk) ▸ hk) h1L
            · rwa [← ha_vars k (Or.inr hk)]
          · intro hy; exact Or.inr ⟨a, h1R, hy⟩
        have he2 : ((∃ k, Sum.inl k ∈ t₂.vars ∧ x k = true) ∨ (∃ k, Sum.inr k ∈ t₂.vars ∧ y k = true)) ↔
            x a = true := by
          constructor
          · rintro (⟨k, hk, hxk⟩ | ⟨k, hk, _⟩)
            · rwa [← ha_vars2 k (Or.inl hk)]
            · exact absurd (ha_vars2 k (Or.inr hk) ▸ hk) h2R
          · intro hx; exact Or.inl ⟨a, h2L, hx⟩
        simp only [he1, he2, exists_eq_left]
        cases x a <;> cases y a <;> decide
    · have hge2 : 2 ≤ S.card := by
        have hpos : 0 < S.card := hS.card_pos
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hpair : ∃ u v, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧
          Sum.inl u ∈ t₁.vars ∧ Sum.inr v ∈ t₁.vars ∧
          Sum.inr u ∈ t₂.vars ∧ Sum.inl v ∈ t₂.vars := by
        rcases hexact a ha with ⟨ha1L, _, _, ha2R⟩ | ⟨_, ha1R, ha2L, _⟩
        · rcases hexact b hb with ⟨hb1L, _, _, _⟩ | ⟨_, hb1R, hb2L, _⟩
          · exact absurd (huniqL a ha b hb ha1L hb1L) hab
          · exact ⟨a, b, ha, hb, hab, ha1L, hb1R, ha2R, hb2L⟩
        · rcases hexact b hb with ⟨hb1L, _, _, hb2R⟩ | ⟨_, hb1R, _, _⟩
          · exact ⟨b, a, hb, ha, hab.symm, hb1L, ha1R, hb2R, ha2L⟩
          · exact absurd (huniqR a ha b hb ha1R hb1R) hab
      rcases hpair with ⟨u, v, huS, hvS, huv, hu1L, hv1R, hu2R, hv2L⟩
      have hSeq : S = {u, v} := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hk
          rcases hexact k hk with ⟨hk1L, _, _, _⟩ | ⟨_, hk1R, _, _⟩
          · left; exact huniqL k hk u huS hk1L hu1L
          · right; exact huniqR k hk v hvS hk1R hv1R
        · rintro (rfl | rfl)
          · exact huS
          · exact hvS
      refine ⟨{{u, v}}, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro e he
          rw [Finset.mem_singleton.mp he]
          exact ⟨Finset.card_pair huv, by rw [hSeq]⟩
        · intro e₁ he₁ e₂ he₂ hne
          exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne
      · intro x y
        simp only [MTree.eval, ht₁_or, ht₂_or, matchFnOn, hSeq, Finset.mem_singleton]
        have h1L_iff : ∀ k, Sum.inl k ∈ t₁.vars ↔ k = u := by
          intro k
          constructor
          · intro hk
            have hkS : k ∈ S := (hL k).mp (Finset.mem_union_left _ hk)
            exact huniqL k hkS u huS hk hu1L
          · rintro rfl; exact hu1L
        have h1R_iff : ∀ k, Sum.inr k ∈ t₁.vars ↔ k = v := by
          intro k
          constructor
          · intro hk
            have hkS : k ∈ S := (hR k).mp (Finset.mem_union_left _ hk)
            exact huniqR k hkS v hvS hk hv1R
          · rintro rfl; exact hv1R
        have h2L_iff : ∀ k, Sum.inl k ∈ t₂.vars ↔ k = v := by
          intro k
          constructor
          · intro hk
            have hkS : k ∈ S := (hL k).mp (Finset.mem_union_right _ hk)
            have hk1L : Sum.inl k ∉ t₁.vars := Finset.disjoint_right.mp hro.2.2 hk
            rcases hexact k hkS with ⟨h, _, _, _⟩ | ⟨_, hk1R, _, _⟩
            · exact absurd h hk1L
            · exact huniqR k hkS v hvS hk1R hv1R
          · rintro rfl; exact hv2L
        have h2R_iff : ∀ k, Sum.inr k ∈ t₂.vars ↔ k = u := by
          intro k
          constructor
          · intro hk
            have hkS : k ∈ S := (hR k).mp (Finset.mem_union_right _ hk)
            have hk1R : Sum.inr k ∉ t₁.vars := Finset.disjoint_right.mp hro.2.2 hk
            rcases hexact k hkS with ⟨hk1L, _, _, _⟩ | ⟨_, h, _, _⟩
            · exact huniqL k hkS u huS hk1L hu1L
            · exact absurd h hk1R
          · rintro rfl; exact hu2R
        simp only [h1L_iff, h1R_iff, h2L_iff, h2R_iff, exists_eq_left, exists_eq_or_imp,
          Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        cases x u <;> cases x v <;> cases y u <;> cases y v <;> decide

private lemma optimal_circuit_is_matchFn {n : ℕ} (hn : 2 ≤ n) (C : Circuit)
    (hM : Monotone2 C) (hsz : C.size + 1 ≤ 2 * n)
    (hrep : Represents (fun i j : Fin n => decide (i = j)) C) :
    ∃ M : Finset (Finset (Fin n)), IsMatching Finset.univ M ∧
      ∀ x y, C.eval (List.ofFn x ++ List.ofFn y) = matchFn M x y := by
  have heval_zeroL : ∀ i : Fin n, C.eval (List.ofFn (fun _ : Fin n => false) ++ List.ofFn (unitVec i)) = false := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by intro h; rw [h0] at h; exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have hle : C.eval (List.ofFn (fun _ : Fin n => false) ++ List.ofFn (unitVec i)) ≤
        C.eval (oneEach j i) := by
      unfold Circuit.eval
      refine monotone2_wires_mono C hM (by simp [oneEach]) (fun k => ?_) C.output
      by_cases hk : k < n
      · simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left, hk]
      · by_cases hk2 : k < n + n
        · simp only [oneEach, unitVec, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
          simp [show k - n < n by omega]
          exact le_refl _
        · simp only [oneEach, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have hf : C.eval (oneEach j i) = false := by rw [hrep j i]; simp [hj]
    rw [hf] at hle
    exact Bool.eq_false_of_le_false hle
  have heval_zeroR : ∀ i : Fin n, C.eval (List.ofFn (unitVec i) ++ List.ofFn (fun _ : Fin n => false)) = false := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by intro h; rw [h0] at h; exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have hle : C.eval (List.ofFn (unitVec i) ++ List.ofFn (fun _ : Fin n => false)) ≤
        C.eval (oneEach i j) := by
      unfold Circuit.eval
      refine monotone2_wires_mono C hM (by simp [oneEach]) (fun k => ?_) C.output
      by_cases hk : k < n
      · simp [oneEach, unitVec, List.getD_eq_getElem?_getD, List.getElem?_append_left, hk]
      · by_cases hk2 : k < n + n
        · simp only [oneEach, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
          simp [show k - n < n by omega]
        · simp only [oneEach, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have hf : C.eval (oneEach i j) = false := by rw [hrep i j]; simp [hj.symm]
    rw [hf] at hle
    exact Bool.eq_false_of_le_false hle
  have hall_inp : ∀ k < 2 * n, k ∈ reach C (2 * n) C.output := by
    intro k hk
    by_contra hnot
    by_cases hkn : k < n
    · let i : Fin n := ⟨k, hkn⟩
      have heq := reach_eq_on_wires C (2 * n)
        (inp₁ := List.ofFn (unitVec i) ++ List.ofFn (unitVec i))
        (inp₂ := List.ofFn (fun _ : Fin n => false) ++ List.ofFn (unitVec i))
        (by simp; omega) (by simp; omega) C.output (fun m hm hmr => ?_)
      · have h1 : C.eval (List.ofFn (unitVec i) ++ List.ofFn (unitVec i)) = true := by
          change C.eval (oneEach i i) = true; rw [hrep i i]; simp
        have h2 := heval_zeroL i
        unfold Circuit.eval at h1 h2
        rw [heq] at h1
        exact Bool.false_ne_true.symm (h1.symm.trans h2)
      · have hmk : m ≠ k := fun h => hnot (h ▸ hmr)
        by_cases hmn : m < n
        · simp [unitVec, List.getD_eq_getElem?_getD, List.getElem?_append_left, hmn,
            Fin.ext_iff, i, hmk]
        · simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
          simp
    · let i : Fin n := ⟨k - n, by omega⟩
      have heq := reach_eq_on_wires C (2 * n)
        (inp₁ := List.ofFn (unitVec i) ++ List.ofFn (unitVec i))
        (inp₂ := List.ofFn (unitVec i) ++ List.ofFn (fun _ : Fin n => false))
        (by simp; omega) (by simp; omega) C.output (fun m hm hmr => ?_)
      · have h1 : C.eval (List.ofFn (unitVec i) ++ List.ofFn (unitVec i)) = true := by
          change C.eval (oneEach i i) = true; rw [hrep i i]; simp
        have h2 := heval_zeroR i
        unfold Circuit.eval at h1 h2
        rw [heq] at h1
        exact Bool.false_ne_true.symm (h1.symm.trans h2)
      · have hmk : m ≠ k := fun h => hnot (h ▸ hmr)
        by_cases hmn : m < n
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hmn]
        · have hsub : m - n ≠ k - n := by omega
          have hmn2 : m - n < n := by omega
          have hne_fin : (⟨m - n, hmn2⟩ : Fin n) ≠ i := fun h => hsub (congrArg Fin.val h)
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem?_ofFn, hmn2, ↓reduceDIte, Option.getD_some]
          simp [unitVec, hne_fin, hne_fin.symm]
  have hout_lt : C.output < 2 * n + C.gates.length := by
    by_contra hge
    push_neg at hge
    have h0 := hrep ⟨0, by omega⟩ ⟨0, by omega⟩
    unfold Circuit.eval at h0
    rw [wires_getD_oob C (oneEach ⟨0, by omega⟩ ⟨0, by omega⟩) C.output (by simp [oneEach]; omega)] at h0
    simp at h0
  let R := reach C (2 * n) C.output
  let G := R.filter (fun w => decide (2 * n ≤ w))
  have hG_sub : G ⊆ (Finset.range C.gates.length).image (fun j => 2 * n + j) := by
    intro w hw
    simp only [G, Finset.mem_filter, decide_eq_true_eq] at hw
    have hw_le := mem_reach_le C (2 * n) C.output w hw.1
    rw [Finset.mem_image]
    exact ⟨w - 2 * n, Finset.mem_range.mpr (by omega), by omega⟩
  have hG_card_le : G.card ≤ 2 * n - 1 := by
    have h1 := Finset.card_le_card hG_sub
    have h2 := Finset.card_image_le (s := Finset.range C.gates.length) (f := fun j => 2 * n + j)
    rw [Finset.card_range] at h2
    have h3 : C.gates.length ≤ 2 * n - 1 := by unfold Circuit.size at hsz; omega
    omega
  have hR_card : R.card = 2 * n + G.card := by
    have hpart : R = Finset.range (2 * n) ∪ G := by
      ext w
      simp only [Finset.mem_union, Finset.mem_range, G, Finset.mem_filter, decide_eq_true_eq]
      constructor
      · intro hw
        by_cases hlt : w < 2 * n
        · left; exact hlt
        · right; exact ⟨hw, by omega⟩
      · rintro (hlt | ⟨hw, _⟩)
        · exact hall_inp w hlt
        · exact hw
    have hdisj : Disjoint (Finset.range (2 * n)) G := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_range] at hw1
      simp only [G, Finset.mem_filter, decide_eq_true_eq] at hw2
      omega
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_range]
  have herase_sub : R.erase C.output ⊆ G.biUnion (gateParents C (2 * n)) := by
    have hrec : ∀ w ∈ R, ∀ x ∈ reach C (2 * n) w, x ≠ w →
        x ∈ (G.filter (· ≤ w)).biUnion (gateParents C (2 * n)) := by
      intro w hw
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro x hx hne
        rw [reach_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
        rcases hx with rfl | ⟨u, hu, hxu⟩
        · exact absurd rfl hne
        · have hwG : w ∈ G := by
            simp only [G, Finset.mem_filter, decide_eq_true_eq]
            refine ⟨hw, ?_⟩
            by_contra hlt
            unfold gateParents at hu
            have hcond : ¬ (2 * n ≤ w ∧ w - 2 * n < C.gates.length) := by omega
            rw [dif_neg hcond] at hu
            simp at hu
          by_cases hxu_eq : x = u
          · rw [hxu_eq]
            exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hwG, le_refl w⟩, hu⟩
          · have huR : u ∈ R := by
              have hsub : reach C (2 * n) u ⊆ reach C (2 * n) w :=
                reach_subset_of_mem_gateParents C (2 * n) w u hu
              have hwsub : ∀ y ∈ reach C (2 * n) w, y ∈ R := by
                intro y hy
                clear ih
                have htrans : ∀ a b c, b ∈ reach C (2 * n) a → c ∈ reach C (2 * n) b → c ∈ reach C (2 * n) a := by
                  intro a
                  induction a using Nat.strong_induction_on with
                  | ind a iha =>
                    intro b c hba hcb
                    rw [reach_eq, Finset.mem_insert, Finset.mem_biUnion] at hba
                    rcases hba with rfl | ⟨v, hv, hbv⟩
                    · exact hcb
                    · exact reach_subset_of_mem_gateParents C (2 * n) a v hv
                        (iha v (mem_gateParents_lt C (2 * n) a v hv) b c hbv hcb)
                exact htrans C.output w y hw hy
              exact hwsub u (reach_subset_of_mem_gateParents C (2 * n) w u hu (self_mem_reach _ _ _))
            have hih := ih u (mem_gateParents_lt C (2 * n) w u hu) huR x hxu hxu_eq
            rcases Finset.mem_biUnion.mp hih with ⟨v, hv, hxv⟩
            rw [Finset.mem_filter] at hv
            exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hv.1, le_trans hv.2 (Nat.le_of_lt (mem_gateParents_lt _ _ _ _ hu))⟩, hxv⟩
    intro x hx
    rw [Finset.mem_erase] at hx
    have h := hrec C.output (self_mem_reach C (2 * n) C.output) x hx.2 hx.1
    rcases Finset.mem_biUnion.mp h with ⟨v, hv, hxv⟩
    exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_filter.mp hv).1, hxv⟩
  have hsum_le : ∑ w ∈ G, (gateParents C (2 * n) w).card ≤ 2 * G.card := by
    calc
      ∑ w ∈ G, (gateParents C (2 * n) w).card ≤ ∑ _w ∈ G, 2 :=
        Finset.sum_le_sum (fun w _ => gateParents_card_le C hM (2 * n) w)
      _ = 2 * G.card := by simp [mul_comm]
  have herase_card : (R.erase C.output).card = 2 * n + G.card - 1 := by
    rw [Finset.card_erase_of_mem (self_mem_reach C (2 * n) C.output), hR_card]
  have hbi_ge : 2 * n + G.card - 1 ≤ (G.biUnion (gateParents C (2 * n))).card := by
    rw [← herase_card]; exact Finset.card_le_card herase_sub
  have hbi_le : (G.biUnion (gateParents C (2 * n))).card ≤ ∑ w ∈ G, (gateParents C (2 * n) w).card :=
    Finset.card_biUnion_le
  have hG_card : G.card = 2 * n - 1 := by omega
  have hbi_eq : (G.biUnion (gateParents C (2 * n))).card = ∑ w ∈ G, (gateParents C (2 * n) w).card := by omega
  have hsum_eq : ∑ w ∈ G, (gateParents C (2 * n) w).card = 2 * G.card := by omega
  have hdeg2 : ∀ w ∈ G, (gateParents C (2 * n) w).card = 2 := by
    intro w hw
    by_contra hne
    have hlt : (gateParents C (2 * n) w).card < 2 :=
      Nat.lt_of_le_of_ne (gateParents_card_le C hM (2 * n) w) hne
    have h1 := Finset.add_sum_erase G (fun x => (gateParents C (2 * n) x).card) hw
    have h2 : ∑ x ∈ G.erase w, (gateParents C (2 * n) x).card ≤ 2 * (G.erase w).card := by
      calc
        ∑ x ∈ G.erase w, (gateParents C (2 * n) x).card ≤ ∑ _x ∈ G.erase w, 2 :=
          Finset.sum_le_sum (fun x _ => gateParents_card_le C hM (2 * n) x)
        _ = 2 * (G.erase w).card := by simp [mul_comm]
    have h3 : (G.erase w).card + 1 = G.card := Finset.card_erase_add_one hw
    omega
  have hpar_disj : ∀ w₁ ∈ G, ∀ w₂ ∈ G, w₁ ≠ w₂ →
      Disjoint (gateParents C (2 * n) w₁) (gateParents C (2 * n) w₂) :=
    biUnion_card_eq_sum_iff_disjoint G (gateParents C (2 * n)) hbi_eq
  have hreach_trans : ∀ a b c, b ∈ reach C (2 * n) a → c ∈ reach C (2 * n) b → c ∈ reach C (2 * n) a := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a iha =>
      intro b c hba hcb
      rw [reach_eq, Finset.mem_insert, Finset.mem_biUnion] at hba
      rcases hba with rfl | ⟨v, hv, hbv⟩
      · exact hcb
      · exact reach_subset_of_mem_gateParents C (2 * n) a v hv
          (iha v (mem_gateParents_lt C (2 * n) a v hv) b c hbv hcb)
  have hstep_parent : ∀ a b, b ∈ reach C (2 * n) a → b ≠ a →
      ∃ p ∈ reach C (2 * n) a, b ∈ gateParents C (2 * n) p := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a iha =>
      intro b hba hne
      rw [reach_eq, Finset.mem_insert, Finset.mem_biUnion] at hba
      rcases hba with rfl | ⟨v, hv, hbv⟩
      · exact absurd rfl hne
      · by_cases hbv_eq : b = v
        · exact ⟨a, self_mem_reach _ _ _, hbv_eq ▸ hv⟩
        · obtain ⟨p, hp, hbp⟩ := iha v (mem_gateParents_lt C (2 * n) a v hv) b hbv hbv_eq
          exact ⟨p, reach_subset_of_mem_gateParents C (2 * n) a v hv hp, hbp⟩
  have hchildren_disj : ∀ w ∈ G, ∀ u ∈ gateParents C (2 * n) w, ∀ v ∈ gateParents C (2 * n) w,
      u ≠ v → Disjoint (reach C (2 * n) u) (reach C (2 * n) v) := by
    intro w hw u hu v hv huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    let common := reach C (2 * n) u ∩ reach C (2 * n) v
    have hne_c : common.Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxu, hxv⟩⟩
    let y := common.max' hne_c
    have hy_mem : y ∈ common := Finset.max'_mem common hne_c
    have hyu : y ∈ reach C (2 * n) u := (Finset.mem_inter.mp hy_mem).1
    have hyv : y ∈ reach C (2 * n) v := (Finset.mem_inter.mp hy_mem).2
    have hpu : ∃ p ∈ G, p ≤ w ∧ y ∈ gateParents C (2 * n) p ∧ (p = w ∨ p ∈ reach C (2 * n) u) := by
      by_cases hyu_eq : y = u
      · exact ⟨w, hw, le_refl w, hyu_eq ▸ hu, Or.inl rfl⟩
      · obtain ⟨p, hpu, hyp⟩ := hstep_parent u y hyu hyu_eq
        have hpR : p ∈ R := hreach_trans C.output w p (Finset.mem_filter.mp hw).1
          (reach_subset_of_mem_gateParents C (2 * n) w u hu hpu)
        have hpG : p ∈ G := by
          simp only [G, Finset.mem_filter, decide_eq_true_eq]
          refine ⟨hpR, ?_⟩
          by_contra hlt
          unfold gateParents at hyp
          have hcond : ¬ (2 * n ≤ p ∧ p - 2 * n < C.gates.length) := by omega
          rw [dif_neg hcond] at hyp; simp at hyp
        exact ⟨p, hpG, le_trans (mem_reach_le _ _ _ _ hpu) (Nat.le_of_lt (mem_gateParents_lt _ _ _ _ hu)),
          hyp, Or.inr hpu⟩
    have hpv : ∃ q ∈ G, q ≤ w ∧ y ∈ gateParents C (2 * n) q ∧ (q = w ∨ q ∈ reach C (2 * n) v) := by
      by_cases hyv_eq : y = v
      · exact ⟨w, hw, le_refl w, hyv_eq ▸ hv, Or.inl rfl⟩
      · obtain ⟨q, hqv, hyq⟩ := hstep_parent v y hyv hyv_eq
        have hqR : q ∈ R := hreach_trans C.output w q (Finset.mem_filter.mp hw).1
          (reach_subset_of_mem_gateParents C (2 * n) w v hv hqv)
        have hqG : q ∈ G := by
          simp only [G, Finset.mem_filter, decide_eq_true_eq]
          refine ⟨hqR, ?_⟩
          by_contra hlt
          unfold gateParents at hyq
          have hcond : ¬ (2 * n ≤ q ∧ q - 2 * n < C.gates.length) := by omega
          rw [dif_neg hcond] at hyq; simp at hyq
        exact ⟨q, hqG, le_trans (mem_reach_le _ _ _ _ hqv) (Nat.le_of_lt (mem_gateParents_lt _ _ _ _ hv)),
          hyq, Or.inr hqv⟩
    rcases hpu with ⟨p, hpG, _, hyp, hpw | hpu'⟩ <;> rcases hpv with ⟨q, hqG, _, hyq, hqw | hqv'⟩
    · have hyu_eq : y = u := by
        by_contra hne
        obtain ⟨p', hp', hyp'⟩ := hstep_parent u y hyu hne
        have hp'lt : p' < w := lt_of_le_of_lt (mem_reach_le _ _ _ _ hp') (mem_gateParents_lt _ _ _ _ hu)
        have hp'R : p' ∈ R := hreach_trans C.output w p' (Finset.mem_filter.mp hw).1
          (reach_subset_of_mem_gateParents C (2 * n) w u hu hp')
        have hp'G : p' ∈ G := by
          simp only [G, Finset.mem_filter, decide_eq_true_eq]
          refine ⟨hp'R, ?_⟩
          by_contra hlt
          unfold gateParents at hyp'
          have hcond : ¬ (2 * n ≤ p' ∧ p' - 2 * n < C.gates.length) := by omega
          rw [dif_neg hcond] at hyp'; simp at hyp'
        exact Finset.disjoint_left.mp (hpar_disj w hw p' hp'G (Nat.ne_of_gt hp'lt)) (hpw ▸ hyp) hyp'
      have hyv_eq : y = v := by
        by_contra hne
        obtain ⟨q', hq', hyq'⟩ := hstep_parent v y hyv hne
        have hq'lt : q' < w := lt_of_le_of_lt (mem_reach_le _ _ _ _ hq') (mem_gateParents_lt _ _ _ _ hv)
        have hq'R : q' ∈ R := hreach_trans C.output w q' (Finset.mem_filter.mp hw).1
          (reach_subset_of_mem_gateParents C (2 * n) w v hv hq')
        have hq'G : q' ∈ G := by
          simp only [G, Finset.mem_filter, decide_eq_true_eq]
          refine ⟨hq'R, ?_⟩
          by_contra hlt
          unfold gateParents at hyq'
          have hcond : ¬ (2 * n ≤ q' ∧ q' - 2 * n < C.gates.length) := by omega
          rw [dif_neg hcond] at hyq'; simp at hyq'
        exact Finset.disjoint_left.mp (hpar_disj w hw q' hq'G (Nat.ne_of_gt hq'lt)) (hqw ▸ hyq) hyq'
      exact huv (hyu_eq.symm.trans hyv_eq)
    · have hqlt : q < w := lt_of_le_of_lt (mem_reach_le _ _ _ _ hqv') (mem_gateParents_lt _ _ _ _ hv)
      exact Finset.disjoint_left.mp (hpar_disj w hw q hqG (Nat.ne_of_gt hqlt)) (hpw ▸ hyp) hyq
    · have hplt : p < w := lt_of_le_of_lt (mem_reach_le _ _ _ _ hpu') (mem_gateParents_lt _ _ _ _ hu)
      exact Finset.disjoint_left.mp (hpar_disj w hw p hpG (Nat.ne_of_gt hplt)) (hqw ▸ hyq) hyp
    · have hpq : p = q := by
        by_contra hne
        exact Finset.disjoint_left.mp (hpar_disj p hpG q hqG hne) hyp hyq
      have hp_mem : p ∈ common := Finset.mem_inter.mpr ⟨hpu', hpq ▸ hqv'⟩
      have hle_y : p ≤ y := Finset.le_max' common p hp_mem
      have hlt_p : y < p := mem_gateParents_lt C (2 * n) p y hyp
      omega
  have hbuild : ∀ w ∈ R, ∃ t : MTree n, t.ReadOnce ∧
      (∀ i : Fin n, Sum.inl i ∈ t.vars ↔ i.val ∈ reach C (2 * n) w) ∧
      (∀ i : Fin n, Sum.inr i ∈ t.vars ↔ n + i.val ∈ reach C (2 * n) w) ∧
      (∀ x y, t.eval x y = (C.wires (List.ofFn x ++ List.ofFn y)).getD w false) := by
    intro w hw
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hlt : w < 2 * n
      · by_cases hwn : w < n
        · refine ⟨MTree.leafL ⟨w, hwn⟩, trivial, ?_, ?_, ?_⟩
          · intro i
            simp only [MTree.vars, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]
            have hrg : reach C (2 * n) w = {w} := by
              rw [reach_eq]
              have hp : gateParents C (2 * n) w = ∅ := by
                unfold gateParents
                rw [dif_neg (by omega)]
              simp [hp]
            rw [hrg, Finset.mem_singleton]
          · intro i
            simp only [MTree.vars, Finset.mem_singleton, reduceCtorEq, false_iff]
            intro hmem
            have hle := mem_reach_le C (2 * n) w (n + i.val) hmem
            omega
          · intro x y
            rw [wires_getD_prefix C.gates (List.ofFn x ++ List.ofFn y) C.output w (by simp; omega)]
            simp [MTree.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left, hwn]
        · refine ⟨MTree.leafR ⟨w - n, by omega⟩, trivial, ?_, ?_, ?_⟩
          · intro i
            simp only [MTree.vars, Finset.mem_singleton, reduceCtorEq, false_iff]
            have hrg : reach C (2 * n) w = {w} := by
              rw [reach_eq]
              have hp : gateParents C (2 * n) w = ∅ := by
                unfold gateParents
                rw [dif_neg (by omega)]
              simp [hp]
            rw [hrg, Finset.mem_singleton]; omega
          · intro i
            simp only [MTree.vars, Finset.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
            have hrg : reach C (2 * n) w = {w} := by
              rw [reach_eq]
              have hp : gateParents C (2 * n) w = ∅ := by
                unfold gateParents
                rw [dif_neg (by omega)]
              simp [hp]
            rw [hrg, Finset.mem_singleton]; omega
          · intro x y
            rw [wires_getD_prefix C.gates (List.ofFn x ++ List.ofFn y) C.output w (by simp; omega)]
            simp only [MTree.eval, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp; omega)]
            simp [show w - n < n by omega]
      · have hwG : w ∈ G := Finset.mem_filter.mpr ⟨hw, decide_eq_true (by omega)⟩
        have hw_le : w ≤ C.output := mem_reach_le C (2 * n) C.output w hw
        have hj : w - 2 * n < C.gates.length := by omega
        have hpc : (gateParents C (2 * n) w).card = 2 := hdeg2 w hwG
        obtain ⟨u, v, huv, hp_eq⟩ := Finset.card_eq_two.mp hpc
        have hu_mem : u ∈ gateParents C (2 * n) w := hp_eq ▸ Finset.mem_insert_self u {v}
        have hv_mem : v ∈ gateParents C (2 * n) w := hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have huR : u ∈ R := hreach_trans C.output w u hw (reach_subset_of_mem_gateParents _ _ _ _ hu_mem (self_mem_reach _ _ _))
        have hvR : v ∈ R := hreach_trans C.output w v hw (reach_subset_of_mem_gateParents _ _ _ _ hv_mem (self_mem_reach _ _ _))
        obtain ⟨t₁, hro₁, hL₁, hR₁, hev₁⟩ := ih u (mem_gateParents_lt C (2 * n) w u hu_mem) huR
        obtain ⟨t₂, hro₂, hL₂, hR₂, hev₂⟩ := ih v (mem_gateParents_lt C (2 * n) w v hv_mem) hvR
        have hdisj_r : Disjoint (reach C (2 * n) u) (reach C (2 * n) v) :=
          hchildren_disj w hwG u hu_mem v hv_mem huv
        have hdisj_t : Disjoint t₁.vars t₂.vars := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          cases z with
          | inl i => exact Finset.disjoint_left.mp hdisj_r ((hL₁ i).mp hz1) ((hL₂ i).mp hz2)
          | inr i => exact Finset.disjoint_left.mp hdisj_r ((hR₁ i).mp hz1) ((hR₂ i).mp hz2)
        have hg_inp : ∀ z, z ∈ (C.gates[w - 2 * n]).inputs ↔ z = u ∨ z = v := by
          have hsub_len : (C.gates[w - 2 * n]).inputs.length ≤ 2 := (hM _ (List.getElem_mem hj)).2
          have hu_in : u ∈ (C.gates[w - 2 * n]).inputs := by
            unfold gateParents at hu_mem
            rw [dif_pos ⟨by omega, hj⟩] at hu_mem
            exact (List.mem_filter.mp (List.mem_toFinset.mp hu_mem)).1
          have hv_in : v ∈ (C.gates[w - 2 * n]).inputs := by
            unfold gateParents at hv_mem
            rw [dif_pos ⟨by omega, hj⟩] at hv_mem
            exact (List.mem_filter.mp (List.mem_toFinset.mp hv_mem)).1
          cases hlist : (C.gates[w - 2 * n]).inputs with
          | nil => rw [hlist] at hu_in; simp at hu_in
          | cons a l =>
            cases l with
            | nil =>
              rw [hlist] at hu_in hv_in
              simp only [List.mem_singleton] at hu_in hv_in
              exact absurd (hu_in.trans hv_in.symm) huv
            | cons b l' =>
              cases l' with
              | nil =>
                rw [hlist] at hu_in hv_in
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_in hv_in
                intro z
                simp only [List.mem_cons, List.not_mem_nil, or_false]
                rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
                · exact absurd rfl huv
                · rfl
                · exact or_comm
                · exact absurd rfl huv
              | cons c l'' =>
                rw [hlist] at hsub_len; simp at hsub_len
        have hlist_pair : (C.gates[w - 2 * n]).inputs = [u, v] ∨ (C.gates[w - 2 * n]).inputs = [v, u] := by
          have hsub_len : (C.gates[w - 2 * n]).inputs.length ≤ 2 := (hM _ (List.getElem_mem hj)).2
          cases hlist : (C.gates[w - 2 * n]).inputs with
          | nil =>
            have := (hg_inp u).mpr (Or.inl rfl); rw [hlist] at this; simp at this
          | cons a l =>
            cases l with
            | nil =>
              have hu1 := (hg_inp u).mpr (Or.inl rfl)
              have hv1 := (hg_inp v).mpr (Or.inr rfl)
              rw [hlist] at hu1 hv1; simp at hu1 hv1; exact absurd (hu1.trans hv1.symm) huv
            | cons b l' =>
              cases l' with
              | nil =>
                have ha := (hg_inp a).mp (by rw [hlist]; simp)
                have hb := (hg_inp b).mp (by rw [hlist]; simp)
                have hu1 := (hg_inp u).mpr (Or.inl rfl)
                have hv1 := (hg_inp v).mpr (Or.inr rfl)
                rw [hlist] at hu1 hv1; simp at hu1 hv1
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · rcases hv1 with h | h <;> exact absurd h.symm huv
                · left; rfl
                · right; rfl
                · rcases hu1 with h | h <;> exact absurd h huv
              | cons c l'' => rw [hlist] at hsub_len; simp at hsub_len
        have hvarsL : ∀ i : Fin n, Sum.inl i ∈ t₁.vars ∪ t₂.vars ↔ i.val ∈ reach C (2 * n) w := by
          intro i
          rw [Finset.mem_union, hL₁, hL₂]
          conv_rhs => rw [reach_eq, hp_eq]
          simp only [Finset.mem_insert, Finset.biUnion_insert, Finset.biUnion_singleton, Finset.mem_union]
          have hne_w : i.val ≠ w := by omega
          simp [hne_w]
        have hvarsR : ∀ i : Fin n, Sum.inr i ∈ t₁.vars ∪ t₂.vars ↔ n + i.val ∈ reach C (2 * n) w := by
          intro i
          rw [Finset.mem_union, hR₁, hR₂]
          conv_rhs => rw [reach_eq, hp_eq]
          simp only [Finset.mem_insert, Finset.biUnion_insert, Finset.biUnion_singleton, Finset.mem_union]
          have hne_w : n + i.val ≠ w := by omega
          simp [hne_w]
        have hu_lt : u < w := mem_gateParents_lt C (2 * n) w u hu_mem
        have hv_lt : v < w := mem_gateParents_lt C (2 * n) w v hv_mem
        have hop := (hM _ (List.getElem_mem hj)).1
        rcases hop with hop_and | hop_or
        · refine ⟨MTree.and t₁ t₂, ⟨hro₁, hro₂, hdisj_t⟩, hvarsL, hvarsR, ?_⟩
          intro x y
          have hwm : w = (List.ofFn x ++ List.ofFn y).length + (w - 2 * n) := by simp; omega
          conv_rhs => rw [hwm]
          rw [wires_getD_gate C (List.ofFn x ++ List.ofFn y) (w - 2 * n) hj]
          simp only [MTree.eval, hev₁, hev₂, hop_and]
          have hul : u < (List.ofFn x ++ List.ofFn y).length + (w - 2 * n) := by simp; omega
          have hvl : v < (List.ofFn x ++ List.ofFn y).length + (w - 2 * n) := by simp; omega
          rcases hlist_pair with hlp | hlp
          · rw [hlp]
            simp only [GateOp.eval, List.map_cons, List.map_nil, hul, hvl, ↓reduceIte,
              List.all_cons, List.all_nil, id_eq, Bool.and_true]
          · rw [hlp]
            simp only [GateOp.eval, List.map_cons, List.map_nil, hul, hvl, ↓reduceIte,
              List.all_cons, List.all_nil, id_eq, Bool.and_true]
            exact Bool.and_comm _ _
        · refine ⟨MTree.or t₁ t₂, ⟨hro₁, hro₂, hdisj_t⟩, hvarsL, hvarsR, ?_⟩
          intro x y
          have hwm : w = (List.ofFn x ++ List.ofFn y).length + (w - 2 * n) := by simp; omega
          conv_rhs => rw [hwm]
          rw [wires_getD_gate C (List.ofFn x ++ List.ofFn y) (w - 2 * n) hj]
          simp at hop_or
          simp only [MTree.eval, hev₁, hev₂, hop_or]
          have hul : u < (List.ofFn x ++ List.ofFn y).length + (w - 2 * n) := by simp; omega
          have hvl : v < (List.ofFn x ++ List.ofFn y).length + (w - 2 * n) := by simp; omega
          rcases hlist_pair with hlp | hlp
          · rw [hlp]
            simp only [GateOp.eval, List.map_cons, List.map_nil, hul, hvl, ↓reduceIte,
              List.any_cons, List.any_nil, id_eq, Bool.or_false]
          · rw [hlp]
            simp only [GateOp.eval, List.map_cons, List.map_nil, hul, hvl, ↓reduceIte,
              List.any_cons, List.any_nil, id_eq, Bool.or_false]
            exact Bool.or_comm _ _
  obtain ⟨t, hro, hL, hR, hev⟩ := hbuild C.output (self_mem_reach C (2 * n) C.output)
  have hL' : ∀ i : Fin n, Sum.inl i ∈ t.vars ↔ i ∈ (Finset.univ : Finset (Fin n)) := by
    intro i; simp [hL, hall_inp i.val (by omega)]
  have hR' : ∀ i : Fin n, Sum.inr i ∈ t.vars ↔ i ∈ (Finset.univ : Finset (Fin n)) := by
    intro i; simp [hR, hall_inp (n + i.val) (by omega)]
  have hS_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hdiag : ∀ i ∈ (Finset.univ : Finset (Fin n)), t.eval (unitVec i) (unitVec i) = true := by
    intro i _; rw [hev]; change C.eval (oneEach i i) = true; rw [hrep i i]; simp
  have hoff : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → t.eval (unitVec i) (unitVec j) = false := by
    intro i _ j _ hij; rw [hev]; change C.eval (oneEach i j) = false; rw [hrep i j]; simp [hij]
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      t.eval (unitVec i) (fun _ => false) = false ∧ t.eval (fun _ => false) (unitVec i) = false := by
    intro i _; rw [hev, hev]; exact ⟨heval_zeroR i, heval_zeroL i⟩
  obtain ⟨M, hM_match, hM_eq⟩ := classify_mtree t Finset.univ hS_ne hro hL' hR' hdiag hoff hzero
  refine ⟨M, hM_match, ?_⟩
  intro x y
  unfold Circuit.eval
  rw [← hev x y, hM_eq x y]
  simp [matchFn, matchFnOn]

private lemma exists_circuit_of_matching {n : ℕ} (hn : 2 ≤ n) (M : Finset (Finset (Fin n)))
    (hM : IsMatching Finset.univ M) :
    ∃ C : Circuit, Monotone2 C ∧ C.size + 1 ≤ 2 * n ∧
      Represents (fun i j : Fin n => decide (i = j)) C ∧
      ∀ x y, matchFn M x y = C.eval (List.ofFn x ++ List.ofFn y) := by
  let covered : Finset (Fin n) := M.biUnion id
  let free : List (Fin n) := (Finset.univ \ covered).toList
  let pairs : List (Finset (Fin n)) := M.toList
  have hcov_card : covered.card = 2 * M.card := by
    rw [Finset.card_biUnion]
    · simp only [id_eq]
      calc
        ∑ e ∈ M, e.card = ∑ _e ∈ M, 2 := Finset.sum_congr rfl (fun e he => (hM.1 e he).1)
        _ = 2 * M.card := by simp [mul_comm]
    · intro e₁ he₁ e₂ he₂ hne; exact hM.2 e₁ he₁ e₂ he₂ hne
  have hfree_len : free.length = n - 2 * M.card := by
    simp only [free, Finset.length_toList]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcov_card]
  have hpairs_len : pairs.length = M.card := Finset.length_toList M
  have h2M_le : 2 * M.card ≤ n := by
    rw [← hcov_card]
    exact le_trans (Finset.card_le_univ covered) (by simp)
  let gFree : List Gate := free.map (fun i => Gate.mk .and [i.val, n + i.val])
  let pairGateFn : Finset (Fin n) → ℕ → List Gate := fun e base =>
    if h : e.Nonempty then
      let a := e.min' h
      let b := e.max' h
      [Gate.mk .or [a.val, n + b.val],
       Gate.mk .or [b.val, n + a.val],
       Gate.mk .and [base, base + 1]]
    else []
  let buildPairs : List (Finset (Fin n)) → ℕ → List Gate × List ℕ :=
    fun ps base => ps.foldl (fun (acc : List Gate × List ℕ) e =>
      let b := base + acc.1.length
      (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) ([], [])
  let bp := buildPairs pairs (2 * n + gFree.length)
  let freeWires : List ℕ := (List.range free.length).map (fun k => 2 * n + k)
  let allWires : List ℕ := freeWires ++ bp.2
  have hbp_len : bp.1.length = 3 * M.card ∧ bp.2.length = M.card ∧
      (∀ g ∈ bp.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) := by
    have hgen : ∀ (ps : List (Finset (Fin n))) (base : ℕ),
        (∀ e ∈ ps, e.card = 2) →
        (buildPairs ps base).1.length = 3 * ps.length ∧
        (buildPairs ps base).2.length = ps.length ∧
        (∀ g ∈ (buildPairs ps base).1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) := by
      intro ps base hps
      have hfold : ∀ (qs : List (Finset (Fin n))) (accG : List Gate) (accW : List ℕ),
          (∀ e ∈ qs, e.card = 2) →
          (∀ g ∈ accG, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
          let res := qs.foldl (fun (acc : List Gate × List ℕ) e =>
            let b := base + acc.1.length
            (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) (accG, accW)
          res.1.length = accG.length + 3 * qs.length ∧
          res.2.length = accW.length + qs.length ∧
          (∀ g ∈ res.1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) := by
        intro qs
        induction qs with
        | nil =>
          intro accG accW _ hacc
          exact ⟨by simp, by simp, hacc⟩
        | cons e qs ih =>
          intro accG accW hqs hacc
          have he2 : e.card = 2 := hqs e (List.mem_cons_self)
          have hne : e.Nonempty := Finset.card_pos.mp (by omega)
          have hpg_len : (pairGateFn e (base + accG.length)).length = 3 := by
            simp [pairGateFn, hne]
          have hpg_ok : ∀ g ∈ pairGateFn e (base + accG.length),
              g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
            intro g hg
            simp only [pairGateFn, hne, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> simp
          simp only [List.foldl_cons]
          have hrec := ih (accG ++ pairGateFn e (base + accG.length)) (accW ++ [base + accG.length + 2])
            (fun e' he' => hqs e' (List.mem_cons_of_mem _ he'))
            (fun g hg => by
              rcases List.mem_append.mp hg with h1 | h2
              · exact hacc g h1
              · exact hpg_ok g h2)
          refine ⟨?_, ?_, hrec.2.2⟩
          · rw [hrec.1, List.length_append, hpg_len]; simp; omega
          · rw [hrec.2.1, List.length_append]; simp; omega
      have h := hfold ps [] [] hps (by simp)
      simpa [buildPairs] using h
    have h := hgen pairs (2 * n + gFree.length) (fun e he => (hM.1 e (Finset.mem_toList.mp he)).1)
    simpa [bp, hpairs_len] using h
  have hallW_len : allWires.length = n - M.card := by
    simp only [allWires, freeWires, List.length_append, List.length_map, List.length_range,
      hfree_len, hbp_len.2.1]
    omega
  have hallW_pos : 0 < allWires.length := by omega
  let orFold : ℕ → List ℕ → ℕ → List Gate × ℕ := fun cur ws base =>
    ws.foldl (fun (acc : List Gate × ℕ) w =>
      (acc.1 ++ [Gate.mk .or [acc.2, w]], base + acc.1.length)) ([], cur)
  have horFold_props : ∀ (cur : ℕ) (ws : List ℕ) (base : ℕ),
      (orFold cur ws base).1.length = ws.length ∧
      (∀ g ∈ (orFold cur ws base).1, g.op = .or ∧ g.inputs.length = 2) ∧
      ∀ (pre : List Gate) (inp : List Bool), inp.length + pre.length = base →
        cur < base → (∀ w ∈ ws, w < base) →
        ((Circuit.mk (pre ++ (orFold cur ws base).1) 0).wires inp).getD (orFold cur ws base).2 false =
          (((Circuit.mk pre 0).wires inp).getD cur false ||
            ws.any (fun w => ((Circuit.mk pre 0).wires inp).getD w false)) := by
    intro cur ws base
    have hgen : ∀ (qs : List ℕ) (accG : List Gate) (accW : ℕ),
        (∀ g ∈ accG, g.op = .or ∧ g.inputs.length = 2) →
        let res := qs.foldl (fun (acc : List Gate × ℕ) w =>
          (acc.1 ++ [Gate.mk .or [acc.2, w]], base + acc.1.length)) (accG, accW)
        res.1.length = accG.length + qs.length ∧
        (∀ g ∈ res.1, g.op = .or ∧ g.inputs.length = 2) ∧
        ∀ (pre : List Gate) (inp : List Bool), inp.length + pre.length = base →
          accW < base + accG.length → (∀ w ∈ qs, w < base) →
          ((Circuit.mk (pre ++ res.1) 0).wires inp).getD res.2 false =
            (((Circuit.mk (pre ++ accG) 0).wires inp).getD accW false ||
              qs.any (fun w => ((Circuit.mk pre 0).wires inp).getD w false)) := by
      intro qs
      induction qs with
      | nil =>
        intro accG accW hacc
        refine ⟨by simp, hacc, ?_⟩
        intro pre inp _ _ _
        simp
      | cons w qs ih =>
        intro accG accW hacc
        simp only [List.foldl_cons]
        have hacc' : ∀ g ∈ accG ++ [Gate.mk .or [accW, w]], g.op = .or ∧ g.inputs.length = 2 := by
          intro g hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact hacc g h1
          · rw [List.mem_singleton.mp h2]; exact ⟨rfl, rfl⟩
        have hrec := ih (accG ++ [Gate.mk .or [accW, w]]) (base + accG.length) hacc'
        refine ⟨?_, hrec.2.1, ?_⟩
        · rw [hrec.1, List.length_append]; simp; omega
        · intro pre inp hbase haccW hqs
          have hw_lt : w < base := hqs w (List.mem_cons_self)
          have hstep := hrec.2.2 pre inp hbase (by rw [List.length_append]; simp)
            (fun w' hw' => hqs w' (List.mem_cons_of_mem _ hw'))
          rw [hstep]
          have hgate : ((Circuit.mk (pre ++ (accG ++ [Gate.mk .or [accW, w]])) 0).wires inp).getD
              (base + accG.length) false =
              (((Circuit.mk (pre ++ accG) 0).wires inp).getD accW false ||
                ((Circuit.mk pre 0).wires inp).getD w false) := by
            rw [← List.append_assoc]
            have hidx : base + accG.length = inp.length + (pre ++ accG).length := by
              rw [List.length_append]; omega
            rw [hidx, wires_getD_step (pre ++ accG) (Gate.mk .or [accW, w]) inp 0]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
              id_eq, Bool.or_false]
            congr 1
            rw [wires_append]
            exact wires_getD_prefix accG _ 0 w (by rw [wires_length]; omega)
          rw [hgate]
          simp [Bool.or_assoc]
    have h := hgen ws [] cur (by simp)
    simpa [orFold] using h
  cases hallW_eq : allWires with
  | nil => rw [hallW_eq] at hallW_pos; simp at hallW_pos
  | cons w0 ws =>
    let baseOr := 2 * n + gFree.length + bp.1.length
    let of := orFold w0 ws baseOr
    let C : Circuit := ⟨gFree ++ bp.1 ++ of.1, of.2⟩
    have hC_mono : Monotone2 C := by
      intro g hg
      simp only [C, List.mem_append] at hg
      rcases hg with (hg1 | hg2) | hg3
      · simp only [gFree, List.mem_map] at hg1
        rcases hg1 with ⟨i, _, rfl⟩
        simp
      · exact hbp_len.2.2 g hg2
      · have h := (horFold_props w0 ws baseOr).2.1 g hg3
        exact ⟨Or.inr h.1, by omega⟩
    have hC_sz : C.size + 1 ≤ 2 * n := by
      simp only [C, Circuit.size, List.length_append]
      have hws : ws.length + 1 = n - M.card := by
        have := hallW_len; rw [hallW_eq] at this; simp at this; exact this
      have hgf : gFree.length = n - 2 * M.card := by simp [gFree, hfree_len]
      have hof : of.1.length = ws.length := (horFold_props w0 ws baseOr).1
      omega
    have hC_eval : ∀ x y, matchFn M x y = C.eval (List.ofFn x ++ List.ofFn y) := by
      intro x y
      let inp := List.ofFn x ++ List.ofFn y
      have hinp_len : inp.length = 2 * n := by simp [inp]; omega
      have hinp_L : ∀ i : Fin n, inp.getD i.val false = x i := by
        intro i; simp [inp, List.getD_eq_getElem?_getD, List.getElem?_append_left, i.isLt]
      have hinp_R : ∀ i : Fin n, inp.getD (n + i.val) false = y i := by
        intro i; simp [inp, List.getD_eq_getElem?_getD, List.getElem?_append_right]
      have hpre_free : ∀ k (hk : k < free.length),
          ((Circuit.mk (gFree ++ bp.1) 0).wires inp).getD (2 * n + k) false =
            (x (free[k]) && y (free[k])) := by
        intro k hk
        rw [wires_append]
        have hlen_f : ((Circuit.mk gFree 0).wires inp).length = 2 * n + gFree.length := by
          rw [wires_length, hinp_len]
        have hk_g : k < gFree.length := by simp [gFree, hk]
        rw [wires_getD_prefix bp.1 _ 0 (2 * n + k) (by rw [hlen_f]; omega)]
        rw [← hinp_len, wires_getD_gate (Circuit.mk gFree 0) inp k hk_g]
        have hgk : gFree[k] = Gate.mk .and [(free[k]).val, n + (free[k]).val] := by
          simp [gFree]
        rw [hgk]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
          Bool.and_true]
        have hlt1 : (free[k]).val < inp.length + k := by omega
        have hlt2 : n + (free[k]).val < inp.length + k := by omega
        simp only [hlt1, hlt2, ↓reduceIte]
        rw [wires_getD_prefix gFree inp 0 _ (by omega),
            wires_getD_prefix gFree inp 0 _ (by omega),
            hinp_L, hinp_R]
      have hpre_pairs : ∀ w ∈ bp.2, w < baseOr ∧
          ∃ e ∈ M, ((Circuit.mk (gFree ++ bp.1) 0).wires inp).getD w false =
            decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true)) := by
        have hgen_ev : ∀ (ps : List (Finset (Fin n))) (pre : List Gate),
            (∀ e ∈ ps, e ∈ M) →
            let base := inp.length + pre.length
            let res := buildPairs ps base
            (∀ w ∈ res.2, w < base + res.1.length) ∧
            (∀ w ∈ res.2, ∃ e ∈ ps,
              ((Circuit.mk (pre ++ res.1) 0).wires inp).getD w false =
                decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) ∧
            (∀ e ∈ ps, ∃ w ∈ res.2,
              ((Circuit.mk (pre ++ res.1) 0).wires inp).getD w false =
                decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) := by
          intro ps pre hps
          let base := inp.length + pre.length
          have hfold_ev : ∀ (qs : List (Finset (Fin n))) (accG : List Gate) (accW : List ℕ),
              (∀ e ∈ qs, e ∈ M) →
              (∀ w ∈ accW, w < base + accG.length) →
              (∀ w ∈ accW, ∃ e ∈ ps,
                ((Circuit.mk (pre ++ accG) 0).wires inp).getD w false =
                  decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) →
              (∀ e ∈ qs, e ∈ ps) →
              let res := qs.foldl (fun (acc : List Gate × List ℕ) e =>
                let b := base + acc.1.length
                (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) (accG, accW)
              (∀ w ∈ res.2, w < base + res.1.length) ∧
              (∀ w ∈ res.2, ∃ e ∈ ps,
                ((Circuit.mk (pre ++ res.1) 0).wires inp).getD w false =
                  decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) ∧
              (∀ e ∈ qs, ∃ w ∈ res.2,
                ((Circuit.mk (pre ++ res.1) 0).wires inp).getD w false =
                  decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true))) := by
            intro qs
            induction qs with
            | nil =>
              intro accG accW _ hlt hev _
              exact ⟨hlt, hev, by simp⟩
            | cons e qs ih =>
              intro accG accW hqs hlt hev hsub
              have heM : e ∈ M := hqs e (List.mem_cons_self)
              have he2 : e.card = 2 := (hM.1 e heM).1
              have hne : e.Nonempty := Finset.card_pos.mp (by omega)
              let a := e.min' hne
              let b := e.max' hne
              have hab : a ≠ b := by
                intro h
                have : ∀ z ∈ e, z = a := fun z hz =>
                  le_antisymm (h ▸ Finset.le_max' e z hz) (Finset.min'_le e z hz)
                have hsub1 : e ⊆ {a} := fun z hz => Finset.mem_singleton.mpr (this z hz)
                have hle1 := Finset.card_le_card hsub1
                simp at hle1; omega
              have he_eq : e = {a, b} := by
                have hsub2 : ({a, b} : Finset (Fin n)) ⊆ e := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz
                  · exact Finset.min'_mem e hne
                  · rw [Finset.mem_singleton.mp hz]; exact Finset.max'_mem e hne
                exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hab, he2])).symm
              let base0 := base + accG.length
              have hpg_eq : pairGateFn e base0 =
                  [Gate.mk .or [a.val, n + b.val],
                   Gate.mk .or [b.val, n + a.val],
                   Gate.mk .and [base0, base0 + 1]] := by
                simp [pairGateFn, hne, a, b]
              let accG' := accG ++ pairGateFn e base0
              have hlen_accG' : accG'.length = accG.length + 3 := by simp [accG', hpg_eq]
              have hval_e : ((Circuit.mk (pre ++ accG') 0).wires inp).getD (base0 + 2) false =
                  decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true)) := by
                have h0 : ((Circuit.mk (pre ++ accG') 0).wires inp).getD base0 false = (x a || y b) := by
                  have hsplit : pre ++ accG' = ((pre ++ accG) ++ [Gate.mk .or [a.val, n + b.val]]) ++
                      [Gate.mk .or [b.val, n + a.val], Gate.mk .and [base0, base0 + 1]] := by
                    simp [accG', hpg_eq, List.append_assoc]
                  rw [hsplit, wires_append, wires_getD_prefix]
                  · have hidx : base0 = inp.length + (pre ++ accG).length := by
                      simp [base0, base, List.length_append]; omega
                    rw [hidx, wires_getD_step]
                    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                      id_eq, Bool.or_false]
                    rw [wires_getD_prefix _ inp 0 a.val (by omega),
                        wires_getD_prefix _ inp 0 (n + b.val) (by omega),
                        hinp_L, hinp_R]
                  · rw [wires_length]; simp [base0, base, List.length_append]; omega
                have h1 : ((Circuit.mk (pre ++ accG') 0).wires inp).getD (base0 + 1) false = (x b || y a) := by
                  have hsplit : pre ++ accG' = (((pre ++ accG) ++ [Gate.mk .or [a.val, n + b.val]]) ++
                      [Gate.mk .or [b.val, n + a.val]]) ++ [Gate.mk .and [base0, base0 + 1]] := by
                    simp [accG', hpg_eq, List.append_assoc]
                  rw [hsplit, wires_append, wires_getD_prefix]
                  · have hidx : base0 + 1 = inp.length + ((pre ++ accG) ++ [Gate.mk .or [a.val, n + b.val]]).length := by
                      simp [base0, base, List.length_append]; omega
                    rw [hidx, wires_getD_step]
                    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                      id_eq, Bool.or_false]
                    rw [wires_getD_prefix _ inp 0 b.val (by omega),
                        wires_getD_prefix _ inp 0 (n + a.val) (by omega),
                        hinp_L, hinp_R]
                  · rw [wires_length]; simp [base0, base, List.length_append]; omega
                have h2 : ((Circuit.mk (pre ++ accG') 0).wires inp).getD (base0 + 2) false =
                    (((Circuit.mk (pre ++ accG') 0).wires inp).getD base0 false &&
                      ((Circuit.mk (pre ++ accG') 0).wires inp).getD (base0 + 1) false) := by
                  have hsplit : pre ++ accG' = (((pre ++ accG) ++ [Gate.mk .or [a.val, n + b.val],
                      Gate.mk .or [b.val, n + a.val]])) ++ [Gate.mk .and [base0, base0 + 1]] := by
                    simp [accG', hpg_eq, List.append_assoc]
                  rw [hsplit]
                  have hidx : base0 + 2 = inp.length + ((pre ++ accG) ++ [Gate.mk .or [a.val, n + b.val],
                      Gate.mk .or [b.val, n + a.val]]).length := by
                    simp [base0, base, List.length_append]; omega
                  rw [hidx, wires_getD_step]
                  simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                    id_eq, Bool.and_true]
                  congr 1
                  · conv_rhs => rw [wires_append]
                    refine (wires_getD_prefix _ _ 0 _ ?_).symm
                    simp only [wires_length, List.length_append, List.length_cons, List.length_nil, base0, base]; omega
                  · conv_rhs => rw [wires_append]
                    refine (wires_getD_prefix _ _ 0 _ ?_).symm
                    simp only [wires_length, List.length_append, List.length_cons, List.length_nil, base0, base]; omega
                rw [h2, h0, h1, he_eq]
                simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
                  forall_eq_or_imp, forall_eq]
                cases x a <;> cases x b <;> cases y a <;> cases y b <;> decide
              simp only [List.foldl_cons]
              have hrec := ih accG' (accW ++ [base0 + 2])
                (fun e' he' => hqs e' (List.mem_cons_of_mem _ he'))
                (fun w hw => by
                  rcases List.mem_append.mp hw with h1 | h2
                  · have := hlt w h1; omega
                  · rw [List.mem_singleton.mp h2]; omega)
                (fun w hw => by
                  rcases List.mem_append.mp hw with h1 | h2
                  · obtain ⟨e', he', hev'⟩ := hev w h1
                    refine ⟨e', he', ?_⟩
                    have hpref : ((Circuit.mk (pre ++ accG') 0).wires inp).getD w false =
                        ((Circuit.mk (pre ++ accG) 0).wires inp).getD w false := by
                      have : pre ++ accG' = (pre ++ accG) ++ pairGateFn e base0 := by simp [accG', List.append_assoc]
                      rw [this, wires_append]
                      refine wires_getD_prefix _ _ 0 w ?_
                      have hlw : ((Circuit.mk (pre ++ accG) 0).wires inp).length = inp.length + pre.length + accG.length := by
                        simp only [wires_length, List.length_append, Nat.add_assoc]
                      rw [hlw]; exact hlt w h1
                    rw [hpref, hev']
                  · rw [List.mem_singleton.mp h2]
                    exact ⟨e, hsub e (List.mem_cons_self), hval_e⟩)
                (fun e' he' => hsub e' (List.mem_cons_of_mem _ he'))
              refine ⟨hrec.1, hrec.2.1, ?_⟩
              intro e' he'
              rcases List.mem_cons.mp he' with rfl | he_qs
              · have hmem_res : base0 + 2 ∈ (qs.foldl (fun (acc : List Gate × List ℕ) e =>
                    let b := base + acc.1.length
                    (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) (accG', accW ++ [base0 + 2])).2 := by
                  have hmono : ∀ (rs : List (Finset (Fin n))) (ag : List Gate) (aw : List ℕ) (z : ℕ),
                      z ∈ aw → z ∈ (rs.foldl (fun (acc : List Gate × List ℕ) e =>
                        let b := base + acc.1.length
                        (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) (ag, aw)).2 := by
                    intro rs
                    induction rs with
                    | nil => intro _ _ _ hz; exact hz
                    | cons r rs ihr =>
                      intro ag aw z hz; simp only [List.foldl_cons]
                      exact ihr _ _ z (List.mem_append_left _ hz)
                  exact hmono qs accG' (accW ++ [base0 + 2]) (base0 + 2) (by simp)
                have hpref_res : ∀ (rs : List (Finset (Fin n))) (ag : List Gate) (aw : List ℕ) (z : ℕ),
                    z < base + ag.length →
                    ((Circuit.mk (pre ++ (rs.foldl (fun (acc : List Gate × List ℕ) e =>
                      let b := base + acc.1.length
                      (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) (ag, aw)).1) 0).wires inp).getD z false =
                    ((Circuit.mk (pre ++ ag) 0).wires inp).getD z false := by
                  intro rs
                  induction rs with
                  | nil => intro _ _ _ _; rfl
                  | cons r rs ihr =>
                    intro ag aw z hz
                    simp only [List.foldl_cons]
                    rw [ihr (ag ++ pairGateFn r (base + ag.length)) (aw ++ [base + ag.length + 2]) z
                      (by rw [List.length_append]; omega)]
                    have : pre ++ (ag ++ pairGateFn r (base + ag.length)) =
                        (pre ++ ag) ++ pairGateFn r (base + ag.length) := by simp [List.append_assoc]
                    rw [this, wires_append]
                    refine wires_getD_prefix _ _ 0 z ?_
                    have hlw : ((Circuit.mk (pre ++ ag) 0).wires inp).length = inp.length + pre.length + ag.length := by
                      simp only [wires_length, List.length_append, Nat.add_assoc]
                    rw [hlw]; exact hz
                refine ⟨base0 + 2, hmem_res, ?_⟩
                rw [hpref_res qs accG' (accW ++ [base0 + 2]) (base0 + 2) (by omega), hval_e]
              · exact hrec.2.2 e' he_qs
          have h := hfold_ev ps [] [] hps (by simp) (by simp) (fun _ h => h)
          simpa [buildPairs, base] using h
        have h := hgen_ev pairs gFree (fun e he => Finset.mem_toList.mp he)
        have hbp_eq : bp = buildPairs pairs (inp.length + gFree.length) := by simp [bp, hinp_len]
        intro w hw
        rw [hbp_eq] at hw
        refine ⟨?_, ?_⟩
        · have h1 := h.1 w hw
          simpa [bp, baseOr, hinp_len, Nat.add_assoc] using h1
        · obtain ⟨e, he, hev⟩ := h.2.1 w hw
          exact ⟨e, Finset.mem_toList.mp he, by simpa [bp, hinp_len] using hev⟩
      have hpair_hit : ∀ e ∈ M, ∃ w ∈ bp.2,
          ((Circuit.mk (gFree ++ bp.1) 0).wires inp).getD w false =
            decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true)) := by
        have hgen_hit : ∀ (qs : List (Finset (Fin n))) (accG : List Gate) (accW : List ℕ),
            (∀ e ∈ qs, e ∈ M) →
            let base := 2 * n + gFree.length
            let res := qs.foldl (fun (acc : List Gate × List ℕ) e =>
              let b := base + acc.1.length
              (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) (accG, accW)
            ∀ e ∈ qs, ∃ w ∈ res.2,
              ((Circuit.mk (gFree ++ res.1) 0).wires inp).getD w false =
                decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true)) := by
          intro qs
          induction qs with
          | nil => intro _ _ _ _ _ _ h; cases h
          | cons e qs ih =>
            intro accG accW hqs
            dsimp only
            have heM : e ∈ M := hqs e (List.mem_cons_self)
            have he2 : e.card = 2 := (hM.1 e heM).1
            have hne : e.Nonempty := Finset.card_pos.mp (by omega)
            let a := e.min' hne
            let b := e.max' hne
            have hab : a ≠ b := by
              intro h
              have : ∀ z ∈ e, z = a := fun z hz =>
                le_antisymm (h ▸ Finset.le_max' e z hz) (Finset.min'_le e z hz)
              have hle1 := Finset.card_le_card (fun z hz => Finset.mem_singleton.mpr (this z hz))
              simp at hle1; omega
            have he_eq : e = {a, b} := by
              have hsub2 : ({a, b} : Finset (Fin n)) ⊆ e := by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz
                · exact Finset.min'_mem e hne
                · rw [Finset.mem_singleton.mp hz]; exact Finset.max'_mem e hne
              exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hab, he2])).symm
            let base := 2 * n + gFree.length
            let base0 := base + accG.length
            have hpg_eq : pairGateFn e base0 =
                [Gate.mk .or [a.val, n + b.val],
                 Gate.mk .or [b.val, n + a.val],
                 Gate.mk .and [base0, base0 + 1]] := by simp [pairGateFn, hne, a, b]
            let accG' := accG ++ pairGateFn e base0
            have hlen_accG' : accG'.length = accG.length + 3 := by simp [accG', hpg_eq]
            intro e' he'
            rw [List.foldl_cons]
            rcases List.mem_cons.mp he' with he'eq | he_qs
            · rw [he'eq]
              have hval_e : ((Circuit.mk (gFree ++ accG') 0).wires inp).getD (base0 + 2) false =
                  decide ((∃ i ∈ e, x i = true ∧ y i = true) ∨ (∀ i ∈ e, x i = true) ∨ (∀ i ∈ e, y i = true)) := by
                have h0 : ((Circuit.mk (gFree ++ accG') 0).wires inp).getD base0 false = (x a || y b) := by
                  have hsplit : gFree ++ accG' = ((gFree ++ accG) ++ [Gate.mk .or [a.val, n + b.val]]) ++
                      [Gate.mk .or [b.val, n + a.val], Gate.mk .and [base0, base0 + 1]] := by
                    simp [accG', hpg_eq, List.append_assoc]
                  rw [hsplit, wires_append, wires_getD_prefix]
                  · have hidx : base0 = inp.length + (gFree ++ accG).length := by
                      simp [base0, base, hinp_len, List.length_append]; omega
                    rw [hidx, wires_getD_step]
                    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                      id_eq, Bool.or_false]
                    rw [wires_getD_prefix _ inp 0 a.val (by omega),
                        wires_getD_prefix _ inp 0 (n + b.val) (by omega),
                        hinp_L, hinp_R]
                  · rw [wires_length]; simp [base0, base, hinp_len, List.length_append]; omega
                have h1 : ((Circuit.mk (gFree ++ accG') 0).wires inp).getD (base0 + 1) false = (x b || y a) := by
                  have hsplit : gFree ++ accG' = (((gFree ++ accG) ++ [Gate.mk .or [a.val, n + b.val]]) ++
                      [Gate.mk .or [b.val, n + a.val]]) ++ [Gate.mk .and [base0, base0 + 1]] := by
                    simp [accG', hpg_eq, List.append_assoc]
                  rw [hsplit, wires_append, wires_getD_prefix]
                  · have hidx : base0 + 1 = inp.length + ((gFree ++ accG) ++ [Gate.mk .or [a.val, n + b.val]]).length := by
                      simp [base0, base, hinp_len, List.length_append]; omega
                    rw [hidx, wires_getD_step]
                    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                      id_eq, Bool.or_false]
                    rw [wires_getD_prefix _ inp 0 b.val (by omega),
                        wires_getD_prefix _ inp 0 (n + a.val) (by omega),
                        hinp_L, hinp_R]
                  · rw [wires_length]; simp [base0, base, hinp_len, List.length_append]; omega
                have h2 : ((Circuit.mk (gFree ++ accG') 0).wires inp).getD (base0 + 2) false =
                    (((Circuit.mk (gFree ++ accG') 0).wires inp).getD base0 false &&
                      ((Circuit.mk (gFree ++ accG') 0).wires inp).getD (base0 + 1) false) := by
                  have hsplit : gFree ++ accG' = (((gFree ++ accG) ++ [Gate.mk .or [a.val, n + b.val],
                      Gate.mk .or [b.val, n + a.val]])) ++ [Gate.mk .and [base0, base0 + 1]] := by
                    simp [accG', hpg_eq, List.append_assoc]
                  rw [hsplit]
                  have hidx : base0 + 2 = inp.length + ((gFree ++ accG) ++ [Gate.mk .or [a.val, n + b.val],
                      Gate.mk .or [b.val, n + a.val]]).length := by
                    simp [base0, base, hinp_len, List.length_append]; omega
                  rw [hidx, wires_getD_step]
                  simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                    id_eq, Bool.and_true]
                  congr 1
                  · conv_rhs => rw [wires_append]
                    refine (wires_getD_prefix _ _ 0 _ ?_).symm
                    simp only [wires_length, List.length_append, List.length_cons, List.length_nil,
                      base0, base, inp, List.length_ofFn]; omega
                  · conv_rhs => rw [wires_append]
                    refine (wires_getD_prefix _ _ 0 _ ?_).symm
                    simp only [wires_length, List.length_append, List.length_cons, List.length_nil,
                      base0, base, inp, List.length_ofFn]; omega
                rw [h2, h0, h1, he_eq]
                simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
                  forall_eq_or_imp, forall_eq]
                cases x a <;> cases x b <;> cases y a <;> cases y b <;> decide
              have hmono : ∀ (rs : List (Finset (Fin n))) (ag : List Gate) (aw : List ℕ) (z : ℕ),
                  z ∈ aw → z ∈ (rs.foldl (fun (acc : List Gate × List ℕ) e =>
                    let b := base + acc.1.length
                    (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) (ag, aw)).2 := by
                intro rs
                induction rs with
                | nil => intro _ _ _ hz; exact hz
                | cons r rs ihr =>
                  intro ag aw z hz; simp only [List.foldl_cons]
                  exact ihr _ _ z (List.mem_append_left _ hz)
              have hpref_res : ∀ (rs : List (Finset (Fin n))) (ag : List Gate) (aw : List ℕ) (z : ℕ),
                  z < base + ag.length →
                  ((Circuit.mk (gFree ++ (rs.foldl (fun (acc : List Gate × List ℕ) e =>
                    let b := base + acc.1.length
                    (acc.1 ++ pairGateFn e b, acc.2 ++ [b + 2])) (ag, aw)).1) 0).wires inp).getD z false =
                  ((Circuit.mk (gFree ++ ag) 0).wires inp).getD z false := by
                intro rs
                induction rs with
                | nil => intro _ _ _ _; rfl
                | cons r rs ihr =>
                  intro ag aw z hz
                  simp only [List.foldl_cons]
                  rw [ihr (ag ++ pairGateFn r (base + ag.length)) (aw ++ [base + ag.length + 2]) z
                    (by rw [List.length_append]; omega)]
                  have : gFree ++ (ag ++ pairGateFn r (base + ag.length)) =
                      (gFree ++ ag) ++ pairGateFn r (base + ag.length) := by simp [List.append_assoc]
                  rw [this, wires_append]
                  refine wires_getD_prefix _ _ 0 z ?_
                  have hlw : ((Circuit.mk (gFree ++ ag) 0).wires inp).length = 2 * n + gFree.length + ag.length := by
                    rw [wires_length, hinp_len, List.length_append, Nat.add_assoc]
                  rw [hlw]; exact hz
              refine ⟨base0 + 2, hmono qs accG' (accW ++ [base0 + 2]) (base0 + 2) (by simp), ?_⟩
              rw [hpref_res qs accG' (accW ++ [base0 + 2]) (base0 + 2) (by omega), hval_e]
            · exact ih accG' (accW ++ [base0 + 2]) (fun e'' he'' => hqs e'' (List.mem_cons_of_mem _ he'')) e' he_qs
        intro e he
        exact hgen_hit pairs [] [] (fun e' he' => Finset.mem_toList.mp he') e (Finset.mem_toList.mpr he)
      have hall_lt : ∀ w ∈ allWires, w < baseOr := by
        intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · simp only [freeWires, List.mem_map, List.mem_range] at h1
          rcases h1 with ⟨k, hk, rfl⟩
          have : gFree.length = free.length := by simp [gFree]
          omega
        · exact (hpre_pairs w h2).1
      have hC_any : C.eval inp =
          allWires.any (fun w => ((Circuit.mk (gFree ++ bp.1) 0).wires inp).getD w false) := by
        unfold Circuit.eval
        change ((Circuit.mk ((gFree ++ bp.1) ++ of.1) of.2).wires inp).getD of.2 false = _
        have h := (horFold_props w0 ws baseOr).2.2 (gFree ++ bp.1) inp
          (by rw [hinp_len, List.length_append]; omega)
          (hall_lt w0 (by rw [hallW_eq]; simp))
          (fun w hw => hall_lt w (by rw [hallW_eq]; exact List.mem_cons_of_mem _ hw))
        rw [hallW_eq, List.any_cons]
        exact h
      rw [hC_any]
      apply Bool.eq_iff_iff.mpr
      simp only [matchFn, decide_eq_true_eq, List.any_eq_true]
      constructor
      · rintro (⟨i, hxi, hyi⟩ | ⟨e, he, hex⟩)
        · by_cases hi : i ∈ covered
          · rcases Finset.mem_biUnion.mp hi with ⟨e, heM, hie⟩
            obtain ⟨w, hw, hwev⟩ := hpair_hit e heM
            refine ⟨w, List.mem_append_right _ hw, ?_⟩
            rw [hwev]
            exact decide_eq_true (Or.inl ⟨i, hie, hxi, hyi⟩)
          · have hi_free : i ∈ free := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi_free
            refine ⟨2 * n + k, List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), ?_⟩
            rw [hpre_free k hk, hxi, hyi]; rfl
        · obtain ⟨w, hw, hwev⟩ := hpair_hit e he
          refine ⟨w, List.mem_append_right _ hw, ?_⟩
          rw [hwev]
          exact decide_eq_true (Or.inr hex)
      · rintro ⟨w, hw, hwt⟩
        rcases List.mem_append.mp hw with h1 | h2
        · simp only [freeWires, List.mem_map, List.mem_range] at h1
          rcases h1 with ⟨k, hk, rfl⟩
          rw [hpre_free k hk, Bool.and_eq_true] at hwt
          exact Or.inl ⟨free[k], hwt.1, hwt.2⟩
        · obtain ⟨e, heM, hwev⟩ := (hpre_pairs w h2).2
          rw [hwev, decide_eq_true_eq] at hwt
          rcases hwt with ⟨i, _, hxi, hyi⟩ | hex
          · exact Or.inl ⟨i, hxi, hyi⟩
          · exact Or.inr ⟨e, heM, hex⟩
    refine ⟨C, hC_mono, hC_sz, ?_, hC_eval⟩
    intro u v
    have h1 := (hC_eval (unitVec u) (unitVec v)).symm
    change C.eval (List.ofFn (unitVec u) ++ List.ofFn (unitVec v)) = decide (u = v)
    rw [h1]
    simp only [matchFn, unitVec]
    by_cases huv : u = v
    · rw [decide_eq_true huv]
      exact decide_eq_true (Or.inl ⟨u, by simp, by simp [huv]⟩)
    · rw [decide_eq_false huv]
      apply decide_eq_false
      rintro (⟨i, hiu, hiv⟩ | ⟨e, he, hL | hR⟩)
      · simp only [decide_eq_true_eq] at hiu hiv
        exact huv (hiu.symm.trans hiv)
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hM.1 e he).1
        have ha : a = u := decide_eq_true_eq.mp (hL a (Finset.mem_insert_self _ _))
        have hb : b = u := decide_eq_true_eq.mp (hL b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        exact hab (ha.trans hb.symm)
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hM.1 e he).1
        have ha : a = v := decide_eq_true_eq.mp (hR a (Finset.mem_insert_self _ _))
        have hb : b = v := decide_eq_true_eq.mp (hR b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        exact hab (ha.trans hb.symm)

private lemma matchFn_obs_empty {n : ℕ} (M : Finset (Finset (Fin n))) (hM : IsMatching Finset.univ M)
    (R : Finset (Fin n)) :
    matchFn M (fun i => decide (i ∈ R)) (fun _ => decide (False)) = true ↔
      ∃ e ∈ M, e ⊆ R := by
  simp only [matchFn, decide_eq_true_eq, decide_false, reduceCtorEq, and_false, exists_false,
    false_or]
  constructor
  · rintro ⟨e, he, hL | hR⟩
    · exact ⟨e, he, fun i hi => hL i hi⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [(hM.1 e he).1]; decide)
      exact False.elim (hR a ha)
  · rintro ⟨e, he, hsub⟩
    exact ⟨e, he, Or.inl (fun i hi => hsub hi)⟩

private lemma matchFn_obs_pair {n : ℕ} (M : Finset (Finset (Fin n))) (hM : IsMatching Finset.univ M)
    (R S : Finset (Fin n)) :
    matchFn M (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S)) = false ↔
      Disjoint R S ∧ ∀ e ∈ M, ¬ (e ⊆ R) ∧ ¬ (e ⊆ S) := by
  simp only [matchFn, decide_eq_false_iff_not, not_or, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Finset.disjoint_left.mpr (fun i hiR hiS => h1 i (decide_eq_true hiR) (decide_eq_true hiS)), ?_⟩
    intro e he
    have h := h2 e he
    push_neg at h
    exact ⟨fun hsub => by rcases h.1 with ⟨i, hi, hni⟩; exact hni (decide_eq_true (hsub hi)),
           fun hsub => by rcases h.2 with ⟨i, hi, hni⟩; exact hni (decide_eq_true (hsub hi))⟩
  · rintro ⟨hd, h2⟩
    refine ⟨fun i hiR hiS => Finset.disjoint_left.mp hd (decide_eq_true_eq.mp hiR) (decide_eq_true_eq.mp hiS), ?_⟩
    intro e he
    exact ⟨fun hL => (h2 e he).1 (fun i hi => decide_eq_true_eq.mp (hL i hi)),
           fun hR => (h2 e he).2 (fun i hi => decide_eq_true_eq.mp (hR i hi))⟩

private lemma matchFn_inj {n : ℕ} {M₁ M₂ : Finset (Finset (Fin n))}
    (h1 : IsMatching Finset.univ M₁) (h2 : IsMatching Finset.univ M₂)
    (heq : matchFn M₁ = matchFn M₂) : M₁ = M₂ := by
  ext e
  constructor
  · intro he1
    have hobs : matchFn M₁ (fun i => decide (i ∈ e)) (fun _ => decide False) = true :=
      (matchFn_obs_empty M₁ h1 e).mpr ⟨e, he1, subset_refl e⟩
    rw [heq, matchFn_obs_empty M₂ h2 e] at hobs
    rcases hobs with ⟨e', he2, hsub⟩
    have hcard_eq : e'.card = e.card := by rw [(h2.1 e' he2).1, (h1.1 e he1).1]
    rwa [← Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)]
  · intro he2
    have hobs : matchFn M₂ (fun i => decide (i ∈ e)) (fun _ => decide False) = true :=
      (matchFn_obs_empty M₂ h2 e).mpr ⟨e, he2, subset_refl e⟩
    rw [← heq, matchFn_obs_empty M₁ h1 e] at hobs
    rcases hobs with ⟨e', he1, hsub⟩
    have hcard_eq : e'.card = e.card := by rw [(h1.1 e' he1).1, (h2.1 e he2).1]
    rwa [← Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)]


def Fits {n : Nat} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  (∃ C : Circuit, Monotone2 C ∧ C.size+1 ≤ 2*n ∧ Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
  (∀ R ∈ pos, f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ (∅ : Finset (Fin n)))) = true) ∧
  (∀ z ∈ neg, f (fun i => decide (i ∈ z.1)) (fun j => decide (j ∈ z.2)) = false)

def Eligible {n : Nat} (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n)))
    (M : Finset (Finset (Fin n))) : Prop :=
  IsMatching Finset.univ M ∧ (∀ R ∈ pos, ∃ e ∈ M, e ⊆ R) ∧
  ∀ z ∈ neg, Disjoint z.1 z.2 ∧ ∀ e ∈ M, ¬ e ⊆ z.1 ∧ ¬ e ⊆ z.2

theorem fitting_count {n : Nat} (hn : 2 ≤ n) (pos : List (Finset (Fin n)))
    (neg : List (Finset (Fin n) × Finset (Fin n))) :
    Nat.card {f // Fits pos neg f} = Nat.card {M // Eligible pos neg M} := by
  classical
  let F : {M // Eligible pos neg M} → {f // Fits pos neg f} := fun ⟨M,hM⟩ =>
    ⟨matchFn M,exists_circuit_of_matching hn M hM.1,
      fun R hR => by simpa only [Finset.notMem_empty, decide_false] using (matchFn_obs_empty M hM.1 R).mpr (hM.2.1 R hR),
      fun z hz => (matchFn_obs_pair M hM.1 z.1 z.2).mpr (hM.2.2 z hz)⟩
  apply Nat.card_congr (Equiv.ofBijective F ?_).symm
  constructor
  · intro M N h
    apply Subtype.ext
    exact matchFn_inj M.property.1 N.property.1 (congrArg Subtype.val h)
  · rintro ⟨f,⟨C,hm,hs,hr,hv⟩,hp,hnn⟩
    obtain ⟨M,hM,he⟩ := optimal_circuit_is_matchFn hn C hm hs hr
    have hf : f = matchFn M := funext fun x => funext fun y => (hv x y).trans (he x y)
    subst f
    have hgood : Eligible pos neg M := by
      refine ⟨hM,?_,fun z hz => (matchFn_obs_pair M hM z.1 z.2).mp (hnn z hz)⟩
      intro R hR
      apply (matchFn_obs_empty M hM R).mp
      simpa only [Finset.notMem_empty, decide_false] using hp R hR
    exact ⟨⟨M,hgood⟩,rfl⟩

end PEqualNP.Outside.L_meta_32582.Cube
namespace PEqualNP.Outside.L_meta_32582.Cube

variable {n : ℕ}
abbrev Eset (n : ℕ) := Finset (Finset (Fin n))
abbrev Neg (n : ℕ) := List (Finset (Fin n) × Finset (Fin n))
def allowed (neg : Neg n) : Eset n :=
  Finset.univ.filter fun e => e.card = 2 ∧ ∀ z ∈ neg, ¬ e ⊆ z.1 ∧ ¬ e ⊆ z.2
def forced (pos : List (Finset (Fin n))) (neg : Neg n) :=
  (allowed neg).filter fun e => ∃ R ∈ pos, e ⊆ R
def feasible (pos : List (Finset (Fin n))) (neg : Neg n) : Prop :=
  (∀ z ∈ neg, Disjoint z.1 z.2) ∧ (∀ R ∈ pos, ∃ e ∈ allowed neg, e ⊆ R)
def sparse (neg : Neg n) := IsMatching Finset.univ (allowed neg)

theorem onlyEdge {R e f : Finset (Fin n)} {neg : Neg n} (hs : sparse neg) (hr : R.card ≤ 3)
    (he : e∈allowed neg) (hf : f∈allowed neg) (er : e ⊆ R) (fr : f ⊆ R) : e=f := by
  by_contra neq
  have du := Finset.card_union_of_disjoint (hs.2 _ he _ hf neq)
  have le := Finset.card_le_card (Finset.union_subset er fr)
  have h1 := (hs.1 e he).1
  have h2 := (hs.1 f hf).1
  omega

theorem interval (pos : List (Finset (Fin n))) (neg : Neg n) (M : Eset n)
    (h3 : ∀ R∈pos, R.card ≤ 3) (hs : sparse neg) :
    Eligible pos neg M ↔ feasible pos neg ∧ forced pos neg ⊆ M ∧ M ⊆ allowed neg := by
  constructor
  · rintro ⟨mt,hp,hn⟩
    have sub : M ⊆ allowed neg := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mt.1 e he).1,fun z hz => (hn z hz).2 e he⟩
    refine ⟨⟨fun z hz => (hn z hz).1,?_⟩,?_,sub⟩
    · intro R hR
      obtain ⟨e,he,er⟩ := hp R hR
      exact ⟨e,sub he,er⟩
    · intro e he
      obtain ⟨ea,R,hR,er⟩ := Finset.mem_filter.mp he
      obtain ⟨f,hf,fr⟩ := hp R hR
      rw [onlyEdge hs (h3 R hR) ea (sub hf) er fr]
      exact hf
  · rintro ⟨⟨hn,hp⟩,inc,sub⟩
    refine ⟨⟨fun e he => hs.1 _ (sub he),fun e he f hf neq => hs.2 _ (sub he) _ (sub hf) neq⟩,?_,?_⟩
    · intro R hR
      obtain ⟨e,he,er⟩ := hp R hR
      exact ⟨e,inc (Finset.mem_filter.mpr ⟨he,R,hR,er⟩),er⟩
    · intro z hz
      exact ⟨hn z hz,fun e he => (Finset.mem_filter.mp (sub he)).2.2 z hz⟩

def optional (pos : List (Finset (Fin n))) (neg : Neg n) : Eset n := allowed neg \ forced pos neg

noncomputable def freeFlags (pos : List (Finset (Fin n))) (neg : Neg n) (h3 : ∀ R∈pos,R.card≤3)
    (hs : sparse neg) (feas : feasible pos neg) :
    (↥(optional pos neg) → Bool) ≃ {M // Eligible pos neg M} := by
  classical
  let A := allowed neg
  let F := forced pos neg
  let O := optional pos neg
  let build (b : ↥O → Bool) := F ∪ O.filter (fun e => ∃ h : e∈O, b ⟨e,h⟩=true)
  let pack (M : Eset n) (i : ↥O) := decide (i.val∈M)
  have mem (b : ↥O → Bool) (e : Finset (Fin n)) :
      e∈build b ↔ e∈F ∨ ∃ he : e∈O, b ⟨e,he⟩=true := by
    simp only [build,Finset.mem_union,Finset.mem_filter]
    exact or_congr_right ⟨And.right,fun h => ⟨h.choose,h⟩⟩
  have fa : F ⊆ A := Finset.filter_subset _ _
  have part (b : ↥O → Bool) : Eligible pos neg (build b) := by
    apply (interval _ _ _ h3 hs).mpr
    refine ⟨feas,fun e he => (mem _ _).mpr (Or.inl he),?_⟩
    intro e he
    rcases (mem _ _).mp he with h|⟨h,_⟩
    · exact fa h
    · exact (Finset.mem_sdiff.mp h).1
  refine ⟨fun b => ⟨build b,part b⟩,fun m => pack m.val,?_,?_⟩
  · intro b
    funext i
    have nf := (Finset.mem_sdiff.mp i.property).2
    change decide (i.val ∈ build b) = b i
    by_cases hb : b i=true
    · rw [decide_eq_true ((mem _ _).mpr (Or.inr ⟨i.property,hb⟩)),hb]
    · rw [decide_eq_false (fun he => ?_)]
      · cases h : b i <;> simp_all
      · rcases (mem _ _).mp he with h|⟨h,v⟩
        · exact nf h
        · exact hb v
  · rintro ⟨m,hm⟩
    apply Subtype.ext
    ext e
    change e∈build (pack m) ↔ e∈m
    rw [mem]
    obtain ⟨_,fsub,msub⟩ := (interval _ _ _ h3 hs).mp hm
    constructor
    · rintro (he|⟨h,yes⟩)
      · exact fsub he
      · exact of_decide_eq_true yes
    · intro he
      by_cases hf : e∈F
      · exact Or.inl hf
      · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨msub he,hf⟩,decide_eq_true he⟩

theorem physical_cube_count (hn : 2≤n) (pos : List (Finset (Fin n))) (neg : Neg n)
    (h3 : ∀ R∈pos,R.card≤3) (hs : sparse neg) :
    (feasible pos neg → Nat.card {f // Fits pos neg f} = 2^(optional pos neg).card) ∧
    (¬feasible pos neg → Nat.card {f // Fits pos neg f}=0) := by
  classical
  rw [fitting_count hn]
  constructor
  · intro hf
    rw [← Nat.card_congr (freeFlags pos neg h3 hs hf)]
    simp [Nat.card_eq_fintype_card]
  · intro hf
    haveI : IsEmpty {M // Eligible pos neg M} := ⟨fun m => hf ((interval pos neg _ h3 hs).mp m.property).1⟩
    simp [Nat.card_eq_fintype_card]

end PEqualNP.Outside.L_meta_32582.Cube

namespace PEqualNP.Outside.L_meta_32582.Projection

noncomputable def fiber {I J : Type} (h : I ↪ J) (bits : I → Bool) :
    {w : J → Bool // ∀ i, w (h i) = bits i} ≃ ((j : {j // j ∉ Set.range h}) → Bool) := by
  classical
  let put (rest : {j // j ∉ Set.range h} → Bool) (j : J) :=
    if z : j ∈ Set.range h then bits z.choose else rest ⟨j,z⟩
  have yes (rest : {j // j ∉ Set.range h} → Bool) (i : I) : put rest (h i) = bits i := by
    have e : h i ∈ Set.range h := ⟨i,rfl⟩
    simp only [put,dif_pos e]
    exact congrArg bits (h.injective e.choose_spec)
  refine ⟨fun w j => w.val j.val,fun rest => ⟨put rest,yes rest⟩,?_,?_⟩
  · intro w
    apply Subtype.ext
    funext j
    change put (fun j => w.val j.val) j = w.val j
    by_cases z : j ∈ Set.range h
    · obtain ⟨i,rfl⟩ := z
      exact (yes (fun j => w.val j.val) i).trans (w.property i).symm
    · simp only [put,dif_neg z]
  · intro rest
    funext j
    change put rest j.val = rest j
    simp only [put,dif_neg j.property]

theorem exact {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (h : I ↪ J) (bits : I → Bool) :
    Fintype.card (I → Bool) * Nat.card {w : J → Bool // ∀ i, w (h i) = bits i} = Fintype.card (J → Bool) := by
  classical
  rw [Nat.card_congr (fiber h bits),Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun,Fintype.card_bool,←pow_add]
  congr 1
  have same : Fintype.card I = Fintype.card ↥(Set.range h) :=
    Fintype.card_congr (Equiv.ofInjective h h.injective)
  have partition := Fintype.card_subtype_compl (fun j => j ∈ Set.range h)
  have sub := Fintype.card_le_of_injective h h.injective
  omega

theorem address {n L : ℕ} (hn : n*n ≤ L) :
    ∃ g : (Fin n × Fin n) ↪ Fin L, ∀ i j, (g (i,j)).val = n*i.val+j.val := by
  refine ⟨⟨fun p => ⟨n*p.1.val+p.2.val,?_⟩,?_⟩,fun _ _ => rfl⟩
  · calc
      n*p.1.val+p.2.val < n*p.1.val+n := Nat.add_lt_add_left p.2.isLt _
      _ = n*(p.1.val+1) := (Nat.mul_succ _ _).symm
      _ ≤ n*n := Nat.mul_le_mul_left _ p.1.isLt
      _ ≤ L := hn
  · rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have eq' : n*i.val+j.val=n*k.val+l.val := congrArg Fin.val eq
    have npos : 0<n := Nat.zero_lt_of_lt i.isLt
    have cut : ∀ (a b : Fin n), (n*a.val+b.val)/n = a.val := by
      intro a b
      rw [Nat.mul_add_div npos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have ci : i.val=k.val := (cut i j).symm.trans ((congrArg (fun t => t/n) eq').trans (cut k l))
    have cj : j.val=l.val := by rw [ci] at eq'; omega
    exact Prod.ext (Fin.ext ci) (Fin.ext cj)

end PEqualNP.Outside.L_meta_32582.Projection
namespace PEqualNP.Outside.L_meta_32582.Cube

variable {n : ℕ}
def pairs (n : ℕ) := (List.finRange n).flatMap fun i =>
  ((List.finRange n).filter (fun j => decide (i<j))).map fun j => (i,j)

def physicalCode (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : List Bool :=
  (pairs n).map fun z => f (fun i => decide (i∈({z.1,z.2}:Finset (Fin n)))) (fun _ => false)

theorem memPair (i j : Fin n) : (i,j)∈pairs n ↔ i<j := by
  exact Comb.mem_pairsL (i,j)

theorem probeMatch (M : Eset n) (hm : IsMatching Finset.univ M) (i j : Fin n) (lt : i<j) :
    matchFn M (fun a => decide (a∈({i,j}:Finset (Fin n)))) (fun _ => false) = decide ({i,j}∈M) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  rw [show (fun _ : Fin n => false) = (fun _ : Fin n => decide False) from rfl,matchFn_obs_empty M hm]
  constructor
  · rintro ⟨e,he,sub⟩
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [(hm.1 e he).1,Finset.card_pair lt.ne])
    rwa [←eq]
  · exact fun he => ⟨_,he,Finset.Subset.refl _⟩

theorem matchCode (M : Eset n) (hm : IsMatching Finset.univ M) :
    physicalCode (matchFn M) = (pairs n).map (fun z => decide ({z.1,z.2}∈M)) := by
  apply List.map_congr_left
  rintro ⟨i,j⟩ h
  exact probeMatch M hm i j ((memPair i j).mp h)

theorem orient {e : Finset (Fin n)} (h : e.card=2) :
    ∃ p : Fin n × Fin n, p.1<p.2 ∧ e={p.1,p.2} := by
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨(i,j),lt,rfl⟩
  · exact ⟨(j,i),gt,Finset.pair_comm _ _⟩

theorem orientedUnique {i j k l : Fin n} (ij : i<j) (kl : k<l)
    (eq : ({i,j}:Finset (Fin n))={k,l}) : (i,j)=(k,l) := by
  have vi : i∈({i,j}:Finset (Fin n)) := by simp
  rw [eq] at vi
  have v : i=k ∨ i=l := by simpa using vi
  have wj : j∈({i,j}:Finset (Fin n)) := by simp
  rw [eq] at wj
  have w : j=k ∨ j=l := by simpa using wj
  rcases v with rfl|rfl <;> rcases w with rfl|rfl <;> first | rfl | omega

theorem codeIdentifies {M N : Eset n} (hm : IsMatching Finset.univ M) (hn : IsMatching Finset.univ N)
    (eq : physicalCode (matchFn M)=physicalCode (matchFn N)) : M=N := by
  rw [matchCode _ hm,matchCode _ hn] at eq
  have agree := List.map_inj_left.mp eq
  ext e
  by_cases two : e.card=2
  · obtain ⟨⟨i,j⟩,lt,rfl⟩ := orient two
    have t := agree (i,j) ((memPair _ _).mpr lt)
    exact decide_eq_decide.mp t
  · exact ⟨fun h => (two (hm.1 _ h).1).elim,fun h => (two (hn.1 _ h).1).elim⟩

end PEqualNP.Outside.L_meta_32582.Cube
namespace PEqualNP.Outside.L_meta_32582.SparseProgram
open PEqualNP.Outside.L_meta_32582 Writer Lib.Universal Lib.Machines Comb Fo Gad

theorem pass_spec {n : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))) :
    pass s pos neg ↔ (∀ z∈neg, Disjoint z.1 z.2) ∧
    ∀ R∈pos, ∃ i j : Fin n, i<j ∧ i∈R ∧ j∈R ∧ allowed neg i j := by
  let ov := Fo.ex .Q 0 (.ex .N 1 (.and (.inA 1 0) (.inB 1 0)))
  let pairF := Fo.and (.lt 0 1) (.and (.inP 0 2) (.and (.inP 1 2) allow1))
  let inside := Fo.ex .N 0 (.ex .N 1 pairF)
  let base : ℕ → ℕ := fun _ => 0
  have overlap : eval s pos neg base ov ↔ ∃ z∈neg, ¬Disjoint z.1 z.2 := by
    simp only [ov,eval,bd,Function.update_self,Function.update_of_ne (show (0:ℕ)≠1 by decide)]
    constructor
    · rintro ⟨q,hq,i,hi,⟨_,_,ha⟩,_,_,hb⟩
      exact ⟨neg[q],List.getElem_mem hq,Finset.not_disjoint_iff.mpr ⟨⟨i,hi⟩,ha,hb⟩⟩
    · rintro ⟨z,hz,ovl⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp hz
      obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp ovl
      exact ⟨q,hq,i.val,i.isLt,⟨i.isLt,hq,hi⟩,i.isLt,hq,hj⟩
  have existsP (r : Fin pos.length) :
      eval s pos neg (Function.update base 2 r.val) inside ↔
      ∃ i j : Fin n, i<j ∧ i∈pos[r] ∧ j∈pos[r] ∧ allowed neg i j := by
    simp only [inside,eval_ex,bd]
    have cells (i j : Fin n) :
        eval s pos neg (Function.update (Function.update (Function.update base 2 r.val) 0 i.val) 1 j.val) pairF ↔
        i<j ∧ i∈pos[r] ∧ j∈pos[r] ∧ allowed neg i j := by
      let val := Function.update (Function.update (Function.update base 2 r.val) 0 i.val) 1 j.val
      have a : val 0 = i.val := by simp [val,Function.update]
      have b : val 1 = j.val := by simp [val]
      have c : val 2 = r.val := by simp [val,Function.update]
      change eval s pos neg val pairF ↔ _
      rw [show pairF=Fo.and (.lt 0 1) (.and (.inP 0 2) (.and (.inP 1 2) allow1)) by rfl]
      simp only [eval_and,eval_lt,eval_inP s pos neg val 0 2 i r a c,eval_inP s pos neg val 1 2 j r b c,
        allow1,eval_allowedF s pos neg val 0 1 3 (by decide) (by decide) (by rw [a]; exact i.isLt)
          (by rw [b]; exact j.isLt),a,b]
      rfl
    constructor
    · rintro ⟨i,hi,j,hj,h⟩
      exact ⟨⟨i,hi⟩,⟨j,hj⟩,(cells ⟨i,hi⟩ ⟨j,hj⟩).mp h⟩
    · rintro ⟨i,j,h⟩
      exact ⟨i,i.isLt,j,j.isLt,(cells i j).mpr h⟩
  change (¬eval s pos neg base ov) ∧
    ¬ (∃ r < pos.length, ¬eval s pos neg (Function.update base 2 r) inside) ↔ _
  rw [overlap]
  push_neg
  constructor
  · rintro ⟨h,allx⟩
    refine ⟨h,?_⟩
    intro R hr
    obtain ⟨r,hr,rfl⟩ := List.mem_iff_getElem.mp hr
    exact (existsP ⟨r,hr⟩).mp (allx r hr)
  · rintro ⟨hn,hp⟩
    exact ⟨hn,fun r hr => (existsP ⟨r,hr⟩).mpr (hp _ (List.getElem_mem hr))⟩

end PEqualNP.Outside.L_meta_32582.SparseProgram
namespace PEqualNP.Outside.L_meta_32582.Cube
open PEqualNP.Outside.L_meta_32582
variable {n : ℕ}
theorem allowedPair (neg : Neg n) (i j : Fin n) (lt : i<j) :
    ({i,j} : Finset (Fin n))∈ allowed neg ↔ Gad.allowed neg j i := by
  simp only [allowed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.card_pair lt.ne,eq_self,
    Finset.insert_subset_iff,Finset.singleton_subset_iff,Gad.allowed]
  constructor
  · intro h
    exact ⟨lt.ne.symm,fun z hz => ⟨fun ⟨a,b⟩ => (h z hz).1 ⟨b,a⟩,fun ⟨a,b⟩ => (h z hz).2 ⟨b,a⟩⟩⟩
  · intro h
    exact fun z hz => ⟨fun ⟨a,b⟩ => (h.2 z hz).1 ⟨b,a⟩,fun ⟨a,b⟩ => (h.2 z hz).2 ⟨b,a⟩⟩

theorem forcesPair (pos : List (Finset (Fin n))) (neg : Neg n) (i j : Fin n) :
    ({i,j}:Finset (Fin n))∈forced pos neg ↔ {i,j}∈allowed neg ∧ ∃ R∈pos,i∈R∧j∈R := by
  simp only [forced,Finset.mem_filter,Finset.insert_subset_iff,Finset.singleton_subset_iff]

theorem passFeasible (s : ℕ) (pos : List (Finset (Fin n))) (neg : Neg n) :
    SparseProgram.pass s pos neg ↔ feasible pos neg := by
  rw [SparseProgram.pass_spec,feasible]
  apply and_congr Iff.rfl
  constructor
  · intro hp R hR
    obtain ⟨i,j,lt,hi,hj,hallow⟩ := hp R hR
    exact ⟨{i,j},(allowedPair neg i j lt).mpr
      ⟨lt.ne.symm,fun z hz => ⟨fun ⟨a,b⟩ => (hallow.2 z hz).1 ⟨b,a⟩,fun ⟨a,b⟩ => (hallow.2 z hz).2 ⟨b,a⟩⟩⟩,
      Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩⟩
  · intro hp R hR
    obtain ⟨e,he,er⟩ := hp R hR
    obtain ⟨⟨i,j⟩,lt,rfl⟩ := orient (Finset.mem_filter.mp he).2.1
    have al := (allowedPair neg i j lt).mp he
    exact ⟨i,j,lt,er (by simp),er (by simp),lt.ne,fun z hz =>
      ⟨fun ⟨a,b⟩ => (al.2 z hz).1 ⟨b,a⟩,fun ⟨a,b⟩ => (al.2 z hz).2 ⟨b,a⟩⟩⟩

theorem slots (pos : List (Finset (Fin n))) (neg : Neg n) {L : ℕ} (hl : n*n≤L) :
    ∃ g : ↥(optional pos neg) ↪ Fin L, ∀ (e : ↥(optional pos neg)) (i j : Fin n),
      i<j → e.val={i,j} → (g e).val = i.val*n+j.val := by
  classical
  let orientE (e : ↥(optional pos neg)) := orient (Finset.mem_filter.mp (Finset.mem_sdiff.mp e.property).1).2.1
  let k (e : ↥(optional pos neg)) := (orientE e).choose
  have sp (e : ↥(optional pos neg)) : (k e).1 < (k e).2 ∧ e.val={(k e).1,(k e).2} := (orientE e).choose_spec
  let emb : ↥(optional pos neg) ↪ (Fin n × Fin n) := ⟨k, fun {e f} eq =>
    Subtype.ext ((sp e).2.trans (by rw [eq]; exact (sp f).2.symm))⟩
  obtain ⟨g,price⟩ := Projection.address hl
  refine ⟨emb.trans g,?_⟩
  intro e i j lt he
  have hk : k e = (i,j) := orientedUnique (sp e).1 lt ((sp e).2.symm.trans he)
  change (g (k e)).val = _
  rw [hk,price,Nat.mul_comm]

theorem matchingRep (hn : 2≤n) {pos : List (Finset (Fin n))} {neg : Neg n}
    {f} (hf : Fits pos neg f) : ∃ M, Eligible pos neg M ∧ f=matchFn M := by
  obtain ⟨⟨C,hm,hs,hr,hv⟩,hp,hnn⟩ := hf
  obtain ⟨M,hM,he⟩ := optimal_circuit_is_matchFn hn C hm hs hr
  have hf : f = matchFn M := funext fun x => funext fun y => (hv x y).trans (he x y)
  subst f
  refine ⟨M,⟨hM,?_,fun z hz => (matchFn_obs_pair M hM z.1 z.2).mp (hnn z hz)⟩,rfl⟩
  intro R hR
  apply (matchFn_obs_empty M hM R).mp
  simpa only [Finset.notMem_empty, decide_false] using hp R hR

theorem fittingRep (hn : 2≤n) {pos : List (Finset (Fin n))} {neg : Neg n}
    {M} (hM : Eligible pos neg M) : Fits pos neg (matchFn M) := by
  exact ⟨exists_circuit_of_matching hn M hM.1,
    fun R hR => by simpa only [Finset.notMem_empty, decide_false] using (matchFn_obs_empty M hM.1 R).mpr (hM.2.1 R hR),
    fun z hz => (matchFn_obs_pair M hM.1 z.1 z.2).mpr (hM.2.2 z hz)⟩

end PEqualNP.Outside.L_meta_32582.Cube
namespace PEqualNP.Outside.L_meta_32582.Cube
open PEqualNP.Outside.L_meta_32582 Writer
variable {n L : ℕ} (s : ℕ) (pos : List (Finset (Fin n))) (neg : Neg n)
variable (h3 : ∀ R∈pos,R.card≤3) (hs : sparse neg) (hf : feasible pos neg)
variable (g : ↥(optional pos neg) ↪ Fin L) (coord : ∀ e (i j : Fin n),
      i<j → e.val={i,j} → (g e).val=i.val*n+j.val)

include coord in
theorem readMap (t : Fin L → Bool) :
    SparseProgram.program (packedInput s pos neg (List.ofFn t)) = physicalCode
      (matchFn ((freeFlags pos neg h3 hs hf) (fun e => t (g e))).val) := by
  classical
  let Q := freeFlags pos neg h3 hs hf
  let M := Q (fun e => t (g e))
  have back (e : ↥(optional pos neg)) : decide (e.val ∈ M.val) = t (g e) := by
    change Q.symm (Q (fun e => t (g e))) e = _
    rw [Q.symm_apply_apply]
  change _ = physicalCode (matchFn M.val)
  rw [SparseProgram.exact_output,if_pos ((passFeasible s pos neg).mpr hf),matchCode M.val M.property.1]
  change (pairs n).map _ = (pairs n).map _
  apply List.map_congr_left
  rintro ⟨i,j⟩ hij
  have lt := (memPair i j).mp hij
  let e : Finset (Fin n) := {i,j}
  change decide (Gad.allowed neg j i ∧ ((∃ R∈pos,i∈R∧j∈R) ∨
    (List.ofFn t).getD (i.val*n+j.val) false=true))=decide (e∈M.val)
  apply decide_eq_decide.mpr
  obtain ⟨_,fsub,msub⟩ := (interval pos neg M.val h3 hs).mp M.property
  by_cases he : e ∈ allowed neg
  · have al := (allowedPair neg i j lt).mp he
    rw [and_iff_right al]
    by_cases forcedE : e∈forced pos neg
    · exact ⟨fun _ => fsub forcedE,fun _ => Or.inl ((forcesPair pos neg i j).mp forcedE).2⟩
    · have notObs : ¬∃ R∈pos,i∈R∧j∈R := fun obs => forcedE ((forcesPair pos neg i j).mpr ⟨he,obs⟩)
      rw [or_iff_right notObs]
      let z : ↥(optional pos neg) := ⟨e,Finset.mem_sdiff.mpr ⟨he,forcedE⟩⟩
      have rank := coord z i j lt rfl
      have read : (List.ofFn t).getD (g z).val false=t (g z) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show (g z).val < (List.ofFn t).length by simpa using (g z).isLt)]
      rw [←rank,read,←back z]
      exact decide_eq_true_eq
  · have no := fun (h : Gad.allowed neg j i) => he ((allowedPair neg i j lt).mpr h)
    exact ⟨fun h => (no h.1).elim,fun h => (he (msub h)).elim⟩

include h3 hs hf in
theorem sparse_sampler (hn : 2≤n) (hl : n*n≤L) :
    (∀ t : Fin L → Bool, ∃ f, Fits pos neg f ∧
      SparseProgram.program (packedInput s pos neg (List.ofFn t))=physicalCode f) ∧
    ∀ f, Fits pos neg f →
      Nat.card {f // Fits pos neg f} * Nat.card {t : Fin L→Bool //
        SparseProgram.program (packedInput s pos neg (List.ofFn t))=physicalCode f} = 2^L := by
  classical
  obtain ⟨addr,coordinate⟩ := slots pos neg hl
  let Q := freeFlags pos neg h3 hs hf
  have out := readMap s pos neg h3 hs hf addr coordinate
  constructor
  · intro t
    let M := Q (fun e => t (addr e))
    exact ⟨matchFn M.val,fittingRep hn M.property,out t⟩
  · intro f fit
    obtain ⟨N,good,rfl⟩ := matchingRep hn fit
    let goal : {M // Eligible pos neg M} := ⟨N,good⟩
    let want := Q.symm goal
    have eqv (t : Fin L→Bool) : SparseProgram.program (packedInput s pos neg (List.ofFn t))=physicalCode (matchFn N) ↔
        ∀ e, t (addr e)=want e := by
      rw [out t]
      constructor
      · intro eq
        have same := codeIdentifies (Q (fun e => t (addr e))).property.1 good.1 eq
        have pulled := congrArg Q.symm (Subtype.ext same : Q (fun e => t (addr e)) = goal)
        rw [Q.symm_apply_apply] at pulled
        exact congrFun pulled
      · intro eq
        have same : Q (fun e => t (addr e))=goal := (congrArg Q (funext eq)).trans (Q.apply_symm_apply goal)
        exact congrArg (fun m => physicalCode (matchFn m.val)) same
    let E : {t : Fin L→Bool // SparseProgram.program (packedInput s pos neg (List.ofFn t))=physicalCode (matchFn N)} ≃
        {t : Fin L→Bool // ∀ e, t (addr e)=want e} :=
      ⟨fun t => ⟨t.val,(eqv t.val).mp t.property⟩,fun t => ⟨t.val,(eqv t.val).mpr t.property⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr E,(physical_cube_count hn pos neg h3 hs).1 hf]
    simpa [Fintype.card_fun] using Projection.exact addr want

end PEqualNP.Outside.L_meta_32582.Cube

import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Ring.Nat

namespace PEqualNP.Outside.L_lib_3410
open Sum (inl inr getLeft? getRight?)
open Function (update)
open Turing.TM2 (stepAux Stmt)
open Nat (succ_mul lt_of_succ_lt_succ div_eq_of_lt mul_add_mod)
open Bool (and_eq_true_iff not_eq_true' false_eq_true and_eq_true)
open List (getD flatMap_congr)
abbrev Bits := List Bool
abbrev TaggedBits := List (Bool ⊕ Bool)
abbrev EdgeIndex (n : ℕ) := Fin n × Fin n
abbrev EdgeTest (n : ℕ) := EdgeIndex n → Bool
abbrev Weights (n : ℕ) := EdgeIndex n → ℕ
open Finset (mem_filter mem_range disjoint_left mem_erase mem_insert mem_singleton mem_union)
open Nat (mod_eq_of_lt pow_le_pow_right lt_two_pow_self two_pow_pos)
lemma range_filter_bound {n x : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (h : x ∈ (Finset.range n).filter p) : x < n := Finset.mem_range.mp (Finset.mem_filter.mp h).1
open Finset (card_biUnion card_bij card_erase_of_mem card_le_card card_lt_card card_range filter_subset mem_biUnion mem_image mem_sdiff mem_univ sum_add_distrib sum_bij sum_congr sum_const)
open Function (iterate_add_apply iterate_fixed iterate_succ_apply iterate_succ_apply' update_eq_self_iff update_idem update_of_ne update_self)
open List (append_assoc append_nil filterMap_append filterMap_cons filter_append filter_congr filter_cons filter_eq_nil_iff finRange flatMap_append flatMap_cons flatMap_nil flatMap_singleton foldl_cons getD_eq_getElem head?_cons head?_nil length_append length_cons length_drop length_map length_replicate length_reverse length_set length_tail length_take map_append map_congr_left map_map mem_finRange mem_flatMap mem_map mem_toFinset nil_append range_succ replicate replicate_add replicate_succ reverse_reverse tail_cons tail_nil take_append_drop take_left')
section Module
namespace Lib
structure FiniteProgram {α β Γ Δ : Type} (input : α → List Γ) (output : β → List Δ) (f : α → β)
    extends Turing.TM2ComputableInPolyTime input output f where
  alphabet : ∀ k, Finite (tm.Γ k)
  sizeBound : Polynomial ℕ
  size_le : ∀ a, (output (f a)).length ≤ sizeBound.eval (input a).length
abbrev HasProgram {α β Γ Δ : Type} (input : α → List Γ) (output : β → List Δ) (f : α → β) :=
  Nonempty (FiniteProgram input output f)
noncomputable def identityProgram {α Γ : Type} [Fintype Γ] (input : α → List Γ) :
    FiniteProgram input input id :=
  { Turing.idComputableInPolyTime input with
    alphabet := fun _ => inferInstanceAs (Finite Γ)
    sizeBound := Polynomial.X
    size_le := fun x => by simp }
abbrev CPTs (f:Bits → Bits):Prop:=Lib.HasProgram (fun x:Bits=>x) (fun x:Bits=>x) f
end Lib
namespace Lib.Machines
open Turing
section
abbrev Drains {α β σ ρ : Type} (tag : α → β) (step : σ → σ)
    (cfg : List α → List β → ρ → σ) (done : List β → σ) : Prop :=
  ∀ xs t b, step^[xs.length+1] (cfg xs t b) = done (xs.reverse.map tag ++ t)
theorem drainStack {α β σ ρ : Type} {tag : α → β} {step : σ → σ}
    {cfg : List α → List β → ρ → σ} {done : List β → σ}
    (stop : ∀ t b, step (cfg [] t b) = done t)
    (move : ∀ x xs t b, ∃ b', step (cfg (x::xs) t b) = cfg xs (tag x::t) b') :
    Drains tag step cfg done := by
  intro xs; induction xs with
  | nil => intro t b; simpa using stop t b
  | cons x xs ih =>
    intro t b; obtain ⟨b',h⟩ := move x xs t b
    rw [List.length_cons,iterate_succ_apply,h,ih]; simp
theorem step_on_some {α : Type} {f : α → Option α} {a : α} {b : Option α}
    (step : f a = b) : (flip bind f) (some a) = b := step
theorem oneStep {α : Type} {f : α → Option α} {a b : α} (step : f a = some b) :
    (flip bind f)^[1] (some a) = some b := step
theorem d43 {σ : Type} (f : σ → Option σ) (n:ℕ) :
    (flip bind f)^[n] none=none:= iterate_fixed (f := flip bind f) rfl n
theorem withEndpoints {σ : Type} {f : Option σ → Option σ} {n : ℕ} {x x' y y' : σ}
    (start : x = x') (run : f^[n] (some x') = some y') (stop : y = y') :
    f^[n] (some x) = some y := by rw [start,stop]; exact run
theorem successfulRun {α : Type} (step : α → Option α) (P : ℕ → α → α → Prop)
    (start : ∀ a, P 0 a a) (advance : ∀ n a b c, step a = some b → P n b c → P (n+1) a c) :
    ∀ n a c, (flip bind step)^[n] (some a) = some c → P n a c := by
  intro n
  induction n with
  | zero => intro a c run; exact Option.some.inj run ▸ start a
  | succ n ih =>
    intro a c run
    rw [iterate_succ_apply] at run
    change (flip bind step)^[n] (step a) = some c at run
    cases h : step a <;> (grind only [d43])
theorem d59 {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h:∀ c c',f c=some c' → g (emb c)=some (emb c')) :
    ∀ (n:ℕ) (a b : σ),(flip bind f)^[n] (some a)=some b →
      (flip bind g)^[n] (some (emb a))=some (emb b):=by
  apply successfulRun f (fun n a b => (flip bind g)^[n] (some (emb a)) = some (emb b))
  · intro a; rfl
  · intro n a b c edge tail
    rw [iterate_succ_apply]
    change (flip bind g)^[n] (g (emb a)) = _
    rwa [h a b edge]
theorem runEmbedded (tm : FinTM2) {τ : Type} (step : τ → Option τ) (emb : tm.Cfg → τ)
    (instr : ∀ l v S, step (emb ⟨some l,v,S⟩) = some (emb (stepAux (tm.m l) v S))) :
    ∀ n a b, (flip bind tm.step)^[n] (some a) = some b →
      (flip bind step)^[n] (some (emb a)) = some (emb b) := by
  apply d59 tm.step step emb
  rintro ⟨(_ | l),v,S⟩ b h
  · cases h
  · cases h; exact instr l v S
section
variable (tm:FinTM2)
theorem d4 (s:List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main,tm.initialState,update (fun _=>[]) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ):=by
  unfold initList
  congr 1
  funext k
  by_cases h:k=tm.k₀
  · subst h;simp
  · simp [h]
theorem d5 (s:List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none,tm.initialState,update (fun _=>[]) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ):=by
  unfold haltList
  congr 1
  funext k
  by_cases h:k=tm.k₁
  · subst h;simp
  · simp [h]
end
theorem d37 (p:Polynomial ℕ) {x y:ℕ} (h:x ≤ y):p.eval x ≤ p.eval y:=by
  simp [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end
section
section update
variable {ι : Type} [DecidableEq ι] {β : ι → Type}
theorem d51 (E:∀ i,β i) {a b c : ι} (hab:a≠b) (hac:a≠c)
    (x x' : β a) (y : β b) (z : β c) :
    update (update (update (update E a x) b y) c z) a x' =
      update (update (update E a x') b y) c z:=by
  rw [Function.update_comm hac.symm,Function.update_comm hab.symm,update_idem]
theorem d50 (E:∀ i,β i) {a b c : ι} (hbc:b≠c)
    (x : β a) (y y' : β b) (z : β c) :
    update (update (update (update E a x) b y) c z) b y' =
      update (update (update E a x) b y') c z:=by
  rw [Function.update_comm hbc.symm,update_idem]
end update
variable (M1 M2:FinTM2)
abbrev CK:Type:=Option (M1.K ⊕ M2.K)
abbrev CΓ : CK M1 M2 → Type
  | none=>M2.Γ M2.k₀
  | some (inl k)=>M1.Γ k
  | some (inr k)=>M2.Γ k
abbrev CΛ : Type:=M1.Λ ⊕ M2.Λ ⊕ Bool
abbrev Cσ : Type:=M1.σ × M2.σ × Option (M2.Γ M2.k₀)
variable {M1 M2}
section Subroutine
variable {K J σ τ Λ Δ : Type} [DecidableEq K] [DecidableEq J] {Γ : J → Type}
variable (stack : K → J) (read : τ → σ) (write : τ → σ → τ)
variable (label : Λ → Δ) (finish : Stmt Γ Δ τ)
def liftInstruction : Stmt (fun k => Γ (stack k)) Λ σ → Stmt Γ Δ τ
  | .push k f q => .push (stack k) (fun t => f (read t)) (liftInstruction q)
  | .peek k f q => .peek (stack k) (fun t o => write t (f (read t) o)) (liftInstruction q)
  | .pop k f q => .pop (stack k) (fun t o => write t (f (read t) o)) (liftInstruction q)
  | .load f q => .load (fun t => write t (f (read t))) (liftInstruction q)
  | .branch f p q => .branch (fun t => f (read t)) (liftInstruction p) (liftInstruction q)
  | .goto f => .goto (fun t => label (f (read t)))
  | .halt => finish
end Subroutine
def tr1:Stmt M1.Γ M1.Λ M1.σ → Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  liftInstruction (Γ := CΓ M1 M2) (fun k => some (inl k)) (Prod.fst) (fun t x => (x,t.2)) (inl) (.goto (fun _ => inr (inr false)))
def tr2:Stmt M2.Γ M2.Λ M2.σ → Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  liftInstruction (Γ := CΓ M1 M2) (fun k => some (inr k)) (fun t => t.2.1) (fun t x => (t.1,x,t.2.2)) (fun l => inr (inl l)) (.halt)
variable (M1 M2)
def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : M2.Γ M2.k₀) :
    Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  .pop (some (inl M1.k₁)) (fun s o => (s.1,s.2.1,o.map φ))
    (.branch (fun s => s.2.2.isSome)
      (.push none (fun s => s.2.2.getD d) (.goto fun _ => inr (inr false)))
      (.goto fun _ => inr (inr true)))
def tB (d : M2.Γ M2.k₀) : Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  .pop none (fun s o => (s.1,s.2.1,o))
    (.branch (fun s => s.2.2.isSome)
      (.push (some (inr M2.k₀)) (fun s => s.2.2.getD d) (.goto fun _ => inr (inr true)))
      (.goto fun _ => inr (inl M2.main)))
section
variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:M2.Γ M2.k₀)
def prog :
    CΛ M1 M2 → Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | inl l=>tr1 (M1.m l)
  | inr (inl l)=>tr2 (M2.m l)
  | inr (inr false)=>tA M1 M2 φ d
  | inr (inr true)=>tB M1 M2 d
def comp:FinTM2 :=
  haveI:=M1.kFin
  haveI:=M2.kFin
  haveI:=M1.ΛFin
  haveI:=M2.ΛFin
  haveI:=M1.σFin
  haveI:=M2.σFin
  haveI:=M2.Γk₀Fin
  { K:=CK M1 M2
    k₀:=some (inl M1.k₀)
    k₁:=some (inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main:=inl M1.main
    σ := Cσ M1 M2
    initialState:=(M1.initialState,M2.initialState,none)
    Γk₀Fin:=M1.Γk₀Fin
    m:=prog M1 M2 φ d }
end
variable {M1 M2}
def d49 (S:∀ k,List (M1.Γ k)):∀ k,List (CΓ M1 M2 k)
  | none=>[]
  | some (inl k)=>S k
  | some (inr _)=>[]
def d48 (S:∀ k,List (M2.Γ k)):∀ k,List (CΓ M1 M2 k)
  | none=>[]
  | some (inl _)=>[]
  | some (inr k)=>S k
theorem d13 (S:∀ k,List (M1.Γ k)) (k:M1.K) (x:List (M1.Γ k)) :
    (d49 (update S k x):∀ k,List (CΓ M1 M2 k)) =
      update (d49 S) (some (inl k)) x:=by
  funext j
  rcases j with _ | j | j
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : j = k <;> subst_vars <;> simp [d49, *]
  · rw [update_of_ne (by simp)]; rfl
theorem d12 (S:∀ k,List (M2.Γ k)) (k:M2.K) (x:List (M2.Γ k)) :
    (d48 (update S k x):∀ k,List (CΓ M1 M2 k)) =
      update (d48 S) (some (inr k)) x:=by
  funext j
  rcases j with _ | j | j
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : j = k <;> subst_vars <;> simp [d48, *]
theorem d56 :
    (d49 (fun _=>[]):∀ k,List (CΓ M1 M2 k))=fun _=>[]:=by
  funext j;rcases j with _ | j | j <;> rfl
theorem d55 :
    (d48 (fun _=>[]):∀ k,List (CΓ M1 M2 k))=fun _=>[]:=by
  funext j;rcases j with _ | j | j <;> rfl
def emb1 (w:M2.σ × Option (M2.Γ M2.k₀)) (c:TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (inr (inr false)) inl),(c.var,w),d49 c.stk⟩
def emb2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (c:TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l=>inr (inl l)),(u,c.var,b),d48 c.stk⟩
theorem sim1 (w:M2.σ × Option (M2.Γ M2.k₀)) (q:Stmt M1.Γ M1.Λ M1.σ) (v:M1.σ)
    (S:∀ k,List (M1.Γ k)) :
    stepAux (tr1 q) ((v,w):Cσ M1 M2) (d49 S)=emb1 w (stepAux q v S):=by
  induction q generalizing v S <;> try rfl
  all_goals simp only [tr1,liftInstruction,stepAux,← d13]
  all_goals try apply_assumption
  case branch f _ _ _ _ => cases f v <;> apply_assumption
theorem sim2 (u:M1.σ) (b:Option (M2.Γ M2.k₀)) (q:Stmt M2.Γ M2.Λ M2.σ) (v:M2.σ)
    (S:∀ k,List (M2.Γ k)) :
    stepAux (tr2 q) ((u,v,b):Cσ M1 M2) (d48 S)=emb2 u b (stepAux q v S):=by
  induction q generalizing v S <;> try rfl
  all_goals simp only [tr2,liftInstruction,stepAux,← d12]
  all_goals try apply_assumption
  case branch f _ _ _ _ => cases f v <;> apply_assumption
variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d:M2.Γ M2.k₀)
def st (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)):∀ k,List (CΓ M1 M2 k) :=
  update (update (update (fun _=>[])
    (some (inl M1.k₁)) l) none t) (some (inr M2.k₀)) u
section
variable (l:List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀))
theorem st_fst :
    (st l t u:∀ k,List (CΓ M1 M2 k)) (some (inl M1.k₁))=l:=by
  unfold st
  simp
theorem st_snd :
    (st l t u:∀ k,List (CΓ M1 M2 k)) none=t:=by
  unfold st
  rfl
theorem st_thd :
    (st l t u:∀ k,List (CΓ M1 M2 k)) (some (inr M2.k₀))=u:=by
  unfold st
  rw [update_self]
end
theorem d66 (l l':List (M1.Γ M1.k₁)) (t u:List (M2.Γ M2.k₀)) :
    update (st l t u:∀ k,List (CΓ M1 M2 k)) (some (inl M1.k₁)) l'=st l' t u :=
  d51 _ (by simp) (by simp) _ _ _ _
section
variable (l:List (M1.Γ M1.k₁))
theorem d41 (t t' u:List (M2.Γ M2.k₀)) :
    update (st l t u:∀ k,List (CΓ M1 M2 k)) none t'=st l t' u :=
  d50 _ (by simp) _ _ _ _
theorem d90 (t u u':List (M2.Γ M2.k₀)) :
    update (st l t u:∀ k,List (CΓ M1 M2 k)) (some (inr M2.k₀)) u'=st l t u' :=
  update_idem _ _ _
theorem d79 :
    (st l [] []:∀ k,List (CΓ M1 M2 k)) =
      update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (inl M1.k₁)) l:=by
  unfold st
  rw [update_eq_self_iff.mpr,update_eq_self_iff.mpr]
  · rfl
  · rfl
end
theorem st_end (u:List (M2.Γ M2.k₀)) :
    (st [] [] u:∀ k,List (CΓ M1 M2 k)) =
      update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (inr M2.k₀)) u:=by
  unfold st
  congr 1
  rw [update_eq_self_iff.mpr,update_eq_self_iff.mpr]
  · rfl
  · rfl
end
section
variable {M1 M2:FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)
abbrev CCfg (M1 M2:FinTM2):Type:=TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
section
variable (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ)
theorem loopA (u : List (M2.Γ M2.k₀)) : Drains φ
    (flip bind (TM2.step (prog M1 M2 φ dd)))
    (fun l t b => some (⟨some (inr (inr false)),(v1,v2,b),st l t u⟩ : CCfg M1 M2))
    (fun t => some ⟨some (inr (inr true)),(v1,v2,none),st [] t u⟩) := by
  apply drainStack <;> intros <;> simp [flip,bind,TM2.step,prog,tA,stepAux,st_fst,d66,st_snd,d41]
theorem loopB : Drains id (flip bind (TM2.step (prog M1 M2 φ dd)))
    (fun t u b => some (⟨some (inr (inr true)),(v1,v2,b),st [] t u⟩ : CCfg M1 M2))
    (fun u => some ⟨some (inr (inl M2.main)),(v1,v2,none),st [] [] u⟩) := by
  apply drainStack <;> intros <;> simp [flip,bind,TM2.step,prog,tB,stepAux,st_snd,d41,st_thd,d90]
end
theorem d120 (d:M2.Γ M2.k₀)
    (v1:M1.σ) (v2:M2.σ) (o:List (M1.Γ M1.k₁)) :
    ∃ n,n ≤ 2 * o.length+2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (inr (inr false)),(v1,v2,none),
            update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (inr (inl M2.main)),(v1,v2,none),
          update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (inr M2.k₀))
            (o.map φ)⟩:=by
  refine ⟨((o.map φ).reverse++[]).length+1+(o.length+1),by simp;omega,?_⟩
  rw [iterate_add_apply,← d79,loopA,List.map_reverse,loopB,← st_end]
  simp
theorem d114 (d:M2.Γ M2.k₀) (i:List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState,none) (initList M1 i)=initList (comp M1 M2 φ d) i:=by
  rw [d4]
  refine Eq.trans ?_ (d4 (comp M1 M2 φ d) i).symm
  show (⟨_,_,d49 _⟩:CCfg M1 M2)=_
  rw [d13,d56]
  rfl
theorem d115 (w:M2.σ × Option (M2.Γ M2.k₀)) (o:List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (inr (inr false)),(M1.initialState,w),
        update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (inl M1.k₁)) o⟩ :
        CCfg M1 M2):=by
  rw [d5]
  show (⟨_,_,d49 _⟩:CCfg M1 M2)=_
  rw [d13,d56]
  rfl
theorem d112 (u:M1.σ) (i:List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (inr (inl M2.main)),(u,M2.initialState,none),
        update (fun _=>[]:∀ k,List (CΓ M1 M2 k)) (some (inr M2.k₀)) i⟩ :
        CCfg M1 M2):=by
  rw [d4]
  show (⟨_,_,d48 _⟩:CCfg M1 M2)=_
  rw [d12,d55]
  rfl
theorem d113 (d:M2.Γ M2.k₀) (o:List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o)=haltList (comp M1 M2 φ d) o:=by
  rw [d5]
  refine Eq.trans ?_ (d5 (comp M1 M2 φ d) o).symm
  show (⟨_,_,d48 _⟩:CCfg M1 M2)=_
  rw [d12,d55]
  rfl
theorem d136 (d:M2.Γ M2.k₀)
    (i:List (M1.Γ M1.k₀)) (o1:List (M1.Γ M1.k₁)) (o2:List (M2.Γ M2.k₁)) (s1 s2:ℕ)
    (h1:(flip bind (TM2.step M1.m))^[s1] (some (initList M1 i))=some (haltList M1 o1))
    (h2:(flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n,n ≤ s1+(2 * o1.length+2)+s2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2):=by
  have p1:=runEmbedded M1 (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState,none)) (fun l v S => congrArg some (sim1 _ (M1.m l) v S)) s1 _ _ h1
  rw [d114 φ d,d115] at p1
  obtain ⟨nt,hnt,pt⟩:=d120 φ d M1.initialState M2.initialState o1
  have p2:=runEmbedded M2 (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (fun l v S => congrArg some (sim2 _ _ (M2.m l) v S)) s2 _ _ h2
  rw [d112,d113 φ d] at p2
  refine ⟨s2+(nt+s1),by omega,?_⟩
  rw [iterate_add_apply,iterate_add_apply,p1,pt,p2]
  rfl
noncomputable def boundedOutput {tm : FinTM2} {x : List (tm.Γ tm.k₀)}
    {y : List (tm.Γ tm.k₁)} {limit : ℕ} (run : ∃ n, n ≤ limit ∧
      (flip bind (TM2.step tm.m))^[n] (some (initList tm x)) = some (haltList tm y)) :
    TM2OutputsInTime tm x (some y) limit :=
  ⟨⟨run.choose,run.choose_spec.2⟩,run.choose_spec.1⟩
theorem identityMap {γ : Type} (l : List γ) : l.map (Equiv.refl γ).invFun = l := by simp
noncomputable def boundedIdentityOutput {tm : FinTM2} {x : List (tm.Γ tm.k₀)}
    {y : List (tm.Γ tm.k₁)} {limit : ℕ} (run : ∃ n, n ≤ limit ∧
      (flip bind (TM2.step tm.m))^[n] (some (initList tm x)) = some (haltList tm y)) :
    TM2OutputsInTime tm (x.map (Equiv.refl _).invFun) (some (y.map (Equiv.refl _).invFun)) limit := by
  rw [identityMap,identityMap]
  exact boundedOutput run
end
section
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
abbrev BankAlphabet (out : Type) : M.K ⊕ FX → Type
  | inl k => M.Γ k
  | inr FX.I => Bool ⊕ Bool
  | inr FX.W | inr FX.T => Bool
  | inr FX.O => out
abbrev FstΓ := BankAlphabet M (Bool ⊕ Bool)
abbrev FstΛ : Type:=M.Λ ⊕ FL
abbrev Fstσ : Type:=M.σ × Option (Bool ⊕ Bool)
def bit:Option (Bool ⊕ Bool) → Bool
  | none=>false
  | some (inl b)=>b
  | some (inr b)=>b
def isFst:Option (Bool ⊕ Bool) → Bool
  | some (inl _)=>true
  | _=>false
variable {M}
abbrev BankStmt (M : FinTM2) (α L : Type) :=
  Stmt (BankAlphabet M α) (M.Λ ⊕ L) (M.σ × Option (Bool ⊕ Bool))
abbrev BankCfg (M : FinTM2) (α L : Type) :=
  TM2.Cfg (BankAlphabet M α) (M.Λ ⊕ L) (M.σ × Option (Bool ⊕ Bool))
section
variable {α L : Type}
def scanTags (here next : L) : BankStmt M α L :=
  .pop (inr FX.I) (fun s o => (s.1,o))
    (.branch (fun s => s.2.isSome)
      (.branch (fun s => isFst s.2)
        (.push (inr FX.T) (fun s => bit s.2) (.goto fun _ => inr here))
        (.push (inr FX.W) (fun s => bit s.2) (.goto fun _ => inr here)))
      (.goto fun _ => inr next))
def bankMove (src dst : M.K ⊕ FX) (readBit : BankAlphabet M α src → Bool)
    (writeBit : Bool → BankAlphabet M α dst) (here : L) (done : BankStmt M α L) : BankStmt M α L :=
  .pop src (fun s o => (s.1,o.map fun a => inl (readBit a)))
    (.branch (fun s => s.2.isSome)
      (.push dst (fun s => writeBit (bit s.2)) (.goto fun _ => inr here)) done)
def bankInstr (finish : L) : Stmt M.Γ M.Λ M.σ → BankStmt M α L :=
  liftInstruction (Γ := BankAlphabet M α) inl Prod.fst (fun t x => (x,t.2)) inl (.goto fun _ => inr finish)
def bankMachine [Fintype L] (start : L) (code : M.Λ ⊕ L → BankStmt M α L) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX, k₀ := inr FX.I, k₁ := inr FX.O, Γ := BankAlphabet M α,
    Λ := M.Λ ⊕ L, main := inr start, σ := M.σ × Option (Bool ⊕ Bool),
    initialState := (M.initialState,none), Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool)), m := code }
end
variable (M)
section
variable (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
def d0 :
    FstΛ M → Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | inl l => bankInstr FL.l3 (M.m l)
  | inr FL.l1 => scanTags FL.l1 FL.l2
  | inr FL.l2 => bankMove (inr FX.T) (inl M.k₀) id e₀ FL.l2 (.goto fun _ => inl M.main)
  | inr FL.l3 => bankMove (inr FX.W) (inr FX.O) id inr FL.l3 (.goto fun _ => inr FL.l4)
  | inr FL.l4 => bankMove (inl M.k₁) (inr FX.T) e₁ id FL.l4 (.goto fun _ => inr FL.l5)
  | inr FL.l5 => bankMove (inr FX.T) (inr FX.O) id inl FL.l5 .halt
def firstM : FinTM2 := bankMachine FL.l1 (d0 M e₀ e₁)
end
variable {M}
def bankStacks {α : Type} (S : ∀ k, List (M.Γ k)) (i : TaggedBits) (w t : Bits)
    (o : List α) : ∀ k, List (BankAlphabet M α k)
  | inl k => S k
  | inr FX.I => i
  | inr FX.W => w
  | inr FX.T => t
  | inr FX.O => o
section bankStacks
variable {α : Type} (S:∀ k,List (M.Γ k)) (i:TaggedBits) (w t:Bits) (o:List α)
theorem d23 (k:M.K) (x:List (M.Γ k)) :
    update (bankStacks S i w t o) (inl k) x=bankStacks (update S k x) i w t o:=by
  funext j
  rcases j with j | j
  · by_cases h : j = k <;> subst_vars <;> simp [bankStacks, *]
  · rw [update_of_ne (by simp)]; cases j <;> rfl
theorem d33 (i':TaggedBits) :
    update (bankStacks S i w t o) (inr FX.I) i'=bankStacks S i' w t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _) <;> simp [bankStacks]
theorem d45 (w':Bits) :
    update (bankStacks S i w t o) (inr FX.W) w'=bankStacks S i w' t o:=by
  funext j
  rcases j with j | (_ | _ | _ | _) <;> simp [bankStacks]
theorem d18 (t':Bits) :
    update (bankStacks S i w t o) (inr FX.T) t'=bankStacks S i w t' o:=by
  funext j
  rcases j with j | (_ | _ | _ | _) <;> simp [bankStacks]
theorem d46 (o':List α) :
    update (bankStacks S i w t o) (inr FX.O) o'=bankStacks S i w t o':=by
  funext j
  rcases j with j | (_ | _ | _ | _) <;> simp [bankStacks]
end bankStacks
abbrev FCfg1 (M:FinTM2):Type:=TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)
variable {α L : Type} (finish : L) (b : Option (Bool ⊕ Bool)) (i : TaggedBits) (w t : Bits) (o : List α)
def bankEmbed (c : TM2.Cfg M.Γ M.Λ M.σ) : BankCfg M α L :=
  ⟨some (c.l.elim (inr finish) inl),(c.var,b),bankStacks c.stk i w t o⟩
theorem bankStep (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    stepAux (bankInstr finish q) (v,b) (bankStacks S i w t o) = bankEmbed finish b i w t o (stepAux q v S) := by
  induction q generalizing v S <;> try rfl
  all_goals simp only [bankInstr,liftInstruction,stepAux,d23]
  all_goals try apply_assumption
  case branch f _ _ _ _ => cases f v <;> apply_assumption
theorem bankInit (l : List (M.Γ M.k₀)) :
    bankEmbed finish b i w t o (initList M l) =
      ⟨some (inl M.main),(M.initialState,b),bankStacks (update (fun _ => []) M.k₀ l) i w t o⟩ := by
  rw [d4]; rfl
theorem bankHalt (l : List (M.Γ M.k₁)) :
    bankEmbed finish b i w t o (haltList M l) =
      ⟨some (inr finish),(M.initialState,b),bankStacks (update (fun _ => []) M.k₁ l) i w t o⟩ := by
  rw [d5]; rfl
end
section
theorem d6 {σ : Type} (f : σ → Option σ) {a b:ℕ} {x y z : σ}
    (h₁:(flip bind f)^[a] (some x)=some y) (h₂:(flip bind f)^[b] (some y)=some z) :
    (flip bind f)^[b+a] (some x)=some z:=by
  rw [iterate_add_apply,h₁,h₂]
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
section bankStacks
variable {α : Type} (S:∀ k,List (M.Γ k)) (i:TaggedBits) (w t:Bits) (o:List α)
@[simp] theorem bankStacks_M (k:M.K):bankStacks S i w t o (inl k)=S k:=rfl
@[simp] theorem bankStacks_I:bankStacks S i w t o (inr FX.I)=i:=rfl
@[simp] theorem bankStacks_W:bankStacks S i w t o (inr FX.W)=w:=rfl
@[simp] theorem bankStacks_T:bankStacks S i w t o (inr FX.T)=t:=rfl
@[simp] theorem bankStacks_O:bankStacks S i w t o (inr FX.O)=o:=rfl
end bankStacks
variable (v:M.σ) (S:∀ k,List (M.Γ k)) (w:Bits) (o:TaggedBits)
section
variable {α L : Type} (code : M.Λ ⊕ L → BankStmt M α L) (here : L)
variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (o : List α)
theorem scanTagsRun (next : L) (step : code (inr here) = scanTags here next) :∀ (i:TaggedBits) (w t:Bits) (b:Option (Bool ⊕ Bool)),
    (flip bind (TM2.step code))^[i.length+1]
        (some (⟨some (inr here),(v,b),bankStacks S i w t o⟩:BankCfg M α L)) =
      some ⟨some (inr next),(v,none),
        bankStacks S [] ((i.filterMap getRight?).reverse++w)
          ((i.filterMap getLeft?).reverse++t) o⟩:=by
  intro i
  induction i with
  | nil=>intro w t b;simp [flip, bind, TM2.step,step,scanTags,stepAux,d33]
  | cons x i ih =>
    intro w t b
    rw [length_cons,iterate_succ_apply]
    cases x
    all_goals conv_lhs => arg -1; simp [flip,bind,TM2.step,step,scanTags,stepAux,d33,d18,isFst,bit,d45]
    all_goals rw [ih]; simp [filterMap_cons]
theorem loadBankRun (next : M.Λ ⊕ L)
    (step : code (inr here) = bankMove (inr FX.T) (inl M.k₀) id e₀ here (.goto fun _ => next))
    (i : TaggedBits) (cn : Bits) :
    ∀ (t:Bits) (S:∀ k,List (M.Γ k)) (b:Option (Bool ⊕ Bool)),
    ((flip bind (TM2.step code)))^[t.length+1]
        (some (⟨some (inr here),(v,b),bankStacks S i cn t o⟩:BankCfg M α L)) =
      some ⟨some (next),(v,none),
        bankStacks (update S M.k₀ (t.reverse.map e₀++S M.k₀)) i cn [] o⟩:=by
  intro t
  induction t with
  | nil =>
    intro S b
    have:update S M.k₀ (([]:Bits).reverse.map e₀++S M.k₀)=S:=by simp
    rw [this]
    simp [flip, bind, TM2.step,step,bankMove,stepAux,d18]
  | cons a t ih =>
    intro S b
    rw [length_cons,iterate_succ_apply]
    conv_lhs =>
      arg -1
      simp [flip, bind, TM2.step,step,bankMove,stepAux,d18,d23,bit]
    rw [ih];simp
end
theorem loop3: Drains inr (flip bind (TM2.step (d0 M e₀ e₁)))
    (fun w o b => some (⟨some (inr FL.l3),(v,b),bankStacks S [] w [] o⟩:FCfg1 M))
    (fun o => some ⟨some (inr FL.l4),(v,none),bankStacks S [] [] [] o⟩) := by
  apply drainStack
  · intros; simp [flip, bind, TM2.step,d0,bankMove,stepAux,d45]
  · intros; simp [flip, bind, TM2.step,d0,bankMove,stepAux,d45,d46,bit] <;> exact ⟨_,rfl⟩
theorem loop4: Drains e₁ (flip bind (TM2.step (d0 M e₀ e₁)))
    (fun m t b => some (⟨some (inr FL.l4),(v,b),bankStacks (update S M.k₁ m) [] [] t o⟩ : FCfg1 M))
    (fun t => some ⟨some (inr FL.l5),(v,none), bankStacks (update S M.k₁ []) [] [] t o⟩) := by
  apply drainStack
  · intros; simp [flip, bind, TM2.step,d0,bankMove,stepAux,d23]
  · intros; simp [flip, bind, TM2.step,d0,bankMove,stepAux,d18,d23,bit] <;> exact ⟨_,rfl⟩
theorem loop5: Drains inl (flip bind (TM2.step (d0 M e₀ e₁)))
    (fun t o b => some (⟨some (inr FL.l5),(v,b),bankStacks S [] [] t o⟩:FCfg1 M))
    (fun o => some ⟨none,(v,none),bankStacks S [] [] [] o⟩) := by
  apply drainStack
  · intros; simp [flip, bind, TM2.step,d0,bankMove,stepAux,d18]
  · intros; simp [flip, bind, TM2.step,d0,bankMove,stepAux,d18,d46,bit] <;> exact ⟨_,rfl⟩
end
section
open PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (e₁:M.Γ M.k₁ → Bool)
theorem d97 {α : Type} :(bankStacks (fun _=>[]) [] [] [] []:∀ k,List (BankAlphabet M α k))=fun _=>[]:=by
  funext j;rcases j with j | (_ | _ | _ | _) <;> rfl
theorem d96 {α : Type} (i:TaggedBits) :
    (bankStacks (fun _=>[]) i [] [] []:∀ k,List (BankAlphabet M α k)) =
      update (fun _=>[]:∀ k,List (BankAlphabet M α k)) (inr FX.I) i :=
  (d33 (fun _=>[]) [] [] [] [] i).symm.trans (by rw [d97])
theorem d95 {α : Type} (o:List α) :
    (bankStacks (fun _=>[]) [] [] [] o:∀ k,List (BankAlphabet M α k)) =
      update (fun _=>[]:∀ k,List (BankAlphabet M α k)) (inr FX.O) o :=
  (d46 (fun _=>[]) [] [] [] [] o).symm.trans (by rw [d97])
theorem d16 {γ δ : Type} (l:List γ) :
    l.filterMap (fun _=>(none:Option δ))=[]:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp
theorem d26 (x w:Bits) :
    (encodePair (x,w)).filterMap getLeft? = x:=by
  have h1:(getLeft? ∘ (inl:Bool → Bool ⊕ Bool):Bool → Option Bool)=some:=rfl
  have h2:(getLeft? ∘ (inr:Bool → Bool ⊕ Bool):Bool → Option Bool)=fun _=>none:=rfl
  simp [encodePair,filterMap_append,List.filterMap_map,h1,h2,
    List.filterMap_some]
theorem d24 (x w:Bits) :
    (encodePair (x,w)).filterMap getRight? = w:=by
  have h1:(getRight? ∘ (inl:Bool → Bool ⊕ Bool):Bool → Option Bool)=fun _=>none:=rfl
  have h2:(getRight? ∘ (inr:Bool → Bool ⊕ Bool):Bool → Option Bool)=some:=rfl
  simp [encodePair,filterMap_append,List.filterMap_map,h1,h2,
    List.filterMap_some]
theorem d9 (x w:Bits) :
    (encodePair (x,w)).length=x.length+w.length:=by
  simp [encodePair]
theorem d107 (x w0:Bits) (input : TaggedBits)
    (left : input.filterMap getLeft? = x) (right : input.filterMap getRight? = w0)
    (size : input.length = x.length+w0.length) (m:List (M.Γ M.k₁)) (s:ℕ)
    (h:(flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀)))=some (haltList M m)) :
    ∃ n,n ≤ s+2 * x.length+2 * w0.length+2 * m.length+5 ∧
      (flip bind (TM2.step (d0 M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) input)) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁,w0))):=by
  have q1 := scanTagsRun (d0 M e₀ e₁) FL.l1 M.initialState (fun _=>[]) [] FL.l2 rfl input [] [] none
  rw [left,right,append_nil,append_nil,d96] at q1
  have q2 := loadBankRun e₀ (d0 M e₀ e₁) FL.l2 M.initialState [] (inl M.main) rfl [] w0.reverse x.reverse (fun _=>[]) none
  simp only [reverse_reverse,append_nil] at q2
  have q3:=runEmbedded M (TM2.step (d0 M e₀ e₁))
    (bankEmbed FL.l3 none [] w0.reverse [] []) (fun l v S => congrArg some (bankStep FL.l3 none [] w0.reverse [] [] (M.m l) v S)) s _ _ h
  rw [bankInit,bankHalt] at q3
  have q4 := loop3 e₀ e₁ M.initialState (update (fun _=>[]) M.k₁ m) w0.reverse [] none
  simp only [reverse_reverse,append_nil] at q4
  have q5 := loop4 e₀ e₁ M.initialState (fun _=>[]) (w0.map inr) m [] none
  simp only [Function.update_eq_self,append_nil] at q5
  have q6 := loop5 e₀ e₁ M.initialState (fun _=>[]) (m.reverse.map e₁) (w0.map inr) none
  dsimp only at q6
  rw [d95] at q6
  have run := d6 _ (d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3) q4) q5) q6
  refine ⟨_,?_,withEndpoints (d4 (firstM M e₀ e₁) input) run ?_⟩
  swap
  · refine (d5 (firstM M e₀ e₁) (encodePair (m.map e₁,w0))).trans ?_
    simp [encodePair]
    rfl
  simp only [size,length_reverse,length_map]
  omega
theorem taggedFirst {α : Type} (enc : α → TaggedBits)
    (parts : α → Bits × Bits)
    (left : ∀ a, (enc a).filterMap getLeft? = (parts a).1)
    (right : ∀ a, (enc a).filterMap getRight? = (parts a).2)
    (size : ∀ a, (enc a).length = (parts a).1.length + (parts a).2.length) (f:Bits → Bits)
    (c:Lib.FiniteProgram (fun x:Bits=>x) (fun x:Bits=>x) f) :
    Nonempty (Lib.FiniteProgram enc encodePair
      (fun a=>(f (parts a).1,(parts a).2))):=by
  let e₀:Bool → c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun
  let e₁:c.tm.Γ c.tm.k₁ → Bool:=c.outputAlphabet
  let T:Polynomial ℕ :=
    c.time+Polynomial.C 2 * c.sizeBound +
      Polynomial.C 2 * Polynomial.X+Polynomial.C 5
  refine ⟨{
    tm:=firstM c.tm e₀ e₁
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=T
    sizeBound := c.sizeBound+Polynomial.X
    size_le := by
      intro a
      rw [d9,Polynomial.eval_add,Polynomial.eval_X,size]
      have width := (c.size_le (parts a).1).trans
        (d37 c.sizeBound (Nat.le_add_right _ (parts a).2.length))
      omega
    alphabet := by
      rintro (k|k)
      · exact c.alphabet k
      · cases k
        · exact inferInstanceAs (Finite (Bool ⊕ Bool))
        · exact inferInstanceAs (Finite Bool)
        · exact inferInstanceAs (Finite Bool)
        · exact inferInstanceAs (Finite (Bool ⊕ Bool))
    outputsFun := ?_ }⟩
  intro a
  apply boundedIdentityOutput
  obtain ⟨x,w,hp⟩ : ∃ x w, parts a = (x,w) := ⟨_,_,rfl⟩
  have hl := left a
  have hr := right a
  have hz := size a
  rw [hp] at hl hr hz ⊢
  let r := c.outputsFun x
  let s := r.steps
  have b1 := r.steps_le_m
  have h : (flip bind c.tm.step)^[s] (some (initList c.tm (x.map e₀))) =
      some (haltList c.tm ((f x).map c.outputAlphabet.invFun)) := r.evals_in_steps
  obtain ⟨n,hn,hrun⟩:=d107 e₀ e₁ x w (enc a) hl hr hz _ s h
  have hm:(List.map c.outputAlphabet.invFun (f x)).map e₁=f x:=
    Function.LeftInverse.list_map c.outputAlphabet.right_inv (f x)
  rw [hm] at hrun
  refine ⟨n,hn.trans ?_,hrun⟩
  have small := Nat.le_add_right x.length w.length
  have time := b1.trans (d37 c.time small)
  have width := (c.size_le x).trans (d37 c.sizeBound small)
  simp [T,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,hz]
  omega
end
end Lib.Machines
namespace Lib.Machines.Iter
open Turing
section
inductive IL
  | l1 | l2 | l3 | l4 | l5 | l6
  deriving DecidableEq
instance:Fintype IL :=
  Fintype.ofList [IL.l1,IL.l2,IL.l3,IL.l4,IL.l5,IL.l6] (fun x=>by cases x <;> simp)
variable (M:FinTM2)
abbrev ItΓ := BankAlphabet M Bool
abbrev ItΛ : Type:=M.Λ ⊕ IL
abbrev Itσ : Type:=M.σ × Option (Bool ⊕ Bool)
variable {M}
variable (M)
section
variable (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
def d1 :
    ItΛ M → Stmt (ItΓ M) (ItΛ M) (Itσ M)
  | inl l => bankInstr IL.l4 (M.m l)
  | inr IL.l1 => scanTags IL.l1 IL.l2
  | inr IL.l2 => bankMove (inr FX.T) (inl M.k₀) id e₀ IL.l2 (.goto fun _ => inr IL.l3)
  | inr IL.l3 =>
    .pop (inr FX.W) (fun s o=>(s.1,o.map inl))
      (.branch (fun s=>s.2.isSome)
        (.goto fun _=>inl M.main)
        (.goto fun _=>inr IL.l5))
  | inr IL.l4 => bankMove (inl M.k₁) (inr FX.T) e₁ id IL.l4 (.goto fun _ => inr IL.l2)
  | inr IL.l5 => bankMove (inl M.k₀) (inr FX.T) d₀ id IL.l5 (.goto fun _ => inr IL.l6)
  | inr IL.l6 => bankMove (inr FX.T) (inr FX.O) id id IL.l6 .halt
def iterM : FinTM2 := bankMachine IL.l1 (d1 M e₀ d₀ e₁)
end
variable {M}
abbrev ICfg (M:FinTM2):Type:=TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)
end
section
open PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
variable (v:M.σ) (S:∀ k,List (M.Γ k))
theorem d157 (b:Option (Bool ⊕ Bool)) (a:Bool) (i:TaggedBits)
    (cn t o:Bits) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (inr IL.l3),(v,b),bankStacks S i (a :: cn) t o⟩:ICfg M) =
      some ⟨some (inl M.main),(v,some (inl a)),bankStacks S i cn t o⟩:=by
  simp [TM2.step,d1,stepAux,d45]
theorem i3_nil (b:Option (Bool ⊕ Bool)) (i:TaggedBits) (t o:Bits) :
    TM2.step (d1 M e₀ d₀ e₁)
        (⟨some (inr IL.l3),(v,b),bankStacks S i [] t o⟩:ICfg M) =
      some ⟨some (inr IL.l5),(v,none),bankStacks S i [] t o⟩:=by
  simp [TM2.step,d1,stepAux,d45]
theorem iloop4 (i:TaggedBits) (cn o:Bits) : Drains e₁ ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))
    (fun m t b => some (⟨some (inr IL.l4),(v,b),bankStacks (update S M.k₁ m) i cn t o⟩ : ICfg M))
    (fun t => some ⟨some (inr IL.l2),(v,none), bankStacks (update S M.k₁ []) i cn t o⟩) := by
  apply drainStack
  · intros; simp [flip, bind, TM2.step,d1,bankMove,stepAux,d23]
  · intros; simp [flip, bind, TM2.step,d1,bankMove,stepAux,d18,d23,bit] <;> exact ⟨_,rfl⟩
theorem iloop5 (i:TaggedBits) (cn o:Bits) : Drains d₀ ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))
    (fun m t b => some (⟨some (inr IL.l5),(v,b),bankStacks (update S M.k₀ m) i cn t o⟩ : ICfg M))
    (fun t => some ⟨some (inr IL.l6),(v,none), bankStacks (update S M.k₀ []) i cn t o⟩) := by
  apply drainStack
  · intros; simp [flip, bind, TM2.step,d1,bankMove,stepAux,d23]
  · intros; simp [flip, bind, TM2.step,d1,bankMove,stepAux,d18,d23,bit] <;> exact ⟨_,rfl⟩
theorem iloop6 (i : TaggedBits) (cn : Bits) : Drains id (flip bind (TM2.step (d1 M e₀ d₀ e₁)))
    (fun t o b => some (⟨some (inr IL.l6),(v,b),bankStacks S i cn t o⟩ : ICfg M))
    (fun o => some ⟨none,(v,none),bankStacks S i cn [] o⟩) := by
  apply drainStack
  · intros; simp [flip,bind,TM2.step,d1,bankMove,stepAux,d18]
  · intros; simp [flip,bind,TM2.step,d1,bankMove,stepAux,d18,d46,bit] <;> exact ⟨_,rfl⟩
theorem d28 (k:M.K) :
    update (fun _=>[]:∀ k,List (M.Γ k)) k []=fun _=>[] :=
  Function.update_eq_self k (fun _=>[]:∀ k,List (M.Γ k))
end
section
open PEqualNP.Library
variable {M:FinTM2} (e₀:Bool → M.Γ M.k₀) (d₀:M.Γ M.k₀ → Bool) (e₁:M.Γ M.k₁ → Bool)
section
variable (g:Bits → Bits) (p:Polynomial ℕ) (hd:∀ a,d₀ (e₀ a)=a) (hrun:∀ z:Bits,∃ (s:ℕ) (m:List (M.Γ M.k₁)),s ≤ p.eval z.length ∧ (flip bind (TM2.step M.m))^[s] (some (initList M (z.map e₀)))=some (haltList M m) ∧ m.map e₁=g z)
include hd hrun
theorem d71 :
    ∀ (cn z:Bits) (L:ℕ) (b:Option (Bool ⊕ Bool)),
      (∀ j ≤ cn.length,(g^[j] z).length ≤ L) →
      ∃ n,n ≤ cn.length * (p.eval L+2 * L+3)+2 * L+3 ∧
        ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n]
            (some (⟨some (inr IL.l3),(M.initialState,b),
              bankStacks (update (fun _=>[]) M.k₀ (z.map e₀)) [] cn [] []⟩:ICfg M)) =
          some ⟨none,(M.initialState,none),
            bankStacks (fun _=>[]) [] [] [] (g^[cn.length] z)⟩:=by
  intro cn
  induction cn with
  | nil =>
    intro z L b hL
    have hz:((z.map e₀).reverse.map d₀).reverse=z:=by
      rw [List.map_reverse,reverse_reverse]
      exact Function.LeftInverse.list_map hd z
    have q1 := oneStep (i3_nil e₀ d₀ e₁ M.initialState (update (fun _=>[]) M.k₀ (z.map e₀)) b [] [] [])
    have q2:=iloop5 e₀ d₀ e₁ M.initialState (fun _=>[]) [] [] [] (z.map e₀) [] none
    rw [d28,append_nil] at q2
    have q3:=iloop6 e₀ d₀ e₁ M.initialState (fun _=>[]) [] []
      ((z.map e₀).reverse.map d₀) [] none
    simp only [List.map_id] at q3
    rw [append_nil,hz] at q3
    refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3⟩
    have hz0:z.length ≤ L:=hL 0 (Nat.zero_le _)
    simp only [length_reverse,length_map,List.length_nil] at hz0 ⊢
    omega
  | cons a cn ih =>
    intro z L b hL
    obtain ⟨s,m,hs,hm,hmg⟩:=hrun z
    simp at hL
    have hz0:z.length ≤ L:=hL 0 (Nat.zero_le _)
    have hgz:(g z).length ≤ L:=hL 1 (by omega)
    have hml:m.length=(g z).length:=by rw [← hmg,length_map]
    have q1 := oneStep (d157 e₀ d₀ e₁ M.initialState (update (fun _=>[]) M.k₀ (z.map e₀)) b a [] cn [] [])
    have q2:=runEmbedded M (TM2.step (d1 M e₀ d₀ e₁))
      (bankEmbed IL.l4 (some (inl a)) [] cn [] []) (fun l v S => congrArg some (bankStep IL.l4 (some (inl a)) [] cn [] [] (M.m l) v S))
      s _ _ hm
    rw [bankInit,bankHalt] at q2
    have q3:=iloop4 e₀ d₀ e₁ M.initialState (fun _=>[]) [] cn [] m [] (some (inl a))
    rw [d28,append_nil,List.map_reverse,hmg] at q3
    have q4:=loadBankRun e₀ (d1 M e₀ d₀ e₁) IL.l2 M.initialState [] (inr IL.l3) rfl [] cn (g z).reverse (fun _=>[]) none
    rw [append_nil,reverse_reverse] at q4
    obtain ⟨n,hn,q5⟩:=ih (g z) L none (fun j hj=>by
      have:=hL (j+1) (by omega)
      rwa [iterate_succ_apply] at this)
    have e:g^[(a :: cn).length] z=g^[cn.length] (g z):=iterate_succ_apply g _ z
    rw [e]
    refine ⟨_,?_,d6 _ (d6 _ (d6 _ (d6 _ q1 q2) q3) q4) q5⟩
    have hp:p.eval z.length ≤ p.eval L:=d37 p (by omega)
    rw [length_reverse,length_cons,succ_mul]
    generalize cn.length * (p.eval L+2 * L+3)=A at hn ⊢
    omega
theorem d80
    (y u:Bits) (L:ℕ) (hL:∀ j ≤ u.length,(g^[j] y).length ≤ L) :
    ∃ n,n ≤ u.length * (p.eval L+2 * L+3)+2 * L+2 * y.length+u.length+5 ∧
      ((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[n] (some (initList (iterM M e₀ d₀ e₁) (encodePair (y,u)))) =
        some (haltList (iterM M e₀ d₀ e₁) (g^[u.length] y)):=by
  have q1:((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1]
      (some (initList (iterM M e₀ d₀ e₁) (encodePair (y,u)))) =
      some (⟨some (inr IL.l2),(M.initialState,none),
        bankStacks (fun _=>[]) [] u.reverse y.reverse []⟩:ICfg M):=by
    have:=scanTagsRun (d1 M e₀ d₀ e₁) IL.l1 M.initialState (fun _=>[]) [] IL.l2 rfl (encodePair (y,u)) [] [] none
    rw [d26,d24,append_nil,append_nil,d96] at this
    exact (congrArg (fun c=>((flip bind (TM2.step (d1 M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1] (some c))
      (d4 (iterM M e₀ d₀ e₁) (encodePair (y,u)))).trans this
  have q2:=loadBankRun e₀ (d1 M e₀ d₀ e₁) IL.l2 M.initialState [] (inr IL.l3) rfl [] u.reverse y.reverse (fun _=>[]) none
  rw [append_nil,reverse_reverse] at q2
  obtain ⟨n,hn,q3⟩:=d71 e₀ d₀ e₁ g p hd hrun u.reverse y L none
    (by rw [length_reverse];exact hL)
  rw [length_reverse] at hn q3
  rw [d95] at q3
  have q3' :=
    q3.trans (congrArg some (d5 (iterM M e₀ d₀ e₁) (g^[u.length] y))).symm
  refine ⟨_,?_,d6 _ (d6 _ q1 q2) q3'⟩
  rw [d9,length_reverse]
  omega
end
theorem iter_polyTime_measure (g:Bits → Bits)
    (c:Lib.FiniteProgram (fun x:Bits=>x) (fun x:Bits=>x) g)
    (m:Bits → ℕ) (a:ℕ)
    (hm:∀ y:Bits,m (g y) ≤ m y)
    (hg:∀ y:Bits,(g y).length ≤ y.length+m y)
    (ha:∀ y:Bits,m y ≤ a * y.length+a) :
    Nonempty (Lib.FiniteProgram PEqualNP.Library.encodePair
      (fun x:Bits=>x) (fun p:Bits × Bits=>g^[p.2.length] p.1)):=by
  let e₀:Bool → c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun
  let d₀:c.tm.Γ c.tm.k₀ → Bool:=c.inputAlphabet
  let e₁:c.tm.Γ c.tm.k₁ → Bool:=c.outputAlphabet
  let W:Polynomial ℕ :=
    Polynomial.X+Polynomial.X * (Polynomial.C a * Polynomial.X+Polynomial.C a)
  let T:Polynomial ℕ :=
    Polynomial.X * (c.time.comp W+Polynomial.C 2 * W+Polynomial.C 3) +
      Polynomial.C 2 * W+Polynomial.C 3 * Polynomial.X+Polynomial.C 5
  have hd:∀ a,d₀ (e₀ a)=a:=fun a=>c.inputAlphabet.right_inv a
  have hrun:∀ z:Bits,∃ (s:ℕ) (m:List (c.tm.Γ c.tm.k₁)),
      s ≤ c.time.eval z.length ∧
      (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (z.map e₀))) =
        some (haltList c.tm m)∧m.map e₁=g z:=by
    intro z
    refine ⟨(c.outputsFun z).steps,List.map c.outputAlphabet.invFun (g z),
      (c.outputsFun z).steps_le_m,(c.outputsFun z).evals_in_steps,?_⟩
    exact Function.LeftInverse.list_map c.outputAlphabet.right_inv (g z)
  have growth (y u : Bits) (j : ℕ) (hj : j ≤ u.length) :
      (g^[j] y).length ≤ W.eval (y.length+u.length) := by
    have step (k : ℕ) : m (g^[k] y) ≤ m y ∧ (g^[k] y).length ≤ y.length+k*m y := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply',Nat.succ_mul]
        have decrease := hm (g^[k] y)
        have length := hg (g^[k] y)
        omega
    refine (step j).2.trans ?_
    simp only [W,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    exact Nat.add_le_add (Nat.le_add_right y.length u.length)
      (Nat.mul_le_mul (by omega : j ≤ y.length+u.length)
        ((ha y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left a
          (Nat.le_add_right y.length u.length)) a)))
  refine ⟨{
    tm:=iterM c.tm e₀ d₀ e₁
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=T
    sizeBound := W
    size_le := fun ⟨y,u⟩ => by simpa [d9] using growth y u u.length le_rfl
    alphabet := by
      rintro (k|k)
      · exact c.alphabet k
      · cases k
        · exact inferInstanceAs (Finite (Bool ⊕ Bool))
        · exact inferInstanceAs (Finite Bool)
        · exact inferInstanceAs (Finite Bool)
        · exact inferInstanceAs (Finite Bool)
    outputsFun := ?_ }⟩
  rintro ⟨y,u⟩
  apply boundedIdentityOutput
  let total := y.length+u.length
  let cap := W.eval total
  obtain ⟨n,hn,run⟩ := d80 e₀ d₀ e₁ g c.time hd hrun y u cap (growth y u)
  have scale := Nat.mul_le_mul_right (c.time.eval cap+2*cap+3) (Nat.le_add_left u.length y.length)
  refine ⟨n,hn.trans ?_,run⟩
  simp only [T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,d9]
  change _ ≤ total*(c.time.eval cap+2*cap+3)+2*cap+3*total+5
  dsimp only [total] at *
  omega
theorem iter_polyTime (g:Bits → Bits)
    (c:Lib.FiniteProgram (fun x:Bits=>x) (fun x:Bits=>x) g)
    (k:ℕ) (hk:∀ y:Bits,(g y).length ≤ y.length+k) :
    Lib.HasProgram encodePair (fun x:Bits=>x)
      (fun p:Bits × Bits=>g^[p.2.length] p.1) :=
  iter_polyTime_measure g c (fun _=>k) k (fun _=>le_rfl) hk (fun _=>Nat.le_add_left k _)
end
end Lib.Machines.Iter
namespace Lib.Machines
section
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
def d65 (o:TrS Γ₀ Q → Option Γ₁) (d:Γ₁)
    (next:Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s=>(o s).isSome)
    (.push .out (fun s => (o s).getD d) next) next
def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q₀:Q)
    (d:Γ₁):Bool → Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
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
    (fin:Q → Option Γ₁) (q₀:Q) (d:Γ₁):FinTM2 where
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
    update (trSt l t u) .inp l'=trSt l' t u:=by
  funext k;cases k <;> simp [trSt]
theorem d19 (l:List Γ₀) (t t':List (Q × Option Γ₀)) (u:List Γ₁) :
    update (trSt l t u) .tmp t'=trSt l t' u:=by
  funext k;cases k <;> simp [trSt]
theorem d78 (l:List Γ₀) (t:List (Q × Option Γ₀)) (u u':List Γ₁) :
    update (trSt l t u) .out u'=trSt l t u':=by
  funext k;cases k <;> simp [trSt]
theorem d87 (l:List Γ₀) :
    (trSt l [] []:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) =
      update (fun _=>[]:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .inp l:=by
  funext k;cases k <;> simp [trSt]
theorem d121 (u:List Γ₁) :
    (trSt [] [] u:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) =
      update (fun _=>[]:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .out u:=by
  funext k;cases k <;> simp [trSt]
abbrev TrCfg (Γ₀ Γ₁ Q:Type):Type:=TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
theorem d25 (o:TrS Γ₀ Q → Option Γ₁) (d:Γ₁)
    (next:Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s:TrS Γ₀ Q) (l:List Γ₀)
    (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    stepAux (d65 o d next) s (trSt l t u) =
      stepAux next s (trSt l t ((o s).toList++u)):=by
  cases ho : o s <;> simp [d65,stepAux,ho,trSt,d78]
variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin:Q → Option Γ₁) (q₀:Q)
  (d:Γ₁)
theorem d122 (s:TrS Γ₀ Q) (e:Q × Option Γ₀)
    (t:List (Q × Option Γ₀)) (u:List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true,s,trSt [] (e :: t) u⟩:TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true,(e.1,e.2,true),trSt [] t (trOut δ fin e++u)⟩:=by
  simp only [TM2.step,trProg,stepAux]
  have e1:(trSt [] (e :: t) u:∀ k,List (TrΓ Γ₀ Γ₁ Q k)) .tmp=e :: t:=rfl
  rw [e1]
  rw [d19,d25 _ _,d25 _ _]
  simp [stepAux,trOut]
abbrev trReadCfg (q : Q) (xs : List Γ₀) (t : List (Q × Option Γ₀)) : TrCfg Γ₀ Γ₁ Q :=
  ⟨some false,(q,none,false),trSt xs t []⟩
abbrev trEmitCfg (q : Q) (x : Option Γ₀) (t : List (Q × Option Γ₀)) (out : List Γ₁) :
    TrCfg Γ₀ Γ₁ Q := ⟨some true,(q,x,true),trSt [] t out⟩
theorem nestedTransducer (q : Q) (xs : List Γ₀) (t : List (Q × Option Γ₀)) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[2*xs.length+2]
      (some (trReadCfg q xs t)) = some (trEmitCfg q xs.head? t (fstRun2 δ fin q xs)) := by
  induction xs generalizing q t with
  | nil =>
    have scan : TM2.step (trProg δ fin q₀ d) (trReadCfg q [] t) =
        some (⟨some true,(q₀,none,false),trSt [] ((q,none)::t) []⟩ : TrCfg Γ₀ Γ₁ Q) := by
      simp [TM2.step,trProg,stepAux,trSt,d40,d19]
    have emit := d122 δ fin q₀ d (q₀,none,false) (q,none) t []
    change flip bind _ (flip bind _ (some (trReadCfg q [] t))) = _
    rw [step_on_some scan,step_on_some emit]
    simp [trEmitCfg,trOut,trO1,trO2,fstRun2]
  | cons x xs ih =>
    have scan : TM2.step (trProg δ fin q₀ d) (trReadCfg q (x::xs) t) =
        some (trReadCfg (δ q x).1 xs ((q,some x)::t)) := by
      simp [trReadCfg,TM2.step,trProg,stepAux,trSt,d40,d19]
    let out := fstRun2 δ fin (δ q x).1 xs
    have emit := d122 δ fin q₀ d ((δ q x).1,xs.head?,true) (q,some x) t out
    have count : 2*(x::xs).length+2 = (2*xs.length+2+1)+1 := by simp; omega
    rw [count,iterate_succ_apply,step_on_some scan,Function.iterate_succ_apply',ih]
    rw [step_on_some emit]
    simp [trEmitCfg,trOut,trO1,trO2,fstRun2,out]
theorem nestedRun [Fintype Γ₀] [Fintype Q] (xs : List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[2*xs.length+3]
        (some (initList (trM δ fin q₀ d) xs)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ xs)) := by
  apply withEndpoints (d4 (trM δ fin q₀ d) xs) ?_ (d5 (trM δ fin q₀ d) _)
  change (flip bind (TM2.step (trProg δ fin q₀ d)))^[2*xs.length+2+1]
    (some (⟨some false,(q₀,none,false),Function.update (fun _ => []) .inp xs⟩ : TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none,(q₀,none,false),Function.update (fun _ => []) .out (fstRun2 δ fin q₀ xs)⟩ : TrCfg Γ₀ Γ₁ Q)
  rw [← d87,Function.iterate_succ_apply']
  rw [show _ = _ from nestedTransducer δ fin q₀ d q₀ xs []]
  simp [trEmitCfg,flip,bind,TM2.step,trProg,stepAux,trSt,d19,← d121]
theorem fst2_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Finite βΓ] [Inhabited βΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin:Q → Option βΓ) (q₀:Q) (h:∀ a,eb (f a)=fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Lib.FiniteProgram ea eb f):=by
  classical
  let d : βΓ := default
  refine ⟨{
    tm:=trM δ fin q₀ d
    inputAlphabet:=Equiv.refl _
    outputAlphabet:=Equiv.refl _
    time:=Polynomial.C 2 * Polynomial.X+Polynomial.C 3
    sizeBound := Polynomial.C 2 * Polynomial.X+1
    size_le := by
      intro a
      rw [h]
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
      have width (xs : List αΓ) (q : Q) : (fstRun2 δ fin q xs).length ≤ 2*xs.length+1 := by
        induction xs generalizing q with
        | nil => exact Option.length_toList_le
        | cons x xs ih =>
          have a := @Option.length_toList_le _ (δ q x).2.1
          have b := @Option.length_toList_le _ (δ q x).2.2
          have t := ih (δ q x).1
          simp [fstRun2]
          omega
      exact width _ _
    alphabet := by
      intro k
      cases k
      · exact inferInstanceAs (Finite αΓ)
      · exact inferInstanceAs (Finite (Q × Option αΓ))
      · assumption
    outputsFun := ?_ }⟩
  intro a
  apply boundedIdentityOutput
  refine ⟨2*(ea a).length+3,?_,?_⟩
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]; omega
  · rw [h a]; exact nestedRun δ fin q₀ d (ea a)
theorem fst_polyTime {α β αΓ βΓ Q:Type} [Fintype αΓ] [Finite βΓ] [Inhabited βΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin:Q → Option βΓ) (q₀:Q)
    (h:∀ a,eb (f a)=fstRun δ fin q₀ (ea a)) :
    Nonempty (Lib.FiniteProgram ea eb f) :=
  fst2_polyTime ea eb f (fun q a=>((δ q a).1,(δ q a).2,none)) fin q₀
    (fun a=>(h a).trans (d36 δ fin q₀ (ea a)))
end
section
open PEqualNP.Library
theorem d7 {α β αΓ βΓ : Type} [Fintype αΓ] [Finite βΓ] [Inhabited βΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h:∀ a,eb (f a)=(ea a).filterMap φ) :
    Nonempty (Lib.FiniteProgram ea eb f):=by
  apply fst_polyTime ea eb f (fun (_ : Unit) x => ((),φ x)) (fun _ => none) ()
  intro a
  rw [h a]
  induction ea a with
  | nil => rfl
  | cons x xs ih => cases e : φ x <;> simp [fstRun,e,← ih]
section
variable {α β γ : Type} (h : α → β) (φ : β → Option γ)
end
theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} [Inhabited βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf:Lib.HasProgram ea eb f)
    (hg:Lib.HasProgram eb ec g) :
    Lib.HasProgram ea ec (fun a=>g (f a)):=by
  obtain ⟨c1⟩:=hf
  obtain ⟨c2⟩:=hg
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x=>c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d := c2.inputAlphabet.invFun (default : βΓ)
  let T:Polynomial ℕ :=
    c1.time+(Polynomial.C 2 * c1.sizeBound +
      Polynomial.C 2) +
      c2.time.comp c1.sizeBound
  refine ⟨{
    tm:=comp c1.tm c2.tm φ d
    inputAlphabet:=c1.inputAlphabet
    outputAlphabet:=c2.outputAlphabet
    time:=T
    sizeBound := c2.sizeBound.comp c1.sizeBound
    size_le := fun x => by
      rw [Polynomial.eval_comp]
      exact (c2.size_le (f x)).trans (d37 _ (c1.size_le x))
    alphabet := by
      rintro (_ | (k | k))
      · exact c2.alphabet _
      · exact c1.alphabet k
      · exact c2.alphabet k
    outputsFun := ?_ }⟩
  intro a
  apply boundedOutput
  have r1:=c1.outputsFun a
  have r2:=c2.outputsFun (f a)
  have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
      List.map c2.inputAlphabet.invFun (eb (f a)):=by
    simp [map_map, φ]
  obtain ⟨n,hn,hrun⟩ := d136 φ d _ _ _ r1.steps r2.steps r1.evals_in_steps
    (by rw [hφ]; exact r2.evals_in_steps)
  refine ⟨n,hn.trans ?_,hrun⟩
  have b1:=r1.steps_le_m
  have b2:=r2.steps_le_m
  have width := c1.size_le a
  have time := b2.trans (d37 c2.time width)
  simp [T,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_comp]
  omega
theorem taggedPair {α Γ : Type} [Fintype Γ] (ea : α → List Γ)
    (f : α → Bits × Bits) (u v : Γ → Option Bool)
    (spec : ∀ a, f a = ((ea a).filterMap u, (ea a).filterMap v)) :
    Lib.HasProgram ea encodePair f := by
  let step := fun (_ : Unit) (x : Γ) => ((), (u x).map (inl (β := Bool)), (v x).map (inr (α := Bool)))
  let run := fstRun2 step (fun _ => none) ()
  have make : Lib.HasProgram ea (fun a => run (ea a)) id :=
    fst2_polyTime _ _ _ step _ () (fun _ => rfl)
  have splitRun (xs : List Γ) :
      (run xs).filterMap getLeft? = xs.filterMap u ∧
      (run xs).filterMap getRight? = xs.filterMap v ∧
      (run xs).length = (xs.filterMap u).length + (xs.filterMap v).length := by
    induction xs with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons x xs ih =>
      rcases ih with ⟨left,right,size⟩
      dsimp only [run,step] at left right size ⊢
      cases h : u x <;> cases k : v x <;>
        simp [fstRun2,h,k,List.filterMap_cons,getLeft?,getRight?,left,right,size,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have unpack : Lib.HasProgram (fun a => run (ea a)) encodePair f := by
    apply taggedFirst (fun a => run (ea a)) f _ _ _ id (Lib.identityProgram _) <;> (simp_all)
  exact cpt_comp (f := id) (g := f) make unpack
theorem d84 :
    Lib.HasProgram PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:Bits × Bits=>(p.2,p.1)):=by
  apply taggedPair _ _ getRight? getLeft?
  rintro ⟨x,w⟩
  rw [d26,d24]
theorem d171 :
    Lib.HasProgram (fun x:Bits=>x)
      PEqualNP.Library.encodePair (fun x:Bits=>(x,x)):=by
  apply taggedPair _ _ some some
  intro x
  simp
theorem d74 :
    Lib.HasProgram PEqualNP.Library.encodePair
      (fun x:Bits=>x) (fun p:Bits × Bits=>p.1++p.2):=by
  refine d7 _ _ _
    (fun s:Bool ⊕ Bool=>Sum.elim (fun b=>some b) (fun b=>some b) s) ?_
  rintro ⟨x,w⟩
  simp only [encodePair,filterMap_append]
  simp
theorem d38 {f:Bits → Bits}
    (hf:Lib.CPTs f) :
    Lib.HasProgram PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:Bits × Bits=>(f p.1,p.2)):=by
  obtain ⟨c⟩:=hf
  exact taggedFirst _ id (fun p => d26 p.1 p.2) (fun p => d24 p.1 p.2)
    (fun p => d9 p.1 p.2) f c
theorem d101 {g:Bits → Bits}
    (hg:Lib.CPTs g) :
    Lib.HasProgram PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p:Bits × Bits=>(p.1,g p.2)) :=
  cpt_comp (cpt_comp d84 (d38 hg)) d84
theorem cpt_pair {f g:Bits → Bits}
    (hf:Lib.CPTs f)
    (hg:Lib.CPTs g) :
    Lib.HasProgram (fun x:Bits=>x)
      PEqualNP.Library.encodePair (fun x:Bits=>(f x,g x)) :=
  cpt_comp (cpt_comp d171 (d101 hg)) (d38 hf)
theorem cpt_id : Lib.CPTs (fun x : Bits => x) :=
  ⟨Lib.identityProgram (fun x : Bits => x)⟩
end
end Lib.Machines
namespace Lib.Machines.Rev
open Turing PEqualNP.Library Lib.Machines
def prog:Unit → Stmt (fun _:Bool=>Bool) Unit (Option Bool)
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
def st (l u:Bits):Bool → Bits:=fun k=>cond k u l
theorem d79 (l:Bits) :
    st l []=update (fun _=>([]:Bits)) false l:=by
  funext k;cases k <;> simp [st]
theorem st_end (u:Bits) :
    st [] u=update (fun _=>([]:Bits)) true u:=by
  funext k;cases k <;> simp [st]
theorem run (xs : Bits) :
    (flip bind (TM2.step prog))^[xs.length+1] (some (initList tm xs)) = some (haltList tm xs.reverse) := by
  have drain : Drains id (flip bind (TM2.step prog))
      (fun l u (_ : Unit) => some (⟨some (),none,st l u⟩ : RCfg))
      (fun u => some ⟨none,none,st [] u⟩) := by
    apply drainStack
    · intros; simp [flip,bind,TM2.step,prog,stepAux,st]
    · intro x l u b
      refine ⟨(),?_⟩
      simp [flip,bind,TM2.step,prog,stepAux,st]
      funext k; cases k <;> simp [st]
  have exec := drain xs [] ()
  simp [List.map_id] at exec
  apply withEndpoints (d4 tm xs) _ (d5 tm xs.reverse)
  change (flip bind (TM2.step prog))^[xs.length+1]
    (some (⟨some (),none,update (fun _ => []) false xs⟩ : RCfg)) =
    some (⟨none,none,update (fun _ => []) true xs.reverse⟩ : RCfg)
  simpa [d79,st_end] using exec
noncomputable def reverseComputable :
    Lib.FiniteProgram (fun x:Bits=>x) (fun x:Bits=>x)
      (fun x:Bits=>x.reverse) where
  tm:=tm
  inputAlphabet:=Equiv.refl _
  outputAlphabet:=Equiv.refl _
  time:=Polynomial.X+1
  sizeBound := Polynomial.X
  size_le := fun x => by simp
  alphabet := fun _ => inferInstanceAs (Finite Bool)
  outputsFun a := boundedIdentityOutput ⟨a.length+1, by simp, run a⟩
end Lib.Machines.Rev
namespace Lib.Universal
section
def un (n:ℕ):Bits:=replicate n true
def pairB (a b:Bits):Bits:=un a.length++false :: (a++b)
def unpairB (s:Bits):Bits × Bits :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b:Bits):unpairB (pairB a b)=(a,b):=by
  simp_all [pairB, un, unpairB]
end
section
@[simp] theorem un_zero:un 0=[]:=rfl
@[simp] theorem un_length (n:ℕ):(un n).length=n:=length_replicate
def hd (s:Bits):Bits:=s.takeWhile id
def dropN (s:Bits):Bits:=(s.dropWhile id).tail
def sel (f a b:Bits):Bits:=if f=[] then a else b
def mulU (u v:Bits):Bits:=un (u.length * v.length)
def blank (s:Bits):Bits:=s.map fun _=>false
end
section
open PEqualNP.Library Lib.Machines
private theorem cptc {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h:Lib.HasProgram ea eb f) (e:∀ a,f a=f' a) :
    Lib.HasProgram ea eb f':=by
  obtain rfl:f=f':=funext e
  exact h
theorem mapBitsEnd (emit : Bool → Bool) (last : Option Bool) :
    Lib.CPTs (fun xs => xs.map emit ++ last.toList) := by
  apply fst_polyTime _ _ _ (fun (_ : Unit) b => ((),some (emit b))) (fun _ => last) ()
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (emit x :: ·) ih
theorem mapBits (emit : Bool → Bool) : Lib.CPTs (List.map emit) := by
  simpa using mapBitsEnd emit none
theorem d117 :
    Lib.HasProgram encodePair (fun x:Bits=>x)
      (fun p:Bits × Bits=>pairB p.1 p.2):=by
  have hA:Lib.HasProgram encodePair encodePair
      (fun p:Bits × Bits=>(p.1,p.1++p.2)):=by
    apply taggedPair _ _ getLeft? (fun x => some (Sum.elim id id x))
    rintro ⟨x,w⟩
    rw [d26]
    simp [encodePair, List.filterMap_map, Function.comp_def]
  have hU := mapBitsEnd (fun _ => true) (some false)
  refine cptc (cpt_comp (cpt_comp hA (d38 hU)) d74) ?_
  rintro ⟨x,w⟩
  simp [pairB,un]
theorem cpt_const (word : Bits) : Lib.CPTs (fun _ => word) := by
  have appendBit (b : Bool) : Lib.CPTs (fun xs => xs ++ [b]) := by
    simpa using mapBitsEnd id (some b)
  induction word using List.reverseRecOn with
  | nil =>
    apply d7 _ _ _ (fun _ => none)
    intro xs
    simp
  | append_singleton xs b ih =>
    exact cpt_comp (f := fun _ : Bits => xs) (g := fun ys => ys ++ [b]) ih (appendBit b)
theorem d35 :
    Lib.HasProgram encodePair (fun x:Bits=>x)
      (fun p:Bits × Bits=>if p.1=[] then p.2 else []):=by
  obtain ⟨c⟩:=cpt_const []
  have hI:=Iter.iter_polyTime (fun _:Bits=>([]:Bits)) c 0 (by simp)
  refine cptc (cpt_comp d84 hI) ?_
  rintro ⟨x,w⟩
  cases x with
  | nil=>simp
  | cons b l=>simp [iterate_succ_apply']
theorem d62 :
    Lib.HasProgram encodePair (fun x:Bits=>x)
      (fun p:Bits × Bits=>if p.1=[] then [] else p.2):=by
  have hneg :=
    cpt_comp (cpt_pair cpt_id (cpt_const [true])) d35
  refine cptc (cpt_comp (d38 hneg) d35) ?_
  rintro ⟨x,w⟩
  cases x with
  | nil=>simp
  | cons b l=>simp
end
section
open PEqualNP.Library Lib.Machines
private def prefixStep (pred : Bool → Bool) (keep : Bool) (scanning x : Bool) : Bool × Option Bool :=
  let more := scanning && pred x
  (more, if (if keep then more else !scanning) then some x else none)
private theorem prefixRun (pred : Bool → Bool) (keep scanning : Bool) (xs : Bits) :
    fstRun (prefixStep pred keep) (fun _ => none) scanning xs =
      (if scanning then (if keep then xs.takeWhile pred else (xs.dropWhile pred).tail)
      else if keep then [] else xs) := by
  induction xs generalizing scanning with
  | nil => cases scanning <;> cases keep <;> rfl
  | cons x xs ih =>
    cases scanning <;> cases keep <;> cases h : pred x <;>
      simp [fstRun,prefixStep,h,ih]
private theorem cpt_prefix (pred : Bool → Bool) (keep : Bool) :
    Lib.CPTs (fun xs => if keep then xs.takeWhile pred else (xs.dropWhile pred).tail) :=
  fst_polyTime _ _ _ (prefixStep pred keep) (fun _ => none) true
    (fun xs => by simpa using (prefixRun pred keep true xs).symm)
theorem cpt_hd : Lib.CPTs hd := cpt_prefix id true
theorem cpt_dropN : Lib.CPTs dropN := cpt_prefix id false
theorem cpt_tail : Lib.CPTs (fun s : Bits => s.tail) := by
  apply cptc (cpt_prefix (fun _ => false) false)
  intro xs; cases xs <;> rfl
theorem cpt_blank : Lib.CPTs blank := mapBits (fun _ => false)
section
variable {u v:Bits → Bits} (hu:Lib.CPTs u) (hv:Lib.CPTs v)
include hu hv
theorem cpt_app2 :
    Lib.CPTs
      (fun s=>u s++v s) :=
  cptc (cpt_comp (cpt_pair hu hv) d74) (fun _=>rfl)
theorem cpt_pairB2 :
    Lib.CPTs
      (fun s=>pairB (u s) (v s)) :=
  cptc (cpt_comp (cpt_pair hu hv) d117) (fun _=>rfl)
end
theorem cpt_sel {f a b:Bits → Bits}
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
theorem cpt_iterLen {g cnt arg:Bits → Bits}
    (hg:Lib.CPTs g)
    (hgl:∀ s,(g s).length ≤ s.length)
    (hcnt:Lib.CPTs cnt)
    (harg:Lib.CPTs arg) :
    Lib.CPTs
      (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI :=
    Iter.iter_polyTime g c 0 (fun y=>by simpa using hgl y)
  exact cptc (cpt_comp (cpt_pair harg hcnt) hI) (fun _=>rfl)
theorem computableDrop {n xs : Bits → Bits} (hn : Lib.CPTs n) (hx : Lib.CPTs xs) :
    Lib.CPTs (fun s => (xs s).drop (n s).length) := by
  refine cptc (cpt_iterLen cpt_tail (fun l => by simp) hn hx) ?_
  intro s
  exact List.tail_iterate _ _
theorem computableTake {n xs : Bits → Bits} (hn : Lib.CPTs n) (hx : Lib.CPTs xs) :
    Lib.CPTs (fun s => (xs s).take (n s).length) := by
  have rev : Lib.CPTs (fun s : Bits => s.reverse) := ⟨Rev.reverseComputable⟩
  refine cptc (cpt_comp (computableDrop (computableDrop hn hx) (cpt_comp hx rev)) rev) ?_
  intro s
  rw [List.drop_reverse,List.reverse_reverse,List.length_drop]
  rcases le_total (n s).length (xs s).length with h | h <;> (simp_all <;> omega)
theorem cpt_unpairB1 : Lib.CPTs (fun s : Bits => (unpairB s).1) :=
  computableTake cpt_hd cpt_dropN
theorem cpt_unpairB2 : Lib.CPTs (fun s : Bits => (unpairB s).2) :=
  computableDrop cpt_hd cpt_dropN
end
end Lib.Universal
namespace MachineBits
open PEqualNP.Library Lib Lib.Universal Lib.Machines
lemma q39 {f g:Bits → Bits} (hf:CPTs f) (h : ∀ x, f x = g x := by intro x; rfl) : CPTs g:=by
  have:f=g:=funext h
  rwa [← this]
lemma q157:CPTs (fun s:Bits=>s.reverse):=⟨Rev.reverseComputable⟩
lemma q121 {g cnt arg:Bits → Bits} (k:ℕ)
    (hg:CPTs g) (hgl:∀ s,(g s).length ≤ s.length+k)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI :=
    Iter.iter_polyTime g c k hgl
  exact cpt_comp (cpt_pair harg hcnt) hI
lemma q213 {g cnt arg:Bits → Bits}
    (m:Bits → ℕ) (a:ℕ)
    (hg:CPTs g)
    (hm:∀ y,m (g y) ≤ m y)
    (hgl:∀ y,(g y).length ≤ y.length+m y)
    (ha:∀ y,m y ≤ a * y.length+a)
    (hcnt:CPTs cnt) (harg:CPTs arg) :
    CPTs (fun s=>g^[(cnt s).length] (arg s)):=by
  obtain ⟨c⟩:=hg
  have hI :=
    Iter.iter_polyTime_measure g c m a hm hgl ha
  exact cpt_comp (cpt_pair harg hcnt) hI
lemma q7 (a b:Bits):(pairB a b).length=2 * a.length+b.length+1:=by
  simp [pairB,un];omega
lemma q0 (y:Bits) :
    2 * (unpairB y).1.length+(unpairB y).2.length ≤ y.length:=by
  dsimp only [unpairB]
  have hsplit := (List.takeWhile_append_dropWhile (p:=id) (l:=y)).symm
  have hylen:y.length=(y.takeWhile id).length+(y.dropWhile id).length:=by
    conv_lhs=>rw [hsplit]
    exact length_append
  set a:=(y.takeWhile id).length
  set t:=(y.dropWhile id).tail
  have htlen:t.length ≤ (y.dropWhile id).length:=by
    dsimp only [t];cases y.dropWhile id <;> simp
  simp_all <;> omega
lemma q18 {g cnt arg:Bits → Bits} (c:ℕ)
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
def q47 (s:Bits):Bits:=replicate s.length true
lemma q89 : CPTs q47 := by
  change CPTs (fun s : Bits => replicate s.length true)
  simpa [List.map_const_fun] using mapBits (Function.const Bool true)
def q79 (s:Bits):Bits :=
  pairB (unpairB s).1 ((unpairB s).2++(unpairB s).1)
lemma q169:CPTs q79 :=
  cpt_pairB2 cpt_unpairB1 (cpt_app2 cpt_unpairB2 cpt_unpairB1)
lemma q99 (a:Bits):∀ k b,q79^[k] (pairB (q47 a) b)=pairB (q47 a) (b++un (k * a.length))
  | 0,b=>by simp [un]
  | k+1,b=>by
    rw [iterate_succ_apply,q79,unpairB_pairB,q99 a k (b++q47 a)]
    congr 1
    simp [q47,un,append_assoc,succ_mul,Nat.add_comm]
lemma q42 {u v:Bits → Bits} (hu:CPTs u) (hv:CPTs v) :
    CPTs (fun s=>mulU (u s) (v s)):=by
  have h1 :=
    q18 1 q169 (fun y=>by rw [q79,unpairB_pairB])
      (fun y=>by
        rw [q79,q7,length_append]
        have:=q0 y
        omega)
      hu (cpt_pairB2 (cpt_comp hv q89) (cpt_const []))
  have h2:=cpt_comp h1 cpt_unpairB2
  have heq:(fun s=>(unpairB (q79^[(u s).length] (pairB (q47 (v s)) []))).2)=(fun s=>mulU (u s) (v s)):=by
    funext s
    rw [q99,unpairB_pairB,nil_append];rfl
  rwa [heq] at h2
def q17 (s:Bits):Bits :=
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
def takeN (lenU xs : Bits) := xs.take lenU.length
def dropN' (lenU xs : Bits) := xs.drop lenU.length
lemma q12 (lenU xs : Bits) : takeN lenU xs = xs.take lenU.length := rfl
lemma q40 (lenU xs : Bits) : dropN' lenU xs = xs.drop lenU.length := rfl
lemma q24 {u v : Bits → Bits} (hu : CPTs u) (hv : CPTs v) :
    CPTs (fun s => takeN (u s) (v s)) := computableTake hu hv
lemma cpt_dropN' {u v : Bits → Bits} (hu : CPTs u) (hv : CPTs v) :
    CPTs (fun s => dropN' (u s) (v s)) := computableDrop hu hv
def val:Bits → ℕ
  | []=>0
  | b :: l=>b.toNat+2 * val l
lemma q124 (l:Bits):val l < 2 ^ l.length:=by
  induction l with
  | nil=>simp [val]
  | cons b l ih =>
    simp [val,pow_succ]
    cases b <;> simp <;> omega
lemma q58 (a b:Bits):val (a++b)=val a+2 ^ a.length * val b:=by
  induction a with
  | nil=>simp [val]
  | cons x l ih =>
    simp [val, length_cons, pow_succ, ih]
    ring
lemma q52 (k:ℕ):val (replicate k false)=0:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [replicate_succ,val,ih]
lemma q37 (l:Bits):val (blank l)=0:=by
  simp_all [blank, q52]
lemma q33 (l:Bits) : (blank l).length = l.length := by simp [blank]
lemma q140 (k:ℕ) (l:Bits):val (l.take k)=val l % 2 ^ k:=by
  induction k generalizing l with
  | zero=>simp [val,Nat.mod_one]
  | succ k ih =>
    cases l with
    | nil=>simp [val]
    | cons b r =>
      simp [val, ih, pow_succ']
      have hlt:b.toNat < 2:=by cases b <;> decide
      have hdiv:(b.toNat+2 * val r) % (2 * 2 ^ k)=b.toNat+2 * (val r % 2 ^ k):=by
        have h1:=Nat.div_add_mod (val r) (2 ^ k)
        have h3:b.toNat+2 * val r=(2 * 2 ^ k) * (val r / 2 ^ k)+(b.toNat+2 * (val r % 2 ^ k)):=by
          linarith
        rw [h3,mul_add_mod]
        exact mod_eq_of_lt (by omega)
      exact hdiv.symm
def carryStep (carry bit : Bool) : Bool × Option Bool := (carry && bit,some (xor carry bit))
def carryEnd (carry : Bool) : Option Bool := if carry then some true else none
def q28 := fstRun carryStep carryEnd true
lemma carry_spec (xs : Bits) (c : Bool) :
    let out := fstRun carryStep carryEnd c xs
    val out = val xs + c.toNat ∧ out.length ≤ xs.length+1 := by
  induction xs generalizing c with
  | nil => cases c <;> decide
  | cons b xs ih =>
    obtain ⟨value,size⟩ := ih (c && b)
    cases c <;> cases b <;> simp [fstRun,carryStep,val] at value size ⊢ <;> omega
lemma q182 (l : Bits) : val (q28 l) = val l+1 := (carry_spec l true).1
lemma q183 (l : Bits) : (q28 l).length ≤ l.length+1 := (carry_spec l true).2
lemma q139 : CPTs q28 :=
  fst_polyTime _ _ _ carryStep carryEnd true (fun _ => rfl)
def q48 (u : Bits) := q28^[u.length] []
lemma counter_value (n : ℕ) : val (q28^[n] []) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',q182,ih]
lemma q41:CPTs q48 :=
  q121 1 q139 q183 cpt_id (cpt_const [])
def padW (wU x:Bits):Bits:=takeN wU (x++blank wU)
lemma q19 (wU x:Bits):(padW wU x).length=wU.length:=by
  dsimp only [padW]
  rw [q12,length_take,length_append,q33]
  omega
lemma q26 (wU x:Bits):val (padW wU x)=val x % 2 ^ wU.length:=by
  dsimp only [padW]
  simp [q12, q140, q58, q37]
lemma q30 (wU x:Bits) (h:x.length ≤ wU.length):val (padW wU x)=val x:=by
  rw [q26]
  exact mod_eq_of_lt (lt_of_lt_of_le (q124 x) (pow_le_pow_right (by omega) h))
lemma q13 {uw ux:Bits → Bits} (hw:CPTs uw) (hx:CPTs ux) :
    CPTs (fun s=>padW (uw s) (ux s)) :=
  q24 hw (cpt_app2 hx (cpt_comp hw cpt_blank))
def natW (wU u:Bits):Bits:=padW wU (q48 u)
lemma q54 (wU u:Bits):(natW wU u).length=wU.length:=q19 wU _
lemma q114 (wU u:Bits):val (natW wU u)=u.length % 2 ^ wU.length:=by
  unfold natW q48; rw [q26,counter_value]
lemma q50 {uw uu:Bits → Bits} (hw:CPTs uw) (hu:CPTs uu) :
    CPTs (fun s=>natW (uw s) (uu s)) :=
  q13 hw (cpt_comp hu q41)
def q77 (x:Bits):Bits:=x.map (!·)
lemma q195 (x:Bits):val (q77 x)+val x+1=2 ^ x.length:=by
  induction x with
  | nil=>simp [q77,val]
  | cons b l ih =>
    simp [q77, val, length_cons, pow_succ] at ih ⊢
    cases b <;> simp <;> omega
lemma q204 : CPTs q77 := mapBits (!·)
def incW (width bits : Bits) := padW width (q28 bits)
lemma q215 (width bits : Bits) : (incW width bits).length = width.length := q19 ..
lemma q214 (width bits : Bits) : val (incW width bits) = (val bits+1) % 2^width.length := by
  rw [incW,q26,q182]
lemma q218 {w x : Bits → Bits} (hw : CPTs w) (hx : CPTs x) :
    CPTs (fun s => incW (w s) (x s)) := q13 hw (cpt_comp hx q139)
def negW (wU x:Bits):Bits:=incW wU (q77 (padW wU x))
lemma neg_add_word (width x : Bits) : val (negW width x)+val x ≡ 0 [MOD 2^width.length] := by
  have complement := q195 (padW width x)
  rw [q19] at complement
  have combined : val (q77 (padW width x))+1+val (padW width x) = 2^width.length := by omega
  rw [negW,q214]
  calc
    _ ≡ (val (q77 (padW width x))+1) + val (padW width x) [MOD 2^width.length] :=
      (Nat.mod_modEq ..).add (by rw [q26]; exact (Nat.mod_modEq ..).symm)
    _ ≡ 0 [MOD 2^width.length] := combined ▸ Nat.modulus_modEq_zero
lemma q120 {uw ux:Bits → Bits} (hw:CPTs uw) (hx:CPTs ux) :
    CPTs (fun s=>negW (uw s) (ux s)) :=
  q218 hw (cpt_comp (q13 hw hx) q204)
def addDigit (digits acc : Bits) := sel (q17 digits) acc (q28 acc)
lemma addDigitValue (b : Bool) (xs acc : Bits) : val (addDigit (b::xs) acc) = val acc+b.toNat := by
  cases b <;> simp [addDigit,q17,sel,q182]
lemma addDigitLength (xs acc : Bits) : (addDigit xs acc).length ≤ acc.length+1 := by
  unfold addDigit sel
  split <;> first | exact q183 _ | omega
lemma cpt_addDigit {a b : Bits → Bits} (ha : CPTs a) (hb : CPTs b) :
    CPTs (fun s => addDigit (a s) (b s)) := cpt_sel (cpt_comp ha q35) hb (cpt_comp hb q139)
def sumDigit (s : Bits) :=
  let a := (unpairB s).1
  let r := unpairB (unpairB s).2
  pairB a.tail (pairB r.1.tail (addDigit r.1 (addDigit a (false::r.2))))
lemma sumDigitLength (s : Bits) : (sumDigit s).length ≤ s.length+5 := by
  dsimp only [sumDigit]
  rw [q7,q7]
  have := q0 s
  have := q0 (unpairB s).2
  have := addDigitLength (unpairB s).1 (false::(unpairB (unpairB s).2).2)
  have := addDigitLength (unpairB (unpairB s).2).1 (addDigit (unpairB s).1 (false::(unpairB (unpairB s).2).2))
  simp [List.length_tail] at *
  omega
lemma cpt_sumDigit : CPTs sumDigit := by
  have a := cpt_unpairB1
  have b := cpt_comp cpt_unpairB2 cpt_unpairB1
  have acc := cpt_comp cpt_unpairB2 cpt_unpairB2
  exact cpt_pairB2 (cpt_comp a cpt_tail) (cpt_pairB2 (cpt_comp b cpt_tail)
    (cpt_addDigit b (cpt_addDigit a (cpt_app2 (cpt_const [false]) acc))))
lemma sumDigitsRun (xs ys acc : Bits) (h : xs.length=ys.length) :
    ∃ r, sumDigit^[xs.length] (pairB xs (pairB ys acc))=pairB [] (pairB [] r) ∧
      val r = 2^xs.length * val acc + val xs.reverse + val ys.reverse := by
  induction xs generalizing ys acc with
  | nil => cases ys <;> simp_all [val]; exact ⟨acc,rfl,rfl⟩
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      let next := addDigit (b::ys) (addDigit (a::xs) (false::acc))
      have hv : val next = 2*val acc+a.toNat+b.toNat := by simp [next,addDigitValue,val]
      obtain ⟨out,run,answer⟩ := ih ys next (by simpa using h)
      refine ⟨out, ?_, ?_⟩
      · rw [List.length_cons,iterate_succ_apply]
        simpa only [sumDigit,unpairB_pairB,List.tail_cons,next] using run
      · rw [answer,hv]
        have he : ys.length=xs.length := by simpa using h.symm
        simp [List.reverse_cons,q58,List.length_reverse,val,he,pow_succ]
        ring
def addW (width a b : Bits) : Bits :=
  let start := pairB (padW width a).reverse (pairB (padW width b).reverse [])
  padW width (unpairB (unpairB (sumDigit^[width.length] start)).2).2
lemma q36 (w a b : Bits) : (addW w a b).length=w.length := q19 ..
lemma q205 (w a b : Bits) : val (addW w a b)=(val a+val b)%2^w.length := by
  obtain ⟨out,run,answer⟩ := sumDigitsRun (padW w a).reverse (padW w b).reverse [] (by simp [q19])
  rw [List.length_reverse,q19] at run
  simp [val,q26] at answer
  simp only [addW,run,unpairB_pairB,q26,answer,Nat.add_mod_mod,Nat.mod_add_mod]
lemma q82 {w a b : Bits → Bits} (hw : CPTs w) (ha : CPTs a) (hb : CPTs b) :
    CPTs (fun s => addW (w s) (a s) (b s)) := by
  have fin := q121 5 cpt_sumDigit sumDigitLength hw (cpt_pairB2 (cpt_comp (q13 hw ha) q157)
    (cpt_pairB2 (cpt_comp (q13 hw hb) q157) (cpt_const [])))
  have value := cpt_comp (cpt_comp fin cpt_unpairB2) cpt_unpairB2
  exact q13 hw value
def subW (wU a b:Bits):Bits:=addW wU a (negW wU b)
lemma q63 (wU a b:Bits):(subW wU a b).length=wU.length:=q36 wU _ _
lemma subW_add_mod (w a b : Bits) :
    (val (subW w a b) + val b) % 2^w.length = val a % 2^w.length := by
  rw [subW,q205]
  calc
    _ ≡ (val a + val (negW w b)) + val b [MOD 2^w.length] := (Nat.mod_modEq ..).add_right _
    _ ≡ val a [MOD 2^w.length] := by simpa [Nat.add_assoc] using (neg_add_word w b).add_left (val a)
lemma q83 (w a b : Bits) (ha : val a < 2^w.length) (hge : val b ≤ val a) :
    val (subW w a b) = val a - val b := by
  apply Nat.ModEq.eq_of_lt_of_lt (m := 2^w.length) _ (by rw [← q63 w a b]; exact q124 _) (by omega)
  apply Nat.ModEq.add_right_cancel' (val b)
  rw [Nat.sub_add_cancel hge]
  exact subW_add_mod w a b
lemma q148 {uw ua ub:Bits → Bits} (hw:CPTs uw) (ha:CPTs ua) (hb:CPTs ub) :
    CPTs (fun s=>subW (uw s) (ua s) (ub s)) :=
  q82 hw ha (q120 hw hb)
def rowAdvance (tape : Bits) : Bits :=
  let fixed := (unpairB tape).1
  pairB fixed (addW (unpairB fixed).1 (unpairB tape).2 (unpairB fixed).2)
def rowOffsetWord (width word count : Bits) : Bits :=
  (unpairB (rowAdvance^[count.length] (pairB (pairB width word) (blank width)))).2
lemma cpt_rowOffset {width word count : Bits → Bits}
    (hw : CPTs width) (hx : CPTs word) (hn : CPTs count) :
    CPTs (fun s => rowOffsetWord (width s) (word s) (count s)) := by
  have left := cpt_comp cpt_unpairB1 cpt_unpairB1
  have right := cpt_comp cpt_unpairB1 cpt_unpairB2
  have step : CPTs rowAdvance := cpt_pairB2 cpt_unpairB1 (q82 left cpt_unpairB2 right)
  apply cpt_comp (q18 2 step _ _ hn (cpt_pairB2 (cpt_pairB2 hw hx) (cpt_comp hw cpt_blank))) cpt_unpairB2
  · intro y; simp [rowAdvance,unpairB_pairB]
  · intro y
    rw [rowAdvance,q7,q36]
    have := q0 y
    have := q0 (unpairB y).1
    omega
def q49 (s:Bits):Bits:=s.filter id
lemma q150:CPTs q49 :=
  fst_polyTime _ _ _ (fun (_:Unit) (b:Bool)=>((),if b then some true else none))
    (fun _=>none) () fun s=>by
      induction s with
      | nil=>rfl
      | cons b r ih=>cases b <;> simp [fstRun,q49] at ih ⊢ <;> exact ih
end MachineBits
namespace Padding
open Turing PEqualNP.Library Lib.Machines Lib.Universal
lemma poly_le_pow (p : Polynomial ℕ) : ∃ c : ℕ, ∀ n : ℕ, p.eval n ≤ (n + 2) ^ c := by
  let S := (Finset.range (p.natDegree + 1)).sum (fun i => p.coeff i)
  refine ⟨p.natDegree + S + 1, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have h1 : ∀ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i ≤ p.coeff i * (n + 2) ^ p.natDegree := by
    intro i hi
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) i).trans (pow_le_pow_right (by omega) hi'))
  calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (n + 2) ^ p.natDegree := Finset.sum_le_sum h1
    _ = S * (n + 2) ^ p.natDegree := by rw [← Finset.sum_mul]
    _ ≤ (n + 2) ^ (S + 1) * (n + 2) ^ p.natDegree := by
        apply Nat.mul_le_mul_right
        have h2 := lt_of_lt_of_le (lt_two_pow_self) (pow_le_pow_right (by omega) (Nat.le_succ S))
        exact le_of_lt (lt_of_lt_of_le h2 (Nat.pow_le_pow_left (by omega) (S + 1)))
    _ = (n + 2) ^ (p.natDegree + S + 1) := by rw [← pow_add, Nat.add_comm (S + 1), Nat.add_assoc]
lemma cpt_to_tm2 (f : Bits → Bits) (hf : Lib.CPTs f) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ x : Bits,
        Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
          (some ((f x).map M.outputAlphabet.invFun)) ((x.length + 2) ^ c)) := by
  obtain ⟨c0⟩ := hf
  obtain ⟨C, hC⟩ := poly_le_pow c0.time
  refine ⟨c0.toTM2ComputableAux, C, c0.alphabet, fun x => ?_⟩
  let h := c0.outputsFun x
  exact ⟨{ h with steps_le_m := h.steps_le_m.trans (hC x.length) }⟩
end Padding
end Module
namespace DSL
open PEqualNP.Library Lib Lib.Universal Lib.Machines MachineBits
lemma b4 (n : ℕ) : (un n).length = n := length_replicate
lemma cpt_c {f g : Bits → Bits} (hf : CPTs f) (hg : CPTs g) :
    CPTs (fun s => g (f s)) :=
  cpt_comp hf hg
lemma val_tail_eq_div2 (l : Bits) : val l.tail = val l / 2 := by
  cases l with
  | nil => simp [val]
  | cons b r =>
    simp [tail_cons, val]
    cases b <;> simp <;> omega
def div2W (wU a : Bits) : Bits := padW wU (padW wU a).tail
lemma div2W_len (wU a : Bits) : (div2W wU a).length = wU.length := q19 wU _
lemma div2W_val (wU a : Bits) : val (div2W wU a) = (val a % 2 ^ wU.length) / 2 := by
  dsimp only [div2W]
  have hlen : (padW wU a).tail.length ≤ wU.length := by
    rw [length_tail, q19]; omega
  rw [q30 wU _ hlen, val_tail_eq_div2, q26]
lemma cpt_div2W {uw ua : Bits → Bits} (hw : CPTs uw) (ha : CPTs ua) :
    CPTs (fun s => div2W (uw s) (ua s)) :=
  q13 hw (cpt_comp (q13 hw ha) cpt_tail)
def mod2W (wU a : Bits) : Bits := padW wU (q17 a)
lemma mod2W_len (wU a : Bits) : (mod2W wU a).length = wU.length := q19 wU _
lemma mod2W_val (wU a : Bits) (hw : 1 ≤ wU.length) : val (mod2W wU a) = val a % 2 := by
  dsimp only [mod2W]
  cases a with
  | nil =>
    have : q17 [] = [] := rfl
    rw [this, q26]; simp [val]
  | cons b r =>
    have hq : q17 (b :: r) = if b then [true] else [] := by cases b <;> rfl
    rw [hq]
    cases b <;> (simp_all [q26, val] <;> omega)
lemma cpt_mod2W {uw ua : Bits → Bits} (hw : CPTs uw) (ha : CPTs ua) :
    CPTs (fun s => mod2W (uw s) (ua s)) :=
  q13 hw (cpt_comp ha q35)
lemma filter_id_nil_iff (l : Bits) : l.filter id = [] ↔ val l = 0 := by
  induction l <;> (simp_all [val])
def nzFlag (x : Bits) : Bits := q49 x
lemma nzFlag_nil_iff (x : Bits) : nzFlag x = [] ↔ val x = 0 := filter_id_nil_iff x
lemma cpt_nzFlag {ux : Bits → Bits} (hx : CPTs ux) :
    CPTs (fun s => nzFlag (ux s)) := cpt_comp hx q150
def eqW (wU a b : Bits) : Bits :=
  padW wU (sel (nzFlag (subW wU a b)) [true] [])
section
variable (wU a b : Bits)
lemma eqW_len : (eqW wU a b).length = wU.length := q19 wU _
lemma val_subW_zero_iff
    (ha : val a < 2 ^ wU.length) (hb : val b < 2 ^ wU.length) :
    val (subW wU a b) = 0 ↔ val a = val b := by
  constructor
  · intro eq
    have rel := subW_add_mod wU a b
    simpa [eq,mod_eq_of_lt ha,mod_eq_of_lt hb] using rel.symm
  · intro eq
    rw [q83 _ _ _ ha eq.ge,eq,Nat.sub_self]
lemma eqW_val (hw : 1 ≤ wU.length)
    (ha : val a < 2 ^ wU.length) (hb : val b < 2 ^ wU.length) :
    val (eqW wU a b) = if val a = val b then 1 else 0 := by
  dsimp only [eqW]
  by_cases he : val a = val b
  · simp_all [nzFlag_nil_iff, val_subW_zero_iff, sel, q30, val]
  · have hne : nzFlag (subW wU a b) ≠ [] := fun h =>
      he ((val_subW_zero_iff wU a b ha hb).mp ((nzFlag_nil_iff _).mp h))
    simp [sel, hne, he]
    rw [q26]; simp [val]
end
lemma cpt_eqW {uw ua ub : Bits → Bits} (hw : CPTs uw) (ha : CPTs ua) (hb : CPTs ub) :
    CPTs (fun s => eqW (uw s) (ua s) (ub s)) :=
  q13 hw (cpt_sel (cpt_nzFlag (q148 hw ha hb)) (cpt_const [true]) (cpt_const []))
def ltW (wU a b : Bits) : Bits :=
  let w1 := true :: wU
  let d := subW w1 a b
  padW wU (dropN' wU d)
lemma ltW_len (wU a b : Bits) : (ltW wU a b).length = wU.length := q19 wU _
lemma val_drop_eq_div (k : ℕ) (l : Bits) (hk : k ≤ l.length) :
    val (l.drop k) = val l / 2 ^ k := by
  have hv := congrArg val (take_append_drop k l)
  rw [q58, length_take, Nat.min_eq_left hk] at hv
  have hlt : val (l.take k) < 2 ^ k := by
    have := q124 (l.take k)
    rwa [length_take, Nat.min_eq_left hk] at this
  rw [← hv, Nat.add_mul_div_left _ _ (two_pow_pos k), div_eq_of_lt hlt, zero_add]
lemma ltW_val (wU a b : Bits) (hw : 1 ≤ wU.length)
    (ha : val a < 2 ^ wU.length) (hb : val b < 2 ^ wU.length) :
    val (ltW wU a b) = if val a < val b then 1 else 0 := by
  let M := 2 ^ wU.length
  let wide := true :: wU
  let diff := subW wide a b
  have len : diff.length = wU.length + 1 := q63 wide a b
  have ww : 2 ^ wide.length = M+M := by simp [wide,M,pow_succ,Nat.mul_two]
  have dropLen : (dropN' wU diff).length = 1 := by rw [q40,length_drop,len]; omega
  change val (padW wU (dropN' wU diff)) = _
  rw [q30 wU _ (dropLen ▸ hw),q40,val_drop_eq_div _ _ (by omega)]
  have bound : val diff < M+M := by rw [← ww,← q63 wide a b]; exact q124 diff
  have sum := subW_add_mod wide a b
  change (val diff + val b) % 2^wide.length = val a % 2^wide.length at sum
  change val a < M at ha
  change val b < M at hb
  rw [ww,mod_eq_of_lt (by omega : val a < M+M)] at sum
  by_cases h : val a < val b
  · rw [if_pos h]
    have high : M ≤ val diff := by
      by_contra! low
      rw [mod_eq_of_lt (by omega)] at sum
      omega
    exact Nat.div_eq_of_lt_le (by simpa using high) (by simpa [Nat.two_mul] using bound)
  · rw [if_neg h]
    apply Nat.div_eq_of_lt
    have sub := q83 wide a b (by rw [ww]; omega) (by omega)
    change val diff = _ at sub
    omega
lemma cpt_ltW {uw ua ub : Bits → Bits} (hw : CPTs uw) (ha : CPTs ua) (hb : CPTs ub) :
    CPTs (fun s => ltW (uw s) (ua s) (ub s)) := by
  have hw1 := cpt_app2 (cpt_const [true]) hw
  have hd := q148 hw1 ha hb
  exact q13 hw (cpt_dropN' hw hd)
def tsubW (wU a b : Bits) : Bits :=
  sel (nzFlag (ltW wU a b)) (subW wU a b) (blank wU)
lemma tsubW_len (wU a b : Bits) : (tsubW wU a b).length = wU.length := by
  dsimp only [tsubW, sel]; split_ifs; exact q63 wU a b; exact q33 wU
lemma tsubW_val (wU a b : Bits) (hw : 1 ≤ wU.length)
    (ha : val a < 2 ^ wU.length) (hb : val b < 2 ^ wU.length) :
    val (tsubW wU a b) = val a - val b := by
  dsimp only [tsubW, sel]
  by_cases hlt : val a < val b <;> (grind only [nzFlag, ltW, nzFlag_nil_iff, ltW_val, q37, q83])
lemma cpt_tsubW {uw ua ub : Bits → Bits} (hw : CPTs uw) (ha : CPTs ua) (hb : CPTs ub) :
    CPTs (fun s => tsubW (uw s) (ua s) (ub s)) :=
  cpt_sel (cpt_nzFlag (cpt_ltW hw ha hb)) (q148 hw ha hb) (cpt_comp hw cpt_blank)
def pow2SubW (wU : Bits) (k : ℕ) : Bits :=
  let pre := dropN' (un k) wU
  padW wU (blank pre ++ [true])
lemma pow2SubW_len (wU : Bits) (k : ℕ) : (pow2SubW wU k).length = wU.length := q19 wU _
lemma pow2SubW_val (wU : Bits) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ wU.length) :
    val (pow2SubW wU k) = 2 ^ (wU.length - k) := by
  dsimp only [pow2SubW]
  have hpl : (dropN' (un k) wU).length = wU.length - k := by
    rw [q40, length_drop, b4]
  have hlen : (blank (dropN' (un k) wU) ++ [true]).length ≤ wU.length := by
    rw [length_append, q33, hpl, List.length_singleton]; omega
  rw [q30 wU _ hlen, q58, q37, q33, hpl]
  simp [val]
lemma cpt_pow2SubW {uw : Bits → Bits} (hw : CPTs uw) (k : ℕ) :
    CPTs (fun s => pow2SubW (uw s) k) :=
  q13 hw (cpt_app2 (cpt_comp (cpt_dropN' (cpt_const (un k)) hw) cpt_blank) (cpt_const [true]))
def encWord (B x : ℕ) : Bits := natW (un B) (un x)
lemma encWord_branch {P : Prop} [Decidable P] {B x y : ℕ} :
    (if P then encWord B x else encWord B y) = encWord B (if P then x else y) := by
  split <;> rfl
lemma encWord_len (B x : ℕ) : (encWord B x).length = B := by
  unfold encWord; rw [q54,b4]
lemma encWord_val (B x : ℕ) : val (encWord B x) = x % 2 ^ B := by
  unfold encWord; rw [q114,b4,b4]
lemma encWord_val_of_lt (B x : ℕ) (h : x < 2 ^ B) : val (encWord B x) = x := by
  rw [encWord_val, mod_eq_of_lt h]
lemma word_ext_of_val {k : ℕ} {a b : Bits}
    (ha : a.length = k) (hb : b.length = k) (hv : val a = val b) : a = b := by
  induction k generalizing a b with
  | zero => cases a <;> cases b <;> simp_all
  | succ k ih =>
    cases a with
    | nil => simp at ha
    | cons ba ra =>
      cases b with
      | nil => simp at hb
      | cons bb rb =>
        simp [val] at hv
        have hba : ba = bb := by cases ba <;> cases bb <;> simp at hv ⊢ <;> omega
        subst hba
        exact congrArg (ba :: ·) (ih (by simpa using ha) (by simpa using hb) (by omega))
lemma padW_eq_encWord (wU l : Bits) : padW wU l = encWord wU.length (val l) :=
  word_ext_of_val (q19 wU l) (encWord_len wU.length (val l)) (by rw [q26, encWord_val])
lemma eq_encWord_of_len_val {B x : ℕ} {l : Bits}
    (hl : l.length = B) (hv : val l = x % 2 ^ B) : l = encWord B x :=
  word_ext_of_val hl (encWord_len B x) (by rw [hv, encWord_val])
lemma encWord_zero (B : ℕ) : encWord B 0 = blank (un B) :=
  word_ext_of_val (encWord_len B 0) (by rw [q33, b4]) (by rw [encWord_val, Nat.zero_mod, q37])
lemma addEncoded (B x y : ℕ) : addW (un B) (encWord B x) (encWord B y) = encWord B (x+y) :=
  eq_encWord_of_len_val (by rw [q36,b4]) (by simp [q205,encWord_val])
lemma rowOffsetEncoded (B x n : ℕ) :
    rowOffsetWord (un B) (encWord B x) (un n) = encWord B (x*n) := by
  let fixed := pairB (un B) (encWord B x)
  have run (k : ℕ) : rowAdvance^[k] (pairB fixed (blank (un B))) =
      pairB fixed (encWord B (x*k)) := by
    induction k with
    | zero => simp [encWord_zero]
    | succ k ih =>
      rw [iterate_succ_apply',ih]
      simp only [rowAdvance,fixed,unpairB_pairB,addEncoded,Nat.mul_succ]
  change (unpairB (rowAdvance^[(un n).length] (pairB fixed (blank (un B))))).2 = _
  rw [b4,run n,unpairB_pairB]
def encArr (B : ℕ) (xs : List ℕ) : Bits := xs.flatMap (encWord B)
lemma encArr_len (B : ℕ) (xs : List ℕ) : (encArr B xs).length = xs.length * B := by
  simp_all [encArr, encWord_len]
lemma encArr_nil (B : ℕ) : encArr B [] = [] := rfl
lemma encArr_cons (B x : ℕ) (r : List ℕ) : encArr B (x :: r) = encWord B x ++ encArr B r := rfl
lemma encArr_append (B : ℕ) (a b : List ℕ) : encArr B (a ++ b) = encArr B a ++ encArr B b :=
  flatMap_append
def indexStep (y : Bits) : Bits :=
  let cap := (unpairB y).1
  let bits := (unpairB (unpairB y).2).1
  let acc := (unpairB (unpairB y).2).2
  pairB cap (pairB bits.tail (takeN cap (acc ++ acc ++ q17 bits)))
def boundedIndex (cap bits : Bits) : Bits :=
  (unpairB (unpairB (indexStep^[bits.length] (pairB cap (pairB bits.reverse [])))).2).2
lemma cpt_boundedIndex {u i : Bits → Bits} (hu : CPTs u) (hi : CPTs i) :
    CPTs (fun s => boundedIndex (u s) (i s)) := by
  have b := cpt_c cpt_unpairB2 cpt_unpairB1
  have a := cpt_c cpt_unpairB2 cpt_unpairB2
  have step := cpt_pairB2 cpt_unpairB1
    (cpt_pairB2 (cpt_c b cpt_tail) (q24 cpt_unpairB1 (cpt_app2 (cpt_app2 a a) (cpt_c b q35))))
  have len (y) : (indexStep y).length ≤ y.length+2*(unpairB y).1.length+2 := by
    simp only [indexStep,q7,q12,length_take,length_tail]
    have := q0 y
    have := q0 (unpairB y).2
    omega
  have init := cpt_pairB2 hu (cpt_pairB2 (cpt_c hi q157) (cpt_const []))
  exact cpt_c (cpt_c (q18 2 step (fun _ => by simp [unpairB_pairB]) len hi init)
    cpt_unpairB2) cpt_unpairB2
lemma boundedIndex_length (cap bits : Bits) :
    (boundedIndex cap bits).length = min cap.length (val bits) := by
  have scan (xs rest : Bits) : ∃ acc : Bits, acc.length = min cap.length (val xs) ∧
      indexStep^[xs.length] (pairB cap (pairB (xs.reverse ++ rest) [])) = pairB cap (pairB rest acc) := by
    induction xs generalizing rest with
    | nil => exact ⟨[],by simp [val],rfl⟩
    | cons b xs ih =>
      obtain ⟨acc,h,eq⟩ := ih (b::rest)
      simp [List.reverse_cons,append_assoc,
        iterate_succ_apply',eq,indexStep,unpairB_pairB,tail_cons]
      refine ⟨_,?_,rfl⟩
      cases b <;> simp [q12,q17,val,h] <;> omega
  obtain ⟨acc,h,eq⟩ := scan bits []
  simpa [boundedIndex,append_nil,unpairB_pairB] using
    (congrArg (fun y => (unpairB (unpairB y).2).2.length) eq).trans (by simp [unpairB_pairB,h])
def arrayOffset (w cap idx : Bits) := mulU (boundedIndex cap idx) w
def getArr (w cap arr idx : Bits) := padW w (dropN' (arrayOffset w cap idx) arr)
lemma cpt_getArr {uw um ua ui : Bits → Bits}
    (hw : CPTs uw) (hm : CPTs um) (ha : CPTs ua) (hi : CPTs ui) :
    CPTs (fun s => getArr (uw s) (um s) (ua s) (ui s)) :=
  q13 hw (cpt_dropN' (q42 (cpt_boundedIndex hm hi) hw) ha)
def setArr (w cap arr idx value : Bits) :=
  let offset := arrayOffset w cap idx
  let tail := dropN' offset arr
  takeN offset arr ++ takeN (takeN w tail) (padW w value) ++ dropN' w tail
lemma cpt_setArr {uw um ua ui uv : Bits → Bits}
    (hw : CPTs uw) (hm : CPTs um) (ha : CPTs ua) (hi : CPTs ui) (hv : CPTs uv) :
    CPTs (fun s => setArr (uw s) (um s) (ua s) (ui s) (uv s)) := by
  have offset := q42 (cpt_boundedIndex hm hi) hw
  have tail := cpt_dropN' offset ha
  exact cpt_app2 (cpt_app2 (q24 offset ha) (q24 (q24 hw tail) (q13 hw hv))) (cpt_dropN' hw tail)
private lemma array_parts (B : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < 2^B) :
    let off := arrayOffset (un B) (un xs.length) (encWord B i)
    takeN off (encArr B xs) = encArr B (xs.take i) ∧ dropN' off (encArr B xs) = encArr B (xs.drop i) := by
  have split := encArr_append B (xs.take i) (xs.drop i)
  simp at split
  have size : (encArr B (xs.take i)).length = min xs.length i * B := by
    simp [encArr_len,Nat.min_comm]
  dsimp only
  have offset_length : (arrayOffset (un B) (un xs.length) (encWord B i)).length = min xs.length i * B := by
    simp [arrayOffset,mulU,boundedIndex_length,encWord_val_of_lt B i hi]
  rw [q12,q40,offset_length,split]
  simp_all
private lemma read_suffix (B : ℕ) (xs : List ℕ) (i : ℕ) :
    padW (un B) (encArr B (xs.drop i)) = encWord B (xs.getD i 0) := by
  induction xs generalizing i with
  | nil =>
    simp [encArr,padW,encWord_zero,q12,q33]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp_all [encArr_cons, padW, q12, encWord_len]
    | succ i => exact ih i
lemma getArr_spec (B : ℕ) (xs : List ℕ) (idx : ℕ) (hidx : idx < 2 ^ B) :
    getArr (un B) (un xs.length) (encArr B xs) (encWord B idx) = encWord B (xs.getD idx 0) := by
  rw [getArr,(array_parts B xs idx hidx).2,read_suffix]
private lemma patch_suffix (B v : ℕ) (xs : List ℕ) (i : ℕ) :
    let tail := encArr B (xs.drop i)
    encArr B (xs.take i) ++ takeN (takeN (un B) tail) (encWord B v) ++ dropN' (un B) tail =
      encArr B (xs.set i v) := by
  induction xs generalizing i with
  | nil => simp [encArr,q12,q40]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp_all [encArr_nil, encArr_cons, q12, q40, encWord_len]
    | succ i =>
      simp_all [encArr_cons, encWord]
lemma setArr_spec (B : ℕ) (xs : List ℕ) (idx v : ℕ) (hidx : idx < 2 ^ B) :
    setArr (un B) (un xs.length) (encArr B xs) (encWord B idx) (encWord B v) =
      encArr B (xs.set idx v) := by
  have word : padW (un B) (encWord B v) = encWord B v := by
    rw [padW,q12,b4,take_left' (encWord_len B v)]
  rw [setArr,(array_parts B xs idx hidx).1,(array_parts B xs idx hidx).2,word]
  exact patch_suffix B v xs idx
def clampLen (ref out : Bits) : Bits :=
  sel (dropN' ref out) out ref
lemma clampLen_le (ref out : Bits) : (clampLen ref out).length ≤ ref.length := by
  dsimp only [clampLen, sel]
  by_cases h : dropN' ref out = []
  · rw [if_pos h]
    simp [q40] at h
    exact h
  · rw [if_neg h]
lemma clampLen_eq_of_le (ref out : Bits) (h : out.length ≤ ref.length) :
    clampLen ref out = out := by
  simp_all [clampLen, sel, dropN']
lemma cpt_clampLen {ur uo : Bits → Bits} (hr : CPTs ur) (ho : CPTs uo) :
    CPTs (fun s => clampLen (ur s) (uo s)) :=
  cpt_sel (cpt_dropN' hr ho) ho hr
def encVec : ∀ {k : ℕ}, (Fin k → Bits) → Bits
  | 0, _ => []
  | _ + 1, f => pairB (f 0) (encVec (fun i => f i.succ))
def getVec : ∀ {k : ℕ}, Fin k → Bits → Bits
  | _ + 1, ⟨0, _⟩, s => (unpairB s).1
  | _ + 1, ⟨i + 1, hi⟩, s => getVec ⟨i, lt_of_succ_lt_succ hi⟩ (unpairB s).2
def setVec : ∀ {k : ℕ}, Fin k → Bits → Bits → Bits
  | _ + 1, ⟨0, _⟩, v, s => pairB v (unpairB s).2
  | _ + 1, ⟨i + 1, hi⟩, v, s => pairB (unpairB s).1 (setVec ⟨i, lt_of_succ_lt_succ hi⟩ v (unpairB s).2)
lemma getVec_encVec : ∀ {k : ℕ} (i : Fin k) (f : Fin k → Bits),
    getVec i (encVec f) = f i
  | _ + 1, ⟨0, _⟩, f => by simp only [encVec, getVec, unpairB_pairB]; rfl
  | _ + 1, ⟨i + 1, hi⟩, f => by
    simp only [encVec, getVec, unpairB_pairB]
    solve_by_elim [getVec_encVec]
lemma setVec_encVec : ∀ {k : ℕ} (i : Fin k) (v : Bits) (f : Fin k → Bits),
    setVec i v (encVec f) = encVec (update f i v)
  | n + 1, ⟨0, _⟩, v, f => by
    simp only [encVec, setVec, unpairB_pairB]
    refine congrArg₂ pairB (by simp) (congrArg encVec ?_)
    funext j; simp [update,Fin.succ_ne_zero]
  | n + 1, ⟨i + 1, hi⟩, v, f => by
    let j : Fin n := ⟨i, lt_of_succ_lt_succ hi⟩
    simp only [encVec,setVec,unpairB_pairB]
    rw [setVec_encVec ⟨i,lt_of_succ_lt_succ hi⟩ v (fun k => f k.succ)]
    change pairB (f 0) (encVec (update (Fin.tail f) j v)) =
      pairB (update f j.succ v 0) (encVec (Fin.tail (update f j.succ v)))
    rw [update_of_ne (Fin.succ_ne_zero j).symm,Fin.tail_update_succ]
lemma encVec_len_eq : ∀ {k : ℕ} {f g : Fin k → Bits},
    (∀ i, (f i).length = (g i).length) → (encVec f).length = (encVec g).length
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp [encVec, q7]
    rw [h 0, encVec_len_eq (fun i => h i.succ)]
lemma cpt_getVec : ∀ {k : ℕ} (i : Fin k), CPTs (getVec i)
  | _ + 1, ⟨0, _⟩ => q39 cpt_unpairB1
  | _ + 1, ⟨i + 1, hi⟩ => q39 (cpt_c cpt_unpairB2 (cpt_getVec ⟨i, lt_of_succ_lt_succ hi⟩))
lemma cpt_setVec : ∀ {k : ℕ} (i : Fin k) {uv us : Bits → Bits},
    CPTs uv → CPTs us → CPTs (fun s => setVec i (uv s) (us s))
  | _ + 1, ⟨0, _⟩, _, _, hv, hs => cpt_pairB2 hv (cpt_c hs cpt_unpairB2)
  | _ + 1, ⟨i + 1, hi⟩, _, _, hv, hs =>
    cpt_pairB2 (cpt_c hs cpt_unpairB1)
      (cpt_setVec ⟨i, lt_of_succ_lt_succ hi⟩ hv (cpt_c hs cpt_unpairB2))
structure Ctx where
  B : ℕ
  N : ℕ
structure CtxValid (ctx : Ctx) : Prop where
  hB : 16 ≤ ctx.B
  hN : 1 ≤ ctx.N
  h4N : 4 * ctx.N + 4 < 2 ^ ctx.B
  hN2 : ctx.N * ctx.N + 2 < 2 ^ ctx.B
def Ctx.valid (ctx : Ctx) : Prop := CtxValid ctx
def Ctx.offset (ctx : Ctx) : ℕ := 2 ^ (ctx.B - 3)
def Ctx.twoOffset (ctx : Ctx) : ℕ := 2 ^ (ctx.B - 2)
section
variable {ctx : Ctx} (h : CtxValid ctx)
include h
lemma CtxValid.B_pos : 1 ≤ ctx.B := by have := h.hB; omega
lemma CtxValid.N_lt : ctx.N < 2 ^ ctx.B := by have := h.h4N; omega
lemma CtxValid.twoN_lt : 2 * ctx.N < 2 ^ ctx.B := by have := h.h4N; omega
lemma CtxValid.fourN_lt : 4 * ctx.N + 4 < 2 ^ ctx.B := h.h4N
lemma CtxValid.N2_lt : ctx.N * ctx.N < 2 ^ ctx.B := by have := h.hN2; omega
lemma CtxValid.twoOffset_eq : ctx.twoOffset = 2 * ctx.offset := by
  dsimp only [Ctx.twoOffset, Ctx.offset]
  have h1 : ctx.B - 2 = (ctx.B - 3) + 1 := by have := h.hB; omega
  rw [h1, pow_succ]; ring
lemma CtxValid.one_lt : 1 < 2 ^ ctx.B := by
  have := pow_le_pow_right (by omega : 1 ≤ 2) h.B_pos; omega
end
inductive BoundTag where
  | bN
  | b2N
  | b4N
  | bN2
  deriving DecidableEq
def BoundTag.val (ctx : Ctx) : BoundTag → ℕ
  | .bN => ctx.N
  | .b2N => 2 * ctx.N
  | .b4N => 4 * ctx.N + 4
  | .bN2 => ctx.N * ctx.N
lemma BoundTag.val_lt {ctx : Ctx} (h : CtxValid ctx) (t : BoundTag) : t.val ctx < 2 ^ ctx.B := by
  cases t
  · exact h.N_lt
  · exact h.twoN_lt
  · exact h.fourN_lt
  · exact h.N2_lt
def encCtx (ctx : Ctx) : Bits :=
  pairB (un ctx.B) (pairB (un ctx.N) (pairB (un (2 * ctx.N)) (pairB (un (4 * ctx.N + 4)) (un (ctx.N * ctx.N)))))
def ctxW (c : Bits) : Bits := (unpairB c).1
def ctxWire : BoundTag → Bits → Bits
  | .bN, c => (unpairB (unpairB c).2).1
  | .b2N, c => (unpairB (unpairB (unpairB c).2).2).1
  | .b4N, c => (unpairB (unpairB (unpairB (unpairB c).2).2).2).1
  | .bN2, c => (unpairB (unpairB (unpairB (unpairB c).2).2).2).2
lemma ctxW_encCtx (ctx : Ctx) : ctxW (encCtx ctx) = un ctx.B := by
  simp only [ctxW, encCtx, unpairB_pairB]
lemma ctxWire_encCtx (t : BoundTag) (ctx : Ctx) : ctxWire t (encCtx ctx) = un (t.val ctx) := by
  cases t <;> simp only [ctxWire, encCtx, BoundTag.val, unpairB_pairB]
lemma cpt_ctxW : CPTs ctxW := cpt_unpairB1
lemma cpt_ctxWire (t : BoundTag) : CPTs (ctxWire t) := by
  cases t
  · exact q39 (cpt_c cpt_unpairB2 cpt_unpairB1)
  · exact q39 (cpt_c (cpt_c cpt_unpairB2 cpt_unpairB2) cpt_unpairB1)
  · exact q39 (cpt_c (cpt_c (cpt_c cpt_unpairB2 cpt_unpairB2) cpt_unpairB2) cpt_unpairB1)
  · exact q39 (cpt_c (cpt_c (cpt_c cpt_unpairB2 cpt_unpairB2) cpt_unpairB2) cpt_unpairB2)
def ArrTag (id : Fin 17) : BoundTag :=
  match id.1 with
  | 0 => .bN2
  | 1 => .bN2
  | 2 => .bN
  | 3 => .bN
  | 4 => .bN
  | 5 => .bN
  | 6 => .bN
  | 7 => .bN
  | 8 => .bN2
  | 9 => .bN2
  | 10 => .bN2
  | 11 => .bN2
  | 12 => .b2N
  | 13 => .b2N
  | 14 => .b2N
  | 15 => .b2N
  | _ => .bN
structure State where
  reg : Fin 8 → ℕ
  arr : Fin 17 → List ℕ
section
variable (ctx : Ctx) (st : State)
def WellFormed : Prop :=
  CtxValid ctx ∧
  (∀ r : Fin 8, st.reg r < 2 ^ ctx.B) ∧
  (∀ a : Fin 17, (st.arr a).length = (ArrTag a).val ctx ∧ ∀ x ∈ st.arr a, x < 2 ^ ctx.B)
def encState : Bits :=
  pairB (encVec (fun r : Fin 8 => encWord ctx.B (st.reg r)))
        (encVec (fun a : Fin 17 => encArr ctx.B (st.arr a)))
def encAll : Bits :=
  pairB (encCtx ctx) (encState ctx st)
def encEnv (a b c : ℕ) : Bits :=
  pairB (encAll ctx st) (pairB (encWord ctx.B a) (pairB (encWord ctx.B b) (encWord ctx.B c)))
end
lemma encAll_len_eq {ctx : Ctx} {s1 s2 : State} (h1 : WellFormed ctx s1) (h2 : WellFormed ctx s2) :
    (encAll ctx s1).length = (encAll ctx s2).length := by
  dsimp only [encAll, encState]
  rw [q7, q7, q7, q7]
  have hr : (encVec (fun r : Fin 8 => encWord ctx.B (s1.reg r))).length =
            (encVec (fun r : Fin 8 => encWord ctx.B (s2.reg r))).length :=
    encVec_len_eq (fun r => by rw [encWord_len, encWord_len])
  have ha : (encVec (fun a : Fin 17 => encArr ctx.B (s1.arr a))).length =
            (encVec (fun a : Fin 17 => encArr ctx.B (s2.arr a))).length :=
    encVec_len_eq (fun a => by rw [encArr_len, encArr_len, (h1.2.2 a).1, (h2.2.2 a).1])
  rw [hr, ha]
abbrev StateOp := Ctx → State → State
abbrev EVal := Ctx → State → ℕ → ℕ → ℕ → ℕ
abbrev EBool := Ctx → State → ℕ → ℕ → ℕ → Bool
def IsCptExpr (f : EVal) : Prop :=
  ∃ g : Bits → Bits, CPTs g ∧
    ∀ ctx st a b c, WellFormed ctx st → a < 2 ^ ctx.B → b < 2 ^ ctx.B → c < 2 ^ ctx.B →
      f ctx st a b c < 2 ^ ctx.B ∧ g (encEnv ctx st a b c) = encWord ctx.B (f ctx st a b c)
def IsCptBool (p : EBool) : Prop :=
  IsCptExpr (fun ctx st a b c => if p ctx st a b c then 1 else 0)
section
variable (e : Bits)
def envAll : Bits := (unpairB e).1
def envCtx : Bits := (unpairB (unpairB e).1).1
def envW : Bits := ctxW (envCtx e)
def envSt : Bits := (unpairB (unpairB e).1).2
def envRegs : Bits := (unpairB (envSt e)).1
def envArrs : Bits := (unpairB (envSt e)).2
def envA : Bits := (unpairB (unpairB e).2).1
def envB : Bits := (unpairB (unpairB (unpairB e).2).2).1
def envC : Bits := (unpairB (unpairB (unpairB e).2).2).2
end
lemma cpt_envAll : CPTs envAll := cpt_unpairB1
lemma cpt_envCtx : CPTs envCtx := q39 (cpt_c cpt_unpairB1 cpt_unpairB1)
lemma cpt_envW : CPTs envW := q39 (cpt_c cpt_envCtx cpt_ctxW)
lemma cpt_envSt : CPTs envSt := q39 (cpt_c cpt_unpairB1 cpt_unpairB2)
lemma cpt_envRegs : CPTs envRegs := q39 (cpt_c cpt_envSt cpt_unpairB1)
lemma cpt_envArrs : CPTs envArrs := q39 (cpt_c cpt_envSt cpt_unpairB2)
lemma cpt_envA : CPTs envA := q39 (cpt_c cpt_unpairB2 cpt_unpairB1)
lemma cpt_envB : CPTs envB := q39 (cpt_c (cpt_c cpt_unpairB2 cpt_unpairB2) cpt_unpairB1)
lemma cpt_envC : CPTs envC := q39 (cpt_c (cpt_c cpt_unpairB2 cpt_unpairB2) cpt_unpairB2)
section
variable (ctx : Ctx) (st : State) (a b c : ℕ)
lemma envAll_encEnv :
    envAll (encEnv ctx st a b c) = encAll ctx st := by simp only [encEnv, envAll, unpairB_pairB]
lemma envCtx_encEnv :
    envCtx (encEnv ctx st a b c) = encCtx ctx := by simp only [encEnv, encAll, envCtx, unpairB_pairB]
lemma envW_encEnv :
    envW (encEnv ctx st a b c) = un ctx.B := by rw [envW, envCtx_encEnv, ctxW_encCtx]
lemma envSt_encEnv :
    envSt (encEnv ctx st a b c) = encState ctx st := by simp only [encEnv, encAll, envSt, unpairB_pairB]
lemma envRegs_encEnv :
    envRegs (encEnv ctx st a b c) = encVec (fun r : Fin 8 => encWord ctx.B (st.reg r)) := by
  rw [envRegs, envSt_encEnv, encState, unpairB_pairB]
lemma envArrs_encEnv :
    envArrs (encEnv ctx st a b c) = encVec (fun id : Fin 17 => encArr ctx.B (st.arr id)) := by
  rw [envArrs, envSt_encEnv, encState, unpairB_pairB]
lemma envA_encEnv :
    envA (encEnv ctx st a b c) = encWord ctx.B a := by simp only [encEnv, envA, unpairB_pairB]
lemma envB_encEnv :
    envB (encEnv ctx st a b c) = encWord ctx.B b := by simp only [encEnv, envB, unpairB_pairB]
lemma envC_encEnv :
    envC (encEnv ctx st a b c) = encWord ctx.B c := by simp only [encEnv, envC, unpairB_pairB]
end
lemma IsCptExpr.of_eq {f f' : EVal} (hf : IsCptExpr f)
    (heq : ∀ ctx st a b c, WellFormed ctx st → a < 2 ^ ctx.B → b < 2 ^ ctx.B → c < 2 ^ ctx.B →
      f ctx st a b c = f' ctx st a b c) : IsCptExpr f' := by
  obtain ⟨g, hg, hspec⟩ := hf
  exact ⟨g, hg, fun ctx st a b c hwf ha hb hc => by
    rw [← heq ctx st a b c hwf ha hb hc]; exact hspec ctx st a b c hwf ha hb hc⟩
lemma IsCptExpr.const (k : ℕ) (hk : k < 2 ^ 16) :
    IsCptExpr (fun _ _ _ _ _ => k) := by
  refine ⟨fun e => natW (envW e) (un k), q50 cpt_envW (cpt_const (un k)), ?_⟩
  intro ctx st a b c hwf _ _ _
  have hkB := lt_of_lt_of_le hk (pow_le_pow_right (by omega) hwf.1.hB)
  refine ⟨hkB, ?_⟩
  dsimp only; rw [envW_encEnv]; rfl
lemma IsCptExpr.tagVal (t : BoundTag) :
    IsCptExpr (fun ctx _ _ _ _ => t.val ctx) := by
  refine ⟨fun e => natW (envW e) (ctxWire t (envCtx e)),
    q50 cpt_envW (cpt_c cpt_envCtx (cpt_ctxWire t)), ?_⟩
  intro ctx st a b c hwf _ _ _
  refine ⟨(t.val_lt hwf.1), ?_⟩
  dsimp only; rw [envW_encEnv, envCtx_encEnv, ctxWire_encCtx]
  apply eq_encWord_of_len_val (by rw [q54, b4])
  rw [q114, b4, b4]
lemma zeroExpr : IsCptExpr (fun _ _ _ _ _ => 0) := IsCptExpr.const 0 (by omega)
lemma oneExpr : IsCptExpr (fun _ _ _ _ _ => 1) := IsCptExpr.const 1 (by omega)
lemma twoExpr : IsCptExpr (fun _ _ _ _ _ => 2) := IsCptExpr.const 2 (by omega)
lemma sizeExpr : IsCptExpr (fun c _ _ _ _ => BoundTag.bN.val c) := IsCptExpr.tagVal .bN
lemma twiceSizeExpr : IsCptExpr (fun c _ _ _ _ => BoundTag.b2N.val c) := IsCptExpr.tagVal .b2N
lemma IsCptExpr.powerBelowWidth (k : ℕ) (nonzero : 0 < k) (small : k ≤ 16) :
    IsCptExpr (fun ctx _ _ _ _ => 2 ^ (ctx.B-k)) := by
  refine ⟨fun e => pow2SubW (envW e) k, cpt_pow2SubW cpt_envW k, ?_⟩
  intro ctx st a b c hwf _ _ _
  have width := hwf.1.hB
  have fits : 2^(ctx.B-k) < 2^ctx.B := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨fits, ?_⟩
  dsimp only; rw [envW_encEnv]
  apply eq_encWord_of_len_val (by rw [pow2SubW_len,b4])
  rw [pow2SubW_val _ k nonzero (by rw [b4]; omega),b4,mod_eq_of_lt fits]
lemma IsCptExpr.offset : IsCptExpr (fun ctx _ _ _ _ => ctx.offset) :=
  IsCptExpr.powerBelowWidth 3 (by decide) (by decide)
lemma IsCptExpr.twoOffset : IsCptExpr (fun ctx _ _ _ _ => ctx.twoOffset) :=
  IsCptExpr.powerBelowWidth 2 (by decide) (by decide)
lemma IsCptExpr.argA : IsCptExpr (fun _ _ a _ _ => a) :=
  ⟨envA, cpt_envA, fun ctx st a b c _ ha _ _ => ⟨ha, envA_encEnv ctx st a b c⟩⟩
lemma IsCptExpr.argB : IsCptExpr (fun _ _ _ b _ => b) :=
  ⟨envB, cpt_envB, fun ctx st a b c _ _ hb _ => ⟨hb, envB_encEnv ctx st a b c⟩⟩
lemma IsCptExpr.argC : IsCptExpr (fun _ _ _ _ c => c) :=
  ⟨envC, cpt_envC, fun ctx st a b c _ _ _ hc => ⟨hc, envC_encEnv ctx st a b c⟩⟩
lemma IsCptExpr.reg (r : Fin 8) : IsCptExpr (fun _ st _ _ _ => st.reg r) := by
  refine ⟨fun e => getVec r (envRegs e), cpt_c cpt_envRegs (cpt_getVec r), ?_⟩
  intro ctx st a b c hwf _ _ _
  refine ⟨hwf.2.1 r, ?_⟩
  dsimp only; rw [envRegs_encEnv, getVec_encVec]
lemma IsCptExpr.arr (id : Fin 17) {idxE : EVal} (hidx : IsCptExpr idxE) :
    IsCptExpr (fun ctx st a b c => (st.arr id).getD (idxE ctx st a b c) 0) := by
  obtain ⟨gi, hgi, hspec⟩ := hidx
  refine ⟨fun e => getArr (envW e) (ctxWire (ArrTag id) (envCtx e)) (getVec id (envArrs e)) (gi e),
    cpt_getArr cpt_envW (cpt_c cpt_envCtx (cpt_ctxWire (ArrTag id)))
      (cpt_c cpt_envArrs (cpt_getVec id)) hgi, ?_⟩
  intro ctx st a b c hwf ha hb hc
  obtain ⟨hilt, hieq⟩ := hspec ctx st a b c hwf ha hb hc
  have hlen := (hwf.2.2 id).1
  have hgd_lt : (st.arr id).getD (idxE ctx st a b c) 0 < 2 ^ ctx.B := by
    by_cases h : idxE ctx st a b c < (st.arr id).length
    · rw [getD_eq_getElem _ _ h]
      exact (hwf.2.2 id).2 _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  refine ⟨hgd_lt, ?_⟩
  dsimp only; rw [envW_encEnv, envCtx_encEnv, ctxWire_encCtx, envArrs_encEnv, getVec_encVec, hieq, ← hlen]
  solve_by_elim [getArr_spec]
lemma comparisonFits {B : ℕ} (h : 1 ≤ B) (p : Prop) [Decidable p] :
    (if p then 1 else 0) < 2^B := by
  have := pow_le_pow_right (by decide : 1 ≤ 2) h
  split <;> omega
lemma IsCptExpr.wordBinary {e₁ e₂ : EVal} (h₁ : IsCptExpr e₁) (h₂ : IsCptExpr e₂)
    (word : Bits → Bits → Bits → Bits) (f : ℕ → ℕ → ℕ → ℕ)
    (cost : ∀ {u a b : Bits → Bits}, CPTs u → CPTs a → CPTs b →
      CPTs (fun s => word (u s) (a s) (b s)))
    (width : ∀ u x y, (word u x y).length = u.length)
    (eval : ∀ u x y, 1 ≤ u.length → val x < 2^u.length → val y < 2^u.length →
      val (word u x y) = f u.length (val x) (val y))
    (bound : ∀ B x y : ℕ, 1 ≤ B → x < 2^B → y < 2^B → f B x y < 2^B) :
    IsCptExpr (fun ctx st a b c => f ctx.B (e₁ ctx st a b c) (e₂ ctx st a b c)) := by
  obtain ⟨g, gc, gs⟩ := h₁
  obtain ⟨k, kc, ks⟩ := h₂
  refine ⟨_, cost cpt_envW gc kc, ?_⟩
  intro ctx st a b c wf ha hb hc
  obtain ⟨hx, ex⟩ := gs ctx st a b c wf ha hb hc
  obtain ⟨hy, ey⟩ := ks ctx st a b c wf ha hb hc
  have small := bound _ _ _ wf.1.B_pos hx hy
  refine ⟨small, ?_⟩
  dsimp only
  rw [envW_encEnv, ex, ey]
  apply eq_encWord_of_len_val (by rw [width, b4])
  rw [eval, b4, encWord_val_of_lt _ _ hx, encWord_val_of_lt _ _ hy, mod_eq_of_lt small]
  · simpa using wf.1.B_pos
  · simpa [b4, encWord_val_of_lt _ _ hx] using hx
  · simpa [b4, encWord_val_of_lt _ _ hy] using hy
section
variable {e1 e2 : EVal} (h1 : IsCptExpr e1) (h2 : IsCptExpr e2)
include h1 h2
lemma IsCptExpr.addM :
    IsCptExpr (fun ctx st a b c => (e1 ctx st a b c + e2 ctx st a b c) % 2 ^ ctx.B) :=
  IsCptExpr.wordBinary h1 h2 addW (fun B x y => (x+y)%2^B) q82 q36
    (fun u x y _ _ _ => q205 u x y) (fun _ _ _ _ _ _ => Nat.mod_lt _ (two_pow_pos _))
lemma IsCptExpr.sub :
    IsCptExpr (fun ctx st a b c => e1 ctx st a b c - e2 ctx st a b c) :=
  IsCptExpr.wordBinary h1 h2 tsubW (fun _ x y => x-y) cpt_tsubW tsubW_len tsubW_val
    (fun _ _ _ _ _ _ => by omega)
end
lemma IsCptExpr.rowOffset {e : EVal} (he : IsCptExpr e) :
    IsCptExpr (fun ctx st a b c => (e ctx st a b c * ctx.N) % 2^ctx.B) := by
  obtain ⟨f,hf,spec⟩ := he
  refine ⟨_,cpt_rowOffset cpt_envW hf (cpt_c cpt_envCtx (cpt_ctxWire .bN)),?_⟩
  intro ctx st a b c wf ha hb hc
  refine ⟨Nat.mod_lt _ (two_pow_pos _),?_⟩
  dsimp only
  rw [envW_encEnv,(spec ctx st a b c wf ha hb hc).2,envCtx_encEnv,ctxWire_encCtx,rowOffsetEncoded]
  apply eq_encWord_of_len_val (encWord_len ..)
  simp [encWord_val,BoundTag.val]
lemma IsCptExpr.div2 {e1 : EVal} (h1 : IsCptExpr e1) :
    IsCptExpr (fun ctx st a b c => e1 ctx st a b c / 2) :=
  IsCptExpr.wordBinary h1 h1 (fun u x _ => div2W u x) (fun _ x _ => x / 2)
    (fun hu hx _ => cpt_div2W hu hx) (fun u x _ => div2W_len u x)
    (fun u x _ hw hx _ => by rw [div2W_val, mod_eq_of_lt hx]) (fun _ x _ _ hx _ => (Nat.div_le_self x 2).trans_lt hx)
lemma IsCptExpr.mod2 {e1 : EVal} (h1 : IsCptExpr e1) :
    IsCptExpr (fun ctx st a b c => e1 ctx st a b c % 2) :=
  IsCptExpr.wordBinary h1 h1 (fun u x _ => mod2W u x) (fun _ x _ => x % 2)
    (fun hu hx _ => cpt_mod2W hu hx) (fun u x _ => mod2W_len u x)
    (fun u x _ hw hx _ => mod2W_val _ _ hw) (fun _ x _ _ hx _ => (Nat.mod_le x 2).trans_lt hx)
lemma selectEncodedBool {b : Bool} {width : ℕ} {word : Bits}
    (bound : (if b then 1 else 0) < 2^width) (code : word = encWord width (if b then 1 else 0))
    (no yes : Bits) : sel (nzFlag word) no yes = if b then yes else no := by
  unfold sel
  rw [code]
  cases b <;> simp_all [nzFlag_nil_iff,encWord_val_of_lt]
lemma IsCptExpr.ite {p : EBool} {e1 e2 : EVal}
    (hp : IsCptBool p) (h1 : IsCptExpr e1) (h2 : IsCptExpr e2) :
    IsCptExpr (fun ctx st a b c => if p ctx st a b c then e1 ctx st a b c else e2 ctx st a b c) := by
  obtain ⟨gp, hgp, hsp⟩ := hp
  obtain ⟨g1, hg1, hs1⟩ := h1
  obtain ⟨g2, hg2, hs2⟩ := h2
  refine ⟨fun e => sel (nzFlag (gp e)) (g2 e) (g1 e), cpt_sel (cpt_nzFlag hgp) hg2 hg1, ?_⟩
  intro ctx st a b c hwf ha hb hc
  obtain ⟨hplt, hpeq⟩ := hsp ctx st a b c hwf ha hb hc
  obtain ⟨h1lt, h1eq⟩ := hs1 ctx st a b c hwf ha hb hc
  obtain ⟨h2lt, h2eq⟩ := hs2 ctx st a b c hwf ha hb hc
  dsimp only
  rw [selectEncodedBool hplt hpeq]
  cases selected : p ctx st a b c
  · exact ⟨h2lt,h2eq⟩
  · exact ⟨h1lt,h1eq⟩
lemma IsCptExpr.bind {eA eB eC f : EVal}
    (hA : IsCptExpr eA) (hB : IsCptExpr eB) (hC : IsCptExpr eC) (hf : IsCptExpr f) :
    IsCptExpr (fun ctx st a b c => f ctx st (eA ctx st a b c) (eB ctx st a b c) (eC ctx st a b c)) := by
  obtain ⟨gA, hgA, hsA⟩ := hA
  obtain ⟨gB, hgB, hsB⟩ := hB
  obtain ⟨gC, hgC, hsC⟩ := hC
  obtain ⟨gf, hgf, hsf⟩ := hf
  refine ⟨fun e => gf (pairB (envAll e) (pairB (gA e) (pairB (gB e) (gC e)))),
    cpt_c (cpt_pairB2 cpt_envAll (cpt_pairB2 hgA (cpt_pairB2 hgB hgC))) hgf, ?_⟩
  intro ctx st a b c hwf ha hb hc
  obtain ⟨hAlt, hAeq⟩ := hsA ctx st a b c hwf ha hb hc
  obtain ⟨hBlt, hBeq⟩ := hsB ctx st a b c hwf ha hb hc
  obtain ⟨hClt, hCeq⟩ := hsC ctx st a b c hwf ha hb hc
  dsimp only; rw [envAll_encEnv, hAeq, hBeq, hCeq]
  solve_by_elim
section
variable {e1 e2 : EVal} (h1 : IsCptExpr e1) (h2 : IsCptExpr e2)
include h1 h2
lemma IsCptBool.eq :
    IsCptBool (fun ctx st a b c => decide (e1 ctx st a b c = e2 ctx st a b c)) := by
  simpa [IsCptBool] using
    (IsCptExpr.wordBinary h1 h2 eqW (fun _ x y => if x = y then 1 else 0)
      cpt_eqW eqW_len eqW_val (fun _ _ _ hB _ _ => comparisonFits hB _))
lemma IsCptBool.lt :
    IsCptBool (fun ctx st a b c => decide (e1 ctx st a b c < e2 ctx st a b c)) := by
  simpa [IsCptBool] using
    (IsCptExpr.wordBinary h1 h2 ltW (fun _ x y => if x < y then 1 else 0)
      cpt_ltW ltW_len ltW_val (fun _ _ _ hB _ _ => comparisonFits hB _))
end
lemma IsCptBool.not {p : EBool} (hp : IsCptBool p) :
    IsCptBool (fun ctx st a b c => !(p ctx st a b c)) :=
  (IsCptExpr.ite hp zeroExpr oneExpr).of_eq (fun ctx st a b c _ _ _ _ => by
    rcases Bool.eq_false_or_eq_true (p ctx st a b c) with h0 | h0 <;> simp [h0])
section
variable {p q : EBool} (hp : IsCptBool p) (hq : IsCptBool q)
include hp hq
lemma IsCptBool.and :
    IsCptBool (fun ctx st a b c => p ctx st a b c && q ctx st a b c) :=
  (IsCptExpr.ite hp hq zeroExpr).of_eq (fun ctx st a b c _ _ _ _ => by
    grind only [st])
lemma IsCptBool.or :
    IsCptBool (fun ctx st a b c => p ctx st a b c || q ctx st a b c) :=
  (IsCptExpr.ite hp oneExpr hq).of_eq (fun ctx st a b c _ _ _ _ => by
    grind only [st])
end
lemma IsCptBool.le {e1 e2 : EVal} (h1 : IsCptExpr e1) (h2 : IsCptExpr e2) :
    IsCptBool (fun ctx st a b c => decide (e1 ctx st a b c ≤ e2 ctx st a b c)) := by
  have h := IsCptBool.not (IsCptBool.lt h2 h1)
  exact h.of_eq (fun ctx st a b c _ _ _ _ => by
    grind only [st])
lemma IsCptBool.bind {eA eB eC : EVal} {p : EBool}
    (hA : IsCptExpr eA) (hB : IsCptExpr eB) (hC : IsCptExpr eC) (hp : IsCptBool p) :
    IsCptBool (fun ctx st a b c => p ctx st (eA ctx st a b c) (eB ctx st a b c) (eC ctx st a b c)) :=
  IsCptExpr.bind hA hB hC hp
lemma IsCptExpr.iterA (tag : BoundTag) {kE initE stepE : EVal}
    (hk : IsCptExpr kE) (hi : IsCptExpr initE) (hs : IsCptExpr stepE) :
    IsCptExpr (fun ctx st a b c =>
      (fun x => stepE ctx st x b c)^[min (kE ctx st a b c) (tag.val ctx)] (initE ctx st a b c)) := by
  obtain ⟨gk, hgk, hsk⟩ := hk
  obtain ⟨gi, hgi, hsi⟩ := hi
  obtain ⟨gs, hgs, hss⟩ := hs
  let put (f : Bits → Bits) (e : Bits) := pairB (envAll e) (pairB (f e) (unpairB (unpairB e).2).2)
  have cost {f} (hf : CPTs f) : CPTs (put f) :=
    cpt_pairB2 cpt_envAll (cpt_pairB2 hf (cpt_c cpt_unpairB2 cpt_unpairB2))
  let step (e : Bits) := clampLen e (put gs e)
  let count (e : Bits) := boundedIndex (ctxWire tag (envCtx e)) (gk e)
  have ticks := cpt_boundedIndex (cpt_c cpt_envCtx (cpt_ctxWire tag)) hgk
  refine ⟨fun e => envA (step^[(count e).length] (put gi e)), cpt_c
    (cpt_iterLen (cpt_clampLen cpt_id (cost hgs)) (fun y => clampLen_le y _) ticks (cost hgi)) cpt_envA,?_⟩
  intro ctx st a b c wf ha hb hc
  obtain ⟨bk,ek⟩ := hsk ctx st a b c wf ha hb hc
  obtain ⟨bi,ei⟩ := hsi ctx st a b c wf ha hb hc
  have write (f : Bits → Bits) (x z : ℕ) (eq : f (encEnv ctx st x b c) = encWord ctx.B z) :
      put f (encEnv ctx st x b c) = encEnv ctx st z b c := by
    unfold put
    rw [eq]
    simp [encEnv,envAll,unpairB_pairB]
  let next := fun x => stepE ctx st x b c
  let init := initE ctx st a b c
  have run (j : ℕ) : next^[j] init < 2^ctx.B ∧
      step^[j] (put gi (encEnv ctx st a b c)) = encEnv ctx st (next^[j] init) b c := by
    induction j with
    | zero => exact ⟨bi,write gi a init ei⟩
    | succ j ih =>
      simp [iterate_succ_apply',ih.2]
      obtain ⟨bz,ez⟩ := hss ctx st (next^[j] init) b c wf ih.1 hb hc
      refine ⟨bz,?_⟩
      unfold step
      rw [write gs _ _ ez]
      apply clampLen_eq_of_le
      simp only [encEnv,q7,encWord_len,le_refl]
  have len : (count (encEnv ctx st a b c)).length = min (kE ctx st a b c) (tag.val ctx) := by
    unfold count
    rw [boundedIndex_length,ek,encWord_val_of_lt _ _ bk,envCtx_encEnv,ctxWire_encCtx,b4]
    exact Nat.min_comm _ _
  obtain ⟨bound,eq⟩ := run (min (kE ctx st a b c) (tag.val ctx))
  exact ⟨bound, by dsimp only; rw [len,eq,envA_encEnv]⟩
def findFirstAux (n : ℕ) (p : ℕ → Bool) : ℕ :=
  (List.range n).findIdx p
lemma findFirstAux_le (n : ℕ) (p : ℕ → Bool) : findFirstAux n p ≤ n := by
  simpa [findFirstAux] using (List.findIdx_le_length (p := p) (xs := List.range n))
lemma findFirstAux_spec (n : ℕ) (p : ℕ → Bool) :
    (findFirstAux n p < n → p (findFirstAux n p) = true ∧ ∀ j < findFirstAux n p, p j = false) ∧
    (findFirstAux n p = n → ∀ j < n, p j = false) := by
  have prior (j : ℕ) (hj : j < findFirstAux n p) : p j = false := by
    simpa using List.not_of_lt_findIdx (xs := List.range n) (p := p) hj
  constructor
  · intro hit
    refine ⟨?_, prior⟩
    have bound : (List.range n).findIdx p < (List.range n).length := by simpa [findFirstAux] using hit
    simpa [findFirstAux] using (List.findIdx_getElem (p := p) (w := bound))
  · intro stop j hj
    exact prior j (by rw [stop]; exact hj)
lemma firstHit {n : ℕ} {p : ℕ → Bool} (h : findFirstAux n p < n) :
    p (findFirstAux n p) = true := ((findFirstAux_spec n p).1 h).1
lemma IsCptExpr.findFirstC (tag : BoundTag) {p : EBool} (hp : IsCptBool p) :
    IsCptExpr (fun ctx st a b _ => findFirstAux (tag.val ctx) (fun i => p ctx st a b i)) := by
  let test := IsCptBool.bind IsCptExpr.argB IsCptExpr.argC IsCptExpr.argA hp
  let zero := zeroExpr
  let step := IsCptExpr.ite test IsCptExpr.argA (IsCptExpr.addM IsCptExpr.argA oneExpr)
  let loop := IsCptExpr.iterA tag (IsCptExpr.tagVal tag) zero step
  apply (IsCptExpr.bind zero IsCptExpr.argA IsCptExpr.argB loop).of_eq
  intro c s a b i wf _ _ _
  let n := tag.val c
  let f := findFirstAux n (p c s a b)
  let advance := fun k => if p c s a b k then k else (k+1)%2^c.B
  have fn : f ≤ n := findFirstAux_le _ _
  have spec := findFirstAux_spec n (p c s a b)
  have prior (j) (hj : j < f) : p c s a b j = false := by
    rcases lt_or_eq_of_le fn with h | h
    · exact (spec.1 h).2 _ hj
    · exact spec.2 h _ (by omega)
  have reach (k) (hk : k ≤ n) : advance^[k] 0 = min k f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih (by omega)]
      by_cases h : k < f
      · rw [Nat.min_eq_left h.le, Nat.min_eq_left h]
        simp [advance, prior k h]
        exact mod_eq_of_lt (lt_of_le_of_lt hk (tag.val_lt wf.1))
      · have hit : p c s a b f = true := (spec.1 (show f < n by omega)).1
        simp [advance, Nat.min_eq_right (show f ≤ k by omega),
          Nat.min_eq_right (show f ≤ k+1 by omega), hit]
  simpa [Nat.min_eq_right fn] using reach n le_rfl
def minOverAux (n : ℕ) (has : ℕ → Bool) (valF : ℕ → ℕ) (defV : ℕ) : ℕ :=
    let good := fun i => has i && decide
      (findFirstAux n (fun j => has j && decide (valF j < valF i)) = n)
    let k := findFirstAux n good
    if k < n then valF k else defV
private lemma absent_iff (n : ℕ) (p : ℕ → Bool) :
    findFirstAux n p = n ↔ ∀ i < n, p i = false := by
  grind only [findFirstAux_le n p, findFirstAux_spec n p]
lemma minOverAux_spec (n : ℕ) (has : ℕ → Bool) (valF : ℕ → ℕ) (defV : ℕ) :
    ((∀ i < n, has i = false) → minOverAux n has valF defV = defV) ∧
    ((∃ i < n, has i = true) →
      (∃ i < n, has i = true ∧ minOverAux n has valF defV = valF i) ∧
      (∀ i < n, has i = true → minOverAux n has valF defV ≤ valF i)) := by
  let good := fun i => has i && decide
    (findFirstAux n (fun j => has j && decide (valF j < valF i)) = n)
  let k := findFirstAux n good
  change ((_ → (if k < n then valF k else defV) = defV) ∧
    (_ → (∃ i < n, has i = true ∧ (if k < n then valF k else defV) = valF i) ∧ _))
  have test (i) : good i = true ↔ has i = true ∧ ∀ j < n, has j = true → valF i ≤ valF j := by
    grind only [absent_iff]
  constructor
  · grind only [absent_iff]
  · rintro ⟨i, hi, yes⟩
    let candidates := (Finset.range n).filter (fun j => has j = true)
    have mem (j) : j ∈ candidates ↔ j < n ∧ has j = true := by simp [candidates]
    obtain ⟨a, ha, least⟩ := Finset.exists_max_image candidates
      (fun j => OrderDual.toDual (valF j)) ⟨i, (mem i).2 ⟨hi, yes⟩⟩
    have chosen := (test a).2 ⟨((mem a).1 ha).2, fun j hj hit => least j ((mem j).2 ⟨hj,hit⟩)⟩
    have bound : k < n := by
      grind only [findFirstAux_le, absent_iff]
    obtain ⟨hit, optimal⟩ := (test k).1 (((findFirstAux_spec n good).1 bound).1)
    exact ⟨⟨k, bound, hit, if_pos bound⟩, fun j hj ok => by
      change (if k < n then valF k else defV) ≤ valF j
      simpa [bound] using optimal j hj ok⟩
lemma minOver_one_param (tag : BoundTag) {has : Ctx → State → ℕ → ℕ → Bool} {v : Ctx → State → ℕ → ℕ → ℕ}
    (h : IsCptBool (fun c s a _ i => has c s a i)) (hv : IsCptExpr (fun c s a _ i => v c s a i)) :
    IsCptExpr (fun c s a _ _ => minOverAux (tag.val c) (has c s a) (v c s a) 0) := by
  let z := zeroExpr
  let n := IsCptExpr.tagVal tag
  let smaller := IsCptBool.and h (IsCptBool.lt hv (IsCptExpr.bind IsCptExpr.argA z IsCptExpr.argB hv))
  let none := IsCptBool.eq (IsCptExpr.findFirstC tag smaller) n
  let best := IsCptBool.and h (IsCptBool.bind IsCptExpr.argA IsCptExpr.argC z none)
  let i := IsCptExpr.findFirstC tag best
  apply (IsCptExpr.ite (IsCptBool.lt i n) (IsCptExpr.bind IsCptExpr.argA z i hv) z).of_eq
  aesop (config := {maxRuleApplications := 25})
def IsCptOp (f : StateOp) : Prop :=
  ∃ g : Bits → Bits,
    CPTs g ∧
    ∀ ctx st, WellFormed ctx st →
      WellFormed ctx (f ctx st) ∧ g (encAll ctx st) = encAll ctx (f ctx st)
lemma IsCptOp.preserves {f : Ctx → State → State} (program : IsCptOp f)
    {c : Ctx} {s : State} (wf : WellFormed c s) : WellFormed c (f c s) := by
  obtain ⟨_,_,cert⟩ := program
  exact (cert c s wf).1
lemma IsCptOp.of_eq {f f' : StateOp} (hf : IsCptOp f)
    (heq : ∀ ctx st, WellFormed ctx st → f ctx st = f' ctx st) : IsCptOp f' := by
  obtain ⟨g, hg, hspec⟩ := hf
  exact ⟨g, hg, fun ctx st hwf => by rw [← heq ctx st hwf]; exact hspec ctx st hwf⟩
def localRegs (f : StateOp) (c : Ctx) (s : State) : State := { f c s with reg := s.reg }
lemma IsCptOp.localRegs {f : StateOp} (program : IsCptOp f) : IsCptOp (DSL.localRegs f) := by
  obtain ⟨g,hg,run⟩ := program
  let raw (x : Bits) := pairB (unpairB x).1 (pairB (unpairB (unpairB x).2).1 (unpairB (unpairB (g x)).2).2)
  have compose : CPTs raw := cpt_pairB2 cpt_unpairB1 (cpt_pairB2
    (cpt_c cpt_unpairB2 cpt_unpairB1) (cpt_c (cpt_c hg cpt_unpairB2) cpt_unpairB2))
  refine ⟨raw,compose,?_⟩
  intro c s ws
  obtain ⟨wf,eq⟩ := run c s ws
  refine ⟨⟨ws.1,ws.2.1,wf.2.2⟩,?_⟩
  unfold raw
  rw [eq]
  simp only [DSL.localRegs,encAll,encState,unpairB_pairB]
lemma IsCptOp.id : IsCptOp (fun _ st => st) :=
  ⟨fun s => s, cpt_id, fun _ _ hwf => ⟨hwf, rfl⟩⟩
lemma IsCptOp.comp {f1 f2 : StateOp} (h1 : IsCptOp f1) (h2 : IsCptOp f2) :
    IsCptOp (fun ctx st => f2 ctx (f1 ctx st)) := by
  obtain ⟨g1, hg1, hs1⟩ := h1
  obtain ⟨g2, hg2, hs2⟩ := h2
  refine ⟨fun s => g2 (g1 s), cpt_comp hg1 hg2, ?_⟩
  grind only
lemma IsCptExpr.onState {e : EVal} (program : IsCptExpr e) :
    ∃ f : Bits → Bits, CPTs f ∧ ∀ ctx st, WellFormed ctx st →
      e ctx st 0 0 0 < 2^ctx.B ∧ f (encAll ctx st) = encWord ctx.B (e ctx st 0 0 0) := by
  obtain ⟨g,hg,eval⟩ := program
  let zero := fun tape : Bits => blank (ctxW (unpairB tape).1)
  have hz := cpt_c (cpt_c cpt_unpairB1 cpt_ctxW) cpt_blank
  refine ⟨fun s => g (pairB s (pairB (zero s) (pairB (zero s) (zero s)))),
    cpt_c (cpt_pairB2 cpt_id (cpt_pairB2 hz (cpt_pairB2 hz hz))) hg,?_⟩
  intro ctx st wf
  simp only [zero, encAll, unpairB_pairB, ctxW_encCtx, ← encWord_zero]
  have positive := two_pow_pos ctx.B
  solve_by_elim
lemma IsCptOp.ite {p : EBool} {f1 f2 : StateOp}
    (hp : IsCptBool p) (h1 : IsCptOp f1) (h2 : IsCptOp f2) :
    IsCptOp (fun ctx st => if p ctx st 0 0 0 then f1 ctx st else f2 ctx st) := by
  obtain ⟨gp, hgp, hsp⟩ := IsCptExpr.onState hp
  obtain ⟨g1, hg1, hs1⟩ := h1
  obtain ⟨g2, hg2, hs2⟩ := h2
  refine ⟨fun s => sel (nzFlag (gp s)) (g2 s) (g1 s),
    cpt_sel (cpt_nzFlag hgp) hg2 hg1, ?_⟩
  intro ctx st hwf
  obtain ⟨hplt,hpeq⟩ := hsp ctx st hwf
  dsimp only
  rw [selectEncodedBool hplt hpeq]
  cases selected : p ctx st 0 0 0
  · exact hs2 ctx st hwf
  · exact hs1 ctx st hwf
lemma IsCptOp.iter (tag : BoundTag) {f : StateOp} (hf : IsCptOp f) :
    IsCptOp (fun ctx st => (f ctx)^[tag.val ctx] st) := by
  obtain ⟨raw,hr,run⟩ := hf
  let g (s : Bits) := clampLen s (raw s)
  have hg : CPTs g := cpt_clampLen cpt_id hr
  have hl (s : Bits) := clampLen_le s (raw s)
  let main : Bits → Bits := fun s => g^[(ctxWire tag (unpairB s).1).length] s
  have hmain_cpt := cpt_iterLen hg hl (cpt_c cpt_unpairB1 (cpt_ctxWire tag)) cpt_id
  refine ⟨main,hmain_cpt,?_⟩
  intro ctx st hwf
  have hiter : ∀ k, WellFormed ctx ((f ctx)^[k] st) ∧ g^[k] (encAll ctx st) = encAll ctx ((f ctx)^[k] st) := by
    intro k
    induction k with
    | zero => exact ⟨hwf, rfl⟩
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih.2]
      obtain ⟨wf,eq⟩ := run ctx _ ih.1
      exact ⟨wf,by unfold g; rw [eq,clampLen_eq_of_le _ _ (encAll_len_eq wf ih.1).le]⟩
  dsimp only [main]
  have hcnt : (ctxWire tag (unpairB (encAll ctx st)).1).length = tag.val ctx := by
    simp only [encAll, unpairB_pairB, ctxWire_encCtx, b4]
  rw [hcnt]
  exact hiter (tag.val ctx)
lemma IsCptOp.setReg (r : Fin 8) {vE : EVal} (hv : IsCptExpr vE) :
    IsCptOp (fun ctx st => { st with reg := update st.reg r (vE ctx st 0 0 0) }) := by
  obtain ⟨gv, hgv, hsv⟩ := IsCptExpr.onState hv
  let raw : Bits → Bits := fun s =>
    let c := (unpairB s).1
    let stS := (unpairB s).2
    pairB c (pairB (setVec r (gv s) (unpairB stS).1) (unpairB stS).2)
  have hmain_cpt : CPTs raw := by
    have hC := cpt_unpairB1
    have hSt := cpt_unpairB2
    have hRaw := cpt_pairB2 hC (cpt_pairB2 (cpt_setVec r hgv (cpt_c hSt cpt_unpairB1)) (cpt_c hSt cpt_unpairB2))
    exact hRaw
  refine ⟨raw,hmain_cpt,?_⟩
  intro ctx st hwf
  obtain ⟨hvlt, hveq⟩ := hsv ctx st hwf
  let st' : State := { st with reg := update st.reg r (vE ctx st 0 0 0) }
  have hwf' : WellFormed ctx st' := by
    refine ⟨hwf.1, fun r' => ?_, hwf.2.2⟩
    by_cases h : r' = r
    · subst h; simp [st', hvlt]
    · simp [st', h, hwf.2.1 r']
  refine ⟨hwf', ?_⟩
  dsimp only [raw, encAll, encState, st']
  simp [unpairB_pairB]
  change pairB (encCtx ctx) (pairB (setVec r (gv (encAll ctx st))
    (encVec fun r => encWord ctx.B (st.reg r))) (encVec fun a => encArr ctx.B (st.arr a))) = _
  rw [hveq,setVec_encVec]
  congr 1; congr 1; congr 1; funext r'
  by_cases h : r' = r
  · subst h; simp
  · simp [h]
lemma IsCptOp.mapArr (id : Fin 17) {valE : EVal} (hval : IsCptExpr valE) :
    IsCptOp (fun ctx st => { st with arr := update st.arr id ((List.range ((ArrTag id).val ctx)).map (fun i => valE ctx st i 0 0)) }) := by
  obtain ⟨gv, hgv, hsv⟩ := hval
  let stepProgram : { f : Bits → Bits // CPTs f } := by
    have hW := cpt_unpairB1
    have hR1 := cpt_unpairB2
    have hAll := cpt_c hR1 cpt_unpairB1
    have hR2 := cpt_c hR1 cpt_unpairB2
    have hCur := cpt_c hR2 cpt_unpairB1
    have hOut := cpt_c hR2 cpt_unpairB2
    have h0 := cpt_c hW cpt_blank
    have hEnv := cpt_pairB2 hAll (cpt_pairB2 hCur (cpt_pairB2 h0 h0))
    have hV := q13 hW (cpt_c hEnv hgv)
    exact ⟨_, cpt_pairB2 hW (cpt_pairB2 hAll (cpt_pairB2 (q218 hW hCur) (cpt_app2 hOut hV)))⟩
  let step := stepProgram.val
  have hstep_fst : ∀ y, (unpairB (step y)).1 = (unpairB y).1 := fun y => by
    dsimp only [step, stepProgram]; rw [unpairB_pairB]
  have hstep_len : ∀ y, (step y).length ≤ y.length + 3 * (unpairB y).1.length + 5 := fun y => by
    dsimp only [step, stepProgram]
    have h0 := q0 y
    have h1 := q0 (unpairB y).2
    have h2 := q0 (unpairB (unpairB y).2).2
    rw [q7, q7, q7, q215, length_append, q19]
    omega
  let raw : Bits → Bits := fun s =>
    let c := (unpairB s).1
    let stS := (unpairB s).2
    let wU := ctxW c
    let init := pairB wU (pairB s (pairB (blank wU) []))
    let fin := step^[(ctxWire (ArrTag id) c).length] init
    let out := (unpairB (unpairB (unpairB fin).2).2).2
    pairB c (pairB (unpairB stS).1 (setVec id out (unpairB stS).2))
  have hmain_cpt : CPTs raw := by
    have hC := cpt_unpairB1
    have hSt := cpt_unpairB2
    have hW := cpt_c hC cpt_ctxW
    have hInit := cpt_pairB2 hW (cpt_pairB2 cpt_id (cpt_pairB2 (cpt_c hW cpt_blank) (cpt_const [])))
    have hFin := q18 5 stepProgram.property hstep_fst
      (fun y => (hstep_len y).trans (by omega)) (cpt_c hC (cpt_ctxWire (ArrTag id))) hInit
    have hOut := cpt_c (cpt_c (cpt_c hFin cpt_unpairB2) cpt_unpairB2) cpt_unpairB2
    have hRaw := cpt_pairB2 hC (cpt_pairB2 (cpt_c hSt cpt_unpairB1)
      (cpt_setVec id hOut (cpt_c hSt cpt_unpairB2)))
    exact hRaw
  refine ⟨raw,hmain_cpt,?_⟩
  intro ctx st hwf
  set M := (ArrTag id).val ctx
  have hMlt : M < 2 ^ ctx.B := (ArrTag id).val_lt hwf.1
  have h0lt := two_pow_pos ctx.B
  let xs := (List.range M).map (fun i => valE ctx st i 0 0)
  let st' : State := { st with arr := update st.arr id xs }
  have hwf' : WellFormed ctx st' := by
    refine ⟨hwf.1, hwf.2.1, fun a => ?_⟩
    by_cases h : a = id
    · subst h
      simp only [st', update_self, xs, length_map, List.length_range]
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      have hilt := lt_trans (List.mem_range.mp hi) hMlt
      grind only
    · simp only [st', update_of_ne h]; exact hwf.2.2 a
  refine ⟨hwf', ?_⟩
  have hiter : ∀ k ≤ M,
      step^[k] (pairB (un ctx.B) (pairB (encAll ctx st) (pairB (encWord ctx.B 0) []))) =
      pairB (un ctx.B) (pairB (encAll ctx st)
        (pairB (encWord ctx.B k) (encArr ctx.B ((List.range k).map (fun i => valE ctx st i 0 0))))) := by
    intro k
    induction k with
    | zero => intro _; simp [encArr]
    | succ k ih =>
      intro hk
      rw [iterate_succ_apply', ih (by omega), range_succ, map_append,
          List.map_singleton, encArr_append, encArr_cons, encArr_nil, append_nil]
      have hklt : k < 2 ^ ctx.B := lt_of_lt_of_le (by omega) (le_of_lt hMlt)
      have hinc : incW (un ctx.B) (encWord ctx.B k) = encWord ctx.B (k + 1) := by
        apply eq_encWord_of_len_val (by rw [q215, b4]); rw [q214, b4, encWord_val_of_lt _ _ hklt]
      obtain ⟨hvlt, hveq⟩ := hsv ctx st k 0 0 hwf hklt h0lt h0lt
      have hpad : padW (un ctx.B) (encWord ctx.B (valE ctx st k 0 0)) = encWord ctx.B (valE ctx st k 0 0) := by
        rw [padW_eq_encWord, b4, encWord_val_of_lt _ _ hvlt]
      dsimp only [step, stepProgram]
      simp only [unpairB_pairB, hinc, ← encWord_zero]
      change pairB (un ctx.B) (pairB (encAll ctx st) (pairB (encWord ctx.B (k + 1))
        (encArr ctx.B ((List.range k).map fun i => valE ctx st i 0 0) ++
          padW (un ctx.B) (gv (encEnv ctx st k 0 0))))) = _
      rw [hveq, hpad]
  dsimp only [raw, encAll, encState, st', xs]
  simp only [unpairB_pairB, ctxW_encCtx, ctxWire_encCtx, b4, ← encWord_zero]
  have hMdef : (ArrTag id).val ctx = M := rfl
  have hAllEq : pairB (encCtx ctx) (pairB (encVec fun r => encWord ctx.B (st.reg r))
      (encVec fun a => encArr ctx.B (st.arr a))) = encAll ctx st := rfl
  rw [hMdef, hAllEq, hiter M le_rfl]
  simp only [unpairB_pairB, setVec_encVec]
  congr 1; congr 1; congr 1; funext a
  by_cases h : a = id
  · subst h; simp
  · simp [h]
private lemma scan_coordinate {n r : ℕ} {p : ℕ → Bool} (hr : r < n) (hit : p r = true)
    (before : ∀ k < r, p k = false) : findFirstAux n p = r := by
  have f := findFirstAux_spec n p
  by_cases h : findFirstAux n p < n
  · grind only
  · grind only [findFirstAux_le]
lemma rows_flatten {α : Type} (n R : ℕ) (f : ℕ → α) :
    (List.range (R*n)).map f =
      (List.range R).flatMap (fun i => (List.range n).map (fun j => f (i*n+j))) := by
  induction R with
  | zero => simp
  | succ r ih =>
    rw [succ_mul, List.range_add, map_append, ih, range_succ,
      flatMap_append, flatMap_singleton, map_map]
    rfl
lemma IsCptOp.mapArr2D (id : Fin 17) (h2d : ArrTag id = .bN2) {v : EVal} (hv : IsCptExpr v) :
    IsCptOp (fun ctx st => { st with arr := update st.arr id ((List.range ctx.N).flatMap
      (fun i => (List.range ctx.N).map (fun j => v ctx st i j 0))) }) := by
  let row := IsCptExpr.findFirstC .bN (IsCptBool.lt IsCptExpr.argA
    (IsCptExpr.rowOffset (IsCptExpr.addM IsCptExpr.argC oneExpr)))
  let col := IsCptExpr.sub IsCptExpr.argA (IsCptExpr.rowOffset row)
  apply (IsCptOp.mapArr id (IsCptExpr.bind row col zeroExpr hv)).of_eq
  intro c s wf
  congr 1
  congr 1
  rw [h2d]
  change (List.range (c.N*c.N)).map _ = _
  rw [rows_flatten c.N c.N]
  apply flatMap_congr
  intro i hi
  apply map_congr_left
  intro j hj
  have ib := List.mem_range.mp hi
  have jb := List.mem_range.mp hj
  let p := fun k => decide (i*c.N+j < ((k+1)%2^c.B*c.N)%2^c.B)
  have norm (k) (hk : k < c.N) : ((k+1)%2^c.B*c.N)%2^c.B = (k+1)*c.N := by
    rw [mod_eq_of_lt (lt_of_le_of_lt hk wf.1.N_lt),
      mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) wf.1.N2_lt)]
  have exactRow : findFirstAux c.N p = i := by
    apply scan_coordinate ib
    · simp only [p, decide_eq_true_eq, norm i ib, Nat.add_mul, Nat.one_mul]; omega
    · intro k hk
      simp only [p, decide_eq_false_iff_not, norm k (by omega)]
      exact Nat.not_lt.mpr ((Nat.mul_le_mul_right c.N hk).trans (Nat.le_add_right _ _))
  change v c s (findFirstAux c.N p) (i*c.N+j-(findFirstAux c.N p*c.N)%2^c.B) 0 = _
  rw [exactRow, mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ ib.le) wf.1.N2_lt)]
  simp
lemma IsCptOp.setArr (id : Fin 17) {index val : EVal} (hi : IsCptExpr index) (hv : IsCptExpr val) :
    IsCptOp (fun c s => {s with arr := update s.arr id ((s.arr id).set (index c s 0 0 0) (val c s 0 0 0))}) := by
  let zero := zeroExpr
  let value := IsCptExpr.bind zero zero zero hv
  apply (IsCptOp.mapArr id (IsCptExpr.ite (IsCptBool.eq IsCptExpr.argA (IsCptExpr.bind zero zero zero hi))
      value (IsCptExpr.arr id IsCptExpr.argA))).of_eq
  intro c s wf
  congr 1
  congr 1
  have len := (wf.2.2 id).1
  apply List.ext_getElem
  · simp [len]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_set]
    split_ifs <;> simp_all [getD]
end DSL
open DSL.IsCptExpr (rowOffset argA argB addM)
open DSL.IsCptExpr renaming ite → selectWord, reg → readReg, arr → readArr, sub → subtract, div2 → halfWord, bind → bindWords, iterA → iterateWord
open DSL.IsCptBool renaming and → both, or → either, not → negateTest, eq → equalWords, lt → lessThan, le → atMost
open DSL.IsCptOp (mapArr mapArr2D setReg)
open DSL.IsCptOp renaming setArr → writeArr, ite → selectState, iter → iterateState
namespace Codec
open PEqualNP.Library Lib Lib.Universal Lib.Machines MachineBits DSL
section
def rDone : Fin 8 := 0
def rMatched : Fin 8 := 1
def rPhaseDone : Fin 8 := 2
def rOrigN : Fin 8 := 3
def rOrigT : Fin 8 := 4
def rAux0 : Fin 8 := 5
def rAux1 : Fin 8 := 6
def rAux2 : Fin 8 := 7
def aAdj : Fin 17 := 0
def aWe : Fin 17 := 1
def aMatch : Fin 17 := 2
def aY : Fin 17 := 3
def aAct : Fin 17 := 4
def aBz : Fin 17 := 5
def aBbase : Fin 17 := 6
def aBlen : Fin 17 := 7
def aBverts : Fin 17 := 8
def aBkids : Fin 17 := 9
def aBedgeU : Fin 17 := 10
def aBedgeV : Fin 17 := 11
def aBpar : Fin 17 := 12
def aLabel : Fin 17 := 13
def aParU : Fin 17 := 14
def aParV : Fin 17 := 15
def aPend : Fin 17 := 16
def header (z : ℕ) : Bits := replicate z true ++ [false]
def pairs (n : ℕ) : List (EdgeIndex n) :=
  (finRange n).flatMap (fun i =>
    ((finRange n).filter (fun j => decide (i < j))).map (fun j => (i, j)))
lemma hd_header (z : ℕ) (r : Bits) : hd (header z ++ r) = un z := by
  dsimp only [hd, header, un]
  induction z with
  | zero => simp
  | succ z ih => simp
lemma dropN_header (z : ℕ) (r : Bits) : dropN (header z ++ r) = r := by
  dsimp only [dropN, header]
  induction z with
  | zero => simp
  | succ z ih => simp
lemma mem_pairs_iff (n : ℕ) (e : EdgeIndex n) : e ∈ pairs n ↔ e.1 < e.2 := by
  simp [pairs, mem_flatMap, mem_finRange, mem_map, List.mem_filter]
    
  grind only
lemma pairs_nodup (n : ℕ) : (pairs n).Nodup := by
  dsimp only [pairs]
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    exact ((List.nodup_finRange n).filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  · exact (List.nodup_finRange n).imp fun {i₁ i₂} hne => by
      intro e he1 he2
      simp [mem_map, List.mem_filter, mem_finRange] at he1 he2
      obtain ⟨j1, _, rfl⟩ := he1
      obtain ⟨j2, _, h2⟩ := he2
      exact hne (Prod.mk.inj h2).1.symm
def rowSlice {n : ℕ} (i : Fin n) (cols : List (Fin n)) : List (EdgeIndex n) :=
  (cols.filter (fun j => decide (i < j))).map (fun j => (i,j))
def rowPairs (n i : ℕ) (hi : i < n) := rowSlice (⟨i,hi⟩ : Fin n) (finRange n)
def cellEdges {n : ℕ} (i j : Fin n) : List (EdgeIndex n) :=
  if i < j then [(i,j)] else []

def edgeRec (allowed : EdgeTest n) (w : Weights n) (e : EdgeIndex n) : Bits :=
  [allowed e] ++ header (w e)
def emptyMatchStep : Bool → Bool → Bool × Option Bool
  | false, _ => (true,some false)
  | true, bit => (bit,none)
def emptyMatchBits := fstRun emptyMatchStep (fun _ => none) false
lemma cpt_emptyMatchBits : CPTs emptyMatchBits :=
  fst_polyTime _ _ _ emptyMatchStep (fun _ => none) false (fun _ => rfl)
lemma emptyMatch_records {n : ℕ} (allowed : EdgeTest n) (w : Weights n)
    (edges : List (EdgeIndex n)) :
    emptyMatchBits (edges.flatMap (edgeRec allowed w)) = edges.map (fun _ => false) := by
  have skip (k : ℕ) (rest : Bits) :
      fstRun emptyMatchStep (fun _ => none) true (header k ++ rest) = emptyMatchBits rest := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  induction edges with
  | nil => rfl
  | cons e es ih =>
    change false :: fstRun emptyMatchStep (fun _ => none) true
      (header (w e) ++ es.flatMap (edgeRec allowed w)) = false :: _
    rw [skip,ih]
abbrev graphTape {n : ℕ} (t : ℕ) (allowed : EdgeTest n)
    (w : Weights n) : Bits :=
  header n ++ header t ++ (pairs n).flatMap (edgeRec allowed w)
lemma read_headers (n t : ℕ) (edges : Bits) :
    let tape := header n ++ header t ++ edges
    hd tape = un n ∧ hd (dropN tape) = un t ∧ dropN (dropN tape) = edges := by
  dsimp only
  rw [append_assoc,hd_header,dropN_header,hd_header,dropN_header]
  exact ⟨rfl,rfl,rfl⟩
lemma finRange_drop_cons (n r : ℕ) (hr : r < n) :
    (finRange n).drop r = ⟨r, hr⟩ :: (finRange n).drop (r + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [hr])]
  simp
lemma pairs_eq_flatMap_range (n : ℕ) :
    pairs n = (finRange n).flatMap (fun i => rowPairs n i.1 i.2) := rfl
def mkCtx (n t inpLen : ℕ) : Ctx :=
  let N := n + (n - 2 * t)
  ⟨9 * N * N + inpLen + 16, N⟩
lemma mkCtx_valid (n t inpLen : ℕ) (ht : 1 ≤ t) (h2t : 2 * t ≤ n) :
    CtxValid (mkCtx n t inpLen) := by
  dsimp only [mkCtx]
  have hN2 : 2 ≤ n + (n - 2 * t) := by omega
  have h4N : 4 * (n + (n - 2 * t)) + 4 < 9 * (n + (n - 2 * t)) * (n + (n - 2 * t)) + inpLen + 16 := by nlinarith
  have hN2b : (n + (n - 2 * t)) * (n + (n - 2 * t)) + 2 < 9 * (n + (n - 2 * t)) * (n + (n - 2 * t)) + inpLen + 16 := by nlinarith
  exact ⟨by nlinarith, le_trans (by decide : 1 ≤ 2) hN2,
    lt_trans h4N lt_two_pow_self,
    lt_trans hN2b lt_two_pow_self⟩
def recordTail : ℕ → Bits → Bits
  | 0, s => s
  | n+1, s => (unpairB (recordTail n s)).2
lemma tailProgram {f : Bits → Bits} (hf : CPTs f) (n : ℕ) :
    CPTs (fun s => recordTail n (f s)) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact cpt_c (f := fun s => recordTail n (f s)) (g := fun s => (unpairB s).2) ih cpt_unpairB2
lemma fieldProgram {f : Bits → Bits} (hf : CPTs f) (n : ℕ) :
    CPTs (fun s => (unpairB (recordTail n (f s))).1) :=
  cpt_c (tailProgram hf n) cpt_unpairB1
abbrev scanCellProgram {count emit : Bits → Bits} (hn : CPTs count) (he : CPTs emit) :
    {f : Bits → Bits // CPTs f} := by
  have fixed := cpt_unpairB1
  have width := fieldProgram fixed 0
  have row := fieldProgram cpt_id 1
  have col := fieldProgram cpt_id 2
  have edge := fieldProgram cpt_id 3
  have more := cpt_c (cpt_c edge cpt_tail) cpt_dropN
  have data := cpt_sel (cpt_nzFlag (cpt_ltW width row col))
    (tailProgram cpt_id 3) (cpt_pairB2 more he)
  have next := q218 width col
  have wrap := cpt_nzFlag (cpt_eqW width next (q50 width hn))
  exact ⟨_,cpt_pairB2 fixed (cpt_pairB2 (cpt_sel wrap row (q218 width row))
    (cpt_pairB2 (cpt_sel wrap next (cpt_c width cpt_blank)) data))⟩

abbrev parseCellData : {f : Bits → Bits // CPTs f} := by
  have fixed := cpt_unpairB1
  have width := fieldProgram fixed 0
  have order := fieldProgram fixed 1
  have cells := fieldProgram fixed 2
  have row := fieldProgram cpt_id 1
  have col := fieldProgram cpt_id 2
  have edge := fieldProgram cpt_id 3
  have adj := fieldProgram cpt_id 4
  have weights := tailProgram cpt_id 5
  have allowed := cpt_c edge q35
  have weight := q50 width (cpt_c (cpt_c edge cpt_tail) cpt_hd)
  have forward := q82 width (cpt_rowOffset width row order) col
  have reverse := q82 width (cpt_rowOffset width col order) row
  have writePair {a v : Bits → Bits} (ha : CPTs a) (hv : CPTs v) :=
    cpt_sel allowed ha (cpt_setArr width cells (cpt_setArr width cells ha forward hv) reverse hv)
  exact ⟨_,cpt_pairB2 (writePair adj (q50 width (cpt_const [true]))) (writePair weights (q82 width weight weight))⟩
abbrev parseEdgeStepRawProgram := scanCellProgram (tailProgram cpt_unpairB1 3) parseCellData.property
abbrev parseEdgeStepRaw : Bits → Bits := parseEdgeStepRawProgram.val
def parseEdgeStep (y : Bits) : Bits := clampLen y (parseEdgeStepRaw y)
lemma cpt_parseEdgeStep : CPTs parseEdgeStep := cpt_clampLen cpt_id parseEdgeStepRawProgram.property
section
variable (n N : ℕ) (allowed : EdgeTest n)
def matPart (valF : Weights n) (r c : ℕ) : List ℕ :=
  (List.range N).flatMap (fun a => (List.range N).map (fun b =>
    if ha : a < n then
      if hb : b < n then
        if a < b then if (a < r ∨ (a = r ∧ b < c)) ∧ allowed (⟨a, ha⟩, ⟨b, hb⟩) then valF (⟨a, ha⟩, ⟨b, hb⟩) else 0
        else if b < a then if (b < r ∨ (b = r ∧ a < c)) ∧ allowed (⟨b, hb⟩, ⟨a, ha⟩) then valF (⟨b, hb⟩, ⟨a, ha⟩) else 0
        else 0
      else 0
    else 0))
def initAdj0 : List ℕ :=
  matPart n N allowed (fun _ => 1) n 0
def initWe0 (w : Weights n) : List ℕ :=
  matPart n N allowed (fun e => 2 * w e) n 0
end
def edgeTapeBound (n : ℕ) (allowed : EdgeTest n) (w : Weights n) :=
  ((pairs n).flatMap (edgeRec allowed w)).length
lemma rowCoordinates {N j : ℕ} (i : ℕ) (hj : j < N) :
    (i*N+j)/N = i ∧ (i*N+j)%N = j := by
  rw [Nat.mul_comm i N, Nat.mul_add_div (by omega : 0 < N), mul_add_mod,
    div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  simp
section
variable (N : ℕ) (f : ℕ → ℕ → ℕ)
lemma flatten_grid :
    (List.range N).flatMap (fun r => (List.range N).map (f r)) =
      (List.range (N*N)).map (fun k => f (k/N) (k%N)) := by
  rw [DSL.rows_flatten N N]
  apply flatMap_congr
  intro i _
  apply List.map_congr_left
  intro j hj
  obtain ⟨hr,hc⟩ := rowCoordinates i (List.mem_range.mp hj)
  simp [hr,hc]
lemma flatMap_range_len :
    ((List.range N).flatMap (fun r => (List.range N).map (f r))).length = N*N := by
  simp
lemma getD_flatMap_range (i j : ℕ) (hi : i < N) (hj : j < N) :
    ((List.range N).flatMap (fun r => (List.range N).map (f r))).getD (i*N+j) 0 = f i j := by
  rw [flatten_grid, getD_eq_getElem _ _ (by simp; nlinarith [Nat.mul_le_mul_right N (show i+1 ≤ N by omega)])]
  obtain ⟨hr,hc⟩ := rowCoordinates i hj
  simp [hr,hc]
end
lemma list_ext_getD {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hget : ∀ k < xs.length, xs.getD k 0 = ys.getD k 0) : xs = ys := by
  apply List.ext_getElem hlen
  intro k h1 h2
  have := hget k h1
  rwa [getD_eq_getElem _ _ h1, getD_eq_getElem _ _ h2] at this
lemma getD_set_eq (xs : List ℕ) (idx v k : ℕ) (hk : k < xs.length) :
    (xs.set idx v).getD k 0 = if k = idx then v else xs.getD k 0 := by
  rw [getD_eq_getElem _ _ (by rw [length_set]; exact hk)]
  by_cases h : k = idx
  · subst h; rw [if_pos rfl, List.getElem_set_self (by rw [length_set]; exact hk)]
  · rw [if_neg h, List.getElem_set_ne (Ne.symm h), getD_eq_getElem _ _ hk]
section
variable (n N : ℕ) (allowed : EdgeTest n) (valF : Weights n)
lemma matPart_len (r c : ℕ) :
    (matPart n N allowed valF r c).length = N * N := flatMap_range_len N _
lemma matPart_zero :
    matPart n N allowed valF 0 0 = replicate (N * N) 0 := by
  unfold matPart
  rw [flatten_grid]
  calc
    _ = (List.range (N*N)).map (fun _ => (0:ℕ)) := by
      apply List.map_congr_left
      intro k hk
      simp
    _ = _ := by simp
lemma matPart_row_end (i : ℕ) :
    matPart n N allowed valF i n = matPart n N allowed valF (i + 1) 0 := by
  dsimp only [matPart]; congr 1; funext a; congr 1; funext b
  grind only
end
lemma matPart_upd (n N : ℕ) (hNn : n ≤ N) (allowed : EdgeTest n) (valF : Weights n)
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    (if decide (i < j) && allowed (⟨i, hi⟩, ⟨j, hj⟩) then
      ((matPart n N allowed valF i j).set (i * N + j) (valF (⟨i, hi⟩, ⟨j, hj⟩))).set
        (j * N + i) (valF (⟨i, hi⟩, ⟨j, hj⟩))
      else matPart n N allowed valF i j) =
    matPart n N allowed valF i (j + 1) := by
  apply list_ext_getD (by split_ifs <;> simp [matPart_len])
  intro k hk
  have hkN2 : k < N * N := by split_ifs at hk <;> simp [matPart_len] at hk <;> exact hk
  have haN : k / N < N := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hkN2)
  have hbN : k % N < N := Nat.mod_lt k (by omega)
  have hk_eq : k = (k / N) * N + (k % N) := by linarith [Nat.div_add_mod k N]
  set a := k / N; set b := k % N
  have habN2 : a * N + b < N * N := by rwa [← hk_eq]
  have hidx_eq : ∀ u v, u < N → v < N → (a * N + b = u * N + v ↔ a = u ∧ b = v) := by
    intro u v hu hv
    constructor
    · grind only [rowCoordinates]
    · rintro ⟨rfl, rfl⟩; rfl
  have hiN : i < N := lt_of_lt_of_le hi hNn
  have hjN : j < N := lt_of_lt_of_le hj hNn
  rw [hk_eq]
  have unchanged (x y : ℕ) (ne : ¬(x = i ∧ y = j)) :
      (x < i ∨ x = i ∧ y < j) ↔ (x < i ∨ x = i ∧ y < j+1) := by omega
  by_cases hdo : i < j ∧ allowed (⟨i, hi⟩, ⟨j, hj⟩) = true
  · have hdoB : (decide (i < j) && allowed (⟨i, hi⟩, ⟨j, hj⟩)) = true := by simp [hdo.1, hdo.2]
    rw [if_pos hdoB, getD_set_eq _ _ _ _ (by rw [length_set, matPart_len]; exact habN2),
        getD_set_eq _ _ _ _ (by rw [matPart_len]; exact habN2)]
    simp only [hidx_eq j i hjN hiN, hidx_eq i j hiN hjN]
    dsimp only [matPart]
    rw [getD_flatMap_range N _ a b haN hbN, getD_flatMap_range N _ a b haN hbN]
    by_cases hji : a = j ∧ b = i <;> grind only
  · have hdoB : (decide (i < j) && allowed (⟨i, hi⟩, ⟨j, hj⟩)) = false := by
      cases hall : allowed (⟨i, hi⟩, ⟨j, hj⟩) <;> by_cases hij' : i < j <;> simp_all
    rw [if_neg (by simp [hdoB])]
    dsimp only [matPart]
    rw [getD_flatMap_range N _ a b haN hbN, getD_flatMap_range N _ a b haN hbN]
    have stay (x y : ℕ) (hx : x < n) (hy : y < n) (ord : x < y) :
        ((x < i ∨ x = i ∧ y < j) ∧ allowed (⟨x,hx⟩,⟨y,hy⟩) = true) ↔
        ((x < i ∨ x = i ∧ y < j+1) ∧ allowed (⟨x,hx⟩,⟨y,hy⟩) = true) := by
      by_cases hit : x = i ∧ y = j
      · grind only
      · rw [unchanged x y hit]
    by_cases ha : a < n <;> by_cases hb : b < n <;> simp only [ha,hb,↓reduceDIte]
    by_cases hab : a < b <;> (grind only)
section
variable (n t : ℕ) (allowed : EdgeTest n) (w : Weights n)
include t allowed w
lemma tape_price_bounds :
    edgeTapeBound n allowed w ≤ (graphTape t allowed w).length ∧
    ∀ e ∈ pairs n, w e ≤ edgeTapeBound n allowed w := by
  constructor
  · simp [edgeTapeBound,graphTape]; omega
  intro e he
  have h1 : ∀ (l : List (EdgeIndex n)), e ∈ l → w e ≤ (l.flatMap (edgeRec allowed w)).length := by
    intro l; induction l with
    | nil => intro h; exact (List.not_mem_nil h).elim
    | cons x r ih =>
      intro h; rw [flatMap_cons, length_append]
      rcases List.mem_cons.mp h with rfl | hr
      · dsimp only [edgeRec, header]; simp; omega
      · have := ih hr; omega
  exact h1 (pairs n) he
lemma two_w_lt_powB
    (e : EdgeIndex n) (he : e ∈ pairs n) :
    let inp := graphTape t allowed w
    2 * w e < 2 ^ (mkCtx n t inp.length).B := by
  intro inp
  have hle : w e ≤ inp.length := ((tape_price_bounds n t allowed w).2 e he).trans (tape_price_bounds n t allowed w).1
  have hlt2 : 2 * w e < 2 ^ (inp.length + 2) := by
    have hpow : inp.length + 1 < 2 ^ (inp.length + 1) := lt_two_pow_self
    have : 2 ^ (inp.length + 2) = 2 * 2 ^ (inp.length + 1) := by ring
    omega
  have hBe : inp.length + 2 ≤ (mkCtx n t inp.length).B := by dsimp only [mkCtx]; omega
  exact lt_of_lt_of_le hlt2 (pow_le_pow_right (by omega) hBe)
end
section
variable {B a b : ℕ} (hB : 1 ≤ B) (ha : a < 2 ^ B) (hb : b < 2 ^ B) (x y : Bits)
include hB ha hb
lemma sel_nzFlag_eqW :
    sel (nzFlag (eqW (un B) (encWord B a) (encWord B b))) x y = if a = b then y else x := by
  grind only [val, eqW, un, encWord, eqW_val, b4, encWord_val_of_lt, sel, nzFlag_nil_iff]
lemma sel_nzFlag_ltW :
    sel (nzFlag (ltW (un B) (encWord B a) (encWord B b))) x y = if a < b then y else x := by
  grind only [val, ltW, un, encWord, ltW_val, b4, encWord_val_of_lt, sel, nzFlag, nzFlag_nil_iff]
end
lemma natW_un_eq (B k : ℕ) : natW (un B) (un k) = encWord B k :=
  rfl
lemma incW_encWord {B k : ℕ} (hk : k < 2 ^ B) : incW (un B) (encWord B k) = encWord B (k + 1) :=
  eq_encWord_of_len_val (by rw [q215, b4]) (by rw [q214, b4, encWord_val_of_lt _ _ hk])
lemma nextEdgeRecord {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i < j)
    (allowed : EdgeTest n) (w : Weights n) (rest : Bits) :
    let e : EdgeIndex n := (⟨i,hi⟩,⟨j,hj⟩)
    let rem := (cellEdges e.1 e.2).flatMap (edgeRec allowed w) ++ rest
    rem = allowed e :: (header (w e) ++ rest) ∧ hd rem.tail = un (w e) ∧ dropN rem.tail = rest := by
  intro e rem
  have eq : rem = allowed e :: (header (w e) ++ rest) := by simp [rem,e,cellEdges,Fin.lt_def,hij,edgeRec]
  rw [eq]
  exact ⟨rfl,hd_header ..,dropN_header ..⟩
abbrev scanFrame (fixed : Bits) (width row col : ℕ) (payload : Bits) :=
  pairB fixed (pairB (encWord width row) (pairB (encWord width col) payload))
abbrev answerFrame (fixed : Bits) (width row col : ℕ) (tail bits score : Bits) :=
  scanFrame fixed width row col (pairB tail (pairB bits score))
abbrev matrixFrame (fixed : Bits) (width row col : ℕ) (tail : Bits) (adj weights : List ℕ) :=
  answerFrame fixed width row col tail (encArr width adj) (encArr width weights)
lemma cursorWordBounds {ctx : Ctx} {n i j : ℕ} (valid : CtxValid ctx)
    (size : n ≤ ctx.N) (row : i < n) (col : j < n) :
    n < 2^ctx.B ∧ i < 2^ctx.B ∧ j < 2^ctx.B ∧ j+1 < 2^ctx.B := by
  have := valid.N_lt
  omega
lemma scanCell_spec {count emit : Bits → Bits} (hc : CPTs count) (he : CPTs emit)
    {ctx : Ctx} {n i j : ℕ} (valid : CtxValid ctx) (sz : n ≤ ctx.N) (hi : i<n) (hj : j<n)
    (fixed rem a b : Bits) (width : (unpairB fixed).1 = un ctx.B)
    (size : count (answerFrame fixed ctx.B i j rem a b) = un n) :
    let src := answerFrame fixed ctx.B i j rem a b
    (scanCellProgram hc he).val src =
      scanFrame fixed ctx.B (if j+1=n then i+1 else i) (if j+1=n then 0 else j+1)
        (if i<j then pairB (dropN rem.tail) (emit src) else pairB rem (pairB a b)) := by
  obtain ⟨hn,hr,hc',hnc⟩ := cursorWordBounds valid sz hi hj
  dsimp only [scanCellProgram, recordTail, answerFrame, scanFrame]
  simp only [unpairB_pairB, width, size, natW_un_eq, incW_encWord hr, incW_encWord hc',
    ← encWord_zero, sel_nzFlag_eqW valid.B_pos hnc hn, sel_nzFlag_ltW valid.B_pos hr hc',
    encWord_branch]

lemma parseEdgeStep_step (ctx : Ctx) (hval : CtxValid ctx) (n : ℕ) (hNn : n ≤ ctx.N)
    (allowed : EdgeTest n) (w : Weights n)
    (i j : ℕ) (hi : i < n) (hj : j < n) (rest : Bits)
    (adjL weL : List ℕ)
    (hadjL : adjL.length = ctx.N * ctx.N) (hweL : weL.length = ctx.N * ctx.N) :
    let fixed := pairB (un ctx.B) (pairB (un ctx.N) (pairB (un (ctx.N * ctx.N)) (un n)))
    let rem := (cellEdges (⟨i,hi⟩ : Fin n) ⟨j,hj⟩).flatMap (edgeRec allowed w) ++ rest
    let rem' := rest
    let doE := decide (i < j) && allowed (⟨i, hi⟩, ⟨j, hj⟩)
    let adjL' := if doE then (adjL.set (i * ctx.N + j) 1).set (j * ctx.N + i) 1 else adjL
    let weL' := if doE then
      (weL.set (i * ctx.N + j) (2 * w (⟨i, hi⟩, ⟨j, hj⟩))).set (j * ctx.N + i) (2 * w (⟨i, hi⟩, ⟨j, hj⟩))
      else weL
    parseEdgeStep (matrixFrame fixed ctx.B i j rem adjL weL) =
    matrixFrame fixed ctx.B (if j + 1 = n then i + 1 else i) (if j + 1 = n then 0 else j + 1) rem' adjL' weL' := by
  intro fixed rem rem' doE adjL' weL'
  let edge : EdgeIndex n := (⟨i,hi⟩,⟨j,hj⟩)
  let frame (row col : ℕ) (tail : Bits) (adj weights : List ℕ) :=
    matrixFrame fixed ctx.B row col tail adj weights
  let src := frame i j rem adjL weL
  let dst := frame (if j+1=n then i+1 else i) (if j+1=n then 0 else j+1) rem' adjL' weL'
  have finish (htail : rem'.length ≤ rem.length) (raw : parseEdgeStepRaw src = dst) :
      parseEdgeStep src = dst := by
    have ha : adjL'.length = adjL.length := by dsimp only [adjL']; split_ifs <;> simp
    have hw : weL'.length = weL.length := by dsimp only [weL']; split_ifs <;> simp
    have size : dst.length ≤ src.length := by
      dsimp only [src,dst,frame]
      simp only [q7,encWord_len,encArr_len,ha,hw]
      omega
    change clampLen src (parseEdgeStepRaw src) = dst
    rw [raw,clampLen_eq_of_le _ _ size]
  change parseEdgeStep src = dst
  have step := scanCell_spec (tailProgram cpt_unpairB1 3) parseCellData.property hval hNn hi hj
    fixed rem (encArr ctx.B adjL) (encArr ctx.B weL) (by simp [fixed,unpairB_pairB])
    (by simp [fixed,recordTail,answerFrame,scanFrame,unpairB_pairB])
  have hN2lt : ctx.N * ctx.N < 2 ^ ctx.B := hval.N2_lt
  have hOneW : natW (un ctx.B) [true] = encWord ctx.B 1 := natW_un_eq ctx.B 1
  have hidx1_lt : i * ctx.N + j < ctx.N * ctx.N := by nlinarith
  have hidx2_lt : j * ctx.N + i < ctx.N * ctx.N := by nlinarith
  by_cases hij : i < j
  · obtain ⟨hrem_eq,hhd,hdn⟩ := nextEdgeRecord hi hj hij allowed w rest
    change rem = allowed edge :: (header (w edge) ++ rem') at hrem_eq
    change hd rem.tail = un (w edge) at hhd
    change dropN rem.tail = rem' at hdn
    apply finish (by rw [hrem_eq]; simp [header]; omega)
    apply step.trans
    dsimp only [dst,frame,parseCellData,recordTail,fixed]
    simp [hij,unpairB_pairB,natW_un_eq,hOneW,hhd,hdn,
      rowOffsetEncoded,addEncoded,← two_mul]
    dsimp only [adjL', weL', doE]
    by_cases hall : allowed edge = true <;> dsimp only [edge] at hall
    · have hq : q17 rem = [true] := by simp only [hrem_eq, edge, hall]; rfl
      have hqne : ([true] : Bits) ≠ [] := List.cons_ne_nil true []
      simp [hq, sel, hqne, hij, hall]
      have writeCell (xs : List ℕ) (idx value : ℕ) (size : xs.length = ctx.N * ctx.N)
          (bound : idx < ctx.N * ctx.N) :
          setArr (un ctx.B) (un (ctx.N * ctx.N)) (encArr ctx.B xs) (encWord ctx.B idx) (encWord ctx.B value) =
            encArr ctx.B (xs.set idx value) := by
        rw [← size]; exact setArr_spec ctx.B _ _ _ (lt_trans bound hN2lt)
      have writePair (xs : List ℕ) (value : ℕ) (size : xs.length = ctx.N*ctx.N) :
          _ := (congrArg (fun bits => setArr (un ctx.B) (un (ctx.N*ctx.N)) bits
                    (encWord ctx.B (j*ctx.N+i)) (encWord ctx.B value))
                  (writeCell xs _ value size hidx1_lt)).trans
            (writeCell (xs.set (i*ctx.N+j) value) _ value (by simpa using size) hidx2_lt)
      rw [writePair adjL 1 hadjL,writePair weL _ hweL]
    · simp_all [q17, sel, edge]
  · have hrem_eq : rem = rem' := by simp [rem,rem',cellEdges,Fin.lt_def,hij]
    have hdoF : doE = false := by dsimp only [doE]; simp [hij]
    apply finish (by rw [hrem_eq])
    apply step.trans
    simp [hij,hrem_eq,dst,frame,adjL',weL',hdoF]
lemma iterate_scan {α : Type} (f : α → α) (row : ℕ → α) (n : ℕ)
    (next : ∀ j < n, f (row j) = row (j+1)) : f^[n] (row 0) = row n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih (fun j hj => next j (by omega)), next k (by omega)]
lemma rowCells {n : ℕ} (i : Fin n) :
    (finRange n).flatMap (cellEdges i) = rowPairs n i i.isLt := by
  unfold rowPairs rowSlice
  generalize finRange n = xs
  induction xs with
  | nil => rfl
  | cons j js ih => by_cases pick : i < j <;> simp [flatMap_cons,cellEdges,pick,ih]

lemma scanLine {α σ : Type} {n : ℕ} (step : σ → σ) (pieces : Fin n → List α)
    (frame : ℕ → List α → List α → σ)
    (advance : ∀ (i : Fin n) pre rest,
      step (frame i pre (pieces i ++ rest)) = frame (i.val+1) (pre ++ pieces i) rest) :
    step^[n] (frame 0 [] ((finRange n).flatMap pieces)) =
      frame n ((finRange n).flatMap pieces) [] := by
  let state k := frame k (((finRange n).take k).flatMap pieces) (((finRange n).drop k).flatMap pieces)
  have next (k) (hk : k < n) : step (state k) = state (k+1) := by
    have takeNext : (finRange n).take (k+1) = (finRange n).take k ++ [⟨k,hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk)]
      simp
    dsimp only [state]
    rw [finRange_drop_cons n k hk,takeNext,flatMap_cons,flatMap_append,flatMap_singleton]
    exact advance ⟨k,hk⟩ _ _
  simpa [state,List.take_of_length_le (by simp : (finRange n).length ≤ n),
    List.drop_eq_nil_of_le (by simp : (finRange n).length ≤ n)] using iterate_scan step state n next

lemma scanTriangle {σ : Type} {n : ℕ} (step : σ → σ)
    (frame : ℕ → ℕ → List (EdgeIndex n) → List (EdgeIndex n) → σ)
    (advance : ∀ (i j : Fin n) pre rest, step (frame i j pre (cellEdges i j ++ rest)) =
      frame (if j.val+1=n then i.val+1 else i.val) (if j.val+1=n then 0 else j.val+1)
        (pre ++ cellEdges i j) rest) :
    step^[n*n] (frame 0 0 [] (pairs n)) = frame n 0 (pairs n) [] := by
  have row (i : Fin n) (pre rest : List (EdgeIndex n)) :
      step^[n] (frame i 0 pre (rowPairs n i i.isLt ++ rest)) =
        frame (i.val+1) 0 (pre ++ rowPairs n i i.isLt) rest := by
    let atColumn k left right := frame (if k=n then i.val+1 else i.val) (if k=n then 0 else k)
      (pre ++ left) (right ++ rest)
    have next (j : Fin n) l r : step (atColumn j l (cellEdges i j ++ r)) =
        atColumn (j.val+1) (l ++ cellEdges i j) r := by
      simpa [atColumn,if_neg (Nat.ne_of_lt j.isLt)] using
        advance i j (pre ++ l) (r ++ rest)
    have hn : 0 ≠ n := (Nat.zero_lt_of_lt i.isLt).ne
    simpa [atColumn,hn,rowCells] using scanLine step (cellEdges i) atColumn next
  rw [Function.iterate_mul,pairs_eq_flatMap_range]
  exact scanLine (step^[n]) (fun i => rowPairs n i i.isLt) (fun r => frame r 0) row
lemma parseEdgeStep_spec (n t : ℕ) (allowed : EdgeTest n) (w : Weights n)
    (ht : 1 ≤ t) (h2t : 2 * t ≤ n) :
    let inp := graphTape t allowed w
    let ctx := mkCtx n t inp.length
    let fixed := pairB (un ctx.B) (pairB (un ctx.N) (pairB (un (ctx.N * ctx.N)) (un n)))
    let init := matrixFrame fixed ctx.B 0 0 ((pairs n).flatMap (edgeRec allowed w)) (replicate (ctx.N * ctx.N) 0) (replicate (ctx.N * ctx.N) 0)
    parseEdgeStep^[n * n] init =
      matrixFrame fixed ctx.B n 0 [] (initAdj0 n ctx.N allowed) (initWe0 n ctx.N allowed w) := by
  intro inp ctx fixed init
  have hval := mkCtx_valid n t inp.length ht h2t
  have hNn : n ≤ ctx.N := by dsimp only [ctx, mkCtx]; omega
  let adjP := matPart n ctx.N allowed (fun _ => 1)
  let weP := matPart n ctx.N allowed (fun e => 2 * w e)
  let frame (r k : ℕ) (_pre edges : List (EdgeIndex n)) :=
    matrixFrame fixed ctx.B r k (edges.flatMap (edgeRec allowed w)) (adjP r k) (weP r k)
  have move (i j : Fin n) (pre edges : List (EdgeIndex n)) :
      parseEdgeStep (frame i j pre (cellEdges i j ++ edges)) =
        frame (if j.val+1=n then i.val+1 else i.val) (if j.val+1=n then 0 else j.val+1)
          (pre ++ cellEdges i j) edges := by
    dsimp only [frame]
    rw [flatMap_append,parseEdgeStep_step ctx hval n hNn allowed w i j i.isLt j.isLt _
      (adjP i j) (weP i j) (matPart_len ..) (matPart_len ..),
      matPart_upd n ctx.N hNn allowed (fun _ => 1) i j i.isLt j.isLt,
      matPart_upd n ctx.N hNn allowed (fun e => 2*w e) i j i.isLt j.isLt]
    by_cases last : j.val+1=n <;> simp [last,adjP,weP,matPart_row_end,fixed]
  simpa [init,frame,adjP,weP,matPart_zero,initAdj0,initWe0] using
    scanTriangle parseEdgeStep frame move
abbrev mkRawInitBitProgram : {f : Bits → Bits // CPTs f} := by
  have hNU := cpt_hd
  have hR1 := cpt_dropN
  have hTU := cpt_c hR1 cpt_hd
  have hED := cpt_c hR1 cpt_dropN
  have hDU := cpt_dropN' (cpt_app2 hTU hTU) hNU
  have hUN := cpt_app2 hNU hDU
  have hU2N := cpt_app2 hUN hUN
  have hU4N := cpt_app2 (cpt_app2 hU2N hU2N) (cpt_const [true, true, true, true])
  have hUN2 := q42 hUN hUN
  have hU3N2 := cpt_app2 (cpt_app2 hUN2 hUN2) hUN2
  have hWU := cpt_app2 (cpt_app2 (cpt_app2 (cpt_app2 hU3N2 hU3N2) hU3N2) q89) (cpt_const (un 16))
  have hFix := cpt_pairB2 hWU (cpt_pairB2 hUN (cpt_pairB2 hUN2 hNU))
  have hZN2 := cpt_c (q42 hWU hUN2) cpt_blank
  have hZ0 := cpt_c hWU cpt_blank
  have hInitP := cpt_pairB2 hFix (cpt_pairB2 hZ0 (cpt_pairB2 hZ0
    (cpt_pairB2 hED (cpt_pairB2 hZN2 hZN2))))
  have hFinP := cpt_iterLen cpt_parseEdgeStep (fun y => clampLen_le y _) (q42 hNU hNU) hInitP
  have hAdj := fieldProgram hFinP 4
  have hWe := tailProgram hFinP 5
  have hPrice := q50 hWU hED
  have hCtxB := cpt_pairB2 hWU (cpt_pairB2 hUN (cpt_pairB2 hU2N (cpt_pairB2 hU4N hUN2)))
  have hNW_n := q50 hWU hNU
  have hNW_t := q50 hWU hTU
  have hZN := cpt_c (q42 hWU hUN) cpt_blank
  have hZ2N := cpt_c (q42 hWU hU2N) cpt_blank
  have hRegsB := cpt_pairB2 hZ0 (cpt_pairB2 hZ0 (cpt_pairB2 hZ0 (cpt_pairB2 hNW_n
    (cpt_pairB2 hNW_t (cpt_pairB2 hPrice (cpt_pairB2 hZ0 (cpt_pairB2 hZ0 (cpt_const []))))))))
  have hArrsB := cpt_pairB2 hAdj (cpt_pairB2 hWe (cpt_pairB2 hZN (cpt_pairB2 hZN (cpt_pairB2 hZN
    (cpt_pairB2 hZN (cpt_pairB2 hZN (cpt_pairB2 hZN (cpt_pairB2 hZN2 (cpt_pairB2 hZN2
      (cpt_pairB2 hZN2 (cpt_pairB2 hZN2 (cpt_pairB2 hZ2N (cpt_pairB2 hZ2N
        (cpt_pairB2 hZ2N (cpt_pairB2 hZ2N (cpt_pairB2 hZN (cpt_const [])))))))))))))))))
  exact ⟨_, (cpt_pairB2 hCtxB (cpt_pairB2 hRegsB hArrsB))⟩
abbrev mkRawInitBit : Bits → Bits := mkRawInitBitProgram.val
lemma cpt_mkRawInitBit : CPTs mkRawInitBit := mkRawInitBitProgram.property
lemma mulU_un_un (a b : ℕ) : mulU (un a) (un b) = un (a * b) := by
  simp [mulU]
lemma blank_un_mul (B k : ℕ) : blank (un (B * k)) = encArr B (replicate k 0) := by
  rw [Nat.mul_comm]
  induction k with
  | zero => simp [un, blank, encArr]
  | succ m ih =>
    rw [succ_mul, Nat.add_comm, replicate_succ, encArr_cons, encWord_zero]
    dsimp only [un, blank] at ih ⊢
    rw [replicate_add, map_append, ih]
def rawInitState (n t : ℕ) (allowed : EdgeTest n) (w : Weights n) : State :=
  let N := n + (n - 2 * t)
  { reg := fun r =>
      match r.1 with
      | 3 => n
      | 4 => t
      | 5 => edgeTapeBound n allowed w
      | _ => 0
    arr := fun a =>
      match a.1 with
      | 0 => initAdj0 n N allowed
      | 1 => initWe0 n N allowed w
      | 2 | 3 | 4 | 5 | 6 | 7 | 16 => replicate N 0
      | 8 | 9 | 10 | 11 => replicate (N * N) 0
      | _ => replicate (2 * N) 0 }
end
section
lemma mkRawInitBit_spec (n t : ℕ) (allowed : EdgeTest n) (w : Weights n)
    (ht : 1 ≤ t) (h2t : 2 * t ≤ n) :
    let inp := graphTape t allowed w
    let ctx := mkCtx n t inp.length
    WellFormed ctx (rawInitState n t allowed w) ∧
    mkRawInitBit inp = encAll ctx (rawInitState n t allowed w) := by
  intro inp ctx
  have hval := mkCtx_valid n t inp.length ht h2t
  have hN_ge_n : n ≤ ctx.N := by dsimp only [ctx, mkCtx]; omega
  have hwm_le := (tape_price_bounds n t allowed w).1
  have hwm_lt : edgeTapeBound n allowed w < 2 ^ ctx.B := by
    have h1 : inp.length < ctx.B := by dsimp only [ctx, mkCtx]; omega
    exact lt_of_le_of_lt hwm_le (lt_trans h1 lt_two_pow_self)
  have h2w_lt : ∀ e ∈ pairs n, 2 * w e < 2 ^ ctx.B := fun e he => two_w_lt_powB n t allowed w e he
  have hwf : WellFormed ctx (rawInitState n t allowed w) := by
    refine ⟨hval, fun r => ?_, fun a => ?_⟩
    · fin_cases r <;> dsimp [rawInitState]
      all_goals (try positivity)
      · exact lt_of_le_of_lt hN_ge_n hval.N_lt
      · exact lt_of_le_of_lt (by omega : t ≤ n) (lt_of_le_of_lt hN_ge_n hval.N_lt)
      · exact hwm_lt
    · fin_cases a <;> simp only [rawInitState, ArrTag, BoundTag.val]
      all_goals (try exact ⟨by simp [ctx, mkCtx], fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; positivity⟩)
      · refine ⟨matPart_len .., fun x hx => ?_⟩
        dsimp only [initAdj0, matPart] at hx
        obtain ⟨a, _, hx1⟩ := mem_flatMap.mp hx
        obtain ⟨b, _, rfl⟩ := mem_map.mp hx1
        have h1 := hval.one_lt
        have h0 : 0 < 2 ^ ctx.B := by omega
        split_ifs <;> assumption
      · refine ⟨matPart_len .., fun x hx => ?_⟩
        dsimp only [initWe0, matPart] at hx
        obtain ⟨a, _, hx1⟩ := mem_flatMap.mp hx
        obtain ⟨b, _, rfl⟩ := mem_map.mp hx1
        split_ifs with h1 h2 h3 h4 h5 h6
        · exact h2w_lt _ ((mem_pairs_iff n _).mpr h3)
        · positivity
        · exact h2w_lt _ ((mem_pairs_iff n _).mpr h5)
        · positivity
        · positivity
        · positivity
        · positivity
  refine ⟨hwf, ?_⟩
  obtain ⟨hhd_n,hhd_t,hdn_2⟩ := read_headers n t ((pairs n).flatMap (edgeRec allowed w))
  change hd inp = _ at hhd_n
  change hd (dropN inp) = _ at hhd_t
  change dropN (dropN inp) = _ at hdn_2
  have hdu : dropN' (un t ++ un t) (un n) = un (n - 2 * t) := by
    rw [q40, length_append, b4]
    dsimp only [un]; rw [List.drop_replicate]; congr 1; omega
  have huN : un n ++ un (n - 2 * t) = un ctx.N := by
    dsimp only [un, ctx, mkCtx]; rw [← replicate_add]
  have hu2N : un ctx.N ++ un ctx.N = un (2 * ctx.N) := by
    dsimp only [un]; rw [← replicate_add]; congr 1; omega
  have hu4N : un (2 * ctx.N) ++ un (2 * ctx.N) ++ [true, true, true, true] = un (4 * ctx.N + 4) := by
    dsimp only [un]
    rw [← replicate_add]
    have h4 : ([true, true, true, true] : Bits) = replicate 4 true := rfl
    rw [h4, ← replicate_add]; congr 1; omega
  have hq47 : q47 inp = un inp.length := rfl
  have hwU : (un (ctx.N * ctx.N) ++ un (ctx.N * ctx.N) ++ un (ctx.N * ctx.N)) ++
      (un (ctx.N * ctx.N) ++ un (ctx.N * ctx.N) ++ un (ctx.N * ctx.N)) ++
      (un (ctx.N * ctx.N) ++ un (ctx.N * ctx.N) ++ un (ctx.N * ctx.N)) ++ un inp.length ++ un 16 = un ctx.B := by
    dsimp only [un, ctx, mkCtx]
    simp only [← replicate_add]; congr 1; ring
  have hnn_len : (mulU (un n) (un n)).length = n * n := by rw [mulU_un_un, b4]
  let fixed := pairB (un ctx.B) (pairB (un ctx.N) (pairB (un (ctx.N * ctx.N)) (un n)))
  have hps : parseEdgeStep^[n*n]
      (matrixFrame fixed ctx.B 0 0 ((pairs n).flatMap (edgeRec allowed w))
        (replicate (ctx.N*ctx.N) 0) (replicate (ctx.N*ctx.N) 0)) =
      matrixFrame fixed ctx.B n 0 [] (initAdj0 n ctx.N allowed) (initWe0 n ctx.N allowed w) :=
    parseEdgeStep_spec n t allowed w ht h2t
  dsimp only [matrixFrame,answerFrame,scanFrame,fixed] at hps
  have price : natW (un ctx.B) ((pairs n).flatMap (edgeRec allowed w)) =
      encWord ctx.B (edgeTapeBound n allowed w) :=
    eq_encWord_of_len_val (by rw [q54,b4]) (by rw [q114,b4]; rfl)
  dsimp only [mkRawInitBit,mkRawInitBitProgram,recordTail]
  simp only [hhd_n, hhd_t, hdn_2, hdu, huN, hu2N, hu4N, mulU_un_un, hq47, hwU, b4, blank_un_mul]
  simp only [← encWord_zero]
  simp only [hps, unpairB_pairB, natW_un_eq,price]
  rfl
abbrev initGraphOpProgram : { f : StateOp // IsCptOp f } := by
  have hcond := either
      (both (lessThan argA (readReg rOrigN))
                     (atMost (readReg rOrigN) argB))
      (both (atMost (readReg rOrigN) argA)
                     (lessThan argB (readReg rOrigN)))
  have h1 := mapArr2D aAdj rfl (selectWord hcond oneExpr
    (readArr aAdj (addM (rowOffset argA) argB)))
  have h1' : IsCptOp (fun ctx st => { st with arr := update st.arr aAdj ((List.range ctx.N).flatMap (fun i => (List.range ctx.N).map (fun j =>
        if (decide (i < st.reg rOrigN) && decide (st.reg rOrigN ≤ j)) ||
           (decide (st.reg rOrigN ≤ i) && decide (j < st.reg rOrigN))
        then 1 else (st.arr aAdj).getD ((i * ctx.N + j) % 2 ^ ctx.B) 0))) }) := by
    apply h1.of_eq
    intro ctx st hwf
    congr 1; congr 1
    apply flatMap_congr
    intro i hi
    · grind only [BoundTag.val]
  have h2 := mapArr aMatch sizeExpr
  have h3 := mapArr aY (addM (addM (readReg rAux0) (readReg rAux0)) IsCptExpr.offset)
  have h4 := mapArr aBpar twiceSizeExpr
  have h5 := mapArr aPend sizeExpr
  exact ⟨_, ((h1'.comp h2).comp h3).comp (h4.comp h5)⟩
abbrev initGraphOp : StateOp := initGraphOpProgram.val
lemma cpt_initGraphOp : IsCptOp initGraphOp := initGraphOpProgram.property
abbrev formatCellData : {f : Bits → Bits // CPTs f} := by
  have fixed := cpt_unpairB1
  have width := fieldProgram fixed 0
  have row := fieldProgram cpt_id 1
  have col := fieldProgram cpt_id 2
  have edge := fieldProgram cpt_id 3
  have bits := fieldProgram cpt_id 4
  have score := tailProgram cpt_id 5
  have mate := cpt_getArr width (fieldProgram fixed 1) (tailProgram fixed 3) row
  have picked := cpt_nzFlag (cpt_eqW width mate col)
  have flag := cpt_sel picked (cpt_const [false]) (cpt_const [true])
  have value := cpt_sel picked (cpt_const []) (cpt_c (cpt_c edge cpt_tail) cpt_hd)
  exact ⟨_,cpt_pairB2 (cpt_app2 bits flag) (cpt_app2 score value)⟩
abbrev formatEdgeStepRawProgram := scanCellProgram (fieldProgram cpt_unpairB1 2) formatCellData.property
abbrev formatEdgeStepRaw : Bits → Bits := formatEdgeStepRawProgram.val
def formatEdgeStep (y : Bits) : Bits := clampLen y (formatEdgeStepRaw y)
lemma cpt_formatEdgeStep : CPTs formatEdgeStep := cpt_clampLen cpt_id formatEdgeStepRawProgram.property
abbrev formatOutputBitProgram : {f : Bits → Bits // CPTs f} := by
  have hInp := cpt_unpairB1
  have hAll := cpt_unpairB2
  have hC := cpt_c hAll cpt_unpairB1
  have hSt := cpt_c hAll cpt_unpairB2
  have hW := cpt_c hC cpt_ctxW
  have hUN := cpt_c hC (cpt_ctxWire .bN)
  have hRegs := cpt_c hSt cpt_unpairB1
  have hArrs := cpt_c hSt cpt_unpairB2
  have hDone := cpt_c hRegs (cpt_getVec rDone)
  have hIsImp := cpt_eqW hW hDone (q50 hW (cpt_const [true, true]))
  have hMatch := cpt_c hArrs (cpt_getVec aMatch)
  have hNU := cpt_c hInp cpt_hd
  have hED := cpt_c (cpt_c hInp cpt_dropN) cpt_dropN
  have hFix := cpt_pairB2 hW (cpt_pairB2 hUN (cpt_pairB2 hNU hMatch))
  have hZ0 := cpt_c hW cpt_blank
  have hInitF := cpt_pairB2 hFix (cpt_pairB2 hZ0 (cpt_pairB2 hZ0
    (cpt_pairB2 hED (cpt_pairB2 (cpt_const []) (cpt_const [])))))
  have hFinF := cpt_iterLen cpt_formatEdgeStep (fun y => clampLen_le y _) (q42 hNU hNU) hInitF
  have hBits := fieldProgram hFinF 4
  have hSum := tailProgram hFinF 5
  have hOk := cpt_app2 (cpt_app2 (cpt_app2 (cpt_const [true]) hBits) hSum) (cpt_const [false])
  exact ⟨_, (cpt_sel (cpt_nzFlag hIsImp) hOk (cpt_const [false]))⟩
abbrev formatOutputBit : Bits → Bits := formatOutputBitProgram.val
lemma cpt_formatOutputBit : CPTs formatOutputBit := formatOutputBitProgram.property
lemma formatEdgeStep_step (ctx : Ctx) (st : State) (hwf : WellFormed ctx st) (n : ℕ) (hNn : n ≤ ctx.N)
    (allowed : EdgeTest n) (w : Weights n)
    (i j : ℕ) (hi : i < n) (hj : j < n) (rest bits sumU : Bits) :
    let fixed := pairB (un ctx.B) (pairB (un ctx.N) (pairB (un n) (encArr ctx.B (st.arr aMatch))))
    let rem := (cellEdges (⟨i,hi⟩ : Fin n) ⟨j,hj⟩).flatMap (edgeRec allowed w) ++ rest
    let rem' := rest
    let isM := decide ((st.arr aMatch).getD i 0 = j)
    let bits' := if i < j then bits ++ [isM] else bits
    let sumU' := if i < j then sumU ++ (if isM then un (w (⟨i, hi⟩, ⟨j, hj⟩)) else []) else sumU
    formatEdgeStep (answerFrame fixed ctx.B i j rem bits sumU) =
    answerFrame fixed ctx.B (if j + 1 = n then i + 1 else i) (if j + 1 = n then 0 else j + 1) rem' bits' sumU' := by
  intro fixed rem rem' isM bits' sumU'
  let frame (row col : ℕ) (tail answer score : Bits) :=
    answerFrame fixed ctx.B row col tail answer score
  let src := frame i j rem bits sumU
  let dst := frame (if j+1=n then i+1 else i) (if j+1=n then 0 else j+1) rem' bits' sumU'
  have finish (raw : formatEdgeStepRaw src = dst) (bound : dst.length ≤ src.length) :
      formatEdgeStep src = dst := by
    change clampLen src (formatEdgeStepRaw src) = dst
    rw [raw,clampLen_eq_of_le _ _ bound]
  have hval := hwf.1
  have step := scanCell_spec (fieldProgram cpt_unpairB1 2) formatCellData.property hval hNn hi hj
    fixed rem bits sumU (by simp [fixed,unpairB_pairB])
    (by simp [fixed,recordTail,answerFrame,scanFrame,unpairB_pairB])
  have hilt := lt_of_lt_of_le hi (lt_of_le_of_lt hNn hval.N_lt).le
  have hjlt := lt_of_lt_of_le hj (lt_of_le_of_lt hNn hval.N_lt).le
  have hmlen : (st.arr aMatch).length = ctx.N := (hwf.2.2 aMatch).1
  have hmi : getArr (un ctx.B) (un ctx.N) (encArr ctx.B (st.arr aMatch)) (encWord ctx.B i) =
      encWord ctx.B ((st.arr aMatch).getD i 0) := by
    rw [← hmlen]; exact getArr_spec ctx.B (st.arr aMatch) i hilt
  have hmilt : (st.arr aMatch).getD i 0 < 2 ^ ctx.B := by
    have hiN : i < (st.arr aMatch).length := by rw [hmlen]; exact lt_of_lt_of_le hi hNn
    rw [getD_eq_getElem _ _ hiN]; exact (hwf.2.2 aMatch).2 _ (List.getElem_mem hiN)
  by_cases hij : i < j
  · obtain ⟨hrem_eq,hhd,hdn⟩ := nextEdgeRecord hi hj hij allowed w rest
    change rem = allowed (⟨i,hi⟩,⟨j,hj⟩) :: (header (w (⟨i,hi⟩,⟨j,hj⟩)) ++ rem') at hrem_eq
    change hd rem.tail = un (w (⟨i,hi⟩,⟨j,hj⟩)) at hhd
    change dropN rem.tail = rem' at hdn
    apply finish
    · apply step.trans
      dsimp only [dst,frame,formatCellData,recordTail,fixed,bits',sumU',isM]
      simp only [hij,↓reduceIte,unpairB_pairB,hmi,hhd,hdn,sel_nzFlag_eqW hval.B_pos hmilt hjlt]
      by_cases hm : (st.arr aMatch).getD i 0 = j <;> (simp_all)
    · dsimp only [src,dst,frame]
      simp only [q7, encWord_len, bits', sumU', hij, ↓reduceIte, length_append, List.length_singleton]
      have hremL : rem.length = w (⟨i, hi⟩, ⟨j, hj⟩) + 2 + rem'.length := by
        rw [hrem_eq]; simp [header]; omega
      have haddL : (if isM = true then un (w (⟨i, hi⟩, ⟨j, hj⟩)) else []).length ≤ w (⟨i, hi⟩, ⟨j, hj⟩) := by
        split_ifs
        · rw [b4]
        · simp
      omega

  · have hrem_eq : rem = rem' := by simp [rem,rem',cellEdges,Fin.lt_def,hij]
    apply finish
    · apply step.trans
      simp [hij,hrem_eq,dst,frame,bits',sumU']
    · grind only [q7, encWord_len]

lemma unaryFilteredSum {α : Type} [DecidableEq α] (pred : α → Prop) [DecidablePred pred]
    (weight : α → ℕ) (xs : List α) (distinct : xs.Nodup) :
    xs.flatMap (fun x => if pred x then un (weight x) else []) = un ((xs.toFinset.filter pred).sum weight) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have missing : x ∉ xs.toFinset.filter pred := fun h => fresh (mem_toFinset.mp (mem_filter.mp h).1)
    rw [flatMap_cons, ih tail, List.toFinset_cons, Finset.filter_insert]
    by_cases take : pred x <;> (simp_all [un])
lemma formatOutputBit_spec (n t : ℕ) (allowed : EdgeTest n) (w : Weights n) (st : State)
    (hwf : WellFormed (mkCtx n t (graphTape t allowed w).length) st) :
    let inp := graphTape t allowed w
    let ctx := mkCtx n t inp.length
    let S : Finset (EdgeIndex n) := (pairs n).toFinset.filter (fun e => (st.arr aMatch).getD e.1.1 0 = e.2.1)
    (st.reg rDone = 2 → formatOutputBit (pairB inp (encAll ctx st)) = [false]) ∧
    (st.reg rDone ≠ 2 → formatOutputBit (pairB inp (encAll ctx st)) =
      [true] ++ (pairs n).map (fun e => decide (e ∈ S)) ++ header (S.sum w)) := by
  intro inp ctx S
  have hval := hwf.1
  have hN_ge_n : n ≤ ctx.N := by dsimp only [ctx, mkCtx]; omega
  have hBpos : 1 ≤ ctx.B := hval.B_pos
  have h2lt : 2 < 2 ^ ctx.B :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (pow_le_pow_right (by decide : 0 < 2) (le_trans (by decide : 2 ≤ 16) hval.hB))
  have htwoW : natW (un ctx.B) [true, true] = encWord ctx.B 2 := natW_un_eq ctx.B 2
  obtain ⟨hhd_n,_,hdn_2⟩ := read_headers n t ((pairs n).flatMap (edgeRec allowed w))
  change hd inp = _ at hhd_n
  change dropN (dropN inp) = _ at hdn_2
  set fixed := pairB (un ctx.B) (pairB (un ctx.N) (pairB (un n) (encArr ctx.B (st.arr aMatch))))
  let pairBit (e : EdgeIndex n) : Bool := decide ((st.arr aMatch).getD e.1.1 0 = e.2.1)
  let pairSumU (l : List (EdgeIndex n)) : Bits :=
    l.flatMap (fun e => if pairBit e then un (w e) else [])
  let frame (r k : ℕ) (pre edges : List (EdgeIndex n)) :=
    answerFrame fixed ctx.B r k (edges.flatMap (edgeRec allowed w)) (pre.map pairBit) (pairSumU pre)
  have move (i j : Fin n) (pre edges : List (EdgeIndex n)) :
      formatEdgeStep (frame i j pre (cellEdges i j ++ edges)) =
        frame (if j.val+1=n then i.val+1 else i.val) (if j.val+1=n then 0 else j.val+1)
          (pre ++ cellEdges i j) edges := by
    dsimp only [frame]
    rw [flatMap_append,formatEdgeStep_step ctx st hwf n hN_ge_n allowed w i j i.isLt j.isLt]
    by_cases pick : i.val<j.val <;> simp [cellEdges,Fin.lt_def,pick,pairSumU,pairBit,fixed]
  have hbits_eq : (pairs n).map pairBit = (pairs n).map (fun e => decide (e ∈ S)) := by
    apply map_congr_left; intro e he
    simp [pairBit, S, mem_toFinset, he]
  have hsumU_eq : pairSumU (pairs n) = un (S.sum w) := by
    simpa [pairSumU,pairBit,S] using unaryFilteredSum (fun e : EdgeIndex n => (st.arr aMatch).getD e.1.1 0 = e.2.1) w _ (pairs_nodup n)
  have hfinF : formatEdgeStep^[(mulU (un n) (un n)).length]
      (answerFrame fixed ctx.B 0 0 ((pairs n).flatMap (edgeRec allowed w)) [] []) =
      answerFrame fixed ctx.B n 0 [] ((pairs n).map (fun e => decide (e ∈ S))) (un (S.sum w)) := by
    rw [mulU_un_un,b4]
    simpa only [frame,flatMap_nil,List.map_nil,show pairSumU [] = [] from rfl,hbits_eq,hsumU_eq] using
      scanTriangle formatEdgeStep frame move
  have hbase : formatOutputBit (pairB inp (encAll ctx st)) =
      if st.reg rDone = 2 then [false]
      else [true] ++ (pairs n).map (fun e => decide (e ∈ S)) ++ header (S.sum w) := by
    dsimp only [formatOutputBit,formatOutputBitProgram,recordTail, encAll, encState]
    simp only [unpairB_pairB, ctxW_encCtx, ctxWire_encCtx, BoundTag.val, getVec_encVec,
      htwoW, hhd_n, hdn_2, ← encWord_zero]
    rw [hfinF]
    simp [unpairB_pairB]
    rw [sel_nzFlag_eqW hBpos (hwf.2.1 rDone) h2lt]
    simp only [header, un]
  rw [hbase]
  grind only
def solveWith (algBit : Bits → Bits) (input : Bits) : Bits :=
  let nU := hd input
  let tU := hd (dropN input)
  let tooBig := dropN' nU (tU ++ tU)
  sel tooBig
    (sel tU
      ([true] ++ emptyMatchBits (dropN (dropN input)) ++ [false])
      (formatOutputBit (pairB input (algBit (mkRawInitBit input)))))
    [false]
lemma cpt_solveWith {algBit : Bits → Bits} (halg : CPTs algBit) :
    CPTs (solveWith algBit) := by
  have hNU := cpt_hd
  have hTU := cpt_c cpt_dropN cpt_hd
  have hTooBig := cpt_dropN' hNU (cpt_app2 hTU hTU)
  have hZero := cpt_app2 (cpt_app2 (cpt_const [true]) (cpt_c (cpt_c cpt_dropN cpt_dropN) cpt_emptyMatchBits))
    (cpt_const [false])
  have hMain := cpt_c (cpt_pairB2 cpt_id (cpt_c cpt_mkRawInitBit halg)) cpt_formatOutputBit
  exact cpt_sel hTooBig (cpt_sel hTU hZero hMain) (cpt_const [false])
lemma solveWith_spec {alg : StateOp} (halg : IsCptOp alg) :
    ∃ f : Bits → Bits, CPTs f ∧
      ∀ (n t : ℕ) (allowed : EdgeTest n) (w : Weights n),
        let inp := graphTape t allowed w
        (2 * t > n → f inp = [false]) ∧
        (t = 0 → f inp = [true] ++ (pairs n).map (fun _ => false) ++ header 0) ∧
        (1 ≤ t → 2 * t ≤ n →
          let ctx := mkCtx n t inp.length
          let finSt := alg ctx (initGraphOp ctx (rawInitState n t allowed w))
          let S : Finset (EdgeIndex n) :=
            (pairs n).toFinset.filter (fun e => (finSt.arr aMatch).getD e.1.1 0 = e.2.1)
          WellFormed ctx finSt ∧
          (finSt.reg rDone = 2 → f inp = [false]) ∧
          (finSt.reg rDone ≠ 2 → f inp = [true] ++ (pairs n).map (fun e => decide (e ∈ S)) ++ header (S.sum w))) := by
  obtain ⟨gFull, hgCpt, hgSpec⟩ := cpt_initGraphOp.comp halg
  refine ⟨solveWith gFull, cpt_solveWith hgCpt, ?_⟩
  intro n t allowed w
  set inp := graphTape t allowed w
  obtain ⟨hhd_n,hhd_t,edgeTape⟩ := read_headers n t ((pairs n).flatMap (edgeRec allowed w))
  change hd inp = _ at hhd_n
  change hd (dropN inp) = _ at hhd_t
  have htb : dropN' (un n) (un t ++ un t) = [] ↔ 2 * t ≤ n := by
    simp [q40, List.drop_eq_nil_iff]; omega
  refine ⟨?_, ?_, ?_⟩
  · simp_all [solveWith, sel, dropN', un]
  · intro ht0
    subst ht0
    dsimp only [solveWith, sel]
    rw [hhd_n, hhd_t]
    have h0 := htb.mpr (by omega)
    have hun0 : un 0 = [] := rfl
    rw [if_pos h0, if_pos hun0]
    change dropN (dropN inp) = _ at edgeTape
    rw [edgeTape,emptyMatch_records]
    rfl
  · intro ht1 h2t
    dsimp only [solveWith, sel]
    rw [hhd_n, hhd_t]
    have htne : un t ≠ [] := by cases t with | zero => omega | succ k => simp [un]
    rw [if_pos (htb.mpr h2t), if_neg htne]
    obtain ⟨hwf0, hrawEq⟩ := mkRawInitBit_spec n t allowed w ht1 h2t
    obtain ⟨hwfFin, hfinEq⟩ := hgSpec (mkCtx n t inp.length) (rawInitState n t allowed w) hwf0
    rw [hrawEq, hfinEq]
    have hfmt := formatOutputBit_spec n t allowed w _ hwfFin
    exact ⟨hwfFin, hfmt.1, hfmt.2⟩
end
end Codec
namespace Algo
open PEqualNP.Library Lib Lib.Universal Lib.Machines MachineBits DSL Codec
open IsCptExpr (argA argB argC addM findFirstC mod2)
open IsCptOp (setReg)
def rSaveU : Fin 8 := rOrigN
def rSaveV : Fin 8 := rOrigT
def idx2D (ctx : Ctx) (u v : ℕ) : ℕ := (u * ctx.N % 2 ^ ctx.B + v) % 2 ^ ctx.B
abbrev UnaryTest (f : Ctx → State → ℕ → Bool) : Prop :=
  ∀ {x : EVal}, IsCptExpr x → IsCptBool (fun c s a b d => f c s (x c s a b d))
abbrev UnaryAccessor (f : Ctx → State → ℕ → ℕ) : Prop :=
  ∀ {x : EVal}, IsCptExpr x → IsCptExpr (fun c s a b d => f c s (x c s a b d))
abbrev BinaryTest (f : Ctx → State → ℕ → ℕ → Bool) : Prop :=
  ∀ {x y : EVal}, IsCptExpr x → IsCptExpr y → IsCptBool (fun c s a b d => f c s (x c s a b d) (y c s a b d))
abbrev BinaryAccessor (f : Ctx → State → ℕ → ℕ → ℕ) : Prop :=
  ∀ {x y : EVal}, IsCptExpr x → IsCptExpr y → IsCptExpr (fun c s a b d => f c s (x c s a b d) (y c s a b d))
lemma cpt_idx2D : BinaryAccessor (fun c _ => idx2D c) :=
  fun {eu ev} hu hv => addM (rowOffset hu) hv
lemma idx2D_eq {ctx : Ctx} (hval : CtxValid ctx) {u v : ℕ} (hu : u < ctx.N) (hv : v < ctx.N) :
    idx2D ctx u v = u * ctx.N + v := by
  dsimp only [idx2D]
  have h2 : u * ctx.N + v < ctx.N * ctx.N := by nlinarith
  have hN2 := hval.N2_lt
  simp [mod_eq_of_lt (lt_trans h2 hN2)]
section
variable (ctx : Ctx) (st : State) (u v : ℕ)
def gAdj : ℕ := (st.arr aAdj).getD (idx2D ctx u v) 0
def gWe : ℕ := (st.arr aWe).getD (idx2D ctx u v) 0
end
def gMatch (st : State) (v : ℕ) : ℕ := (st.arr aMatch).getD v 0
def gY (st : State) (v : ℕ) : ℕ := (st.arr aY).getD v 0
section
variable (st : State) (s : ℕ)
def gAct : ℕ := (st.arr aAct).getD s 0
def gBz : ℕ := (st.arr aBz).getD s 0
def gBbase : ℕ := (st.arr aBbase).getD s 0
def gBlen : ℕ := (st.arr aBlen).getD s 0
end
section
variable (ctx : Ctx) (st : State)
def gBverts (s v : ℕ) : ℕ := (st.arr aBverts).getD (idx2D ctx s v) 0
def gBkids (s i : ℕ) : ℕ := (st.arr aBkids).getD (idx2D ctx s i) 0
def gBedgeU (s i : ℕ) : ℕ := (st.arr aBedgeU).getD (idx2D ctx s i) 0
def gBedgeV (s i : ℕ) : ℕ := (st.arr aBedgeV).getD (idx2D ctx s i) 0
end
section
variable (st : State) (c : ℕ)
def gBpar : ℕ := (st.arr aBpar).getD c 0
def gLabel : ℕ := (st.arr aLabel).getD c 0
def gParU : ℕ := (st.arr aParU).getD c 0
def gParV : ℕ := (st.arr aParV).getD c 0
end
def gPend (st : State) (s : ℕ) : ℕ := (st.arr aPend).getD s 0
lemma arrayRead (id : Fin 17) :
    UnaryAccessor (fun _ s i => (s.arr id).getD i 0) :=
  fun {_} hi => readArr id hi
lemma matrixRead (id : Fin 17) :
    BinaryAccessor (fun c s i j => (s.arr id).getD (idx2D c i j) 0) :=
  fun {_ _} hi hj => readArr id (cpt_idx2D hi hj)
def getBase (ctx : Ctx) (st : State) (cid : ℕ) : ℕ :=
  if decide (cid < ctx.N) then cid else gBbase st (cid - ctx.N)
lemma cpt_getBase : UnaryAccessor getBase :=
  fun {ec} hc => selectWord (lessThan hc sizeExpr) hc
    (arrayRead aBbase (subtract hc sizeExpr))
def isTop (ctx : Ctx) (st : State) (cid : ℕ) : Bool :=
  if decide (cid < ctx.N) then decide (gBpar st cid = 2 * ctx.N)
  else decide (cid < 2 * ctx.N) && decide (gAct st (cid - ctx.N) = 1) && decide (gBpar st cid = 2 * ctx.N)
private lemma cpt_boolIte {p q r : EBool} (hp : IsCptBool p)
    (hq : IsCptBool q) (hr : IsCptBool r) :
    IsCptBool (fun ctx st a b c => if p ctx st a b c then q ctx st a b c else r ctx st a b c) :=
  (selectWord hp hq hr).of_eq (fun ctx st a b c _ _ _ _ => by
    cases h : p ctx st a b c <;> simp [h])
lemma cpt_isTop : UnaryTest isTop := by
  intro x hx
  unfold isTop gBpar gAct
  with_reducible apply_rules [hx, oneExpr, arrayRead aBpar, arrayRead aAct, twiceSizeExpr, sizeExpr, cpt_boolIte, subtract, equalWords, lessThan, both]
def inVerts (ctx : Ctx) (st : State) (cid v : ℕ) : Bool :=
  if decide (cid < ctx.N) then decide (cid = v)
  else decide (gBverts ctx st (cid - ctx.N) v = 1)
lemma cpt_inVerts : BinaryTest inVerts := by
  intro x y hx hy
  with_reducible apply_rules [hx, hy, oneExpr, matrixRead aBverts, sizeExpr, cpt_boolIte, subtract, lessThan, equalWords]
def topStep (ctx : Ctx) (st : State) (x : ℕ) : ℕ :=
  if decide (gBpar st x < 2 * ctx.N) then gBpar st x else x
def topOf (ctx : Ctx) (st : State) (v : ℕ) : ℕ :=
  (topStep ctx st)^[ctx.N] v
lemma cpt_topOf : UnaryAccessor topOf := by
  intro ev hv
  have hstep : IsCptExpr (fun ctx st a _ _ => topStep ctx st a) :=
    selectWord (lessThan (arrayRead aBpar argA) twiceSizeExpr)
      (arrayRead aBpar argA) argA
  have h := iterateWord .bN sizeExpr hv hstep
  exact h.of_eq (fun ctx st a b c _ _ _ _ => by
    simp [topOf, BoundTag.val])
def slackShifted (ctx : Ctx) (st : State) (u v : ℕ) : ℕ :=
  (gY st u + gY st v) % 2 ^ ctx.B - (ctx.twoOffset + gWe ctx st u v) % 2 ^ ctx.B
lemma cpt_slackShifted : BinaryAccessor slackShifted :=
  fun {eu ev} hu hv => subtract (addM (arrayRead aY hu) (arrayRead aY hv))
    (addM IsCptExpr.twoOffset (matrixRead aWe hu hv))
def treeParent (ctx : Ctx) (st : State) (cid : ℕ) : ℕ :=
  if decide (gLabel st cid = 1) then
    if decide (gMatch st (getBase ctx st cid) < ctx.N) then
      topOf ctx st (gMatch st (getBase ctx st cid))
    else 2 * ctx.N
  else if decide (gLabel st cid = 2) then
    topOf ctx st (gParU st cid)
  else 2 * ctx.N
lemma cpt_treeParent : UnaryAccessor treeParent := by
  intro x hx
  unfold treeParent gLabel gMatch gParU
  with_reducible apply_rules [hx, oneExpr, twoExpr, arrayRead aLabel, arrayRead aMatch, arrayRead aParU, sizeExpr, twiceSizeExpr, cpt_getBase, cpt_topOf, equalWords, lessThan, selectWord]
def ancestor (ctx : Ctx) (st : State) (cid k : ℕ) : ℕ :=
  (treeParent ctx st)^[min k ctx.N] cid
lemma cpt_ancestor : BinaryAccessor ancestor :=
  fun {ec ek} hc hk => iterateWord .bN hk hc (cpt_treeParent argA)
section
variable (ctx : Ctx) (st : State) (cid : ℕ)
def rootStep : ℕ :=
  if decide (treeParent ctx st cid < 2 * ctx.N) then treeParent ctx st cid else cid
def rootOf : ℕ :=
  (rootStep ctx st)^[ctx.N] cid
end
lemma cpt_rootOf : UnaryAccessor rootOf := by
  intro ec hc
  have hstep : IsCptExpr (fun ctx st a _ _ => rootStep ctx st a) :=
    selectWord (lessThan (cpt_treeParent argA) twiceSizeExpr)
      (cpt_treeParent argA) argA
  have h := iterateWord .bN sizeExpr hc hstep
  exact h.of_eq (fun ctx st a b c _ _ _ _ => by simp [rootOf, BoundTag.val])
def depthOf (ctx : Ctx) (st : State) (cid : ℕ) : ℕ :=
  findFirstAux ctx.N (fun k => decide (treeParent ctx st (ancestor ctx st cid k) = 2 * ctx.N))
lemma cpt_depthOf : UnaryAccessor depthOf := by
  intro ec hc
  have hpred :=
    equalWords (cpt_treeParent (cpt_ancestor argA argC)) twiceSizeExpr
  exact bindWords hc zeroExpr zeroExpr
    (findFirstC .bN hpred)
abbrev searchEdge (ctx : Ctx) (st : State) (u v : ℕ) : Bool :=
  decide (gAdj ctx st u v = 1) && decide (gLabel st (topOf ctx st u) = 1) &&
    !(decide (topOf ctx st v = topOf ctx st u))
lemma cpt_searchEdge : BinaryTest searchEdge := by
  intro x y hx hy
  unfold searchEdge gAdj gLabel
  with_reducible apply_rules [hx, hy, oneExpr, matrixRead aAdj, arrayRead aLabel, cpt_topOf, equalWords, negateTest, both]
def isTightEdge (ctx : Ctx) (st : State) (u v : ℕ) : Bool :=
  searchEdge ctx st u v && !(decide (gLabel st (topOf ctx st v) = 2)) &&
    decide (slackShifted ctx st u v = 0)
lemma cpt_isTightEdge : BinaryTest isTightEdge := by
  intro x y hx hy
  with_reducible apply_rules [hx, hy, zeroExpr, twoExpr, arrayRead aLabel, cpt_searchEdge, cpt_topOf, cpt_slackShifted, negateTest, equalWords, both]
def hasTightFrom (ctx : Ctx) (st : State) (u : ℕ) : Bool :=
  decide (findFirstAux ctx.N (fun v => isTightEdge ctx st u v) < ctx.N)
lemma cpt_hasTightFrom : UnaryTest hasTightFrom :=
  fun {eu} hu => lessThan
    (bindWords hu zeroExpr zeroExpr
      (findFirstC .bN (cpt_isTightEdge argA argC)))
    sizeExpr
def tightU (ctx : Ctx) (st : State) : ℕ :=
  findFirstAux ctx.N (fun u => hasTightFrom ctx st u)
def tightV (ctx : Ctx) (st : State) : ℕ :=
  findFirstAux ctx.N (fun v => isTightEdge ctx st (tightU ctx st) v)
lemma cpt_tightU : IsCptExpr (fun ctx st _ _ _ => tightU ctx st) :=
  findFirstC .bN (cpt_hasTightFrom argC)
lemma cpt_tightV : IsCptExpr (fun ctx st _ _ _ => tightV ctx st) :=
  bindWords cpt_tightU zeroExpr zeroExpr
    (findFirstC .bN (cpt_isTightEdge argA argC))
def isExpSlot (ctx : Ctx) (st : State) (s : ℕ) : Bool :=
  isTop ctx st ((ctx.N + s) % 2 ^ ctx.B) &&
  decide (gLabel st ((ctx.N + s) % 2 ^ ctx.B) = 2) &&
  decide (gBz st s = 0)
lemma cpt_isExpSlot : UnaryTest isExpSlot := by
  intro x hx
  unfold isExpSlot gLabel gBz
  with_reducible apply_rules [hx, zeroExpr, twoExpr, arrayRead aLabel, arrayRead aBz, addM, sizeExpr, cpt_isTop, equalWords, both]
def expSlot (ctx : Ctx) (st : State) : ℕ :=
  findFirstAux ctx.N (fun s => isExpSlot ctx st s)
lemma cpt_expSlot : IsCptExpr (fun ctx st _ _ _ => expSlot ctx st) :=
  findFirstC .bN (cpt_isExpSlot argC)
def freeSlot (ctx : Ctx) (st : State) : ℕ :=
  findFirstAux ctx.N (fun s => decide (gAct st s = 0))
lemma cpt_freeSlot : IsCptExpr (fun ctx st _ _ _ => freeSlot ctx st) :=
  findFirstC .bN (equalWords (arrayRead aAct argC) zeroExpr)
lemma freeSlot_empty {c : Ctx} {s : State} (h : freeSlot c s < c.N) :
    gAct s (freeSlot c s) = 0 := of_decide_eq_true (firstHit h)
def findKidIdx (ctx : Ctx) (st : State) (s v : ℕ) : ℕ :=
  findFirstAux ctx.N (fun i => decide (i < gBlen st s) && inVerts ctx st (gBkids ctx st s i) v)
lemma cpt_findKidIdx : BinaryAccessor findKidIdx :=
  fun {es ev} hs hv => bindWords hs hv zeroExpr
    (findFirstC .bN (both
      (lessThan argC (arrayRead aBlen argA))
      (cpt_inVerts (matrixRead aBkids argA argC) argB)))
def findKidPos (ctx : Ctx) (st : State) (s cid : ℕ) : ℕ :=
  findFirstAux ctx.N (fun i => decide (i < gBlen st s) && decide (gBkids ctx st s i = cid))
lemma cpt_findKidPos : BinaryAccessor findKidPos :=
  fun {es ec} hs hc => bindWords hs hc zeroExpr
    (findFirstC .bN (both
      (lessThan argC (arrayRead aBlen argA))
      (equalWords (matrixRead aBkids argA argC) argB)))
def hasDeltaEdge (ctx : Ctx) (st : State) (u v : ℕ) : Bool :=
  searchEdge ctx st u v &&
  (decide (gLabel st (topOf ctx st v) = 0) || decide (gLabel st (topOf ctx st v) = 1))
lemma cpt_hasDeltaEdge : BinaryTest hasDeltaEdge := by
  intro x y hx hy
  unfold hasDeltaEdge gLabel
  with_reducible apply_rules [hx, hy, zeroExpr, oneExpr, arrayRead aLabel, cpt_searchEdge, cpt_topOf, equalWords, both, either]
def deltaEdgeVal (ctx : Ctx) (st : State) (u v : ℕ) : ℕ :=
  if decide (gLabel st (topOf ctx st v) = 0) then slackShifted ctx st u v
  else slackShifted ctx st u v / 2
lemma cpt_deltaEdgeVal : BinaryAccessor deltaEdgeVal :=
  fun {eu ev} hu hv => selectWord (equalWords (arrayRead aLabel (cpt_topOf hv)) zeroExpr)
    (cpt_slackShifted hu hv) (halfWord (cpt_slackShifted hu hv))
def hasDeltaFrom (ctx : Ctx) (st : State) (u : ℕ) : Bool :=
  decide (findFirstAux ctx.N (fun v => hasDeltaEdge ctx st u v) < ctx.N)
lemma cpt_hasDeltaFrom : UnaryTest hasDeltaFrom :=
  fun {eu} hu => lessThan
    (bindWords hu zeroExpr zeroExpr
      (findFirstC .bN (cpt_hasDeltaEdge argA argC)))
    sizeExpr
def hasDeltaEdges (ctx : Ctx) (st : State) : Bool :=
  decide (findFirstAux ctx.N (fun u => hasDeltaFrom ctx st u) < ctx.N)
lemma cpt_hasDeltaEdges : IsCptBool (fun ctx st _ _ _ => hasDeltaEdges ctx st) :=
  lessThan (findFirstC .bN (cpt_hasDeltaFrom argC)) sizeExpr
def deltaFrom (ctx : Ctx) (st : State) (u : ℕ) : ℕ :=
  minOverAux ctx.N (fun v => hasDeltaEdge ctx st u v) (fun v => deltaEdgeVal ctx st u v) 0
lemma cpt_deltaFrom : UnaryAccessor deltaFrom :=
  fun {eu} hu => bindWords hu zeroExpr zeroExpr
    (minOver_one_param .bN (has := hasDeltaEdge) (v := deltaEdgeVal) (cpt_hasDeltaEdge argA argC)
      (cpt_deltaEdgeVal argA argC))
def deltaEdges (ctx : Ctx) (st : State) : ℕ :=
  minOverAux ctx.N (fun u => hasDeltaFrom ctx st u) (fun u => deltaFrom ctx st u) 0
lemma cpt_deltaEdges : IsCptExpr (fun ctx st _ _ _ => deltaEdges ctx st) :=
  minOver_one_param .bN (has := fun c s _ => hasDeltaFrom c s) (v := fun c s _ => deltaFrom c s) (cpt_hasDeltaFrom argC)
    (cpt_deltaFrom argC)
def isOddTopBloss (ctx : Ctx) (st : State) (s : ℕ) : Bool :=
  isTop ctx st ((ctx.N + s) % 2 ^ ctx.B) && decide (gLabel st ((ctx.N + s) % 2 ^ ctx.B) = 2)
lemma cpt_isOddTopBloss : UnaryTest isOddTopBloss := by
  intro es hs
  have hbid := addM sizeExpr hs
  exact both (cpt_isTop hbid) (equalWords (arrayRead aLabel hbid) twoExpr)
def hasDeltaBloss (ctx : Ctx) (st : State) : Bool :=
  decide (findFirstAux ctx.N (fun s => isOddTopBloss ctx st s) < ctx.N)
lemma cpt_hasDeltaBloss : IsCptBool (fun ctx st _ _ _ => hasDeltaBloss ctx st) :=
  lessThan (findFirstC .bN (cpt_isOddTopBloss argC)) sizeExpr
def deltaBloss (ctx : Ctx) (st : State) : ℕ :=
  minOverAux ctx.N (fun s => isOddTopBloss ctx st s) (fun s => gBz st s / 2) 0
lemma cpt_deltaBloss : IsCptExpr (fun ctx st _ _ _ => deltaBloss ctx st) :=
  minOver_one_param .bN (has := fun c s _ => isOddTopBloss c s) (v := fun _ s _ i => gBz s i / 2) (cpt_isOddTopBloss argC)
    (halfWord (arrayRead aBz argC))
def hasDelta (ctx : Ctx) (st : State) : Bool :=
  hasDeltaEdges ctx st || hasDeltaBloss ctx st
def deltaVal (ctx : Ctx) (st : State) : ℕ :=
  if hasDeltaEdges ctx st && hasDeltaBloss ctx st then
    if decide (deltaEdges ctx st < deltaBloss ctx st) then deltaEdges ctx st else deltaBloss ctx st
  else if hasDeltaEdges ctx st then deltaEdges ctx st
  else deltaBloss ctx st
lemma cpt_hasDelta : IsCptBool (fun ctx st _ _ _ => hasDelta ctx st) :=
  either cpt_hasDeltaEdges cpt_hasDeltaBloss
lemma cpt_deltaVal : IsCptExpr (fun ctx st _ _ _ => deltaVal ctx st) := by
  unfold deltaVal
  with_reducible apply_rules [cpt_hasDeltaEdges, cpt_hasDeltaBloss, cpt_deltaEdges, cpt_deltaBloss, lessThan, both, selectWord]
abbrev growOpProgram : { f : StateOp // IsCptOp f } := by
  have htv : IsCptExpr (fun ctx st _ _ _ => topOf ctx st (st.reg rSaveV)) :=
    cpt_topOf (readReg rSaveV)
  have htm : IsCptExpr (fun ctx st _ _ _ => topOf ctx st (gMatch st (getBase ctx st (topOf ctx st (st.reg rSaveV))))) :=
    cpt_topOf (arrayRead aMatch (cpt_getBase htv))
  have h1 := writeArr aLabel htv twoExpr
  have h2 := writeArr aParU htv (readReg rSaveU)
  have h3 := writeArr aParV htv (readReg rSaveV)
  have h4 := writeArr aLabel htm oneExpr
  exact ⟨_, ((h1.comp h2).comp h3).comp h4⟩
abbrev growOp : StateOp := growOpProgram.val
lemma cpt_growOp : IsCptOp growOp := growOpProgram.property
def rotIdx (ctx : Ctx) (i j L : ℕ) : ℕ :=
  let s := (i + j) % 2 ^ ctx.B
  if decide (s < L) then s else s - L
lemma cpt_rotIdx {ei ej eL : EVal} (hi : IsCptExpr ei) (hj : IsCptExpr ej) (hL : IsCptExpr eL) :
    IsCptExpr (fun ctx st a b c => rotIdx ctx (ei ctx st a b c) (ej ctx st a b c) (eL ctx st a b c)) := by
  have hs := addM hi hj
  exact selectWord (lessThan hs hL) hs (subtract hs hL)
section
open DSL Codec Function Finset
def baseParent (c : Ctx) (s : State) (d : ℕ) :=
  let par := gBpar s d
  if decide (par<2*c.N) && decide (gBkids c s (par-c.N) 0=d) then par else d
def baseCarrier (c : Ctx) (s : State) (d : ℕ) := (baseParent c s)^[c.N] d
def carrierPartner (c : Ctx) (s : State) (d : ℕ) :=
  let par := gBpar s d
  let b := par-c.N
  let i := findKidPos c s b d
  if decide (par=2*c.N) then gMatch s (getBase c s d)
  else if decide (i%2=1) then gBedgeV c s b i else gBedgeU c s b (i-1)
def treePartner (c : Ctx) (s : State) (x : ℕ) := carrierPartner c s (baseCarrier c s x)
def installPartners (c : Ctx) (s : State) : State :=
  {s with arr := update s.arr aMatch ((List.range c.N).map (treePartner c s))}
theorem install_program : IsCptOp installPartners := by
  let node := IsCptExpr.argA
  let parent := arrayRead aBpar node
  let step := IsCptExpr.ite (IsCptBool.and (IsCptBool.lt parent twiceSizeExpr)
    (IsCptBool.eq (matrixRead aBkids (IsCptExpr.sub parent sizeExpr) zeroExpr) node)) parent node
  have top : IsCptExpr (fun c s a _ _ => baseCarrier c s a) := by
    apply (IsCptExpr.iterA .bN sizeExpr node step).of_eq
    intro c s a b d wf ha hb hd
    rw [min_self]
    rfl
  let par := arrayRead aBpar top
  let b := IsCptExpr.sub par sizeExpr
  let i := cpt_findKidPos b top
  exact IsCptOp.mapArr aMatch (IsCptExpr.ite (IsCptBool.eq par twiceSizeExpr)
    (arrayRead aMatch (cpt_getBase top)) (IsCptExpr.ite (IsCptBool.eq (IsCptExpr.mod2 i) oneExpr)
      (matrixRead aBedgeV b i) (matrixRead aBedgeU b (IsCptExpr.sub i oneExpr))))
end
def edgePort (v : Bool) (s : State) (d : ℕ) := if v then gParV s d else gParU s d
def onSide (start : Fin 8) (c : Ctx) (s : State) (d : ℕ) :=
  let a := topOf c s (s.reg start)
  let h := depthOf c s a
  let i := depthOf c s d
  decide (i≤h) && decide (ancestor c s a (h-i)=d)
def sidePort (start other : Fin 8) (far : Bool) (c : Ctx) (s : State) (d : ℕ) :=
  let head := topOf c s (s.reg start)
  let height := depthOf c s head
  let level := depthOf c s d
  if decide (d=head) then s.reg (if far then other else start)
  else if decide (level % 2=1) then edgePort (!far) s d
  else edgePort far s (ancestor c s head (height-level-1))
def pathPort (far : Bool) (c : Ctx) (s : State) (d : ℕ) :=
  if onSide rSaveU c s d then sidePort rSaveU rSaveV far c s d
  else if onSide rSaveV c s d then sidePort rSaveV rSaveU far c s d else c.N

lemma cpt_sidePort (start other : Fin 8) (far : Bool) : UnaryAccessor (sidePort start other far) := by
  intro e he
  have port (v : Bool) : UnaryAccessor (fun _ s d => edgePort v s d) := by
    cases v <;> first | exact arrayRead aParU | exact arrayRead aParV
  have head := cpt_topOf (IsCptExpr.reg start)
  have rank := cpt_depthOf he
  have height := cpt_depthOf head
  have dist := IsCptExpr.sub height rank
  exact IsCptExpr.ite (IsCptBool.eq he head) (IsCptExpr.reg (if far then other else start))
    (IsCptExpr.ite (IsCptBool.eq (IsCptExpr.mod2 rank) oneExpr)
      (port (!far) he) (port far (cpt_ancestor head (IsCptExpr.sub dist oneExpr))))
lemma cpt_pathPort (far : Bool) : UnaryAccessor (pathPort far) := by
  intro e he
  have has (start : Fin 8) : IsCptBool (fun c s a b d => onSide start c s (e c s a b d)) := by
    have head := cpt_topOf (IsCptExpr.reg start)
    have rank := cpt_depthOf he
    have height := cpt_depthOf head
    exact IsCptBool.and (IsCptBool.le rank height)
      (IsCptBool.eq (cpt_ancestor head (IsCptExpr.sub height rank)) he)
  exact IsCptExpr.ite (has rSaveU) (cpt_sidePort rSaveU rSaveV far he)
    (IsCptExpr.ite (has rSaveV) (cpt_sidePort rSaveV rSaveU far he) sizeExpr)
def plannedMate (c : Ctx) (s : State) (x : ℕ) : ℕ :=
  let d := topOf c s x
  if decide (pathPort false c s d = x) then pathPort true c s d else gMatch s x
section
open DSL Codec Function Finset
def turnIndex (c : Ctx) (s : State) (b v i : ℕ) :=
  rotIdx c i (findKidIdx c s b v) (gBlen s b)
def childPort (c : Ctx) (s : State) (b v i : ℕ) :=
  if decide (i=0) then v else if decide (i%2=1) then gBedgeU c s b (turnIndex c s b v i)
  else gBedgeV c s b (turnIndex c s b v (i-1))
def orbitPosition (c : Ctx) (j L pos : ℕ) :=
  if decide (j ≤ pos) then pos-j else (L-j+pos)%2^c.B
def inheritedPort (c : Ctx) (s : State) (b v d : ℕ) :=
  childPort c s b v (orbitPosition c (findKidIdx c s b v) (gBlen s b) (findKidPos c s b d))
def relayPort (c : Ctx) (s : State) (read : ℕ → ℕ) (t : ℕ) :=
  let d := (c.N+t)%2^c.B
  let par := gBpar s d
  let b := par-c.N
  if decide (par=2*c.N) then read t else inheritedPort c s b (read b) d
def seedPort (c : Ctx) (s : State) (t : ℕ) :=
  let v := pathPort false c s ((c.N+t)%2^c.B)
  if decide (v<c.N) then v else gBbase s t
def baseRounds (c : Ctx) (s : State) : ℕ → List ℕ
  | 0 => (List.range c.N).map (seedPort c s)
  | k+1 => (List.range c.N).map (relayPort c s (fun b => (baseRounds c s k).getD b 0))
def demandStage (c : Ctx) (s : State) (k : ℕ) : State :=
  {s with arr := update (update s.arr aMatch ((List.range c.N).map (plannedMate c s))) aPend (baseRounds c s k)}
def relayStage (c : Ctx) (s : State) : State :=
  {s with arr := update s.arr aPend ((List.range c.N).map (relayPort c s (gPend s)))}
def turnedRow (id : Fin 17) (c : Ctx) (s : State) :=
  (List.range c.N).flatMap (fun b => (List.range c.N).map (fun i =>
    (s.arr id).getD (idx2D c b (turnIndex c s b (gPend s b) i)) 0))
def orientRows (c : Ctx) (s : State) : State :=
  let edges := update (update s.arr aBedgeU (turnedRow aBedgeU c s)) aBedgeV (turnedRow aBedgeV c s)
  let kids := update edges aBkids (turnedRow aBkids c s)
  {s with arr := update kids aBbase ((List.range c.N).map (gPend s))}
def orientForest (c : Ctx) (s : State) := orientRows c (demandStage c s c.N)
def augmentOp (c : Ctx) (s : State) : State :=
  let out := installPartners c (orientForest c s)
  {out with reg := update (update s.reg rMatched ((s.reg rMatched+1)%2^c.B)) rPhaseDone 1}

theorem relay_program : IsCptOp relayStage := by
  let d := IsCptExpr.addM sizeExpr IsCptExpr.argA
  let par := arrayRead aBpar d
  let b := IsCptExpr.sub par sizeExpr
  let v := arrayRead aPend b
  let j := cpt_findKidIdx b v
  let L := arrayRead aBlen b
  let pos := cpt_findKidPos b d
  let i := IsCptExpr.ite (IsCptBool.le j pos) (IsCptExpr.sub pos j)
    (IsCptExpr.addM (IsCptExpr.sub L j) pos)
  let port := IsCptExpr.ite (IsCptBool.eq i zeroExpr) v (IsCptExpr.ite (IsCptBool.eq (IsCptExpr.mod2 i) oneExpr)
    (matrixRead aBedgeU b (cpt_rotIdx i j L)) (matrixRead aBedgeV b (cpt_rotIdx (IsCptExpr.sub i oneExpr) j L)))
  exact IsCptOp.mapArr aPend (IsCptExpr.ite (IsCptBool.eq par twiceSizeExpr) (arrayRead aPend IsCptExpr.argA) port)
theorem demand_program : IsCptOp (fun c s => demandStage c s c.N) := by
  let port := cpt_pathPort false (IsCptExpr.addM sizeExpr IsCptExpr.argA)
  let seed := IsCptOp.mapArr aPend (IsCptExpr.ite (IsCptBool.lt port sizeExpr) port (arrayRead aBbase IsCptExpr.argA))
  let root := cpt_topOf IsCptExpr.argA
  let mate := IsCptOp.mapArr aMatch (IsCptExpr.ite (IsCptBool.eq (cpt_pathPort false root) IsCptExpr.argA)
    (cpt_pathPort true root) (arrayRead aMatch IsCptExpr.argA))
  have init : IsCptOp (fun c s => demandStage c s 0) := by
    apply (seed.comp mate).of_eq
    intro c s wf
    congr 1
    exact Function.update_comm (by decide) _ _ _
  apply (init.comp (IsCptOp.iter .bN relay_program)).of_eq
  intro c s wf
  suffices ∀ k, (relayStage c)^[k] (demandStage c s 0) = demandStage c s k from this c.N
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih]
    exact congrArg (State.mk s.reg) (Function.update_idem _ _ _)
theorem orient_program : IsCptOp orientRows := by
  let j := cpt_findKidIdx IsCptExpr.argA (arrayRead aPend IsCptExpr.argA)
  let pos := cpt_rotIdx IsCptExpr.argB j (arrayRead aBlen IsCptExpr.argA)
  let row (id : Fin 17) (shape : ArrTag id = .bN2) := IsCptOp.mapArr2D id shape (matrixRead id IsCptExpr.argA pos)
  exact (((row aBedgeU rfl).comp (row aBedgeV rfl)).comp (row aBkids rfl)).comp
    (IsCptOp.mapArr aBbase (arrayRead aPend IsCptExpr.argA))
theorem cpt_augmentOp : IsCptOp augmentOp := by
  let run := (demand_program.comp orient_program).comp install_program
  exact (run.localRegs.comp (IsCptOp.setReg rMatched (IsCptExpr.addM (IsCptExpr.reg rMatched) oneExpr))).comp
    (IsCptOp.setReg rPhaseDone oneExpr)
end
section
variable (ctx : Ctx) (st : State)
def shTu : ℕ := topOf ctx st (st.reg rSaveU)
def shTv : ℕ := topOf ctx st (st.reg rSaveV)
def shDu : ℕ := depthOf ctx st (shTu ctx st)
def shDv : ℕ := depthOf ctx st (shTv ctx st)
def shMinD : ℕ :=
  if decide (shDu ctx st < shDv ctx st) then shDu ctx st else shDv ctx st
def shLcaBack : ℕ :=
  findFirstAux ctx.N (fun k =>
    decide (k ≤ shMinD ctx st) &&
    decide (ancestor ctx st (shTu ctx st) (shDu ctx st - (shMinD ctx st - k)) =
            ancestor ctx st (shTv ctx st) (shDv ctx st - (shMinD ctx st - k))))
def shLcaD : ℕ := shMinD ctx st - shLcaBack ctx st
def shLca : ℕ := ancestor ctx st (shTu ctx st) (shDu ctx st - shLcaD ctx st)
def shL1 : ℕ := ((shDu ctx st - shLcaD ctx st) + 1) % 2 ^ ctx.B
def shL2 : ℕ := shDv ctx st - shLcaD ctx st
def shL : ℕ := (shL1 ctx st + shL2 ctx st) % 2 ^ ctx.B
def shKid (i : ℕ) : ℕ :=
  if decide (i < shL1 ctx st) then ancestor ctx st (shTu ctx st) ((shDu ctx st - shLcaD ctx st) - i)
  else ancestor ctx st (shTv ctx st) (i - shL1 ctx st)
end
def shEndpoint (incomingEven incomingOdd outgoingEven outgoingOdd : Ctx → State → ℕ → ℕ)
    (saved : Fin 8) (c : Ctx) (s : State) (i : ℕ) : ℕ :=
  let next := (i+1) % 2^c.B
  let left := shL1 c s
  if decide (next < left) then
    (if decide (i % 2 = 0) then incomingEven c s (shKid c s next) else incomingOdd c s (shKid c s next))
  else if decide (next = left) then s.reg saved
  else if decide ((i-left) % 2 = 0) then outgoingEven c s (shKid c s i) else outgoingOdd c s (shKid c s i)
abbrev shEdgeU := shEndpoint (fun _ => gParU) (fun c s i => gMatch s (getBase c s i))
  getBase (fun _ => gParV) rSaveU
abbrev shEdgeV := shEndpoint (fun _ => gParV) getBase
  (fun c s i => gMatch s (getBase c s i)) (fun _ => gParU) rSaveV
lemma cpt_shTu : IsCptExpr (fun ctx st _ _ _ => shTu ctx st) := cpt_topOf (readReg rSaveU)
lemma cpt_shTv : IsCptExpr (fun ctx st _ _ _ => shTv ctx st) := cpt_topOf (readReg rSaveV)
lemma cpt_shDu : IsCptExpr (fun ctx st _ _ _ => shDu ctx st) := cpt_depthOf cpt_shTu
lemma cpt_shDv : IsCptExpr (fun ctx st _ _ _ => shDv ctx st) := cpt_depthOf cpt_shTv
lemma cpt_shMinD : IsCptExpr (fun ctx st _ _ _ => shMinD ctx st) :=
  selectWord (lessThan cpt_shDu cpt_shDv) cpt_shDu cpt_shDv
lemma cpt_shLcaBack : IsCptExpr (fun ctx st _ _ _ => shLcaBack ctx st) :=
  findFirstC .bN
    (both (atMost argC cpt_shMinD)
      (equalWords
        (cpt_ancestor cpt_shTu (subtract cpt_shDu (subtract cpt_shMinD argC)))
        (cpt_ancestor cpt_shTv (subtract cpt_shDv (subtract cpt_shMinD argC)))))
lemma cpt_shLcaD : IsCptExpr (fun ctx st _ _ _ => shLcaD ctx st) := subtract cpt_shMinD cpt_shLcaBack
lemma cpt_shLca : IsCptExpr (fun ctx st _ _ _ => shLca ctx st) :=
  cpt_ancestor cpt_shTu (subtract cpt_shDu cpt_shLcaD)
lemma cpt_shL1 : IsCptExpr (fun ctx st _ _ _ => shL1 ctx st) :=
  addM (subtract cpt_shDu cpt_shLcaD) oneExpr
lemma cpt_shL2 : IsCptExpr (fun ctx st _ _ _ => shL2 ctx st) := subtract cpt_shDv cpt_shLcaD
lemma cpt_shL : IsCptExpr (fun ctx st _ _ _ => shL ctx st) := addM cpt_shL1 cpt_shL2
lemma cpt_shKid : UnaryAccessor shKid := by
  intro x hx
  unfold shKid
  with_reducible apply_rules [hx, cpt_shL1, cpt_ancestor, cpt_shTu, cpt_shDu, cpt_shLcaD, cpt_shTv, subtract, lessThan, selectWord]
lemma cpt_shEndpoint {a b d e} (ha : UnaryAccessor a) (hb : UnaryAccessor b)
    (hd : UnaryAccessor d) (he : UnaryAccessor e) (saved : Fin 8) : UnaryAccessor (shEndpoint a b d e saved) := by
  intro x hx
  have hn := addM hx oneExpr
  have next := cpt_shKid hn
  have cur := cpt_shKid hx
  exact selectWord (lessThan hn cpt_shL1)
    (selectWord (equalWords (mod2 hx) zeroExpr) (ha next) (hb next))
    (selectWord (equalWords hn cpt_shL1) (readReg saved)
      (selectWord (equalWords (mod2 (subtract hx cpt_shL1)) zeroExpr) (hd cur) (he cur)))
lemma cpt_shEdgeU : UnaryAccessor shEdgeU := by
  intro x hx
  with_reducible solve_by_elim (maxDepth := 16) only [*, hx, arrayRead aParU, arrayRead aMatch, arrayRead aParV, cpt_shEndpoint, cpt_getBase]
lemma cpt_shEdgeV : UnaryAccessor shEdgeV := by
  intro x hx
  with_reducible solve_by_elim (maxDepth := 16) only [*, hx, arrayRead aParV, arrayRead aMatch, arrayRead aParU, cpt_shEndpoint, cpt_getBase]
abbrev shrinkOpProgram : { f : StateOp // IsCptOp f } := by
  have hSlot := readReg rAux0
  have hBid := addM sizeExpr hSlot
  have h0 := setReg rAux0 cpt_freeSlot
  have h1 := mapArr2D aBkids rfl
    (selectWord (both (equalWords argA hSlot) (lessThan argB cpt_shL))
      (cpt_shKid argB) (matrixRead aBkids argA argB))
  have h2 := mapArr2D aBedgeU rfl
    (selectWord (both (equalWords argA hSlot) (lessThan argB cpt_shL))
      (cpt_shEdgeU argB) (matrixRead aBedgeU argA argB))
  have h3 := mapArr2D aBedgeV rfl
    (selectWord (both (equalWords argA hSlot) (lessThan argB cpt_shL))
      (cpt_shEdgeV argB) (matrixRead aBedgeV argA argB))
  have h4 := writeArr aBlen hSlot cpt_shL
  have h5 := writeArr aBbase hSlot (cpt_getBase cpt_shLca)
  have h6 := writeArr aBz hSlot zeroExpr
  have h7 := mapArr2D aBverts rfl
    (selectWord (equalWords argA hSlot)
      (selectWord
        (lessThan
          (findFirstC .bN (both (lessThan argC (arrayRead aBlen argA))
            (cpt_inVerts (matrixRead aBkids argA argC) argB)))
          sizeExpr)
        oneExpr zeroExpr)
      (matrixRead aBverts argA argB))
  have h8 := writeArr aAct hSlot oneExpr
  have h9 := mapArr aBpar
    (selectWord (equalWords argA hBid) twiceSizeExpr
      (selectWord (lessThan (cpt_findKidPos hSlot argA) sizeExpr)
        hBid (arrayRead aBpar argA)))
  have h10 := writeArr aLabel hBid oneExpr
  exact ⟨_, (((((((((h0.comp h1).comp h2).comp h3).comp h4).comp h5).comp h6).comp h7).comp h8).comp h9).comp h10⟩
abbrev shrinkOp : StateOp := shrinkOpProgram.val
lemma cpt_shrinkOp : IsCptOp shrinkOp := shrinkOpProgram.property
def expLabelVal (pos j L : ℕ) : ℕ :=
  if decide (pos = j) then 2
  else if decide (j % 2 = 0) then
    if decide (pos < j) then (if decide (pos % 2 = 1) then 1 else 2) else 0
  else
    if decide (j < pos) && decide (pos < L) then (if decide (pos % 2 = 0) then 1 else 2)
    else if decide (pos = 0) then 2
    else 0
def expansionPort (forward back : Fin 17) (ctx : Ctx) (st : State) (s uIn pos j L : ℕ) : ℕ :=
  if decide (pos = j) then uIn
  else if decide (j % 2 = 0) then
    if decide (pos < j) && decide (pos % 2 = 0) then (st.arr forward).getD (idx2D ctx s pos) 0 else 0
  else
    if decide (j < pos) && decide (pos < L) && decide (pos % 2 = 1) then (st.arr back).getD (idx2D ctx s (pos - 1)) 0
    else if decide (pos = 0) then (st.arr back).getD (idx2D ctx s (L - 1)) 0
    else 0
abbrev expParUVal := expansionPort aBedgeV aBedgeU
abbrev expParVVal := expansionPort aBedgeU aBedgeV
lemma cpt_expLabelVal {ep ej eL : EVal} (hp : IsCptExpr ep) (hj : IsCptExpr ej) (hL : IsCptExpr eL) :
    IsCptExpr (fun ctx st a b c => expLabelVal (ep ctx st a b c) (ej ctx st a b c) (eL ctx st a b c)) := by
  unfold expLabelVal
  with_reducible apply_rules [zeroExpr, oneExpr, twoExpr, mod2, equalWords, lessThan, both, selectWord]
lemma cpt_expansionPort (forward back : Fin 17) {es eu ep ej eL : EVal}
    (hs : IsCptExpr es) (hu : IsCptExpr eu) (hp : IsCptExpr ep) (hj : IsCptExpr ej) (hL : IsCptExpr eL) :
    IsCptExpr (fun ctx st a b c =>
      expansionPort forward back ctx st (es ctx st a b c) (eu ctx st a b c) (ep ctx st a b c) (ej ctx st a b c) (eL ctx st a b c)) :=
  selectWord (equalWords hp hj) hu
    (selectWord (equalWords (mod2 hj) zeroExpr)
      (selectWord (both (lessThan hp hj) (equalWords (mod2 hp) zeroExpr))
        (readArr forward (cpt_idx2D hs hp)) zeroExpr)
      (selectWord (both (both (lessThan hj hp) (lessThan hp hL))
          (equalWords (mod2 hp) oneExpr))
        (readArr back (cpt_idx2D hs (subtract hp oneExpr)))
        (selectWord (equalWords hp zeroExpr)
          (readArr back (cpt_idx2D hs (subtract hL oneExpr)))
          zeroExpr)))
abbrev expandOpProgram : { f : StateOp // IsCptOp f } := by
  have hS := readReg rAux0
  have hU := readReg rAux1
  have hV := readReg rAux2
  have hJ := readReg rSaveU
  have hBid := addM sizeExpr hS
  have hL := (arrayRead aBlen) hS
  have hPos := cpt_findKidPos hS argA
  have h0 := setReg rAux0 cpt_expSlot
  have h1 := setReg rAux1 (arrayRead aParU hBid)
  have h2 := setReg rAux2 (arrayRead aParV hBid)
  have h3 := setReg rSaveU (cpt_findKidIdx hS hV)
  have h4 := writeArr aAct hS zeroExpr
  have h5 := mapArr aBpar
    (selectWord (equalWords (arrayRead aBpar argA) hBid) twiceSizeExpr (arrayRead aBpar argA))
  have h6 := mapArr aLabel
    (selectWord (lessThan hPos hL) (cpt_expLabelVal hPos hJ hL) (arrayRead aLabel argA))
  have h7 := mapArr aParU
    (selectWord (lessThan hPos hL) (cpt_expansionPort aBedgeV aBedgeU hS hU hPos hJ hL) (arrayRead aParU argA))
  have h8 := mapArr aParV
    (selectWord (lessThan hPos hL) (cpt_expansionPort aBedgeU aBedgeV hS hV hPos hJ hL) (arrayRead aParV argA))
  exact ⟨_, (((((((h0.comp h1).comp h2).comp h3).comp h4).comp h5).comp h6).comp h7).comp h8⟩
abbrev expandOp : StateOp := expandOpProgram.val
lemma cpt_expandOp : IsCptOp expandOp := expandOpProgram.property
private abbrev vertexPriceExpr : {e : EVal // IsCptExpr e} := by
  have hD := readReg rAux0
  exact ⟨_, selectWord (equalWords (arrayRead aLabel (cpt_topOf argA)) oneExpr)
      (subtract (arrayRead aY argA) hD)
      (selectWord (equalWords (arrayRead aLabel (cpt_topOf argA)) twoExpr)
        (addM (arrayRead aY argA) hD) (arrayRead aY argA))⟩
private abbrev blossomPriceExpr : {e : EVal // IsCptExpr e} := by
  have hD := readReg rAux0
  have hD2 := addM hD hD
  have hBid := addM sizeExpr argA
  exact ⟨_, selectWord (both (cpt_isTop hBid) (equalWords (arrayRead aLabel hBid) oneExpr))
      (addM (arrayRead aBz argA) hD2)
      (selectWord (both (cpt_isTop hBid) (equalWords (arrayRead aLabel hBid) twoExpr))
        (subtract (arrayRead aBz argA) hD2) (arrayRead aBz argA))⟩
def dualUpdateOp (ctx : Ctx) (st : State) : State :=
  if hasDelta ctx st then
    let st0 := { st with reg := update st.reg rAux0 (deltaVal ctx st) }
    let st1 := { st0 with arr := update st0.arr aY ((List.range ctx.N).map (fun v => vertexPriceExpr.val ctx st0 v 0 0)) }
    { st1 with arr := update st1.arr aBz ((List.range ctx.N).map (fun s => blossomPriceExpr.val ctx st1 s 0 0)) }
  else
    let st1 := { st with reg := update st.reg rDone 2 }
    { st1 with reg := update st1.reg rPhaseDone 1 }
lemma cpt_dualUpdateOp : IsCptOp dualUpdateOp := by
  have h0 := setReg rAux0 cpt_deltaVal
  have hImp := (setReg rDone twoExpr).comp
    (setReg rPhaseDone oneExpr)
  exact selectState cpt_hasDelta ((h0.comp (mapArr aY vertexPriceExpr.property)).comp (mapArr aBz blossomPriceExpr.property)) hImp
abbrev tightEdgeOpProgram : { f : StateOp // IsCptOp f } := by
  have h0 := setReg rSaveU cpt_tightU
  have h1 := setReg rSaveV cpt_tightV
  have hC1 := equalWords (arrayRead aLabel (cpt_topOf (readReg rSaveV))) zeroExpr
  have hC2 := negateTest (equalWords
    (cpt_rootOf (cpt_topOf (readReg rSaveU)))
    (cpt_rootOf (cpt_topOf (readReg rSaveV))))
  exact ⟨_, (h0.comp h1).comp (selectState hC1 cpt_growOp (selectState hC2 cpt_augmentOp cpt_shrinkOp))⟩
abbrev tightEdgeOp : StateOp := tightEdgeOpProgram.val
lemma cpt_tightEdgeOp : IsCptOp tightEdgeOp := tightEdgeOpProgram.property
def phaseStepOp (ctx : Ctx) (st : State) : State :=
  if decide (st.reg rDone = 0) && decide (st.reg rPhaseDone = 0) then
    if decide (tightU ctx st < ctx.N) then tightEdgeOp ctx st
    else if decide (expSlot ctx st < ctx.N) then expandOp ctx st
    else dualUpdateOp ctx st
  else st
lemma cpt_phaseStepOp : IsCptOp phaseStepOp :=
  selectState
    (both (equalWords (readReg rDone) zeroExpr)
                   (equalWords (readReg rPhaseDone) zeroExpr))
    (selectState (lessThan cpt_tightU sizeExpr) cpt_tightEdgeOp
      (selectState (lessThan cpt_expSlot sizeExpr) cpt_expandOp cpt_dualUpdateOp))
    IsCptOp.id
def phaseOp (ctx : Ctx) (st : State) : State :=
  if decide (st.reg rDone = 0) then
    if decide ((st.reg rMatched + st.reg rMatched) % 2 ^ ctx.B = ctx.N) then
      { st with reg := update st.reg rDone 1 }
    else
      let st1 := { st with arr := update st.arr aLabel ((List.range (2 * ctx.N)).map (fun c =>
          if isTop ctx st c && decide (gMatch st (getBase ctx st c) = ctx.N) then 1 else 0)) }
      let st2 := { st1 with reg := update st1.reg rPhaseDone 0 }
      (phaseStepOp ctx)^[4 * ctx.N + 4] st2
  else st
lemma cpt_phaseOp : IsCptOp phaseOp := by
  have hDoneCheck := equalWords
    (addM (readReg rMatched) (readReg rMatched))
    sizeExpr
  have hSetDone := setReg rDone oneExpr
  have hInitLbl := mapArr aLabel
    (selectWord
      (both (cpt_isTop argA)
        (equalWords (arrayRead aMatch (cpt_getBase argA)) sizeExpr))
      oneExpr zeroExpr)
  have hRunPhase := (hInitLbl.comp (setReg rPhaseDone zeroExpr)).comp (iterateState .b4N cpt_phaseStepOp)
  exact selectState (equalWords (readReg rDone) zeroExpr)
    (selectState hDoneCheck hSetDone hRunPhase) IsCptOp.id
def blossomMainOp (ctx : Ctx) (st : State) : State :=
  (phaseOp ctx)^[ctx.N] st
lemma cpt_blossomMainOp : IsCptOp blossomMainOp :=
  iterateState .bN cpt_phaseOp
end Algo
namespace Math
open PEqualNP.Library DSL Codec
def PM (N : ℕ) (adj : ℕ → ℕ → Prop) (m : ℕ → ℕ) : Prop :=
  ∀ u < N, m u < N ∧ m u ≠ u ∧ m (m u) = u ∧ adj u (m u)
def paddedAdj (n t : ℕ) (allowed : EdgeTest n) (u v : ℕ) : Prop :=
  let N := n + (n - 2 * t)
  u < N ∧ v < N ∧
  ((∃ (hu : u < n) (hv : v < n),
      (u < v ∧ allowed (⟨u, hu⟩, ⟨v, hv⟩) = true) ∨
      (v < u ∧ allowed (⟨v, hv⟩, ⟨u, hu⟩) = true)) ∨
   (u < n ∧ n ≤ v) ∨
   (n ≤ u ∧ v < n))
def paddedWe (n t : ℕ) (allowed : EdgeTest n) (w : Weights n) (u v : ℕ) : ℕ :=
  if hu : u < n then
    if hv : v < n then
      if u < v then if allowed (⟨u, hu⟩, ⟨v, hv⟩) then 2 * w (⟨u, hu⟩, ⟨v, hv⟩) else 0
      else if v < u then if allowed (⟨v, hv⟩, ⟨u, hu⟩) then 2 * w (⟨v, hv⟩, ⟨u, hu⟩) else 0
      else 0
    else 0
  else 0
def isMatching (n t : ℕ) (allowed : EdgeTest n) (S : Finset (EdgeIndex n)) : Prop :=
  S ⊆ (pairs n).toFinset ∧
  (∀ e ∈ S, allowed e = true) ∧
  (∀ e ∈ S, ∀ z ∈ S, e ≠ z → Disjoint ({e.1, e.2} : Finset (Fin n)) ({z.1, z.2} : Finset (Fin n))) ∧
  S.card = t
theorem coveredCard {n : ℕ} (S : Finset (EdgeIndex n))
    (ordered : ∀ e ∈ S, e.1 < e.2)
    (apart : ∀ e ∈ S, ∀ z ∈ S, e ≠ z →
      Disjoint ({e.1,e.2} : Finset (Fin n)) {z.1,z.2}) :
    (S.biUnion fun e => ({e.1,e.2} : Finset (Fin n))).card = 2*S.card := by
  rw [card_biUnion (fun e he z hz h => apart e he z hz h)]
  calc
    _ = ∑ _e ∈ S, 2 := sum_congr rfl fun e he => Finset.card_pair (ne_of_lt (ordered e he))
    _ = _ := by simp [Nat.mul_comm]
lemma fixed_point_free_involution_even_card {U : Finset ℕ} {m : ℕ → ℕ}
    (hmem : ∀ u ∈ U, m u ∈ U) (hne : ∀ u ∈ U, m u ≠ u) (hinv : ∀ u ∈ U, m (m u) = u) :
    Even U.card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  simpa using (Finset.sum_involution (s := U) (f := fun _ : ℕ => (1 : ZMod 2))
    (fun a _ => m a) (fun _ _ => by decide) (fun a ha _ => hne a ha) hmem hinv)
lemma PM.closedEven {N : ℕ} {adj : ℕ → ℕ → Prop} {m : ℕ → ℕ} {U : Finset ℕ}
    (h : PM N adj m) (inside : U ⊆ Finset.range N) (closed : ∀ u ∈ U, m u ∈ U) : Even U.card :=
  fixed_point_free_involution_even_card closed (fun u hu => (h u (mem_range.mp (inside hu))).2.1)
    (fun u hu => (h u (mem_range.mp (inside hu))).2.2.1)
section
variable (n t : ℕ) (allowed : EdgeTest n) (w : Weights n) (ht : 1 ≤ t) (h2t : 2 * t ≤ n)
include w ht h2t
omit ht in
lemma pm_to_matching (m : ℕ → ℕ)
    (hpm : PM (n + (n - 2 * t)) (paddedAdj n t allowed) m) :
    let S : Finset (EdgeIndex n) := (pairs n).toFinset.filter (fun e => m e.1.1 = e.2.1)
    isMatching n t allowed S ∧
    ∑ u ∈ Finset.range (n + (n - 2 * t)), paddedWe n t allowed w u (m u) = 4 * S.sum w := by
  classical
  set N := n + (n - 2 * t)
  set S : Finset (EdgeIndex n) := (pairs n).toFinset.filter (fun e => m e.1.1 = e.2.1)
  have hSsub : S ⊆ (pairs n).toFinset := filter_subset _ _
  have hSall : ∀ e ∈ S, allowed e = true := by
    intro e he
    obtain ⟨hep, hme⟩ := mem_filter.mp he
    have hlt : e.1.1 < e.2.1 := (mem_pairs_iff n e).mp (mem_toFinset.mp hep)
    have hadj := (hpm e.1.1 (by omega)).2.2.2
    rw [hme] at hadj
    rcases hadj.2.2 with ⟨hu, hv, ⟨_, ha⟩ | ⟨hgt, _⟩⟩ | ⟨_, hge⟩ | ⟨hge, _⟩
    all_goals omega
  have pairData {e : EdgeIndex n} (he : e ∈ S) :
      e.1.val < e.2.val ∧ m e.1.val = e.2.val ∧ m e.2.val = e.1.val := by
    obtain ⟨hp,hm⟩ := mem_filter.mp he
    exact ⟨(mem_pairs_iff n e).mp (mem_toFinset.mp hp),hm,
      by rw [← hm,(hpm e.1.val (by omega)).2.2.1]⟩
  have hSdisj : ∀ e ∈ S, ∀ z ∈ S, e ≠ z → Disjoint ({e.1, e.2} : Finset (Fin n)) ({z.1, z.2} : Finset (Fin n)) := by
    intro e he z hz hne
    obtain ⟨el,ef,eb⟩ := pairData he
    obtain ⟨zl,zf,zb⟩ := pairData hz
    rw [disjoint_left]
    intro x hx hy
    simp at hx hy
    apply hne
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> apply Prod.ext <;> apply Fin.ext <;> grind
  let D := Finset.Ico n N
  let A := (Finset.range n).filter (fun u => m u < n)
  let B := (Finset.range n).filter (fun u => n ≤ m u)
  have hAB : A.card + B.card = n := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun u => m u < n)
  have inv {u} (hu : u < N) := (hpm u hu).2.2.1
  have hBD : B.card = D.card := by
    apply Finset.card_nbij' m m
    · intro u hu; change u ∈ B at hu
      obtain ⟨un,mu⟩ := mem_filter.mp hu
      exact Finset.mem_Ico.mpr ⟨mu,(hpm u (by have := mem_range.mp un; omega)).1⟩
    · intro v hv
      obtain ⟨vn,vN⟩ := Finset.mem_Ico.mp hv
      have adj := (hpm v vN).2.2.2
      have real : m v < n := by rcases adj.2.2 with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      exact mem_filter.mpr ⟨mem_range.mpr real, by rw [inv vN]; exact vn⟩
    · intro u hu; exact inv (by have := range_filter_bound (show u ∈ B from hu); omega)
    · intro v hv; exact inv (Finset.mem_Ico.mp hv).2
  have hDcard : D.card = n - 2 * t := by simp [D, N]
  have hAcard : A.card = 2 * t := by omega
  let covered := S.biUnion (fun e => ({e.1,e.2} : Finset (Fin n)))
  have belongs (x : Fin n) : x ∈ covered ↔ m x.val < n := by
    constructor
    · intro hx
      obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
      obtain ⟨_,forward,back⟩ := pairData he
      simp at hx
      rcases hx with rfl | rfl
      · rw [forward]; exact e.2.isLt
      · rw [back]; exact e.1.isLt
    · intro hm
      let y : Fin n := ⟨m x.val,hm⟩
      have step := hpm x.val (by have := x.isLt; omega)
      have edge {a b : Fin n} (ord : a.val < b.val) (mate : m a.val = b.val) : (a,b) ∈ S :=
        mem_filter.mpr ⟨mem_toFinset.mpr ((mem_pairs_iff n _).mpr ord),mate⟩
      rcases lt_or_gt_of_ne (Ne.symm step.2.1) with small | large
      · exact mem_biUnion.mpr ⟨(x,y),edge small rfl,by simp⟩
      · exact mem_biUnion.mpr ⟨(y,x),edge large step.2.2.1,by simp⟩
  have cover : A = covered.map Fin.valEmbedding := by
    ext u
    constructor
    · intro hu
      obtain ⟨hn,hm⟩ := mem_filter.mp hu
      exact Finset.mem_map.mpr ⟨⟨u,mem_range.mp hn⟩,(belongs _).mpr hm,rfl⟩
    · intro hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
      exact mem_filter.mpr ⟨mem_range.mpr v.isLt,(belongs v).mp hv⟩
  have count : A.card = 2*S.card := by
    rw [cover,Finset.card_map]
    exact coveredCard S (fun _ he => (pairData he).1) hSdisj
  refine ⟨⟨hSsub, hSall, hSdisj, (by omega)⟩, ?_⟩
  have hsum_zero_out : ∀ u ∈ Finset.range N, u ∉ A → paddedWe n t allowed w u (m u) = 0 := by
    intro u hu huA
    simp [A, not_and, not_lt] at huA
    dsimp only [paddedWe]
    by_cases hun : u < n <;> (grind only)
  have hsum_A : ∑ u ∈ Finset.range N, paddedWe n t allowed w u (m u) =
      ∑ u ∈ A, paddedWe n t allowed w u (m u) := by
    rw [← Finset.sum_subset (fun u hu => by simp [A] at hu; simp; omega) hsum_zero_out]
  rw [hsum_A,cover,Finset.sum_map]
  change (∑ u ∈ covered, paddedWe n t allowed w u.val (m u.val)) = _
  dsimp only [covered]
  rw [Finset.sum_biUnion (fun e he z hz ne => hSdisj e he z hz ne),Finset.mul_sum]
  apply sum_congr rfl
  intro e he
  obtain ⟨ord,forward,back⟩ := pairData he
  have ne : e.1 ≠ e.2 := ne_of_lt ord
  rw [Finset.sum_pair ne,forward,back]
  simp [paddedWe,ord,show ¬ e.2.val < e.1.val by omega,hSall e he] <;> omega
lemma matching_to_pm (S : Finset (EdgeIndex n)) (hS : isMatching n t allowed S) :
    ∃ m : ℕ → ℕ,
      PM (n + (n - 2 * t)) (paddedAdj n t allowed) m ∧
      ∑ u ∈ Finset.range (n + (n - 2 * t)), paddedWe n t allowed w u (m u) = 4 * S.sum w := by
  classical
  set N := n + (n - 2 * t)
  obtain ⟨hSsub, hSall, hSdisj, hScard⟩ := hS
  let cov : Finset (Fin n) := S.biUnion (fun e => {e.1, e.2})
  have hcov_card : cov.card = 2 * t := by
    rw [← hScard]
    exact coveredCard S (fun e he => (mem_pairs_iff n e).mp (mem_toFinset.mp (hSsub he))) hSdisj
  let uncov : Finset (Fin n) := Finset.univ \ cov
  have huncov_card : uncov.card = n - 2 * t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ cov), Finset.card_univ, Fintype.card_fin, hcov_card]
  let eUncov : uncov ≃ Fin (n - 2 * t) :=
    (Finset.equivFin uncov).trans (finCongr huncov_card)
  let m : ℕ → ℕ := fun u =>
    if hu : u < n then
      if hcov : (⟨u, hu⟩ : Fin n) ∈ cov then
        let e := Classical.choose (mem_biUnion.mp hcov)
        if e.1.1 = u then e.2.1 else e.1.1
      else
        n + (eUncov ⟨⟨u, hu⟩, mem_sdiff.mpr ⟨mem_univ _, hcov⟩⟩).1
    else if huN : u < N then
      (eUncov.symm ⟨u - n, by omega⟩).1.1
    else 0
  have huniq : ∀ (v : Fin n) (e₁ e₂ : EdgeIndex n),
      e₁ ∈ S → e₂ ∈ S → v ∈ ({e₁.1, e₁.2} : Finset (Fin n)) → v ∈ ({e₂.1, e₂.2} : Finset (Fin n)) → e₁ = e₂ := by
    intro v e₁ e₂ h1 h2 hv1 hv2
    by_contra hne
    exact disjoint_left.mp (hSdisj e₁ h1 e₂ h2 hne) hv1 hv2
  have hm_edge : ∀ e ∈ S, m e.1.1 = e.2.1 ∧ m e.2.1 = e.1.1 := by
    intro e he
    have hlt := (mem_pairs_iff n e).mp (mem_toFinset.mp (hSsub he))
    have mate (v : Fin n) (hv : v ∈ ({e.1,e.2} : Finset (Fin n))) :
        m v.val = if e.1.val = v.val then e.2.val else e.1.val := by
      have inside : v ∈ cov := mem_biUnion.mpr ⟨e,he,hv⟩
      dsimp only [m]; rw [dif_pos v.isLt,dif_pos inside]
      obtain ⟨member,covers⟩ := Classical.choose_spec (mem_biUnion.mp inside)
      rw [huniq v _ e member he covers hv]
    simp [mate e.1 (by simp),mate e.2 (by simp),Nat.ne_of_lt hlt]
  have cross (v : ↥uncov) :
      m v.1.1 = n + (eUncov v).1 ∧ m (n + (eUncov v).1) = v.1.1 := by
    have outside := (mem_sdiff.mp v.2).2
    have high := (eUncov v).isLt
    constructor
    · dsimp only [m]; rw [dif_pos v.1.isLt,dif_neg outside]
    · dsimp only [m]
      rw [dif_neg (by omega),dif_pos (by omega)]
      have index : (⟨n+(eUncov v).1-n,by omega⟩ : Fin (n-2*t)) = eUncov v :=
        Fin.ext (Nat.add_sub_cancel_left n _)
      simp
  have hpm : PM N (paddedAdj n t allowed) m := by
    intro u huN
    by_cases hun : u < n
    · by_cases hcov : (⟨u, hun⟩ : Fin n) ∈ cov
      · obtain ⟨e, heS, hue⟩ := mem_biUnion.mp hcov
        have hlt := (mem_pairs_iff n e).mp (mem_toFinset.mp (hSsub heS))
        have hall := hSall e heS
        obtain ⟨hm1, hm2⟩ := hm_edge e heS
        simp at hue
        rcases hue with h1 | h1
        · have hu1 : u = e.1.1 := congrArg Fin.val h1
          rw [hu1, hm1]
          refine ⟨by omega, by omega, hm2, by omega, by omega, Or.inl ⟨e.1.2, e.2.2, Or.inl ⟨hlt, hall⟩⟩⟩
        · have hu2 : u = e.2.1 := congrArg Fin.val h1
          rw [hu2, hm2]
          refine ⟨by omega, by omega, hm1, by omega, by omega, Or.inl ⟨e.2.2, e.1.2, Or.inr ⟨hlt, hall⟩⟩⟩
      · let v : ↥uncov := ⟨⟨u,hun⟩,mem_sdiff.mpr ⟨mem_univ _,hcov⟩⟩
        obtain ⟨f,g⟩ := cross v
        have bound := (eUncov v).isLt
        rw [f]
        exact ⟨by omega,by omega,g,huN,by omega,Or.inr (Or.inl ⟨hun,by omega⟩)⟩
    · let idx : Fin (n-2*t) := ⟨u-n,by omega⟩
      let v := eUncov.symm idx
      obtain ⟨f,g⟩ := cross v
      have back : n+(eUncov v).1 = u := by simp [v,idx]; omega
      rw [back] at f g
      rw [g]
      exact ⟨by omega,by omega,f,huN,by omega,Or.inr (Or.inr ⟨by omega,v.1.isLt⟩)⟩
  refine ⟨m, hpm, ?_⟩
  obtain ⟨matched, weight⟩ := pm_to_matching n t allowed w h2t m hpm
  have recover : S = (pairs n).toFinset.filter (fun e => m e.1.1 = e.2.1) :=
    Finset.eq_of_subset_of_card_le (fun e he => mem_filter.mpr ⟨hSsub he, (hm_edge e he).1⟩)
      (le_of_eq (matched.2.2.2.trans hScard.symm))
  rwa [← recover] at weight
end
def dualSlack (y : ℕ → ℤ) (Ω : Finset ℕ) (B : ℕ → Finset ℕ) (z : ℕ → ℤ) (We : ℕ → ℕ → ℕ) (u v : ℕ) : ℤ :=
  y u + y v + (∑ s ∈ Ω, if u ∈ B s ∧ v ∈ B s then z s else 0) - (We u v : ℤ)
section
variable (N : ℕ) (adj : ℕ → ℕ → Prop) (We : ℕ → ℕ → ℕ) (y : ℕ → ℤ) (Ω : Finset ℕ) (B : ℕ → Finset ℕ) (z : ℕ → ℤ) (hB : ∀ s ∈ Ω, B s ⊆ Finset.range N ∧ Odd (B s).card ∧ 0 ≤ z s)
include hB
lemma matching_slack_sum
    (m : ℕ → ℕ) (hpm : PM N adj m) :
    ∑ u ∈ Finset.range N, dualSlack y Ω B z We u (m u) =
      2 * (∑ u ∈ Finset.range N, y u) +
      (∑ s ∈ Ω, (((B s).filter (fun u => m u ∈ B s)).card : ℤ) * z s) -
      ∑ u ∈ Finset.range N, (We u (m u) : ℤ) := by
  classical
  have hsum_y : ∑ u ∈ Finset.range N, y (m u) = ∑ u ∈ Finset.range N, y u := by
    apply Finset.sum_nbij' m m
    all_goals intro u hu
    all_goals first | exact mem_range.mpr (hpm u (mem_range.mp hu)).1
                    | exact (hpm u (mem_range.mp hu)).2.2.1 | rfl
  have hswap : ∑ u ∈ Finset.range N, ∑ s ∈ Ω, (if u ∈ B s ∧ m u ∈ B s then z s else 0) =
      ∑ s ∈ Ω, (((B s).filter (fun u => m u ∈ B s)).card : ℤ) * z s := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s hs => ?_
    have hfilt : (Finset.range N).filter (fun u => u ∈ B s ∧ m u ∈ B s) =
        (B s).filter (fun u => m u ∈ B s) := by
      ext u; simp only [mem_filter]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(hB s hs).1 h1, h1, h2⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hfilt]
  dsimp only [dualSlack]
  simp only [Finset.sum_sub_distrib, sum_add_distrib, hsum_y, hswap]
  ring
lemma weak_duality_bound
    (hfeas : ∀ u < N, ∀ v < N, adj u v → 0 ≤ dualSlack y Ω B z We u v)
    (m : ℕ → ℕ) (hpm : PM N adj m) :
    (∑ u ∈ Finset.range N, (We u (m u) : ℤ)) ≤
      2 * (∑ u ∈ Finset.range N, y u) + ∑ s ∈ Ω, (((B s).card : ℤ) - 1) * z s := by
  classical
  have hnonneg := Finset.sum_nonneg (fun u hu => hfeas u (mem_range.mp hu) (m u) (hpm u (mem_range.mp hu)).1
      (hpm u (mem_range.mp hu)).2.2.2)
  have hcard_le : ∀ s ∈ Ω, (((B s).filter (fun u => m u ∈ B s)).card : ℤ) * z s ≤
      (((B s).card : ℤ) - 1) * z s := by
    intro s hs
    obtain ⟨hBsub, hBodd, hz0⟩ := hB s hs
    let U := (B s).filter (fun u => m u ∈ B s)
    have hUeven : Even U.card := by
      apply hpm.closedEven ((filter_subset _ _).trans hBsub)
      intro u hu
      obtain ⟨inside, mate⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mate, by rwa [(hpm u (mem_range.mp (hBsub inside))).2.2.1]⟩
    have hUsub : U.card ≤ (B s).card := card_le_card (filter_subset _ _)
    have hUne : U.card ≠ (B s).card := by
      intro heq; rw [heq] at hUeven
      exact (Nat.not_even_iff_odd.mpr hBodd) hUeven
    have hUle : (U.card : ℤ) ≤ (B s).card - 1 := by omega
    exact mul_le_mul_of_nonneg_right hUle hz0
  have hexpand := matching_slack_sum N adj We y Ω B z hB m hpm
  have hble := Finset.sum_le_sum hcard_le
  linarith
lemma weak_duality_optimal
    (hfeas : ∀ u < N, ∀ v < N, adj u v → 0 ≤ dualSlack y Ω B z We u v)
    (mStar : ℕ → ℕ) (hpmStar : PM N adj mStar)
    (htight : ∀ u < N, dualSlack y Ω B z We u (mStar u) = 0)
    (hfull : ∀ s ∈ Ω, ((B s).filter (fun u => mStar u ∈ B s)).card = (B s).card - 1) :
    ∀ m : ℕ → ℕ, PM N adj m →
      ∑ u ∈ Finset.range N, We u (m u) ≤ ∑ u ∈ Finset.range N, We u (mStar u) := by
  classical
  have total := matching_slack_sum N adj We y Ω B z hB mStar hpmStar
  have zero :=
    Finset.sum_eq_zero (fun u hu => htight u (mem_range.mp hu))
  have full : (∑ s ∈ Ω, (((B s).filter (fun u => mStar u ∈ B s)).card : ℤ) * z s) =
      ∑ s ∈ Ω, (((B s).card : ℤ) - 1) * z s := by
    refine sum_congr rfl fun s hs => ?_
    have pos : 1 ≤ (B s).card := by obtain ⟨k,hk⟩ := (hB s hs).2.1; omega
    rw [hfull s hs, Nat.cast_sub pos, Nat.cast_one]
  intro m hpm
  have hbd := weak_duality_bound N adj We y Ω B z hB hfeas m hpm
  have hleZ : (∑ u ∈ Finset.range N, (We u (m u) : ℤ)) ≤ ∑ u ∈ Finset.range N, (We u (mStar u) : ℤ) := by
    linarith
  exact_mod_cast hleZ
end
theorem countRepresentatives {I T : Finset ℕ} (P : ℕ → ℕ → Prop)
    (pick : ∀ i ∈ I, ∃ v ∈ T, P i v)
    (unique : ∀ i ∈ I, ∀ j ∈ I, ∀ v, P i v → P j v → i=j) : I.card ≤ T.card := by
  choose f inside member using pick
  let embed (i : I) : T := ⟨f i i.2,inside i i.2⟩
  apply Finset.card_le_card_of_injective (f := embed)
  intro i j eq
  grind only
lemma tutte_berge_no_pm (N : ℕ) (adj : ℕ → ℕ → Prop)
    (E : Finset ℕ) (V : ℕ → Finset ℕ) (O : Finset ℕ)
    (hV : ∀ e ∈ E, V e ⊆ Finset.range N ∧ Odd (V e).card ∧ Disjoint (V e) O)
    (hDisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → Disjoint (V e₁) (V e₂))
    (hCard : O.card < E.card)
    (hEdge : ∀ e ∈ E, ∀ u ∈ V e, ∀ v < N, adj u v → v ∉ V e → v ∈ O) :
    ¬ ∃ m : ℕ → ℕ, PM N adj m := by
  classical
  rintro ⟨m, hpm⟩
  have hex : ∀ e ∈ E, ∃ u ∈ V e, m u ∈ O := by
    intro e he
    obtain ⟨hsub, hodd, _⟩ := hV e he
    by_contra hno
    push_neg at hno
    have hclosed : ∀ u ∈ V e, m u ∈ V e := by
      intro u hu
      by_contra hout
      have huN := mem_range.mp (hsub hu)
      exact hno u hu (hEdge e he u hu (m u) (hpm u huN).1 (hpm u huN).2.2.2 hout)
    exact (Nat.not_even_iff_odd.mpr hodd) (hpm.closedEven hsub hclosed)
  apply (Nat.not_le_of_lt hCard)
  apply countRepresentatives (fun e y => m y ∈ V e)
  · intro e he
    obtain ⟨u,hu,into⟩ := hex e he
    exact ⟨m u,into,by simpa [(hpm u (mem_range.mp ((hV e he).1 hu))).2.2.1] using hu⟩
  · intro i hi j hj v left right
    by_contra apart
    exact disjoint_left.mp (hDisj i hi j hj apart) left right
end Math
namespace Certificates
section
end
section
open DSL Codec Math
def optimalPadded (n t : ℕ) (allowed : EdgeTest n)
    (w : Weights n) (m : ℕ → ℕ) : Prop :=
  let N := n + (n - 2 * t)
  PM N (paddedAdj n t allowed) m ∧ ∀ other, PM N (paddedAdj n t allowed) other →
    (∑ u ∈ Finset.range N, paddedWe n t allowed w u (other u)) ≤
      ∑ u ∈ Finset.range N, paddedWe n t allowed w u (m u)
def CorrectOnPadded (alg : StateOp) : Prop :=
  ∀ (n t : ℕ) (allowed : EdgeTest n) (w : Weights n),
    1 ≤ t → 2 * t ≤ n →
    let inp := graphTape t allowed w
    let ctx := mkCtx n t inp.length
    let st := alg ctx (initGraphOp ctx (rawInitState n t allowed w))
    (st.reg rDone = 2 → ¬ ∃ m, PM ctx.N (paddedAdj n t allowed) m) ∧
    (st.reg rDone ≠ 2 → optimalPadded n t allowed w (fun u => (st.arr aMatch).getD u 0))
theorem machine_of_padded_solver (alg : StateOp) (runtime : IsCptOp alg)
    (correct : CorrectOnPadded alg) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ (n t : ℕ) (allowed : EdgeTest n) (w : Weights n),
      let inp := graphTape t allowed w
      ∃ out : Bits, Nonempty (Turing.TM2OutputsInTime M.tm
        (inp.map M.inputAlphabet.invFun) (some (out.map M.outputAlphabet.invFun)) ((inp.length+2)^c)) ∧
        ((¬ ∃ S, isMatching n t allowed S) → out = [false]) ∧
        ((∃ S, isMatching n t allowed S) → ∃ S, isMatching n t allowed S ∧
          (∀ T, isMatching n t allowed T → T.sum w ≤ S.sum w) ∧
          out = [true] ++ (pairs n).map (fun e => decide (e ∈ S)) ++ header (S.sum w)) := by
  classical
  obtain ⟨f, hf, codec⟩ := solveWith_spec runtime
  obtain ⟨M, c, hfinite, heval⟩ := Padding.cpt_to_tm2 f hf
  refine ⟨M, c, hfinite, ?_⟩
  intro n t allowed w inp
  refine ⟨f inp, heval inp, ?_⟩
  obtain ⟨hbig, hzero, hcase⟩ := codec n t allowed w
  by_cases large : n < 2*t
  · have impossible : ¬ ∃ S, isMatching n t allowed S := by
      rintro ⟨S, hs⟩
      have matching_size_bound : 2 * S.card ≤ n := by
        rw [← Math.coveredCard S (fun e he => (mem_pairs_iff n e).mp (mem_toFinset.mp (hs.1 he))) hs.2.2.1]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have bound := matching_size_bound
      rw [hs.2.2.2] at bound
      omega
    exact ⟨fun _ => hbig large, fun h => (impossible h).elim⟩
  by_cases empty : t = 0
  · subst t
    have hE : isMatching n 0 allowed ∅ := by simp [isMatching]
    refine ⟨fun h => (h ⟨∅, hE⟩).elim, fun _ => ⟨∅, hE, ?_, ?_⟩⟩
    · intro T hT
      simp [(Finset.card_eq_zero.mp hT.2.2.2)]
    · exact hzero rfl
  have pos : 1 ≤ t := by omega
  have small : 2*t ≤ n := by omega
  let ctx := mkCtx n t inp.length
  let st := alg ctx (initGraphOp ctx (rawInitState n t allowed w))
  let mate := fun u => (st.arr aMatch).getD u 0
  let S := (pairs n).toFinset.filter (fun e => mate e.1.val = e.2.val)
  obtain ⟨_, failOut, goodOut⟩ := hcase pos small
  obtain ⟨failCert, goodCert⟩ := correct n t allowed w pos small
  by_cases fail : st.reg rDone = 2
  · refine ⟨fun _ => failOut fail, ?_⟩
    rintro ⟨T, ht⟩
    obtain ⟨m, hm, _⟩ := matching_to_pm n t allowed w pos small T ht
    solve_by_elim
  obtain ⟨pm, optimal⟩ := goodCert fail
  obtain ⟨hs, hweight⟩ := pm_to_matching n t allowed w small mate pm
  refine ⟨fun h => (h ⟨S, hs⟩).elim, fun _ => ⟨S, hs, ?_, goodOut fail⟩⟩
  intro T ht
  obtain ⟨m, hm, hw⟩ := matching_to_pm n t allowed w pos small T ht
  have hle := optimal m hm
  rw [hw, hweight] at hle
  change 4 * T.sum w ≤ 4 * S.sum w at hle
  omega
end
end Certificates
namespace DualBudget
open DSL Codec
def magnitude (inputLen k : ℕ) : ℕ := 2 ^ (inputLen + 1 + 2 * k)
theorem magnitude_initial (inputLen : ℕ) : 2 * inputLen + 1 ≤ magnitude inputLen 0 := by
  have h := lt_two_pow_self (n := inputLen)
  simp [magnitude, pow_succ]
  omega
theorem magnitude_succ (inputLen k : ℕ) :
    magnitude inputLen (k + 1) = 4 * magnitude inputLen k := by
  unfold magnitude
  ring
theorem candidate_le {A δ : ℕ}
    (candidate :
      (∃ (u v : ℤ) (w : ℕ), u ≤ A ∧ v ≤ A ∧ δ ≤ (u + v - (w : ℤ)).toNat) ∨
      (∃ z : ℕ, z ≤ 2 * A ∧ δ ≤ z / 2)) :
    δ ≤ 2 * A := by
  rcases candidate with ⟨u, v, w, hu, hv, hδ⟩ | ⟨z, hz, hδ⟩ <;> omega
theorem offset_room (n t inputLen k : ℕ)
    (hk : k ≤ (mkCtx n t inputLen).N * (2 * (mkCtx n t inputLen).N + 2)) :
    8 * magnitude inputLen k ≤ (mkCtx n t inputLen).offset := by
  let N := (mkCtx n t inputLen).N
  have hc : (mkCtx n t inputLen).B = 9 * N * N + inputLen + 16 := rfl
  have hN := Nat.le_mul_self N
  have hsum : (inputLen + 1 + 2 * k) + 3 ≤ (mkCtx n t inputLen).B - 3 := by
    grind only
  calc
    8 * magnitude inputLen k = 2 ^ ((inputLen + 1 + 2 * k) + 3) := by
      rw [pow_add]; unfold magnitude; ring
    _ ≤ _ := pow_le_pow_right (by decide) hsum
theorem modulus_eq (ctx : Ctx) (hB : 3 ≤ ctx.B) : 2 ^ ctx.B = 8 * ctx.offset := by
  change 2 ^ ctx.B = 8 * 2 ^ (ctx.B - 3)
  conv_lhs => rw [show ctx.B = (ctx.B - 3) + 3 by omega, pow_add]
  ring
def encodeY (O : ℕ) (y : ℤ) : ℕ := ((O : ℤ) + y).toNat
theorem encodeY_cast {O : ℕ} {y : ℤ} (hy : -(O : ℤ) ≤ y) :
    (encodeY O y : ℤ) = (O : ℤ) + y := Int.toNat_of_nonneg (by omega)
theorem slack_exact {O A w : ℕ} {u v : ℤ}
    (hO : 0 < O) (room : 8 * A ≤ O) (hw : w ≤ A)
    (hu : -(A : ℤ) ≤ u ∧ u ≤ A) (hv : -(A : ℤ) ≤ v ∧ v ≤ A) :
    (encodeY O u + encodeY O v) % (8 * O) - (2 * O + w) % (8 * O) =
      (u + v - (w : ℤ)).toNat := by
  have heu := encodeY_cast (O := O) (y := u) (by omega)
  have hev := encodeY_cast (O := O) (y := v) (by omega)
  rw [mod_eq_of_lt (show encodeY O u + encodeY O v < 8 * O by omega),
      mod_eq_of_lt (show 2 * O + w < 8 * O by omega)]
  omega
theorem vertex_update_exact {O A δ : ℕ} {y : ℤ}
    (hO : 0 < O) (room : 8 * A ≤ O)
    (hy : -(A : ℤ) ≤ y ∧ y ≤ A) (hδ : δ ≤ 2 * A) :
    encodeY O y - δ = encodeY O (y - δ) ∧
    (encodeY O y + δ) % (8 * O) = encodeY O (y + δ) := by
  have h0 := encodeY_cast (O := O) (y := y) (by omega)
  have hd := encodeY_cast (O := O) (y := y - δ) (by omega)
  have hi := encodeY_cast (O := O) (y := y + δ) (by omega)
  rw [mod_eq_of_lt (show encodeY O y + δ < 8 * O by omega)]
  omega
theorem blossom_update_exact {O A δ z : ℕ}
    (hO : 0 < O) (room : 8 * A ≤ O) (hz : z ≤ 2 * A) (hδ : δ ≤ 2 * A) :
    (δ + δ) % (8 * O) = 2 * δ ∧
    (z + (δ + δ) % (8 * O)) % (8 * O) = z + 2 * δ ∧
    (2 * δ ≤ z → ((z - (δ + δ) % (8 * O) : ℕ) : ℤ) = (z : ℤ) - 2 * δ) := by
  rw [mod_eq_of_lt (show δ + δ < 8 * O by omega),
      mod_eq_of_lt (show z + (δ + δ) < 8 * O by omega)]
  omega
end DualBudget
namespace Algo
open DSL Codec
section
variable {c : Ctx} {s : State}
theorem found_iff (n : ℕ) (p : ℕ → Bool) :
    findFirstAux n p < n ↔ ∃ i < n, p i = true := by
  grind only [findFirstAux_spec, findFirstAux_le]
theorem selected_tight (h : tightU c s < c.N) :
    tightV c s < c.N ∧ isTightEdge c s (tightU c s) (tightV c s) = true := by
  have hh := ((findFirstAux_spec c.N (hasTightFrom c s)).1 h).1
  have hv := of_decide_eq_true hh
  exact ⟨hv, (firstHit hv)⟩
section
variable (c : Ctx) (s : State)
theorem hasDeltaFrom_iff (u : ℕ) :
    hasDeltaFrom c s u = true ↔ ∃ v < c.N, hasDeltaEdge c s u v = true := by
  simp [hasDeltaFrom, found_iff]
theorem hasDeltaEdges_iff :
    hasDeltaEdges c s = true ↔ ∃ u < c.N, ∃ v < c.N, hasDeltaEdge c s u v = true := by
  simp [hasDeltaEdges, found_iff, hasDeltaFrom_iff]
theorem hasDeltaBloss_iff :
    hasDeltaBloss c s = true ↔ ∃ i < c.N, isOddTopBloss c s i = true := by
  simp [hasDeltaBloss, found_iff]
end
theorem delta_le_blossom {i : ℕ} (hi : i < c.N)
    (h : isOddTopBloss c s i = true) : 2 * deltaVal c s ≤ gBz s i := by
  have hb := (hasDeltaBloss_iff c s).2 ⟨i, hi, h⟩
  have h1 : deltaBloss c s ≤ gBz s i / 2 :=
    ((minOverAux_spec c.N _ _ 0).2 ⟨i, hi, h⟩).2 i hi h
  unfold deltaVal
  cases hasDeltaEdges c s <;> simp [hb] <;> (try split_ifs) <;> omega
theorem no_delta_forces_odd_neighbor {u v : ℕ}
    (h : hasDelta c s = false) (hu : u < c.N) (hv : v < c.N)
    (edge : gAdj c s u v = 1) (even : gLabel s (topOf c s u) = 1)
    (cross : topOf c s v ≠ topOf c s u) (lab : gLabel s (topOf c s v) ≤ 2) :
    gLabel s (topOf c s v) = 2 := by
  by_contra hn
  have ok : hasDeltaEdge c s u v = true := by simp_all [gLabel, topOf, hasDeltaEdge, searchEdge] <;> omega
  have he := (hasDeltaEdges_iff c s).2 ⟨u, hu, v, hv, ok⟩
  simp [hasDelta, he] at h
theorem no_delta_forces_singleton (valid : CtxValid c)
    {b : ℕ} (hb : b < 2*c.N) (top : isTop c s b = true) (odd : gLabel s b = 2)
    (h : hasDelta c s = false) : b < c.N := by
  by_contra! hbig
  let i := b - c.N
  have hi : i < c.N := by dsimp [i]; omega
  have eq : (c.N + i) % 2^c.B = b := by
    rw [show c.N + i = b by dsimp [i]; omega, mod_eq_of_lt (lt_trans hb valid.twoN_lt)]
  have ho := (hasDeltaBloss_iff c s).2 ⟨i, hi, (by simp [isOddTopBloss, eq, top, odd])⟩
  simp [hasDelta, ho] at h
theorem delta_attained (active : hasDelta c s = true) :
    (∃ u < c.N, ∃ v < c.N, hasDeltaEdge c s u v = true ∧ deltaVal c s = deltaEdgeVal c s u v) ∨
    (∃ i < c.N, isOddTopBloss c s i = true ∧ deltaVal c s = gBz s i / 2) := by
  have edge (h : hasDeltaEdges c s = true) :
      ∃ u < c.N, ∃ v < c.N, hasDeltaEdge c s u v = true ∧ deltaEdges c s = deltaEdgeVal c s u v := by
    obtain ⟨u, hu, v, hv, e⟩ := (hasDeltaEdges_iff c s).1 h
    have fromU := (hasDeltaFrom_iff c s u).2 ⟨v, hv, e⟩
    obtain ⟨i, hi, ei, eqi⟩ := ((minOverAux_spec c.N (hasDeltaFrom c s) (deltaFrom c s) 0).2 ⟨u, hu, fromU⟩).1
    obtain ⟨j, hj, ej, eqj⟩ := ((minOverAux_spec c.N (hasDeltaEdge c s i) (deltaEdgeVal c s i) 0).2
      ((hasDeltaFrom_iff c s i).1 ei)).1
    exact ⟨i, hi, j, hj, ej, eqi.trans eqj⟩
  have blossom (h : hasDeltaBloss c s = true) :
      ∃ i < c.N, isOddTopBloss c s i = true ∧ deltaBloss c s = gBz s i / 2 :=
    ((minOverAux_spec c.N _ _ 0).2 ((hasDeltaBloss_iff c s).1 h)).1
  cases he : hasDeltaEdges c s <;> cases hb : hasDeltaBloss c s <;> simp [deltaVal, he, hb]
  · simp [hasDelta, he, hb] at active
  · exact Or.inr (blossom hb)
  · exact Or.inl (edge he)
  · split_ifs
    · exact Or.inl (edge he)
    · exact Or.inr (blossom hb)
end
section
open Math
variable {c : Ctx} {s : State}
def topBlock (c : Ctx) (s : State) (b : ℕ) : Finset ℕ :=
  (Finset.range c.N).filter (fun u => topOf c s u = b)
private theorem mem_topBlock {b u : ℕ} :
    u ∈ topBlock c s b ↔ u < c.N ∧ topOf c s u = b := by simp [topBlock]
theorem exhausted_forest_no_pm
    (exhausted : hasDelta c s = false)
    (labelBound : ∀ u < c.N, gLabel s (topOf c s u) ≤ 2)
    (blocksOdd : ∀ u < c.N, Odd (topBlock c s (topOf c s u)).card)
    (oddPartner : ∀ v < c.N, gLabel s (topOf c s v) = 2 →
      gMatch s v < c.N ∧ gLabel s (topOf c s (gMatch s v)) = 1 ∧
        gMatch s (getBase c s (topOf c s (gMatch s v))) = v)
    (root : ∃ u < c.N, gLabel s (topOf c s u) = 1 ∧
      gMatch s (getBase c s (topOf c s u)) = c.N) :
    ¬ ∃ m, PM c.N (fun u v => gAdj c s u v = 1) m := by
  classical
  let even := ((Finset.range c.N).filter (fun u => gLabel s (topOf c s u) = 1)).image (topOf c s)
  let odd := (Finset.range c.N).filter (fun u => gLabel s (topOf c s u) = 2)
  have memEven {b} : b ∈ even ↔ ∃ u < c.N, gLabel s (topOf c s u) = 1 ∧ topOf c s u = b := by
    simp [even, and_assoc]
  have memOdd {u} : u ∈ odd ↔ u < c.N ∧ gLabel s (topOf c s u) = 2 := by simp [odd]
  obtain ⟨r, hr, rEven, rFree⟩ := root
  have hrE := memEven.mpr ⟨r, hr, rEven, rfl⟩
  let partner := fun v => topOf c s (gMatch s v)
  have pSpec {v} (hv : v ∈ odd) :
      partner v ∈ even.erase (topOf c s r) ∧ gMatch s (getBase c s (partner v)) = v := by
    obtain ⟨vn, vl⟩ := memOdd.mp hv
    obtain ⟨mn, ml, back⟩ := oddPartner v vn vl
    refine ⟨mem_erase.mpr ⟨?_, memEven.mpr ⟨_, mn, ml, rfl⟩⟩, back⟩
    intro h
    change gMatch s (getBase c s (partner v)) = v at back
    rw [h, rFree] at back
    omega
  have fewer := by
    apply Finset.card_le_card_of_injOn partner
    · exact fun v h => (pSpec h).1
    · intro v hv w hw h
      exact (pSpec hv).2.symm.trans ((congrArg (fun b => gMatch s (getBase c s b)) h).trans (pSpec hw).2)
  apply tutte_berge_no_pm c.N _ even _ odd
  · intro b hb
    obtain ⟨u, hu, hl, rfl⟩ := memEven.mp hb
    refine ⟨filter_subset _ _, blocksOdd u hu, disjoint_left.mpr ?_⟩
    intro x hx hxo
    obtain ⟨_, hxb⟩ := mem_topBlock.mp hx
    have bad := (memOdd.mp hxo).2
    rw [hxb, hl] at bad
    contradiction
  · intro a _ b _ h
    exact disjoint_left.mpr (fun _ hx hy => h ((mem_topBlock.mp hx).2.symm.trans (mem_topBlock.mp hy).2))
  · exact lt_of_le_of_lt fewer (Finset.card_erase_lt_of_mem hrE)
  · intro b hb u hu v hv adj outside
    obtain ⟨w, _, hl, rfl⟩ := memEven.mp hb
    obtain ⟨hun, heq⟩ := mem_topBlock.mp hu
    have cross : topOf c s v ≠ topOf c s u := fun h => outside (mem_topBlock.mpr ⟨hv, h.trans heq⟩)
    grind only [no_delta_forces_odd_neighbor]
end
section
open Math
variable (n t len : ℕ) (a : EdgeTest n) (w : Weights n)
def initialState : State := initGraphOp (mkCtx n t len) (rawInitState n t a w)
private theorem raw_weight {u v : ℕ} (hu : u < n + (n - 2*t)) (hv : v < n + (n - 2*t)) :
    (initWe0 n (n+(n-2*t)) a w).getD (u*(n+(n-2*t))+v) 0 = paddedWe n t a w u v := by
  unfold initWe0 matPart
  rw [getD_flatMap_range _ _ _ _ hu hv]
  unfold paddedWe
  split_ifs <;> simp_all
theorem initial_weight {u v : ℕ} (ht : 1 ≤ t) (hn : 2*t ≤ n)
    (hu : u < (mkCtx n t len).N) (hv : v < (mkCtx n t len).N) :
    gWe (mkCtx n t len) (initialState n t len a w) u v = paddedWe n t a w u v := by
  unfold gWe
  rw [idx2D_eq (mkCtx_valid _ _ _ ht hn) hu hv]
  exact raw_weight n t a w hu hv
private theorem raw_adj {u v : ℕ} (hu : u < n + (n - 2*t)) (hv : v < n + (n - 2*t)) :
    (initAdj0 n (n+(n-2*t)) a).getD (u*(n+(n-2*t))+v) 0 = 1 ↔
      (∃ (i : u < n) (j : v < n),
        (u < v ∧ a (⟨u,i⟩, ⟨v,j⟩) = true) ∨ (v < u ∧ a (⟨v,j⟩,⟨u,i⟩) = true)) := by
  unfold initAdj0 matPart
  rw [getD_flatMap_range _ _ _ _ hu hv]
  split_ifs <;> simp_all
  omega
theorem initial_adjacency {u v : ℕ} (ht : 1 ≤ t) (hn : 2*t ≤ n)
    (hu : u < (mkCtx n t len).N) (hv : v < (mkCtx n t len).N) :
    gAdj (mkCtx n t len) (initialState n t len a w) u v = 1 ↔ paddedAdj n t a u v := by
  let c := mkCtx n t len
  have hc : CtxValid c := mkCtx_valid _ _ _ ht hn
  have hidx :=
    lt_of_lt_of_le (by nlinarith [show u + 1 ≤ c.N from hu, show v + 1 ≤ c.N from hv] : u*c.N+v < c.N*c.N) hc.N2_lt.le
  unfold gAdj
  rw [idx2D_eq hc hu hv]
  change ((List.range c.N).flatMap (fun i => (List.range c.N).map (fun j =>
    if (decide (i < n) && decide (n ≤ j)) || (decide (n ≤ i) && decide (j < n)) then 1
    else (initAdj0 n c.N a).getD ((i*c.N+j) % 2^c.B) 0))).getD (u*c.N+v) 0 = 1 ↔ _
  rw [getD_flatMap_range _ _ _ _ hu hv, mod_eq_of_lt hidx]
  unfold paddedAdj
  have hu' : u < n + (n-2*t) := hu
  have hv' : v < n + (n-2*t) := hv
  split_ifs with cross
  · simp_all
  · rw [show c.N = n + (n-2*t) by rfl, raw_adj n t a hu' hv']
    simp only [Bool.or_eq_true, and_eq_true, decide_eq_true_eq] at cross
    simp [hu', hv', or_iff_left cross]
end
end Algo
namespace Math
variable (y dy z dz : ℕ → ℤ) (blocks : Finset ℕ) (verts : ℕ → Finset ℕ) (weight : ℕ → ℕ → ℕ)
private theorem slack_add (u v : ℕ) :
    dualSlack (fun i => y i + dy i) blocks verts (fun i => z i + dz i) weight u v =
      dualSlack y blocks verts z weight u v + dy u + dy v +
      ∑ b ∈ blocks, if u ∈ verts b ∧ v ∈ verts b then dz b else 0 := by
  unfold dualSlack
  have add (b : ℕ) : (if u ∈ verts b ∧ v ∈ verts b then z b + dz b else 0) =
      (if u ∈ verts b ∧ v ∈ verts b then z b else 0) +
      (if u ∈ verts b ∧ v ∈ verts b then dz b else 0) := by split_ifs <;> simp
  simp [add, sum_add_distrib]
  ring
theorem internal_slack_unchanged {u v top : ℕ}
    (active : top ∈ blocks) (inside : u ∈ verts top ∧ v ∈ verts top)
    (cancel : dz top = -(dy u + dy v))
    (unchanged : ∀ b ∈ blocks, b ≠ top → u ∈ verts b → v ∈ verts b → dz b = 0) :
    dualSlack (fun i => y i + dy i) blocks verts (fun i => z i + dz i) weight u v =
      dualSlack y blocks verts z weight u v := by
  rw [slack_add, Finset.sum_eq_single top]
  · simp [inside, cancel]
  · intro b hb hn
    split_ifs with h
    · exact unchanged b hb hn h.1 h.2
    · rfl
  · exact fun hn => (hn active).elim
theorem crossing_slack_update {u v : ℕ}
    (apart : ∀ b ∈ blocks, u ∈ verts b → v ∉ verts b) :
    dualSlack (fun i => y i + dy i) blocks verts (fun i => z i + dz i) weight u v =
      dualSlack y blocks verts z weight u v + dy u + dy v := by
  rw [slack_add, Finset.sum_eq_zero, add_zero]
  intro b hb
  simp_all
end Math
namespace Algo
section
open DSL Codec DualBudget
variable {c : Ctx} {s : State}
private theorem read_range (n : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [getD, hi]
theorem dual_vertex_word {v : ℕ} (hd : hasDelta c s = true) (hv : v < c.N) :
    gY (dualUpdateOp c s) v =
      if gLabel s (topOf c s v) = 1 then gY s v - deltaVal c s
      else if gLabel s (topOf c s v) = 2 then (gY s v + deltaVal c s) % 2 ^ c.B
      else gY s v := by
  simp only [dualUpdateOp, hd, ↓reduceIte]
  change ((List.range c.N).map _).getD v 0 = _
  rw [read_range _ _ hv]
  simp only [decide_eq_true_eq]
  rfl
theorem dual_vertex_exact {v A : ℕ} {y : ℤ}
    (valid : CtxValid c) (hd : hasDelta c s = true) (hv : v < c.N)
    (encoded : gY s v = encodeY c.offset y) (room : 8*A ≤ c.offset)
    (bound : -(A : ℤ) ≤ y ∧ y ≤ A) (step : deltaVal c s ≤ 2*A) :
    gY (dualUpdateOp c s) v = encodeY c.offset
      (if gLabel s (topOf c s v) = 1 then y - deltaVal c s
       else if gLabel s (topOf c s v) = 2 then y + deltaVal c s else y) := by
  have pos : 0 < c.offset := pow_pos (by decide) _
  have hb := valid.hB
  rw [dual_vertex_word hd hv, encoded, modulus_eq c (by omega)]
  obtain ⟨subtr, addn⟩ := vertex_update_exact pos room bound step
  split_ifs <;> first | assumption | rfl
theorem dual_blossom_word {i : ℕ} (hd : hasDelta c s = true)
    (valid : CtxValid c) (hi : i < c.N) :
    let b := c.N + i
    let d := (deltaVal c s + deltaVal c s) % 2^c.B
    gBz (dualUpdateOp c s) i =
      if isTop c s b && decide (gLabel s b = 1) then (gBz s i + d) % 2^c.B
      else if isTop c s b && decide (gLabel s b = 2) then gBz s i - d
      else gBz s i := by
  simp only [dualUpdateOp, hd, ↓reduceIte]
  change ((List.range c.N).map _).getD i 0 = _
  rw [read_range _ _ hi]
  have hlt := valid.twoN_lt
  have id : (c.N+i) % 2^c.B = c.N+i := mod_eq_of_lt (by omega)
  simp only [BoundTag.val,id]
  rfl
end
section
open DSL Codec
variable {c : Ctx} {s : State}
def phaseStopped (s : State) : Prop := s.reg rDone ≠ 0 ∨ s.reg rPhaseDone ≠ 0
def structuralMove (c : Ctx) (s : State) : Prop := tightU c s < c.N ∨ expSlot c s < c.N
instance (c : Ctx) (s : State) : Decidable (structuralMove c s) :=
  inferInstanceAs (Decidable (_ ∨ _))
def outsideEven (c : Ctx) (s : State) : Finset ℕ :=
  (Finset.range c.N).filter (fun u => gLabel s (topOf c s u) ≠ 1)
lemma outside_iff {c : Ctx} (s : State) (v : ℕ) :
    v ∈ outsideEven c s ↔ v < c.N ∧ gLabel s (topOf c s v) ≠ 1 := by simp [outsideEven]
def pendingBlossoms (c : Ctx) (s : State) : Finset ℕ :=
  (Finset.range c.N).filter fun i => gAct s i = 1 ∧
    ∃ u ∈ outsideEven c s, gBverts c s i u = 1
def phaseRank (c : Ctx) (s : State) : ℕ :=
  2 * ((outsideEven c s).card + (pendingBlossoms c s).card) + (if structuralMove c s then 0 else 1)
theorem phaseRank_bound (c : Ctx) (s : State) : phaseRank c s ≤ 4 * c.N + 1 := by
  have outside : (outsideEven c s).card ≤ c.N := by
    simpa [outsideEven, card_range] using card_le_card (filter_subset _ (Finset.range c.N) :
       outsideEven c s ⊆ Finset.range c.N)
  have pending : (pendingBlossoms c s).card ≤ c.N := by
    simpa [pendingBlossoms, card_range] using card_le_card (filter_subset _ (Finset.range c.N) :
       pendingBlossoms c s ⊆ Finset.range c.N)
  unfold phaseRank
  split_ifs <;> omega
theorem phase_stopped_fixed (c : Ctx) (s : State) (h : phaseStopped s) :
    phaseStepOp c s = s := by
  cases h with
  | inl h => simp [phaseStepOp, h]
  | inr h => simp [phaseStepOp, h]
def growEntry (c : Ctx) (s : State) := topOf c s (s.reg rSaveV)
def growMate (c : Ctx) (s : State) := gMatch s (getBase c s (growEntry c s))
theorem grow_top (c : Ctx) (s : State) (v : ℕ) :
    topOf c (growOp c s) v = topOf c s v := rfl
theorem grow_label (wf : WellFormed c s) {b : ℕ} (hb : b < 2*c.N) :
    gLabel (growOp c s) b =
      if b = topOf c s (growMate c s) then 1
      else if b = growEntry c s then 2 else gLabel s b := by
  have len : (s.arr aLabel).length = 2*c.N := (wf.2.2 aLabel).1
  change (((s.arr aLabel).set (growEntry c s) 2).set (topOf c s (growMate c s)) 1).getD b 0 = _
  rw [getD_set_eq _ _ _ _ (by simpa [length_set, len] using hb),
      getD_set_eq _ _ _ _ (len ▸ hb)]
  rfl
lemma rank_of_counts {c : Ctx} {s t : State}
    (h : (outsideEven c t).card + (pendingBlossoms c t).card <
      (outsideEven c s).card + (pendingBlossoms c s).card) : phaseRank c t < phaseRank c s := by
  unfold phaseRank; split_ifs <;> omega
theorem grow_rank_decreases (wf : WellFormed c s)
    (tops : ∀ v < c.N, topOf c s v < 2*c.N)
    (entryFree : gLabel s (growEntry c s) = 0) (mateBound : growMate c s < c.N)
    (mateFresh : gLabel s (topOf c s (growMate c s)) ≠ 1) :
    phaseRank c (growOp c s) < phaseRank c s := by
  let s' := growOp c s
  have sub : outsideEven c s' ⊆ outsideEven c s := by
    intro v hv
    obtain ⟨vn, vl⟩ := (outside_iff s' v).1 hv
    refine (outside_iff s v).2 ⟨vn, ?_⟩
    intro prev
    rw [grow_top, grow_label wf (tops v vn)] at vl
    by_cases entry : topOf c s v = growEntry c s <;> (simp_all)
  have strictly := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩)
    intro eq
    have old := (outside_iff s _).2 ⟨mateBound, mateFresh⟩
    rw [← eq] at old
    have vl := ((outside_iff s' _).1 old).2
    change gLabel (growOp c s) (topOf c (growOp c s) (growMate c s)) ≠ 1 at vl
    simp [grow_top, grow_label wf (tops _ mateBound)] at vl
  have pend : pendingBlossoms c s' ⊆ pendingBlossoms c s := by
    intro i hi
    obtain ⟨ib, active, u, hu, hv⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ib, active, u, sub hu, hv⟩
  exact rank_of_counts (s := s) (t := s') (add_lt_add_of_lt_of_le strictly (card_le_card pend))
def fromBase (j L p : ℕ) : ℕ := if j ≤ p then p-j else L-j+p
theorem rotation_inverse {c : Ctx} (valid : CtxValid c) {j L : ℕ} (jL : j < L) (size : L ≤ c.N) :
    (∀ p < L, fromBase j L p < L ∧ rotIdx c (fromBase j L p) j L = p) ∧
    (∀ i < L, rotIdx c i j L < L ∧ fromBase j L (rotIdx c i j L) = i) := by
  have room := valid.twoN_lt
  constructor
  · intro p hp
    have small : fromBase j L p < L := by unfold fromBase; split <;> omega
    refine ⟨small, ?_⟩
    simp [rotIdx, mod_eq_of_lt (show fromBase j L p + j < 2^c.B by omega)]
    unfold fromBase
    split_ifs <;> omega
  · intro i hi
    simp [rotIdx, mod_eq_of_lt (show i + j < 2^c.B by omega), fromBase]
    split_ifs <;> constructor <;> omega
def contractedId (c : Ctx) (s : State) := c.N + freeSlot c s
def onContractedCycle (c : Ctx) (s : State) (b : ℕ) : Prop :=
  ∃ j < shL c s, shKid c s j = b
theorem shrink_act (wf : WellFormed c s)
    {i : ℕ} (hi : i < c.N) :
    gAct (shrinkOp c s) i = if i = freeSlot c s then 1 else gAct s i := by
  change ((s.arr aAct).set (freeSlot c s) 1).getD i 0 = _
  have len : (s.arr aAct).length = c.N := (wf.2.2 _).1
  exact getD_set_eq _ _ _ _ (len ▸ hi)
theorem shrink_label (wf : WellFormed c s) (room : freeSlot c s < c.N)
    {b : ℕ} (hb : b < 2*c.N) :
    gLabel (shrinkOp c s) b = if b = contractedId c s then 1 else gLabel s b := by
  change ((s.arr aLabel).set ((c.N+freeSlot c s) % 2^c.B) 1).getD b 0 = _
  have len : (s.arr aLabel).length = 2*c.N := (wf.2.2 _).1
  have cap := wf.1.twoN_lt
  rw [mod_eq_of_lt (show c.N+freeSlot c s < 2^c.B by omega)]
  exact getD_set_eq _ _ _ _ (len ▸ hb)
theorem shrink_child (hc : CtxValid c) (room : freeSlot c s < c.N)
    {j : ℕ} (hj : j < c.N) (inCycle : j < shL c s) :
    gBkids c (shrinkOp c s) (freeSlot c s) j = shKid c s j := by
  unfold gBkids
  rw [idx2D_eq hc room hj]
  change ((List.range c.N).flatMap (fun i => (List.range c.N).map (fun k =>
    if decide (i = freeSlot c s) && decide (k < shL c s) then shKid c s k
    else gBkids c s i k))).getD _ 0 = _
  rw [getD_flatMap_range _ _ _ _ room hj]
  simp [inCycle]
theorem shrink_len (wf : WellFormed c s) (room : freeSlot c s < c.N) :
    gBlen (shrinkOp c s) (freeSlot c s) = shL c s := by
  change ((s.arr aBlen).set (freeSlot c s) (shL c s)).getD (freeSlot c s) 0 = _
  have len : (s.arr aBlen).length = c.N := (wf.2.2 _).1
  rw [getD_set_eq _ _ _ _ (len ▸ room), ite_eq_left rfl]
theorem shrink_child_found (wf : WellFormed c s) (room : freeSlot c s < c.N)
    (lengthBound : shL c s ≤ c.N) (b : ℕ) :
    findKidPos c (shrinkOp c s) (freeSlot c s) b < c.N ↔ onContractedCycle c s b := by
  unfold findKidPos onContractedCycle
  rw [found_iff, shrink_len wf room]
  simp
  constructor
  · rintro ⟨i, hn, hi, h⟩
    exact ⟨i, hi, (shrink_child wf.1 room hn hi).symm.trans h⟩
  · rintro ⟨i, hi, h⟩
    have hn := lt_of_lt_of_le hi lengthBound
    exact ⟨i, hn, hi, (shrink_child wf.1 room hn hi).trans h⟩
theorem shrink_parent (wf : WellFormed c s) (room : freeSlot c s < c.N)
    {b : ℕ} (hb : b < 2*c.N) :
    gBpar (shrinkOp c s) b =
      if b = contractedId c s then 2*c.N
      else if findKidPos c (shrinkOp c s) (freeSlot c s) b < c.N then contractedId c s
      else gBpar s b := by
  change ((List.range (2*c.N)).map _).getD b 0 = _
  rw [read_range _ _ hb]
  have cap := wf.1.twoN_lt
  change (if decide (b = (c.N+freeSlot c s) % 2^c.B) then 2*c.N
    else if decide (findKidPos c (shrinkOp c s) (freeSlot c s) b < c.N)
    then (c.N+freeSlot c s) % 2^c.B else gBpar s b) = _
  simp [contractedId, mod_eq_of_lt (show c.N+freeSlot c s < 2^c.B by omega)]
  rfl
theorem shrink_verts (wf : WellFormed c s)
    {i v : ℕ} (hi : i < c.N) (hv : v < c.N) :
    gBverts c (shrinkOp c s) i v =
      if i = freeSlot c s then
        if findFirstAux c.N (fun j => decide (j < gBlen (shrinkOp c s) i) &&
          inVerts c s (gBkids c (shrinkOp c s) i j) v) < c.N then 1 else 0
      else gBverts c s i v := by
  let cell := fun k u => if decide (k = freeSlot c s) then
    if decide (findFirstAux c.N (fun j => decide (j < gBlen (shrinkOp c s) k) &&
        inVerts c s (gBkids c (shrinkOp c s) k j) u) < c.N) then 1 else 0 else gBverts c s k u
  let table := (List.range c.N).flatMap fun k => (List.range c.N).map (cell k)
  calc
    _ = table.getD (i*c.N+v) 0 := congrArg (fun k => table.getD k 0) (idx2D_eq wf.1 hi hv)
    _ = cell i v := getD_flatMap_range _ cell _ _ hi hv
    _ = _ := by dsimp only [cell]; simp
theorem shrink_member (wf : WellFormed c s) (room : freeSlot c s < c.N)
    (lengthBound : shL c s ≤ c.N) {v : ℕ} (hv : v < c.N) :
    gBverts c (shrinkOp c s) (freeSlot c s) v = 1 ↔
      ∃ b, onContractedCycle c s b ∧ inVerts c s b v = true := by
  rw [shrink_verts wf room hv, ite_eq_left rfl, shrink_len wf room]
  simp [ite_eq_left_iff, imp_false, found_iff,
    and_eq_true]
  constructor
  · rintro ⟨j, hj, hL, h⟩
    rw [shrink_child wf.1 room hj hL] at h
    exact ⟨_, ⟨j, hL, rfl⟩, h⟩
  · rintro ⟨b, ⟨j, hL, rfl⟩, h⟩
    have hn := lt_of_lt_of_le hL lengthBound
    exact ⟨j, hn, hL, by rwa [shrink_child wf.1 room hn hL]⟩
theorem shrink_top (wf : WellFormed c s) (room : freeSlot c s < c.N)
    (lengthBound : shL c s ≤ c.N)
    (oldFree : gBpar s (contractedId c s) = 2*c.N)
    (cycleRoots : ∀ b, onContractedCycle c s b → gBpar s b = 2*c.N)
    {v : ℕ} (hv : v < c.N) (depth : (topStep c s)^[c.N-1] v = topOf c s v)
    (root : gBpar s (topOf c s v) = 2*c.N) :
    topOf c (shrinkOp c s) v = if findKidPos c (shrinkOp c s) (freeSlot c s) (topOf c s v) < c.N
      then contractedId c s else topOf c s v := by
  let g := topStep c (shrinkOp c s)
  let f := topStep c s
  let R := contractedId c s
  have rb : R < 2*c.N := by dsimp [R, contractedId]; omega
  have gR : g R = R := by simp [g, topStep, shrink_parent wf room rb, R]
  have step (x : ℕ) (xb : x < 2*c.N) : g (g x) = g (f x) := by
    by_cases rid : x = R
    · subst x
      have fr : f R = R := by simp [f, R, topStep, oldFree]
      rw [fr, gR]
      exact gR
    by_cases cy : findKidPos c (shrinkOp c s) (freeSlot c s) x < c.N
    · grind only [topStep.eq_1 c s x, shrink_parent wf room xb, topStep.eq_1 c (shrinkOp c s) x, shrink_child_found wf room lengthBound x]
    · grind only [topStep.eq_1 c (shrinkOp c s) x, shrink_parent wf room xb, topStep.eq_1 c s x]
  have bounded (k : ℕ) : f^[k] v < 2*c.N := by
    induction k with
    | zero => change v < 2*c.N; omega
    | succ k ih =>
      rw [iterate_succ_apply']; dsimp only [f, topStep]; split
      · exact of_decide_eq_true ‹_›
      · exact ih
  have iter (k : ℕ) : g^[k+1] v = g (f^[k] v) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply' g, ih, iterate_succ_apply' f, step _ (bounded k)]
  have bound : topOf c s v < 2*c.N := bounded c.N
  change g^[c.N] v = _
  calc
    _ = g (f^[c.N-1] v) := by simpa [show c.N-1+1 = c.N by omega] using iter (c.N-1)
    _ = g (topOf c s v) := congrArg g depth
    _ = _ := by
      by_cases rid : topOf c s v = R
      · rw [rid, gR]; split <;> rfl
      · simp only [g, topStep, shrink_parent wf room bound, ite_eq_right (show topOf c s v ≠ contractedId c s from rid)]
        split_ifs <;> simp_all [R]
theorem shrink_rank_decreases (wf : WellFormed c s) (room : freeSlot c s < c.N)
    (lengthBound : shL c s ≤ c.N) (oldFree : gBpar s (contractedId c s) = 2*c.N)
    (cycleRoots : ∀ b, onContractedCycle c s b → gBpar s b = 2*c.N)
    (depth : ∀ v < c.N, (topStep c s)^[c.N-1] v = topOf c s v)
    (roots : ∀ v < c.N, topOf c s v < 2*c.N ∧ gBpar s (topOf c s v) = 2*c.N)
    (members : ∀ b, onContractedCycle c s b → ∀ v < c.N, inVerts c s b v = true → topOf c s v = b)
    (gain : ∃ v < c.N, onContractedCycle c s (topOf c s v) ∧ gLabel s (topOf c s v) ≠ 1) :
    phaseRank c (shrinkOp c s) < phaseRank c s := by
  let s' := shrinkOp c s
  have rb : contractedId c s < 2*c.N := by unfold contractedId; omega
  have missed {v} (h : v ∈ outsideEven c s') :
      ¬onContractedCycle c s (topOf c s v) ∧ v ∈ outsideEven c s := by
    obtain ⟨hv, neq⟩ := (outside_iff s' v).1 h
    have top := shrink_top wf room lengthBound oldFree cycleRoots hv (depth v hv) (roots v hv).2
    have miss : ¬findKidPos c s' (freeSlot c s) (topOf c s v) < c.N := by
      grind only [shrink_label wf room rb]
    refine ⟨fun hit => miss ((shrink_child_found wf room lengthBound _).2 hit), (outside_iff s v).2 ⟨hv, ?_⟩⟩
    rw [ite_eq_right miss] at top
    rw [top] at neq
    intro prev
    apply neq
    rw [shrink_label wf room (roots v hv).1, prev]
    split <;> rfl
  have sub : outsideEven c s' ⊆ outsideEven c s := fun _ h => (missed h).2
  have strict := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩)
    obtain ⟨v, hv, hit, label⟩ := gain
    intro eq
    have old := (outside_iff s v).2 ⟨hv, label⟩
    rw [← eq] at old
    exact (missed old).1 hit
  have pend : pendingBlossoms c s' ⊆ pendingBlossoms c s := by
    intro i hi
    obtain ⟨ib, active, v, vout, vin⟩ := mem_filter.mp hi
    have ib' := mem_range.mp ib
    have vb := ((outside_iff s' v).1 vout).1
    by_cases fresh : i = freeSlot c s
    · grind only [shrink_member wf room lengthBound vb]
    · rw [shrink_act wf ib', ite_eq_right fresh] at active
      rw [shrink_verts wf ib' vb, ite_eq_right fresh] at vin
      exact mem_filter.mpr ⟨ib, active, v, sub vout, vin⟩
  exact rank_of_counts (s := s) (t := s') (add_lt_add_of_lt_of_le strict (card_le_card pend))
def expandedId (c : Ctx) (s : State) := c.N + expSlot c s
theorem expand_act (wf : WellFormed c s) {i : ℕ} (hi : i < c.N) :
    gAct (expandOp c s) i = if i = expSlot c s then 0 else gAct s i := by
  have length : (s.arr aAct).length = c.N := (wf.2.2 _).1
  exact getD_set_eq _ _ _ _ (length ▸ hi)
theorem expand_parent (hc : CtxValid c)
    (found : expSlot c s < c.N) {b : ℕ} (hb : b < 2*c.N) :
    gBpar (expandOp c s) b = if gBpar s b = expandedId c s then 2*c.N else gBpar s b := by
  change ((List.range (2*c.N)).map _).getD b 0 = _
  rw [read_range _ _ hb]
  have cap := hc.twoN_lt
  change (if decide (gBpar s b = (c.N + expSlot c s) % 2^c.B) then 2*c.N else gBpar s b) = _
  simp [expandedId, mod_eq_of_lt (show c.N + expSlot c s < 2^c.B by omega)]
  rfl
theorem expand_label_other {b : ℕ} (hb : b < 2*c.N)
    (other : ¬findKidPos c s (expSlot c s) b < gBlen s (expSlot c s)) :
    gLabel (expandOp c s) b = gLabel s b := by
  change ((List.range (2*c.N)).map _).getD b 0 = _
  rw [read_range _ _ hb]
  apply ite_eq_right
  exact fun h => other (of_decide_eq_true h)
theorem expand_top_other (hc : CtxValid c) (found : expSlot c s < c.N)
    {v : ℕ} (hv : v < c.N) (notSelected : topOf c s v ≠ expandedId c s)
    (selectedRoot : gBpar s (expandedId c s) = 2*c.N) :
    topOf c (expandOp c s) v = topOf c s v := by
  let f := topStep c s
  let g := topStep c (expandOp c s)
  have bound (k : ℕ) : f^[k] v < 2*c.N := by
    induction k with
    | zero => change v < 2*c.N; omega
    | succ k ih =>
      rw [iterate_succ_apply']
      dsimp only [f, topStep]
      split <;> rename_i h
      · exact of_decide_eq_true h
      · exact ih
  have fixed : f (expandedId c s) = expandedId c s := by simp [f, topStep, selectedRoot]
  have step (k : ℕ) (hk : k < c.N) : g (f^[k] v) = f (f^[k] v) := by
    have avoid : gBpar s (f^[k] v) ≠ expandedId c s := by
      intro bad
      have nxt : f^[k+1] v = expandedId c s := by
        rw [iterate_succ_apply']
        have small : expandedId c s < 2*c.N := by unfold expandedId; omega
        simp [f, topStep, bad, small]
      apply notSelected
      change f^[c.N] v = _
      rw [show c.N = (c.N-(k+1))+(k+1) by omega, iterate_add_apply, nxt]
      exact iterate_fixed fixed _
    simp only [g, f, topStep, expand_parent hc found (bound k), ite_eq_right avoid]
  suffices ∀ k ≤ c.N, g^[k] v = f^[k] v from this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]
    exact step k (by omega)
private theorem iterate_read {α β : Type} (step : α → α) (read : α → β)
    (fixed : ∀ s, read (step s) = read s) (k : ℕ) (s : α) : read (step^[k] s) = read s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', fixed, ih]
def rewiredSlot (j : Fin 17) : Bool :=
  j == aMatch || j == aBbase || j == aBkids || j == aBedgeU || j == aBedgeV || j == aPend

def retainedArrays (s : State) (j : {i : Fin 17 // rewiredSlot i = false}) := s.arr j.val

def spliceRewiring (s t : State) : State :=
  {t with arr := fun j => if rewiredSlot j then t.arr j else s.arr j}

theorem splice_eq {s t : State} (same : retainedArrays t = retainedArrays s) : spliceRewiring s t = t := by
  have eq : (spliceRewiring s t).arr = t.arr := by
    funext j
    cases h : rewiredSlot j with
    | false => simpa [spliceRewiring,h] using
        (show s.arr j = t.arr j from (congrFun same ⟨j,h⟩).symm)
    | true => simp [spliceRewiring,h]
  exact congrArg (State.mk t.reg) eq

section
open DSL Codec Function Finset
theorem augmentation_frame (c : Ctx) (s : State) : spliceRewiring s (augmentOp c s)=augmentOp c s := by
  apply splice_eq
  funext ⟨j,h⟩; fin_cases j <;> first | rfl | contradiction
end
private theorem dual_frame (run : hasDelta c s = true) :
    (∀ k, topOf c (dualUpdateOp c s) k = topOf c s k) ∧
    (∀ k, gLabel (dualUpdateOp c s) k = gLabel s k) ∧
    (∀ k, isTop c (dualUpdateOp c s) k = isTop c s k) ∧
    (∀ u v, gAdj c (dualUpdateOp c s) u v = gAdj c s u v) ∧
    (∀ u v, gWe c (dualUpdateOp c s) u v = gWe c s u v) ∧
    (∀ k, gAct (dualUpdateOp c s) k = gAct s k) ∧
    (∀ k v, gBverts c (dualUpdateOp c s) k v = gBverts c s k v) := by
  simp [dualUpdateOp, run]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem dual_makes_move (valid : CtxValid c) (run : hasDelta c s = true)
    (sumFits : ∀ u < c.N, ∀ v < c.N, gY s u + gY s v < 2^c.B)
    (floor : ∀ u < c.N, gLabel s (topOf c s u) = 1 → deltaVal c s ≤ gY s u)
    (edgeParity : ∀ u < c.N, ∀ v < c.N, hasDeltaEdge c s u v = true →
      gLabel s (topOf c s v) = 1 → Even (slackShifted c s u v))
    (blossParity : ∀ i < c.N, isOddTopBloss c s i = true → Even (gBz s i))
    (zFits : ∀ i < c.N, gBz s i < 2^c.B) :
    structuralMove c (dualUpdateOp c s) := by
  let s' := dualUpdateOp c s
  obtain ⟨tops, labels, isT, adj, we, _, _⟩ := dual_frame run
  rcases delta_attained run with ⟨u, hu, v, hv, edge, val⟩ | ⟨i, hi, odd, val⟩
  · have props := edge
    simp [hasDeltaEdge, and_eq_true]
     at props
    obtain ⟨⟨⟨adjUV, uEven⟩, diff⟩, lbl⟩ := props
    have Yu : gY s' u = gY s u - deltaVal c s := by simp [s', dual_vertex_word run hu, uEven]
    have under := floor u hu uEven
    let bound := (c.twoOffset + gWe c s u v) % 2^c.B
    have old : slackShifted c s u v = gY s u + gY s v - bound := by
      unfold slackShifted; rw [mod_eq_of_lt (sumFits u hu v hv)]
    have monotone : gY s' u + gY s' v ≤ bound := by
      rcases lbl with free | even
      · have right : gY s' v = gY s v := by simp [s', dual_vertex_word run hv, free]
        simp [deltaEdgeVal, free] at val
        rw [Yu, right]; omega
      · have right : gY s' v = gY s v - deltaVal c s := by simp [s', dual_vertex_word run hv, even]
        obtain ⟨k, hk⟩ := edgeParity u hu v hv edge even
        simp [deltaEdgeVal, even] at val
        have vr := floor v hv even
        rw [Yu, right]; omega
    have tightSlack : slackShifted c s' u v = 0 := by
      unfold slackShifted
      rw [show gWe c s' u v = gWe c s u v from we u v]
      exact Nat.sub_eq_zero_of_le ((Nat.mod_le _ _).trans monotone)
    have tight : isTightEdge c s' u v = true := by
      rcases lbl with lab | lab <;>
        simp [searchEdge,isTightEdge, s', tops, labels, adj, adjUV, uEven, diff, lab, show slackShifted c (dualUpdateOp c s) u v = 0 from tightSlack]
    exact Or.inl ((found_iff _ _).2 ⟨u, hu, decide_eq_true ((found_iff _ _).2 ⟨v, hv, tight⟩)⟩)
  · have capped := valid.twoN_lt
    have shift : (c.N+i) % 2^c.B = c.N+i := mod_eq_of_lt (by omega)
    have props := odd
    simp [isOddTopBloss, shift, and_eq_true] at props
    obtain ⟨k, eq⟩ := blossParity i hi odd
    have twice : deltaVal c s + deltaVal c s = gBz s i := by omega
    have zero : gBz s' i = 0 := by
      rw [show gBz s' i = _ from dual_blossom_word run valid hi]
      simp [props.1, props.2, twice, mod_eq_of_lt (zFits i hi)]
    have expandable : isExpSlot c s' i = true := by
      simp [isExpSlot, shift, s', isT, labels, props.1, props.2, show gBz (dualUpdateOp c s) i = 0 from zero]
    exact Or.inr ((found_iff _ _).2 ⟨i, hi, expandable⟩)
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
section
variable (c : Ctx) (s : State)
def matchedVertices :=
  (Finset.range c.N).filter fun u => gMatch s u < c.N
def activeSlots :=
  (Finset.range c.N).filter fun i => gAct s i = 1
def blossomVertices (i : ℕ) :=
  (Finset.range c.N).filter fun u => gBverts c s i u = 1
def stateSlack :=
  dualSlack (fun v => (gY s v : ℤ) - c.offset) (activeSlots c s) (blossomVertices c s)
    (fun i => (gBz s i : ℤ)) (gWe c s)
end
structure PrimalState (c : Ctx) (s : State) : Prop where
  agrees : (matchedVertices c s).card = 2 * s.reg rMatched
  mate : ∀ u < c.N, gMatch s u < c.N → gMatch s u ≠ u ∧ gMatch s (gMatch s u) = u ∧ gAdj c s u (gMatch s u) = 1
  unmatched : ∀ u < c.N, ¬ gMatch s u < c.N → gMatch s u = c.N
  odd : ∀ i ∈ activeSlots c s, Odd (blossomVertices c s i).card
  full : ∀ i ∈ activeSlots c s, ((blossomVertices c s i).filter (fun u =>
    gMatch s u ∈ blossomVertices c s i)).card = (blossomVertices c s i).card - 1
  feasible : ∀ u < c.N, ∀ v < c.N, gAdj c s u v = 1 → 0 ≤ stateSlack c s u v
  tight : ∀ u < c.N, gMatch s u < c.N → stateSlack c s u (gMatch s u) = 0
variable (p : PrimalState c s)
include p
theorem primal_size_bound : 2 * s.reg rMatched ≤ c.N := by
  rw [← p.agrees]
  simpa [matchedVertices, card_range] using
    card_le_card (filter_subset (fun u => gMatch s u < c.N) (Finset.range c.N))
theorem primal_exposed (openSize : 2*s.reg rMatched < c.N) :
    ∃ u < c.N, gMatch s u = c.N := by
  have lt : (matchedVertices c s).card < (Finset.range c.N).card := by rwa [p.agrees, card_range]
  obtain ⟨u, hu, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have ub := mem_range.mp hu
  exact ⟨u, ub, p.unmatched u ub (fun q => hx (mem_filter.mpr ⟨hu, q⟩))⟩
theorem primal_success (complete : 2*s.reg rMatched = c.N) :
    PM c.N (fun u v => gAdj c s u v = 1) (gMatch s) ∧
    ∀ m, PM c.N (fun u v => gAdj c s u v = 1) m →
      (∑ u ∈ Finset.range c.N, gWe c s u (m u)) ≤ ∑ u ∈ Finset.range c.N, gWe c s u (gMatch s u) := by
  have sub : matchedVertices c s ⊆ Finset.range c.N := filter_subset _ _
  have allM := Finset.eq_of_subset_of_card_le sub
    (by rw [p.agrees, complete, card_range])
  have bounded (u) (hu : u < c.N) : gMatch s u < c.N := by
    have mem := allM ▸ mem_range.mpr hu
    exact (mem_filter.mp mem).2
  have pm : PM c.N (fun u v => gAdj c s u v = 1) (gMatch s) :=
    fun u hu => ⟨bounded u hu, p.mate u hu (bounded u hu)⟩
  refine ⟨pm, weak_duality_optimal _ _ _ _ _ _ _ ?_ p.feasible _ pm (fun u hu => p.tight u hu (bounded u hu)) p.full⟩
  intro i hi
  exact ⟨filter_subset _ _, p.odd i hi, Int.natCast_nonneg _⟩
end
section
open DSL Codec Math DualBudget
theorem init_weight_ge {n : ℕ} {a : EdgeTest n} {w : Weights n}
    {e : EdgeIndex n} (h : e ∈ pairs n) : w e ≤ edgeTapeBound n a w :=
  (tape_price_bounds n 0 a w).2 e h
theorem padded_bound (n t : ℕ) (a : EdgeTest n) (w : Weights n)
    (u v : ℕ) : paddedWe n t a w u v ≤ 2 * edgeTapeBound n a w := by
  unfold paddedWe
  split_ifs <;> try exact Nat.zero_le _
  all_goals
    apply Nat.mul_le_mul_left
    apply init_weight_ge
    exact (mem_pairs_iff _ _).2 ‹_›
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
theorem primal_grow (p : PrimalState c s) : PrimalState c (growOp c s) :=
  { p with }
variable (wf : WellFormed c s)
include wf
theorem expand_slots :
    activeSlots c (expandOp c s) = (activeSlots c s).erase (expSlot c s) := by
  ext i
  simp [activeSlots, mem_erase]
  by_cases ib : i < c.N
  · rw [expand_act wf ib]; by_cases eq : i = expSlot c s <;> simp [eq, ib]
  · simp [ib]
theorem expand_slack_unchanged (found : expSlot c s < c.N)
    (u v : ℕ) : stateSlack c (expandOp c s) u v = stateSlack c s u v := by
  let s' := expandOp c s
  let slot := expSlot c s
  have exp : isExpSlot c s slot = true := (firstHit found)
  have zero := by
    simp [isExpSlot, and_eq_true] at exp
    exact exp.2
  let term := fun b => if u ∈ blossomVertices c s b ∧ v ∈ blossomVertices c s b then (gBz s b : ℤ) else 0
  have atSlot : term slot = 0 := by simp [term, zero]
  have sum : ∑ b ∈ (activeSlots c s).erase slot, term b = ∑ b ∈ activeSlots c s, term b := by
    by_cases h : slot ∈ activeSlots c s <;> (simp_all)
  change (gY s u : ℤ) - c.offset + ((gY s v : ℤ) - c.offset) +
    (∑ b ∈ activeSlots c s', term b) - (gWe c s u v : ℤ) = _
  rw [show activeSlots c s' = _ from expand_slots wf, sum]
  rfl
theorem primal_expand (found : expSlot c s < c.N)
    (p : PrimalState c s) : PrimalState c (expandOp c s) := by
  let s' := expandOp c s
  have keep : activeSlots c s' ⊆ activeSlots c s := by
    rw [show activeSlots c s' = _ from expand_slots wf]
    exact Finset.erase_subset _ _
  have slack := expand_slack_unchanged wf found
  exact ⟨p.agrees, p.mate, p.unmatched, fun i hi => p.odd i (keep hi),
    fun i hi => p.full i (keep hi), fun u hu v hv he => (slack u v).symm ▸ p.feasible u hu v hv he,
    fun u hu hm => (slack u _).symm ▸ p.tight u hu hm⟩
theorem shrink_slots (found : freeSlot c s < c.N) :
    activeSlots c (shrinkOp c s) = insert (freeSlot c s) (activeSlots c s) := by
  ext i
  simp [activeSlots]
  by_cases ib : i < c.N
  · rw [shrink_act wf ib]; by_cases eq : i = freeSlot c s <;> simp [eq, ib, found]
  omega
theorem shrink_z {i : ℕ} (hi : i < c.N) :
    gBz (shrinkOp c s) i = if i = freeSlot c s then 0 else gBz s i := by
  have len : (s.arr aBz).length = c.N := (wf.2.2 _).1
  exact getD_set_eq _ _ _ _ (len ▸ hi)
theorem shrink_old_vertices (found : freeSlot c s < c.N)
    {i : ℕ} (hi : i ∈ activeSlots c s) : blossomVertices c (shrinkOp c s) i = blossomVertices c s i := by
  let slot := freeSlot c s
  have hfree : slot ∉ activeSlots c s := fun h => by
    have yes := (mem_filter.mp h).2
    rw [(freeSlot_empty found)] at yes; exact Nat.zero_ne_one yes
  have ne : i ≠ slot := fun eq => hfree (eq ▸ hi)
  ext v
  simp only [blossomVertices, mem_filter, mem_range]
  by_cases vb : v < c.N
  · rw [show gBverts c (shrinkOp c s) i v = _ from shrink_verts wf (range_filter_bound hi) vb, if_neg ne]
  · simp [vb]
theorem shrink_slack_unchanged (found : freeSlot c s < c.N)
    (u v : ℕ) : stateSlack c (shrinkOp c s) u v = stateSlack c s u v := by
  let s' := shrinkOp c s
  let slot := freeSlot c s
  have hfree : slot ∉ activeSlots c s := fun h => by
    have yes := (mem_filter.mp h).2
    rw [(freeSlot_empty found)] at yes; exact Nat.zero_ne_one yes
  let term := fun (st : State) i => if u ∈ blossomVertices c st i ∧ v ∈ blossomVertices c st i then (gBz st i : ℤ) else 0
  have fresh : term s' slot = 0 := by
    have zero : gBz s' slot = 0 := by simp [s', slot, shrink_z wf found]
    simp [term, zero]
  have eq (i) (hi : i ∈ activeSlots c s) : term s' i = term s i := by
    grind only [shrink_old_vertices wf found hi, shrink_z wf (range_filter_bound hi)]
  have sum : ∑ i ∈ activeSlots c s', term s' i = ∑ i ∈ activeSlots c s, term s i := by
    rw [shrink_slots wf found, Finset.sum_insert hfree, fresh, zero_add]
    exact sum_congr rfl eq
  change (gY s u : ℤ) - c.offset + ((gY s v : ℤ)-c.offset) + (∑ i ∈ activeSlots c s', term s' i) - (gWe c s u v : ℤ) = _
  rw [sum]; rfl
end
section
open DSL Codec
variable {c : Ctx} {s : State}
def nextCycleChild (L p : ℕ) : ℕ := if p + 1 < L then p + 1 else 0
end
section
open DSL Codec Math
private def graphData (s : State) := (s.arr aAdj, s.arr aWe)
theorem augment_accounting (c : Ctx) (s : State) :
    let out := augmentOp c s
    (out.arr aAdj, out.arr aWe) = (s.arr aAdj, s.arr aWe) ∧ out.reg rDone = s.reg rDone ∧
      out.reg rMatched = (s.reg rMatched+1)%2^c.B ∧ out.reg rPhaseDone = 1 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  rw [← augmentation_frame c s]
  rfl
private def flags (s : State) := (s.reg rDone, s.reg rPhaseDone, s.reg rMatched)
def phaseSearchStart (c : Ctx) (s : State) : State :=
  let labelled := {s with arr := update s.arr aLabel ((List.range (2*c.N)).map
    (fun b => if isTop c s b && decide (gMatch s (getBase c s b) = c.N) then 1 else 0))}
  {labelled with reg := update labelled.reg rPhaseDone 0}
section
variable (c : Ctx) (s : State)
include c s
private theorem tight_graph : graphData (tightEdgeOp c s) = graphData s := by
  unfold tightEdgeOp
  dsimp only
  split
  · rfl
  split
  · exact (augment_accounting _ _).1
  · rfl
private theorem phaseStep_graph : graphData (phaseStepOp c s) = graphData s := by
  unfold phaseStepOp
  split
  · split
    · exact tight_graph c s
    split
    · rfl
    unfold dualUpdateOp
    split <;> rfl
  · rfl
theorem blossomMain_graph :
    let out := blossomMainOp c s
    out.arr aAdj = s.arr aAdj ∧ out.arr aWe = s.arr aWe := by
  have phase (x) : graphData (phaseOp c x) = graphData x := by
    unfold phaseOp
    split
    · split
      · rfl
      · exact iterate_read _ _ (phaseStep_graph c) _ _
    · rfl
  have h := iterate_read _ _ phase c.N s
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
end
theorem blossom_correct_of_certificates
    (certificate : ∀ (n t : ℕ) (a : EdgeTest n) (w : Weights n),
      1 ≤ t → 2*t ≤ n →
      let len := (graphTape t a w).length
      let c := mkCtx n t len
      let st := blossomMainOp c (initialState n t len a w)
      (st.reg rDone = 2 → ¬ ∃ m, PM c.N (fun u v => gAdj c st u v = 1) m) ∧
      (st.reg rDone ≠ 2 → PrimalState c st ∧ 2*st.reg rMatched = c.N)) :
    Certificates.CorrectOnPadded blossomMainOp := by
  intro n t a w ht hn inp c st
  let old := initialState n t inp.length a w
  obtain ⟨fa,fw⟩ := blossomMain_graph c old
  obtain ⟨bad,good⟩ := certificate n t a w ht hn
  have edge {u v} (hu : u < c.N) (hv : v < c.N) : gAdj c st u v = 1 ↔ paddedAdj n t a u v := by
    change (st.arr aAdj).getD _ _ = 1 ↔ _
    rw [show st.arr aAdj = old.arr aAdj from fa]
    exact initial_adjacency n t inp.length a w ht hn hu hv
  have equiv (m) : PM c.N (fun u v => gAdj c st u v = 1) m ↔ PM c.N (paddedAdj n t a) m := by
    constructor <;> intro pm u hu <;> obtain ⟨hv, ne, inv, e⟩ := pm u hu
    · simp_all
    · simp_all
  have weight (m) (pm : PM c.N (paddedAdj n t a) m) :
      ∑ u ∈ Finset.range c.N, gWe c st u (m u) = ∑ u ∈ Finset.range c.N, paddedWe n t a w u (m u) := by
    apply sum_congr rfl
    intro u hu
    have ub := mem_range.mp hu
    unfold gWe
    rw [show st.arr aWe = old.arr aWe from fw]
    exact initial_weight n t inp.length a w ht hn ub (pm u ub).1
  constructor
  · rintro fail ⟨m, pm⟩
    exact bad fail ⟨m, (equiv m).mpr pm⟩
  · intro ok
    obtain ⟨p,done⟩ := good ok
    obtain ⟨pm,optimal⟩ := primal_success p done
    have answer := (equiv _).mp pm
    refine ⟨answer, ?_⟩
    intro m other
    calc
      _ = ∑ u ∈ Finset.range c.N, gWe c st u (m u) := (weight m other).symm
      _ ≤ ∑ u ∈ Finset.range c.N, gWe c st u (gMatch st u) := optimal m ((equiv _).mpr other)
      _ = _ := weight _ answer
end
section
open DSL Codec
variable {c : Ctx} {s : State}
structure BlossomForest (c : Ctx) (s : State) : Prop where
  flag : ∀ i < c.N, gAct s i = 0 ∨ gAct s i = 1
  length : ∀ i ∈ activeSlots c s, 3 ≤ gBlen s i ∧ gBlen s i ≤ c.N
  childBound : ∀ i ∈ activeSlots c s, ∀ j < gBlen s i, gBkids c s i j < 2*c.N
  childParent : ∀ i ∈ activeSlots c s, ∀ j < gBlen s i, gBpar s (gBkids c s i j) = c.N+i
  distinct : ∀ i ∈ activeSlots c s, ∀ j < gBlen s i, ∀ k < gBlen s i,
    gBkids c s i j = gBkids c s i k → j = k
theorem forest_free_slot (pos : 0 < c.N) (forest : BlossomForest c s) :
    freeSlot c s < c.N := by
  let A := activeSlots c s
  let children := fun b => (Finset.range 3).image (gBkids c s b)
  have bound {b j} (hb : b ∈ A) (hj : j ∈ Finset.range 3) : j < gBlen s b :=
    lt_of_lt_of_le (mem_range.mp hj) (forest.length b hb).1
  have count (b) (hb : b ∈ A) : (children b).card = 3 := by
    rw [show (children b).card = (Finset.range 3).card from Finset.card_image_of_injOn
      (fun j hj k hk eq => forest.distinct b hb j (bound hb hj) k (bound hb hk) eq), card_range]
  have disjoint : ∀ b ∈ A, ∀ d ∈ A, b ≠ d → Disjoint (children b) (children d) := by
    intro b hb d hd ne
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h1
    obtain ⟨k,hk,eq⟩ := mem_image.mp h2
    have h := forest.childParent d hd k (bound hd hk)
    rw [eq, forest.childParent b hb j (bound hb hj)] at h
    omega
  have subset : A.biUnion children ⊆ Finset.range (2*c.N) := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (forest.childBound b hb j (bound hb hj))
  have card := card_le_card subset
  rw [card_biUnion (fun b hb d hd h => disjoint b hb d hd h),
    sum_congr rfl count, card_range] at card
  simp [sum_const, smul_eq_mul] at card
  by_contra no
  have eq : freeSlot c s = c.N := Nat.le_antisymm (findFirstAux_le _ _) (by omega)
  have all : A = Finset.range c.N := by
    ext i
    simp [A, activeSlots, and_iff_left_iff_imp]
    intro hi
    rcases forest.flag i hi with zero | one
    · have miss := (findFirstAux_spec _ _).2 eq i hi
      simp [zero] at miss
    · exact one
  rw [all, card_range] at card
  omega
theorem forest_grow (h : BlossomForest c s) :
    BlossomForest c (growOp c s) :=
  { h with }
theorem forest_expand (wf : WellFormed c s)
    (found : expSlot c s < c.N) (h : BlossomForest c s) : BlossomForest c (expandOp c s) := by
  have active {i} (hi : i ∈ activeSlots c (expandOp c s)) : i ≠ expSlot c s ∧ i ∈ activeSlots c s := by
    rwa [expand_slots wf, mem_erase] at hi
  constructor
  · intro i hi
    rw [expand_act wf hi]; split
    · exact Or.inl rfl
    · exact h.flag i hi
  · exact fun i hi => h.length i (active hi).2
  · exact fun i hi => h.childBound i (active hi).2
  · intro i hi j hj
    obtain ⟨ne,prev⟩ := active hi
    change gBpar (expandOp c s) (gBkids c s i j) = _
    rw [expand_parent wf.1 found (h.childBound i prev j hj), (h.childParent i prev j hj)]
    simp [expandedId, ne]
  · exact fun i hi => h.distinct i (active hi).2
variable (wf : WellFormed c s) (h : BlossomForest c s)
include wf h
theorem shrink_old_tables
    {i : ℕ} (hi : i ∈ activeSlots c s) :
    gBlen (shrinkOp c s) i = gBlen s i ∧
    ∀ j < gBlen s i, gBkids c (shrinkOp c s) i j = gBkids c s i j := by
  let slot := freeSlot c s
  let next := shrinkOp c s
  have ib {i} (hi : i ∈ activeSlots c s) : i < c.N := range_filter_bound hi
  have diff {i} (hi : i ∈ activeSlots c s) : i ≠ slot := by
    grind only [(mem_filter.mp hi).right, freeSlot_empty (forest_free_slot wf.left.hN h)]
  have oldL {i} (hi : i ∈ activeSlots c s) : gBlen next i = gBlen s i := by
    change ((s.arr aBlen).set slot _).getD i 0 = _
    have len : (s.arr aBlen).length = c.N := (wf.2.2 _).1
    rw [getD_set_eq _ _ _ _ (len ▸ ib hi), if_neg (diff hi)]
    rfl
  have oldK {i j} (hi : i ∈ activeSlots c s) (hj : j < gBlen s i) :
      gBkids c next i j = gBkids c s i j := by
    have jb := lt_of_lt_of_le hj (h.length i hi).2
    unfold gBkids
    rw [idx2D_eq wf.1 (ib hi) jb]
    change ((List.range c.N).flatMap (fun b => (List.range c.N).map (fun p =>
      if decide (b = slot) && decide (p < shL c s) then shKid c s p else gBkids c s b p))).getD _ 0 = _
    rw [getD_flatMap_range _ _ _ _ (ib hi) jb]
    simp [diff hi, gBkids, idx2D_eq wf.1 (ib hi) jb]
  exact ⟨oldL hi, fun _ hj => oldK hi hj⟩
theorem forest_shrink
    (lengthOK : 3 ≤ shL c s ∧ shL c s ≤ c.N)
    (roots : ∀ j < shL c s, shKid c s j < 2*c.N ∧ gBpar s (shKid c s j) = 2*c.N)
    (fresh : ∀ j < shL c s, shKid c s j ≠ contractedId c s)
    (unique : ∀ j < shL c s, ∀ k < shL c s, shKid c s j = shKid c s k → j = k)
    (unparented : gBpar s (contractedId c s) = 2*c.N) :
    BlossomForest c (shrinkOp c s) := by
  let slot := freeSlot c s
  let next := shrinkOp c s
  have room := forest_free_slot wf.1.hN h
  have active {i} (hi : i ∈ activeSlots c next) : i = slot ∨ i ∈ activeSlots c s := by
    rwa [shrink_slots wf room, mem_insert] at hi
  have ib {i} (hi : i ∈ activeSlots c s) : i < c.N := range_filter_bound hi
  have oldL {i} (hi : i ∈ activeSlots c s) := (shrink_old_tables wf h hi).1
  have oldK {i j} (hi : i ∈ activeSlots c s) (hj : j < gBlen s i) :=
    (shrink_old_tables wf h hi).2 j hj
  have newL := shrink_len wf room
  have newK {j} (hj : j < shL c s) : gBkids c next slot j = shKid c s j :=
    shrink_child wf.1 room (lt_of_lt_of_le hj lengthOK.2) hj
  constructor
  · intro i hi
    rw [shrink_act wf hi]; split
    · exact Or.inr rfl
    · exact h.flag i hi
  · intro i hi
    rcases active hi with rfl | prev
    · exact newL ▸ lengthOK
    · exact oldL prev ▸ h.length i prev
  · intro i hi j hj
    rcases active hi with rfl | prev
    · rw [newL] at hj; rw [newK hj]; exact (roots j hj).1
    · rw [oldL prev] at hj; rw [oldK prev hj]; exact h.childBound i prev j hj
  · intro i hi j hj
    rcases active hi with rfl | prev
    · rw [newL] at hj
      rw [newK hj, shrink_parent wf room (roots j hj).1, if_neg (fresh j hj)]
      have hit := (shrink_child_found wf room lengthOK.2 _).mpr ⟨j,hj,rfl⟩
      rw [if_pos hit]; rfl
    · rw [oldL prev] at hj; rw [oldK prev hj]
      let child := gBkids c s i j
      have par : gBpar s child = c.N+i := h.childParent i prev j hj
      have small := ib prev
      have notRoot : gBpar s child ≠ 2*c.N := by omega
      have notSlot : child ≠ contractedId c s := fun e => notRoot (e ▸ unparented)
      have miss : ¬findKidPos c next slot child < c.N := by
        intro hit
        obtain ⟨p,hp,eq⟩ := (shrink_child_found wf room lengthOK.2 _).mp hit
        apply notRoot
        simpa [← eq] using (roots p hp).2
      rw [shrink_parent wf room (h.childBound i prev j hj), if_neg notSlot, if_neg miss]
      exact par
  · intro i hi j hj k hk eq
    rcases active hi with rfl | prev
    · rw [newL] at hj hk
      rw [newK hj, newK hk] at eq
      exact unique j hj k hk eq
    · rw [oldL prev] at hj hk
      rw [oldK prev hj, oldK prev hk] at eq
      exact h.distinct i prev j hj k hk eq
end
section
def MatchesExcept (vertices : Finset ℕ) (base : ℕ) (mate : ℕ → ℕ) : Prop :=
  base ∈ vertices ∧ ∀ x ∈ vertices, x ≠ base →
    mate x ∈ vertices ∧ mate x ≠ base ∧ mate x ≠ x ∧ mate (mate x) = x
theorem singleton_matches_except (x : ℕ) (mate : ℕ → ℕ) : MatchesExcept {x} x mate :=
  ⟨Finset.mem_singleton_self _, fun _ mem ne => (ne (mem_singleton.mp mem)).elim⟩
end
section
open DSL Codec
variable {c : Ctx} {s : State}
def liveNode (c : Ctx) (s : State) (v : ℕ) : Prop :=
  v < c.N ∨ ∃ b ∈ activeSlots c s, v = c.N+b
def nodeVertices (c : Ctx) (s : State) (b : ℕ) :=
  (Finset.range c.N).filter (fun u => inVerts c s b u = true)
structure ForestPartition (c : Ctx) (s : State) extends BlossomForest c s : Prop where
  childrenLive : ∀ b ∈ activeSlots c s, ∀ j < gBlen s b, liveNode c s (gBkids c s b j)
  parts : ∀ b ∈ activeSlots c s, nodeVertices c s (c.N+b) =
    (Finset.range (gBlen s b)).biUnion (fun j => nodeVertices c s (gBkids c s b j))
  apart : ∀ b ∈ activeSlots c s, ∀ j < gBlen s b, ∀ k < gBlen s b, j ≠ k →
    Disjoint (nodeVertices c s (gBkids c s b j)) (nodeVertices c s (gBkids c s b k))
  nonempty : ∀ b, liveNode c s b → (nodeVertices c s b).Nonempty
  reverseLink : ∀ v, liveNode c s v → gBpar s v = 2*c.N ∨
    ∃ b ∈ activeSlots c s, ∃ j < gBlen s b, gBkids c s b j = v
theorem singleton_vertices {v : ℕ} (hv : v < c.N) :
    nodeVertices c s v = {v} := by
  ext x
  simp [nodeVertices, inVerts,
    hv]
  omega
theorem initial_partition (n t len : ℕ) (a : EdgeTest n) (w : Weights n) :
    ForestPartition (mkCtx n t len) (initialState n t len a w) := by
  let c := mkCtx n t len
  let s := initialState n t len a w
  have none (i) (hi : i ∈ activeSlots c s) : False := by
    have yes := (mem_filter.mp hi).2
    change (replicate c.N 0).getD i 0 = 1 at yes
    simp [getD] at yes
  have small {v} (hv : liveNode c s v) : v < c.N := by
    rcases hv with h | ⟨i,hi,_⟩
    · exact h
    · exact (none i hi).elim
  have initial_forest : BlossomForest (mkCtx n t len) (initialState n t len a w) := by
    let c := mkCtx n t len
    let s := initialState n t len a w
    have off (i : ℕ) : gAct s i = 0 := by
      change (replicate c.N 0).getD i 0 = 0
      simp [getD]
    have empty (i) (hi : i ∈ activeSlots c s) : False :=
      Nat.zero_ne_one ((off i).symm.trans (mem_filter.mp hi).2)
    exact ⟨fun i _ => Or.inl (off i), fun i h => (empty i h).elim,
      fun i h => (empty i h).elim, fun i h => (empty i h).elim, fun i h => (empty i h).elim⟩
  refine ⟨initial_forest, fun i h => (none i h).elim,
    fun i h => (none i h).elim, fun i h => (none i h).elim, ?_, ?_⟩
  · intro v hv
    rw [singleton_vertices (small hv)]
    exact Finset.singleton_nonempty v
  · intro v hv
    left
    change ((List.range (2*c.N)).map _).getD v 0 = 2*c.N
    have bound := small hv
    simp [getD, show v < 2*c.N by omega]
    rfl
theorem liveNode_bound {v : ℕ} (live : liveNode c s v) :
    v < 2*c.N := by
  rcases live with h | ⟨b,h,rfl⟩
  · omega
  · have := range_filter_bound h; omega
theorem forest_parent_grows (f : ForestPartition c s)
    {v : ℕ} (live : liveNode c s v) (has : gBpar s v ≠ 2*c.N) :
    liveNode c s (topStep c s v) ∧ nodeVertices c s v ⊂ nodeVertices c s (topStep c s v) := by
  obtain ⟨b,hb,j,hj,eq⟩ := (f.reverseLink v live).resolve_left has
  have parent := f.childParent b hb j hj
  rw [eq] at parent
  have topLive : liveNode c s (c.N+b) := Or.inr ⟨b,hb,rfl⟩
  have step : topStep c s v = c.N+b := by simp [topStep,parent,liveNode_bound topLive]
  refine ⟨step ▸ topLive, ?_⟩
  rw [step, f.parts b hb, ← eq]
  have sub (k) (hk : k < gBlen s b) : nodeVertices c s (gBkids c s b k) ⊆
      (Finset.range (gBlen s b)).biUnion (fun i => nodeVertices c s (gBkids c s b i)) :=
    fun _ hx => mem_biUnion.mpr ⟨k,mem_range.mpr hk,hx⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sub j hj, ?_⟩
  intro same
  let k := if j = 0 then 1 else 0
  have three := (f.length b hb).1
  have hk : k < gBlen s b := by dsimp [k]; split <;> omega
  have different : j ≠ k := by dsimp [k]; split <;> omega
  obtain ⟨x,hx⟩ := f.nonempty _ (f.childrenLive b hb k hk)
  have inJ := same ▸ sub k hk hx
  exact disjoint_left.mp (f.apart b hb j hj k hk different) inJ hx
theorem forest_top_root (f : ForestPartition c s) {v : ℕ} (hv : v < c.N) :
    (topStep c s)^[c.N-1] v = topOf c s v ∧ liveNode c s (topOf c s v) ∧
    gBpar s (topOf c s v) = 2*c.N := by
  let walk := fun k => (topStep c s)^[k] v
  have next (k) : walk (k+1) = topStep c s (walk k) := iterate_succ_apply' _ _ _
  have stop {b} (root : gBpar s b = 2*c.N) : topStep c s b = b := by simp [topStep, root]
  have growth (k) : liveNode c s (walk k) ∧
      (gBpar s (walk k) = 2*c.N ∨ k+1 ≤ (nodeVertices c s (walk k)).card) := by
    induction k with
    | zero => exact ⟨Or.inl hv, Or.inr (by change 1 ≤ (nodeVertices c s v).card; simp [singleton_vertices hv])⟩
    | succ k ih =>
      rw [next]
      by_cases root : gBpar s (walk k) = 2*c.N
      · rw [stop root]; exact ⟨ih.1, Or.inl root⟩
      · obtain ⟨hl,inc⟩ := forest_parent_grows f ih.1 root
        have a := card_lt_card inc
        have b := ih.2.resolve_left root
        exact ⟨hl, Or.inr (by omega)⟩
  have root : gBpar s (walk (c.N-1)) = 2*c.N := by
    by_contra absent
    have h := growth (c.N-1)
    have larger := card_lt_card (forest_parent_grows f h.1 absent).2
    have bound (x) : (nodeVertices c s x).card ≤ c.N := by
      calc
        _ ≤ (Finset.range c.N).card := card_le_card (filter_subset _ _)
        _ = _ := card_range c.N
    have := bound (topStep c s (walk (c.N-1)))
    omega
  have last : walk c.N = walk (c.N-1) := by
    grind only [next (c.N - 1)]
  change walk (c.N-1) = walk c.N ∧ liveNode c s (walk c.N) ∧ gBpar s (walk c.N) = 2*c.N
  rw [last]
  exact ⟨rfl, (growth _).1, root⟩
theorem partition_grow (p : ForestPartition c s) :
    ForestPartition c (growOp c s) :=
  { p with toBlossomForest := forest_grow p.toBlossomForest }
theorem partition_dual (p : ForestPartition c s) :
    ForestPartition c (dualUpdateOp c s) := by
  have h : BlossomForest c (dualUpdateOp c s) := by
    let h := p.toBlossomForest
    unfold dualUpdateOp
    split <;> exact { h with }
  unfold dualUpdateOp at h ⊢
  split <;> rename_i branch <;> simp only [branch, ↓reduceIte] at h <;>
    exact { p with toBlossomForest := h }
theorem partition_expand (wf : WellFormed c s) (found : expSlot c s < c.N)
    (p : ForestPartition c s) : ForestPartition c (expandOp c s) := by
  let out := expandOp c s
  let b := expSlot c s
  let id := c.N+b
  have cap := wf.1.h4N
  have sel := (firstHit found)
  change isExpSlot c s b = true at sel
  have bid : (c.N+b)%2^c.B = id := mod_eq_of_lt (by change b < c.N at found; omega)
  have big : ¬id < c.N := by dsimp [id]; omega
  simp [isExpSlot,bid,isTop,big,and_eq_true] at sel
  have top := sel.1.1.2
  have active {i} : i ∈ activeSlots c out ↔ i ≠ b ∧ i ∈ activeSlots c s := by
    rw [show activeSlots c out = _ from expand_slots wf, mem_erase]
  have old {x} (live : liveNode c out x) : liveNode c s x := by
    rcases live with hv | ⟨i,hi,rfl⟩
    · exact Or.inl hv
    · exact Or.inr ⟨i,(active.mp hi).2,rfl⟩
  have preserved {x} (live : liveNode c s x) (different : x ≠ id) : liveNode c out x := by
    rcases live with hv | ⟨i,hi,rfl⟩
    · exact Or.inl hv
    · exact Or.inr ⟨i,active.mpr ⟨fun eq => different (congrArg (c.N+·) eq),hi⟩,rfl⟩
  refine ⟨forest_expand wf found p.toBlossomForest, ?_, fun i hi => p.parts i (active.mp hi).2,
    fun i hi => p.apart i (active.mp hi).2, fun x hx => p.nonempty x (old hx), ?_⟩
  · intro i hi j hj
    have kept := (active.mp hi).2
    have ib := range_filter_bound kept
    have edge := p.childParent i kept j hj
    apply preserved (p.childrenLive i kept j hj)
    intro eq
    rw [eq,top] at edge
    omega
  · intro v hv
    have pre := old hv
    by_cases cut : gBpar s v = id
    · left
      simpa [expand_parent wf.1 found (liveNode_bound pre), show expandedId c s = id from rfl,
        cut]
    rcases p.reverseLink v pre with root | ⟨k,hk,j,hj,child⟩
    · grind only [expand_parent wf.left found (liveNode_bound pre)]
    · have par := p.childParent k hk j hj
      rw [child] at par
      have ne : k ≠ b := fun eq => cut (par.trans (congrArg (c.N+·) eq))
      exact Or.inr ⟨k,active.mpr ⟨ne,hk⟩,j,hj,child⟩
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
theorem member_reaches_node (p : ForestPartition c s)
    (v b : ℕ) (hl : liveNode c s b) (hv : v ∈ nodeVertices c s b) :
    ∃ k, (topStep c s)^[k] v = b := by
  rcases hl with small | ⟨i,hi,rfl⟩
  · rw [singleton_vertices small, mem_singleton] at hv
    exact ⟨0,hv⟩
  · rw [p.parts i hi] at hv
    obtain ⟨j,hj,mem⟩ := mem_biUnion.mp hv
    have jbound := mem_range.mp hj
    have ibound := range_filter_bound hi
    let x := gBkids c s i j
    have par : gBpar s x = c.N+i := p.childParent i hi j jbound
    have live := p.childrenLive i hi j jbound
    have step : topStep c s x = c.N+i := by simp [topStep,par,show c.N+i < 2*c.N by omega]
    have inc := (forest_parent_grows p live (show gBpar s x ≠ 2*c.N by omega)).2
    rw [step] at inc
    have lt := card_lt_card inc
    obtain ⟨k,hk⟩ := member_reaches_node p v x live mem
    exact ⟨k+1,(iterate_succ_apply' _ _ _).trans ((congrArg _ hk).trans step)⟩
termination_by (nodeVertices c s b).card
section
variable (p : ForestPartition c s)
include p
private theorem root_of_member {v b : ℕ}
    (live : liveNode c s b) (root : gBpar s b = 2*c.N) (hv : v ∈ nodeVertices c s b) :
    topOf c s v = b := by
  let f := topStep c s
  obtain ⟨k,reach⟩ := member_reaches_node p v b live hv
  have f1 : f b = b := by simp [f,topStep,root]
  have last := (forest_top_root p (range_filter_bound hv)).2.2
  have f2 : f (topOf c s v) = topOf c s v := by simp [f,topStep,last]
  have agree : f^[k] (f^[c.N] v) = f^[c.N] (f^[k] v) := by
    rw [← iterate_add_apply, Nat.add_comm k, iterate_add_apply]
  change f^[k] (topOf c s v) = f^[c.N] (f^[k] v) at agree
  rw [reach, iterate_fixed f2, iterate_fixed f1] at agree
  exact agree
theorem root_vertices_disjoint
    {a b : ℕ} (la : liveNode c s a) (lb : liveNode c s b)
    (ra : gBpar s a = 2*c.N) (rb : gBpar s b = 2*c.N) (ne : a ≠ b) :
    Disjoint (nodeVertices c s a) (nodeVertices c s b) :=
  disjoint_left.mpr (fun _ ha hb =>
    ne ((root_of_member p la ra ha).symm.trans (root_of_member p lb rb hb)))
theorem top_contains_vertex
    {v : ℕ} (hv : v < c.N) : v ∈ nodeVertices c s (topOf c s v) := by
  have all (k : ℕ) : let x := (topStep c s)^[k] v
      liveNode c s x ∧ v ∈ nodeVertices c s x := by
    induction k with
    | zero => exact ⟨Or.inl hv, by simp [singleton_vertices hv]⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      let x := (topStep c s)^[k] v
      by_cases root : gBpar s x = 2*c.N
      · have stay : topStep c s x = x := by simp [topStep,root]
        exact stay ▸ ih
      · have grow := forest_parent_grows p ih.1 root
        exact ⟨grow.1, (Finset.ssubset_iff_subset_ne.mp grow.2).1 ih.2⟩
  exact (all c.N).2
theorem topBlock_vertices
    {b : ℕ} (live : liveNode c s b) (root : gBpar s b = 2*c.N) :
    topBlock c s b = nodeVertices c s b := by
  ext v
  simp [topBlock]
  exact ⟨fun ⟨hv,h⟩ => h ▸ top_contains_vertex p hv,
    fun h => ⟨range_filter_bound h,root_of_member p live root h⟩⟩
end
theorem vertices_of_slot (c : Ctx) (s : State) (i : ℕ) :
    nodeVertices c s (c.N+i) = blossomVertices c s i := by
  ext x
  simp [nodeVertices,blossomVertices,inVerts]
theorem live_node_odd (primal : PrimalState c s) {b : ℕ}
    (live : liveNode c s b) : Odd (nodeVertices c s b).card := by
  rcases live with small | ⟨i,hi,rfl⟩
  · simp [singleton_vertices small]
  · simpa [vertices_of_slot] using primal.odd i hi
theorem forest_failure (p : ForestPartition c s) (primal : PrimalState c s)
    (exhausted : hasDelta c s = false)
    (labels : ∀ u < c.N, gLabel s (topOf c s u) ≤ 2)
    (oddPartner : ∀ v < c.N, gLabel s (topOf c s v) = 2 →
      gMatch s v < c.N ∧ gLabel s (topOf c s (gMatch s v)) = 1 ∧
        gMatch s (getBase c s (topOf c s (gMatch s v))) = v)
    (root : ∃ u < c.N, gLabel s (topOf c s u) = 1 ∧
      gMatch s (getBase c s (topOf c s u)) = c.N) :
    ¬ ∃ m, PM c.N (fun u v => gAdj c s u v = 1) m := by
  apply exhausted_forest_no_pm exhausted labels _ oddPartner root
  intro v hv
  obtain ⟨live,par⟩ := (forest_top_root p hv).2
  rw [topBlock_vertices p live par]
  exact live_node_odd primal live
end
section
open DSL Codec
theorem partition_shrink {c : Ctx} {s : State} (wf : WellFormed c s) (p : ForestPartition c s)
    (lengthOK : 3 ≤ shL c s ∧ shL c s ≤ c.N)
    (roots : ∀ j < shL c s, liveNode c s (shKid c s j) ∧ gBpar s (shKid c s j) = 2*c.N)
    (unique : ∀ j < shL c s, ∀ k < shL c s, shKid c s j = shKid c s k → j = k)
    (unparented : gBpar s (contractedId c s) = 2*c.N) :
    ForestPartition c (shrinkOp c s) := by
  let b := freeSlot c s
  let out := shrinkOp c s
  let id := contractedId c s
  have room : b < c.N := forest_free_slot wf.1.hN p.toBlossomForest
  have vacant : gAct s b = 0 := freeSlot_empty room
  have inactive : b ∉ activeSlots c s := by
    intro hb
    have yes := (mem_filter.mp hb).2
    omega
  have bound {x} (live : liveNode c s x) : x < 2*c.N := by
    rcases live with h | ⟨i,hi,rfl⟩
    · omega
    · have := range_filter_bound hi; omega
  have fresh {x} (live : liveNode c s x) : x ≠ id := by
    rcases live with small | ⟨i,hi,rfl⟩ <;> (grind only [contractedId])
  have old {i} (hi : i ∈ activeSlots c s) := shrink_old_tables wf p.toBlossomForest hi
  have slot {i} : i ∈ activeSlots c out ↔ i = b ∨ i ∈ activeSlots c s := by
    rw [show activeSlots c out = _ from shrink_slots wf room, mem_insert]
  have preserve {x} (live : liveNode c s x) : liveNode c out x := by
    rcases live with h | ⟨i,hi,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,slot.mpr (Or.inr hi),rfl⟩
  have classify {x} (live : liveNode c out x) : x = id ∨ liveNode c s x := by
    rcases live with h | ⟨i,hi,rfl⟩
    · exact Or.inr (Or.inl h)
    · rcases slot.mp hi with rfl | prev
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨i,prev,rfl⟩)
  have verts {x} (live : liveNode c s x) : nodeVertices c out x = nodeVertices c s x := by
    rcases live with small | ⟨i,hi,rfl⟩
    · simp [singleton_vertices small]
    · rw [vertices_of_slot,vertices_of_slot]
      have different : i ≠ b := fun eq => inactive (eq ▸ hi)
      ext v
      simp [blossomVertices, and_congr_right_iff]
      intro hb
      rw [show gBverts c out i v = _ from shrink_verts wf (range_filter_bound hi) hb,ite_eq_right different]
  have L := shrink_len wf room
  have K {j} (hj : j < shL c s) : gBkids c out b j = shKid c s j :=
    shrink_child wf.1 room (lt_of_lt_of_le hj lengthOK.2) hj
  let kids := fun j => nodeVertices c s (shKid c s j)
  have union : nodeVertices c out id = (Finset.range (shL c s)).biUnion kids := by
    rw [show id = c.N+b from rfl,vertices_of_slot]
    ext v
    constructor
    · intro h
      obtain ⟨vb,h⟩ := mem_filter.mp h
      obtain ⟨_,⟨j,hj,rfl⟩,mem⟩ := (shrink_member wf room lengthOK.2 (mem_range.mp vb)).mp h
      exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨vb,mem⟩⟩
    · intro h
      obtain ⟨j,hj,mem⟩ := mem_biUnion.mp h
      obtain ⟨vb,h⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨vb,(shrink_member wf room lengthOK.2 (mem_range.mp vb)).mpr
        ⟨_,⟨j,mem_range.mp hj,rfl⟩,h⟩⟩
  have atOld {i j} (hi : i ∈ activeSlots c s) (hj : j < gBlen s i) :
      nodeVertices c out (gBkids c out i j) = nodeVertices c s (gBkids c s i j) := by
    rw [(old hi).2 j hj,verts (p.childrenLive i hi j hj)]
  have atNew {j} (hj : j < shL c s) : nodeVertices c out (gBkids c out b j) = kids j := by
    rw [K hj,verts (roots j hj).1]
  refine ⟨forest_shrink wf p.toBlossomForest lengthOK
    (fun j hj => ⟨bound (roots j hj).1,(roots j hj).2⟩)
    (fun j hj => fresh (roots j hj).1) unique unparented, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rcases slot.mp hi with rfl | prev
    · rw [L] at hj
      rw [K hj]; exact preserve (roots j hj).1
    · rw [(old prev).1] at hj
      rw [(old prev).2 j hj]; exact preserve (p.childrenLive i prev j hj)
  · intro i hi
    rcases slot.mp hi with rfl | prev
    · rw [L,show nodeVertices c out (c.N+b) = _ from union]
      exact Finset.biUnion_congr rfl (fun j hj => (atNew (mem_range.mp hj)).symm)
    · rw [(old prev).1,verts (Or.inr ⟨i,prev,rfl⟩),p.parts i prev]
      exact Finset.biUnion_congr rfl (fun j hj => (atOld prev (mem_range.mp hj)).symm)
  · intro i hi j hj k hk ne
    rcases slot.mp hi with rfl | prev
    · rw [L] at hj hk
      rw [atNew hj,atNew hk]
      exact root_vertices_disjoint p (roots j hj).1 (roots k hk).1 (roots j hj).2 (roots k hk).2
        (fun e => ne (unique j hj k hk e))
    · rw [(old prev).1] at hj hk
      rw [atOld prev hj,atOld prev hk]
      exact p.apart i prev j hj k hk ne
  · intro x hx
    rcases classify hx with rfl | prev
    · rw [union]
      have pos : 0 < shL c s := by omega
      obtain ⟨v,hv⟩ := p.nonempty _ (roots 0 pos).1
      exact ⟨v,mem_biUnion.mpr ⟨0,mem_range.mpr pos,hv⟩⟩
    · rw [verts prev]; exact p.nonempty _ prev
  · intro x hx
    rcases classify hx with rfl | prev
    · left
      rw [shrink_parent wf room (show id < 2*c.N by dsimp [id,contractedId]; change freeSlot c s < c.N at room; omega),
        ite_eq_left rfl]
    · by_cases hit : findKidPos c out b x < c.N
      · obtain ⟨j,hj,eq⟩ := (shrink_child_found wf room lengthOK.2 x).mp hit
        exact Or.inr ⟨b,slot.mpr (Or.inl rfl),j,L ▸ hj,(K hj).trans eq⟩
      · rcases p.reverseLink x prev with root | ⟨i,hi,j,hj,eq⟩
        · left; rw [shrink_parent wf room (bound prev),ite_eq_right (fresh prev),ite_eq_right hit,root]
        · exact Or.inr ⟨i,slot.mpr (Or.inr hi),j,(old hi).1 ▸ hj, ((old hi).2 j hj).trans eq⟩
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
section
variable (c : Ctx) (s : State)
def NodeMatch : Prop := ∀ b, liveNode c s b →
  MatchesExcept (nodeVertices c s b) (getBase c s b) (gMatch s)
def ForestRoot (b : ℕ) : Prop :=
  liveNode c s b ∧ gBpar s b = 2*c.N
def baseMate (b : ℕ) := gMatch s (getBase c s b)
def mateRoot (b : ℕ) := topOf c s (baseMate c s b)
end
theorem isTop_root {b : ℕ} (h : ForestRoot c s b) : isTop c s b = true := by
  obtain ⟨live,par⟩ := h
  rcases live with small | ⟨i,hi,rfl⟩
  · simp [isTop,small,par]
  · have bound := range_filter_bound hi
    have flag := (mem_filter.mp hi).2
    simp [isTop,par,flag,show c.N+i < 2*c.N by omega]
private theorem vertex_bound {v b : ℕ} (h : v ∈ nodeVertices c s b) :
    v < c.N := range_filter_bound h
theorem initial_nodeMatch (n t len : ℕ) (a : EdgeTest n) (w : Weights n) :
    NodeMatch (mkCtx n t len) (initialState n t len a w) := by
  let c := mkCtx n t len
  intro b h
  rcases h with small | ⟨i,hi,_⟩
  · grind only [singleton_vertices, getBase, singleton_matches_except, gMatch]
  · have yes := (mem_filter.mp hi).2
    change (replicate c.N 0).getD i 0 = 1 at yes
    simp [getD] at yes
theorem baseMate_outside (p : ForestPartition c s)
    (m : NodeMatch c s) (pr : PrimalState c s) {b : ℕ}
    (root : ForestRoot c s b) (matched : baseMate c s b < c.N) :
    let d := mateRoot c s b
    ForestRoot c s d ∧ d ≠ b ∧ getBase c s d = baseMate c s b ∧ baseMate c s d = getBase c s b ∧ mateRoot c s d = b := by
  let x := getBase c s b
  let y := baseMate c s b
  let d := mateRoot c s b
  have xb := (m b root.1).1
  have hx : x < c.N := vertex_bound xb
  have back : gMatch s y = x := (pr.mate x hx matched).2.1
  have ne : y ≠ x := (pr.mate x hx matched).1
  have dr := (forest_top_root p matched).2
  have yd := top_contains_vertex p matched
  have different : d ≠ b := by
    intro same
    have inner := (m b root.1).2 y (same ▸ yd) ne
    exact inner.2.1 back
  have base : getBase c s d = y := by
    by_contra wrong
    have inner := (m d dr.1).2 y yd (Ne.symm wrong)
    have dis := root_vertices_disjoint p dr.1 root.1 dr.2 root.2 different
    have xin := back ▸ inner.1
    exact disjoint_left.mp dis xin xb
  have topx := by
    have mem := (topBlock_vertices p root.1 root.2).symm ▸ xb
    exact (mem_filter.mp mem).2
  have mate : baseMate c s d = x := by unfold baseMate; rw [base]; exact back
  refine ⟨dr,different,base,mate,?_⟩
  change topOf c s (gMatch s (getBase c s d)) = b
  rw [base,back,topx]
def partnerLabel (l : ℕ) := if l = 0 then 0 else 3-l
structure SearchLabels (c : Ctx) (s : State) : Prop where
  bound : ∀ b, ForestRoot c s b → gLabel s b ≤ 2
  exposed : ∀ b, ForestRoot c s b → baseMate c s b = c.N → gLabel s b = 1
  partner : ∀ b, ForestRoot c s b → baseMate c s b < c.N →
    gLabel s (mateRoot c s b) = partnerLabel (gLabel s b)
theorem phaseStart_label (b) (hb : ForestRoot c s b) :
    gLabel (phaseSearchStart c s) b = if baseMate c s b = c.N then 1 else 0 := by
  change ((List.range (2*c.N)).map _).getD b 0 = _
  simp [getD, liveNode_bound hb.1, isTop_root hb,baseMate]
  split <;> rename_i h <;> simp [h]
theorem phaseStart_labels (p : ForestPartition c s)
    (m : NodeMatch c s) (pr : PrimalState c s) : SearchLabels c (phaseSearchStart c s) := by
  have read := @phaseStart_label c s
  constructor
  · intro b hb
    rw [read b hb]; split <;> decide
  · intro b hb free
    change baseMate c s b = c.N at free
    rw [read b hb,ite_eq_left free]
  · intro b hb matched
    change baseMate c s b < c.N at matched
    obtain ⟨dr,_,_,old,_⟩ := baseMate_outside p m pr hb matched
    have xb := vertex_bound (m b hb.1).1
    change gLabel (phaseSearchStart c s) (mateRoot c s b) = partnerLabel _
    rw [read b hb, read _ dr, ite_eq_right (Nat.ne_of_lt matched),old,ite_eq_right (Nat.ne_of_lt xb)]
    rfl
theorem SearchLabels.unlabelled_matched (lab : SearchLabels c s)
    (m : NodeMatch c s) (pr : PrimalState c s) {a : ℕ} (root : ForestRoot c s a)
    (zero : gLabel s a = 0) : baseMate c s a < c.N := by
  by_contra bad
  have out := lab.exposed a root (pr.unmatched _ (vertex_bound (m a root.1).1) bad)
  omega
theorem grow_labels_progress (wf : WellFormed c s)
    (p : ForestPartition c s) (m : NodeMatch c s) (pr : PrimalState c s)
    (lab : SearchLabels c s) (hv : s.reg rSaveV < c.N) (entry : gLabel s (growEntry c s) = 0) :
    SearchLabels c (growOp c s) ∧ phaseRank c (growOp c s) < phaseRank c s := by
  let a := growEntry c s
  let d := mateRoot c s a
  have ar := (forest_top_root p hv).2
  have matched : baseMate c s a < c.N := lab.unlabelled_matched m pr ar entry
  obtain ⟨dr,ne,_,baseD,back⟩ := baseMate_outside p m pr ar matched
  change d ≠ a at ne
  have zero : gLabel s d = 0 := (lab.partner a ar matched).trans (by rw [entry]; rfl)
  have matchedD : baseMate c s d < c.N := baseD ▸ vertex_bound (m a ar.1).1
  have label (x) (h : ForestRoot c s x) : gLabel (growOp c s) x =
      if x = d then 1 else if x = a then 2 else gLabel s x := grow_label wf (liveNode_bound h.1)
  refine ⟨?_,grow_rank_decreases wf (fun v h => liveNode_bound (forest_top_root p h).2.1)
    entry matched (by change gLabel s d ≠ 1; omega)⟩
  constructor
  · intro x hx
    rw [label x hx]; split
    · decide
    split
    · decide
    exact lab.bound x hx
  · intro x hx free
    change baseMate c s x = c.N at free
    have xa : x ≠ a := fun eq => (Nat.ne_of_lt matched) (eq ▸ free)
    have xd : x ≠ d := fun eq => (Nat.ne_of_lt matchedD) (eq ▸ free)
    rw [label x hx,ite_eq_right xd,ite_eq_right xa]
    exact lab.exposed x hx free
  · intro x hx hm
    change baseMate c s x < c.N at hm
    obtain ⟨xr,_,_,_,inv⟩ := baseMate_outside p m pr hx hm
    change gLabel (growOp c s) (mateRoot c s x) = partnerLabel _
    rw [label x hx,label _ xr]
    by_cases xa : x = a
    · subst x; simp [show mateRoot c s a = d from rfl,Ne.symm ne,partnerLabel]
    by_cases xd : x = d
    · subst x; simp [show mateRoot c s d = a from back,Ne.symm ne,partnerLabel]
    have pa : mateRoot c s x ≠ a := fun e => xd (inv.symm.trans (congrArg (mateRoot c s) e))
    have pd : mateRoot c s x ≠ d := fun e => xa (inv.symm.trans ((congrArg (mateRoot c s) e).trans back))
    simp only [ite_eq_right xa,ite_eq_right xd,ite_eq_right pa,ite_eq_right pd]
    exact lab.partner x hx hm
end
section
open DSL Codec
variable {c : Ctx} {s : State}
section
variable (c : Ctx) (s : State) (h : ℕ)
def uAtDepth := ancestor c s (shTu c s) (shDu c s-h)
def vAtDepth := ancestor c s (shTv c s) (shDv c s-h)
end
theorem shrink_lca_scan (hu : shDu c s < c.N) (hv : shDv c s < c.N)
    (sameTree : uAtDepth c s 0 = vAtDepth c s 0) :
    shLcaD c s ≤ min (shDu c s) (shDv c s) ∧
    uAtDepth c s (shLcaD c s) = vAtDepth c s (shLcaD c s) ∧
    ∀ h, shLcaD c s < h → h ≤ min (shDu c s) (shDv c s) → uAtDepth c s h ≠ vAtDepth c s h := by
  let d := shMinD c s
  let k := shLcaBack c s
  let test := fun j => decide (j ≤ d) && decide (uAtDepth c s (d-j) = vAtDepth c s (d-j))
  have minimum : d = min (shDu c s) (shDv c s) := by simp [d,shMinD]; split <;> omega
  have hit : findFirstAux c.N test < c.N := (found_iff _ _).mpr
    ⟨d,by omega,by simp [test,sameTree]⟩
  obtain ⟨win,prior⟩ := (findFirstAux_spec _ _).1 hit
  change test k = true at win
  change ∀ j < k, test j = false at prior
  obtain ⟨kd,atK⟩ := (by simpa [test] using win : k ≤ d ∧ uAtDepth c s (d-k) = vAtDepth c s (d-k))
  have lca : shLcaD c s = d-k := rfl
  refine ⟨by omega,lca ▸ atK,?_⟩
  intro h low high eq
  have miss := prior (d-h) (by omega)
  grind only
theorem count_distinct_roots (p : ForestPartition c s)
    {L : ℕ} (kid : ℕ → ℕ)
    (roots : ∀ i < L, liveNode c s (kid i) ∧ gBpar s (kid i) = 2*c.N)
    (unique : ∀ i < L, ∀ j < L, kid i = kid j → i=j) : L ≤ c.N := by
  rw [← card_range L,← card_range c.N]
  apply Math.countRepresentatives (fun i v => v ∈ nodeVertices c s (kid i))
  · intro i hi
    obtain ⟨v,hv⟩ := p.nonempty _ (roots i (mem_range.mp hi)).1
    exact ⟨v,(mem_filter.mp hv).1,hv⟩
  · intro i hi j hj v iv jv
    have ir := roots i (mem_range.mp hi)
    have jr := roots j (mem_range.mp hj)
    by_contra ne
    exact disjoint_left.mp (root_vertices_disjoint p ir.1 jr.1 ir.2 jr.2
      (fun e => ne (unique i (mem_range.mp hi) j (mem_range.mp hj) e))) iv jv
abbrev ContractionGeometry (c : Ctx) (s : State) :=
    (3 ≤ shL c s ∧ shL c s ≤ c.N) ∧ Odd (shL c s) ∧
    (∀ j < shL c s, liveNode c s (shKid c s j) ∧ gBpar s (shKid c s j) = 2*c.N) ∧
    (∀ i < shL c s, ∀ j < shL c s, shKid c s i = shKid c s j → i=j)
def markedRoot (c : Ctx) (s : State) (b : ℕ) : Prop :=
  ForestRoot c s b ∧ (gLabel s b = 1 ∨ gLabel s b = 2)
structure RankedSearch (c : Ctx) (s : State) (height : ℕ → ℕ) : Prop where
  endAt : ∀ b, markedRoot c s b → (height b = 0 ↔ treeParent c s b = 2*c.N)
  next : ∀ b, markedRoot c s b → 0 < height b →
    markedRoot c s (treeParent c s b) ∧ height (treeParent c s b)+1 = height b
  evenLabel : ∀ b, markedRoot c s b → (gLabel s b = 1 ↔ height b % 2 = 0)
theorem RankedSearch.odd_parent {H : ℕ → ℕ} (r : RankedSearch c s H) {b : ℕ}
    (marked : markedRoot c s b) (odd : gLabel s b = 2) :
    H (treeParent c s b) + 1 = H b ∧ gLabel s (treeParent c s b) = 1 := by
  have parity : H b % 2 ≠ 0 := fun z => by have := (r.evenLabel b marked).2 z; omega
  obtain ⟨parent, level⟩ := r.next b marked (by omega)
  exact ⟨level, (r.evenLabel _ parent).2 (by omega)⟩
private theorem ranked_walk {H : ℕ → ℕ} (r : RankedSearch c s H) {b : ℕ}
    (start : markedRoot c s b) (k : ℕ) (hk : k ≤ H b) :
    let x := (treeParent c s)^[k] b
    markedRoot c s x ∧ H x = H b-k ∧ (rootStep c s)^[k] b = x := by
  induction k with
  | zero => exact ⟨start,(Nat.sub_zero _).symm,rfl⟩
  | succ k ih =>
    let x := (treeParent c s)^[k] b
    obtain ⟨inX,rank,root⟩ := ih (by omega)
    have pos : 0 < H x := by change H x = H b-k at rank; omega
    obtain ⟨live,decreases⟩ := r.next x inX pos
    rw [iterate_succ_apply',iterate_succ_apply',root]
    refine ⟨live,by change H (treeParent c s x) = H b-(k+1); change H x = _ at rank; omega,?_⟩
    change rootStep c s x = treeParent c s x
    simp [rootStep,liveNode_bound live.1.1]
theorem ranked_depth {H : ℕ → ℕ} (p : ForestPartition c s)
    (r : RankedSearch c s H) {b : ℕ} (start : markedRoot c s b) :
    H b < c.N ∧ depthOf c s b = H b ∧ rootOf c s b = ancestor c s b (H b) := by
  let f := treeParent c s
  let path := fun j => f^[j] b
  have walk (j) (hj : j < H b+1) := ranked_walk r start j (by omega)
  have endBound := count_distinct_roots p path (fun j hj => (walk j hj).1.1) (by
    grind only)
  have small : H b < c.N := by omega
  have val (j) (hj : j ≤ H b) : ancestor c s b j = path j := by
    simp [ancestor,min_eq_left (show j ≤ c.N by omega),path,f]
  have last := walk (H b) (by omega)
  have stop : treeParent c s (path (H b)) = 2*c.N := (r.endAt _ last.1).mp (by simpa using last.2.1)
  let test := fun j => decide (treeParent c s (ancestor c s b j) = 2*c.N)
  have yes : test (H b) = true := by simp [test,val _ le_rfl,stop]
  have found := (found_iff c.N test).mpr ⟨H b,small,yes⟩
  obtain ⟨here,before⟩ := (findFirstAux_spec _ _).1 found
  let k := findFirstAux c.N test
  have le : k ≤ H b := by
    by_contra! bad
    have no := before _ bad
    rw [yes] at no; contradiction
  have hz : H (path k) = 0 := (r.endAt _ (walk k (by omega)).1).mpr (by
    have e := of_decide_eq_true here
    rwa [val k le] at e)
  have rankK : H (path k) = H b-k := (walk k (by omega)).2.1
  have depth : k = H b := by omega
  have stand : rootStep c s (path (H b)) = path (H b) := by simp [rootStep,stop]
  refine ⟨small,depth,?_⟩
  rw [val _ le_rfl,rootOf,show c.N = (c.N-H b)+H b by omega,iterate_add_apply]
  rw [show (rootStep c s)^[H b] b = path (H b) from last.2.2,iterate_fixed stand]
def pathNode (c : Ctx) (s : State) (H : ℕ → ℕ) (b h : ℕ) := ancestor c s b (H b-h)
section
variable {H : ℕ → ℕ} (p : ForestPartition c s) (r : RankedSearch c s H) {b : ℕ} (mark : markedRoot c s b) {h : ℕ}
include p r mark
theorem pathNode_spec (bound : h ≤ H b) :
    markedRoot c s (pathNode c s H b h) ∧ H (pathNode c s H b h) = h := by
  have small := (ranked_depth p r mark).1
  obtain ⟨ok,level,_⟩ := ranked_walk r mark (H b-h) (Nat.sub_le _ _)
  simp only [pathNode,ancestor,min_eq_left (show H b-h ≤ c.N by omega)]
  exact ⟨ok,level.trans (by omega)⟩
theorem pathNode_parent (bound : h < H b) :
    treeParent c s (pathNode c s H b (h+1)) = pathNode c s H b h := by
  have small := (ranked_depth p r mark).1
  simp only [pathNode,ancestor,min_eq_left (show H b-(h+1) ≤ c.N by omega),
    min_eq_left (show H b-h ≤ c.N by omega)]
  rw [show H b-h = H b-(h+1)+1 by omega, iterate_succ_apply']
end
theorem phaseStart_ranked (c : Ctx) (s : State) : RankedSearch c (phaseSearchStart c s) (fun _ => 0) := by
  have mark {b} (h : markedRoot c (phaseSearchStart c s) b) :
      gLabel (phaseSearchStart c s) b = 1 ∧ baseMate c s b = c.N := by
    have read := phaseStart_label b (show ForestRoot c s b from h.1)
    by_cases f : baseMate c s b = c.N
    · exact ⟨read.trans (ite_eq_left f),f⟩
    · rw [ite_eq_right f] at read
      rcases h.2 with even | odd <;> omega
  constructor
  · intro b hb
    obtain ⟨lab,free⟩ := mark hb
    have no : ¬ gMatch (phaseSearchStart c s) (getBase c (phaseSearchStart c s) b) < c.N :=
      Nat.not_lt.mpr (Nat.le_of_eq free.symm)
    simp [treeParent,lab,no]
  · intro _ _ h; omega
  · intro b hb; simp [(mark hb).1]
theorem grow_parU (wf : WellFormed c s) {b : ℕ} (hb : b < 2*c.N) :
    gParU (growOp c s) b = if b = growEntry c s then s.reg rSaveU else gParU s b := by
  have len : (s.arr aParU).length = 2*c.N := (wf.2.2 _).1
  exact getD_set_eq _ _ _ _ (len ▸ hb)
structure ContractTrace (c : Ctx) (s : State) : Prop where
  marked : ∀ i < shL c s, markedRoot c s (shKid c s i)
  prefixOdd : shL1 c s % 2 = 1
  prefixBound : shL1 c s ≤ shL c s
  left : ∀ i, i+1 < shL1 c s → treeParent c s (shKid c s (i+1)) = shKid c s i ∧
    (gLabel s (shKid c s (i+1)) = 1 ↔ i%2 = 1)
  bridge : ∀ i, i+1 = shL1 c s → shKid c s i = shTu c s ∧
    shKid c s (nextCycleChild (shL c s) i) = shTv c s
  right : ∀ i < shL c s, shL1 c s ≤ i →
    treeParent c s (shKid c s i) = shKid c s (nextCycleChild (shL c s) i) ∧
    (gLabel s (shKid c s i) = 1 ↔ i%2 = 1)
section
variable {H : ℕ → ℕ} (wf : WellFormed c s) (p : ForestPartition c s)
include wf p
theorem ranked_grow (m : NodeMatch c s) (pr : PrimalState c s)
    (lab : SearchLabels c s) (r : RankedSearch c s H)
    (hu : s.reg rSaveU < c.N) (hv : s.reg rSaveV < c.N)
    (source : gLabel s (topOf c s (s.reg rSaveU)) = 1) (entry : gLabel s (growEntry c s) = 0) :
    ∃ H', RankedSearch c (growOp c s) H' := by
  let a := growEntry c s
  let d := mateRoot c s a
  let u := topOf c s (s.reg rSaveU)
  let out := growOp c s
  have ur : markedRoot c s u := ⟨(forest_top_root p hu).2,Or.inl source⟩
  have ar : ForestRoot c s a := (forest_top_root p hv).2
  have matched : baseMate c s a < c.N := lab.unlabelled_matched m pr ar entry
  obtain ⟨dr,ne,_,dMatch,back⟩ := baseMate_outside p m pr ar matched
  change d ≠ a at ne
  have zero : gLabel s d = 0 := (lab.partner a ar matched).trans (by rw [entry]; rfl)
  have n1 {x} (marked : markedRoot c s x) : x ≠ a := by
    intro eq; rcases marked.2 with h | h <;> rw [eq,entry] at h <;> contradiction
  have n2 {x} (marked : markedRoot c s x) : x ≠ d := by
    intro eq; rcases marked.2 with h | h <;> rw [eq,zero] at h <;> contradiction
  have read {x} (rt : ForestRoot c s x) : gLabel out x =
      if x=d then 1 else if x=a then 2 else gLabel s x := grow_label wf (liveNode_bound rt.1)
  have la : gLabel out a = 2 := by simp [read ar, ite_eq_right (Ne.symm ne)]
  have ld := (read (x := d) dr).trans (ite_eq_left rfl)
  have pa : treeParent c out a = u := by
    simp [treeParent,la]
    change topOf c s (gParU (growOp c s) a) = u
    rw [grow_parU wf (liveNode_bound ar.1),ite_eq_left rfl]
  have dm := dMatch ▸ vertex_bound (m a ar.1).1
  have pd : treeParent c out d = a := by
    simp [treeParent,ld]
    change (if baseMate c s d < c.N then mateRoot c s d else 2*c.N) = a
    rwa [ite_eq_left dm]
  let H' := fun x => if x=a then H u+1 else if x=d then H u+2 else H x
  have ha : H' a = H u + 1 := by simp [H']
  have hd : H' d = H u + 2 := by simp [H',ne]
  have oldH {x} (h : markedRoot c s x) : H' x = H x := by simp [H',n1 h,n2 h]
  have oldL {x} (h : markedRoot c s x) : gLabel out x = gLabel s x := by simp [read h.1,n1 h,n2 h]
  have kept {x} (h : markedRoot c s x) : markedRoot c out x := ⟨h.1,(oldL h).symm ▸ h.2⟩
  have oldP {x} (h : markedRoot c s x) : treeParent c out x = treeParent c s x := by
    have eq : gParU out x = gParU s x := (grow_parU wf (liveNode_bound h.1.1)).trans (ite_eq_right (n1 h))
    simp only [treeParent,oldL h,eq]
    rfl
  have old {x} (h : markedRoot c out x) (xa : x ≠ a) (xd : x ≠ d) : markedRoot c s x := by
    have eq := read (show ForestRoot c s x from h.1)
    rw [ite_eq_right xd,ite_eq_right xa] at eq
    exact ⟨h.1,eq ▸ h.2⟩
  have even := (r.evenLabel u ur).mp source
  have ua := liveNode_bound ur.1.1
  have ab := liveNode_bound ar.1
  refine ⟨H',?_⟩
  constructor
  · intro x hx
    by_cases xa : x = a
    · subst x; rw [ha,pa]; omega
    by_cases xd : x = d
    · subst x; rw [hd,pd]; omega
    have h := old hx xa xd
    rw [oldH h,oldP h]; exact r.endAt x h
  · intro x hx pos
    by_cases xa : x = a
    · subst x; rw [pa,ha,oldH ur]; exact ⟨kept ur,rfl⟩
    by_cases xd : x = d
    · subst x; rw [pd,hd,ha]; exact ⟨⟨ar,Or.inr la⟩,rfl⟩
    have h := old hx xa xd
    rw [oldH h] at pos
    obtain ⟨live,rank⟩ := r.next x h pos
    rw [oldP h,oldH live,oldH h]
    exact ⟨kept live,rank⟩
  · intro x hx
    by_cases xa : x=a
    · subst x; rw [la,ha]; omega
    by_cases xd : x=d
    · subst x; rw [ld,hd]; omega
    have h := old hx xa xd
    rw [oldL h,oldH h]; exact r.evenLabel x h
theorem ranked_shrink_gain (trace : ContractTrace c s) (lens : 3 ≤ shL c s ∧ shL c s ≤ c.N)
    (roots : ∀ i < shL c s, ForestRoot c s (shKid c s i))
    (oldFree : gBpar s (contractedId c s) = 2*c.N) :
    phaseRank c (shrinkOp c s) < phaseRank c s := by
  have root {x} (hit : onContractedCycle c s x) : ForestRoot c s x := by
    obtain ⟨i,hi,rfl⟩ := hit; exact roots i hi
  apply shrink_rank_decreases wf (forest_free_slot wf.1.hN p.toBlossomForest) lens.2 oldFree (fun _ hit => (root hit).2)
    (fun _ hv => (forest_top_root p hv).1)
    (fun _ hv => ⟨liveNode_bound (forest_top_root p hv).2.1,(forest_top_root p hv).2.2⟩)
  · intro b hit v hv mem
    have h : v ∈ nodeVertices c s b := mem_filter.mpr ⟨mem_range.mpr hv,mem⟩
    rw [← topBlock_vertices p (root hit).1 (root hit).2] at h
    exact (mem_filter.mp h).2
  · have witness (i) (hi : i < shL c s) (odd : gLabel s (shKid c s i) ≠ 1) :
        ∃ x < c.N, onContractedCycle c s (topOf c s x) ∧ gLabel s (topOf c s x) ≠ 1 := by
      obtain ⟨x,hx⟩ := p.nonempty _ (roots i hi).1
      rw [← topBlock_vertices p (roots i hi).1 (roots i hi).2] at hx
      obtain ⟨bound,eq⟩ := mem_filter.mp hx
      exact ⟨x,mem_range.mp bound,eq ▸ (show onContractedCycle c s (shKid c s i) from ⟨i,hi,rfl⟩),eq ▸ odd⟩
    by_cases left : 1 < shL1 c s
    · apply witness 1 (by omega)
      exact fun h => (by decide : ¬ 0%2 = 1) ((trace.left 0 left).2.mp h)
    · apply witness 2 (by omega)
      exact fun h => (by decide : ¬ 2%2 = 1) ((trace.right 2 (by omega) (by omega)).2.mp h)
end
private theorem even_parent_pair_eq (c : Ctx) (s : State) (b : ℕ) (label : gLabel s b = 1) :
    treeParent c s b = if baseMate c s b < c.N then mateRoot c s b else 2 * c.N := by
  simp [treeParent,label,baseMate,mateRoot]
  split <;> rename_i h <;> simp [h]
theorem even_parent_pair {H : ℕ → ℕ} (p : ForestPartition c s)
    (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H)
    {b : ℕ} (mark : markedRoot c s b) (even : H b % 2 = 0) (pos : 0 < H b) :
    let par := treeParent c s b
    getBase c s par = baseMate c s b ∧ baseMate c s par = getBase c s b ∧ mateRoot c s par = b := by
  have label := (r.evenLabel b mark).mpr even
  have eq := even_parent_pair_eq c s b label
  have matched : baseMate c s b < c.N := by
    by_contra no
    rw [ite_eq_right no] at eq
    have zero := (r.endAt b mark).mpr eq
    omega
  rw [ite_eq_left matched] at eq
  obtain ⟨_,_,base,_,back⟩ := baseMate_outside p m pr mark.1 matched
  have bb := mem_range.mp (mem_filter.mp (m b mark.1.1).1).1
  dsimp only
  rw [eq]
  refine ⟨base,?_,back⟩
  unfold baseMate
  rw [base]; exact (pr.mate _ bb matched).2.1
theorem path_pair {H : ℕ → ℕ} (p : ForestPartition c s)
    (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H) {b k} (marked : markedRoot c s b) (less : k < H b) (odd : k%2=1) :
      let x := pathNode c s H b k
      let y := pathNode c s H b (k+1)
      getBase c s x = baseMate c s y ∧ baseMate c s x = getBase c s y ∧ mateRoot c s x = y := by
    obtain ⟨mark,rank⟩ := pathNode_spec p r marked (h := k+1) less
    have pair := even_parent_pair p m pr r mark (by rw [rank]; omega) (by rw [rank]; omega)
    simpa [pathNode_parent p r marked less] using pair
theorem contraction_pairs {H : ℕ → ℕ} (wf : WellFormed c s)
    (p : ForestPartition c s) (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H)
    (su : ForestRoot c s (shTu c s)) (sv : ForestRoot c s (shTv c s))
    (eu : gLabel s (shTu c s) = 1) (ev : gLabel s (shTv c s) = 1)
    (sameTree : rootOf c s (shTu c s) = rootOf c s (shTv c s)) (distinct : shTu c s ≠ shTv c s) :
    ContractionGeometry c s ∧ markedRoot c s (shLca c s) ∧ H (shLca c s) = shLcaD c s ∧
    (∀ j < shL c s, H (shLca c s) ≤ H (shKid c s j)) ∧
    shLcaD c s % 2 = 0 ∧ ContractTrace c s := by
  let u := shTu c s
  let v := shTv c s
  let a := shLcaD c s
  let U := pathNode c s H u
  let V := pathNode c s H v
  have um : markedRoot c s u := ⟨su,Or.inl eu⟩
  have vm : markedRoot c s v := ⟨sv,Or.inl ev⟩
  obtain ⟨ub,du,ur⟩ := ranked_depth p r um
  obtain ⟨vb,dv,vr⟩ := ranked_depth p r vm
  change shDu c s = H u at du
  change shDv c s = H v at dv
  have urank := (r.evenLabel u um).mp eu
  have vrank := (r.evenLabel v vm).mp ev
  have toU (h) : uAtDepth c s h = U h := by simp [uAtDepth,U,pathNode,du,u]
  have toV (h) : vAtDepth c s h = V h := by simp [vAtDepth,V,pathNode,dv,v]
  have same : uAtDepth c s 0 = vAtDepth c s 0 := by
    simpa [uAtDepth, vAtDepth, du, dv] using ur.symm.trans (sameTree.trans vr)
  obtain ⟨low,common,apart⟩ := shrink_lca_scan (du ▸ ub) (dv ▸ vb) same
  change a ≤ min (shDu c s) (shDv c s) at low
  rw [du,dv] at low
  have meet : U a = V a := (toU a).symm.trans (common.trans (toV a))
  have parity : a%2 = 0 := by
    by_contra odd
    have ul : a < H u := by omega
    have vl : a < H v := by omega
    have up := (path_pair p m pr r um ul (by omega)).2.2
    have vp := (path_pair p m pr r vm vl (by omega)).2.2
    change mateRoot c s (U a) = U (a+1) at up
    change mateRoot c s (V a) = V (a+1) at vp
    rw [meet,vp] at up
    exact apart (a+1) (by change a < a+1; omega) (by rw [du,dv]; omega)
      ((toU _).trans (up.symm.trans (toV _).symm))
  change H u < c.N at ub
  change H v < c.N at vb
  have cap := wf.1.h4N
  have l1 : shL1 c s = H u-a+1 := by
    unfold shL1; rw [du]; exact mod_eq_of_lt (show H u-a+1 < 2^c.B by omega)
  have len : shL c s = H u-a+1+(H v-a) := by
    unfold shL shL2; rw [l1,dv]; exact mod_eq_of_lt (show H u-a+1+(H v-a) < 2^c.B by omega)
  have left (i) (hi : i < shL1 c s) : shKid c s i = U (a+i) := by
    grind only [shKid, pathNode, ancestor]
  have right (i) (hi : shL1 c s ≤ i) (endI : i < shL c s) :
      shKid c s i = V (H v-(i-shL1 c s)) := by
    grind only [shKid, pathNode, ancestor, shL1]
  have trace : ContractTrace c s := by
    have endU : U (H u) = u := by simp [U,pathNode,ancestor]
    have endV : V (H v) = v := by simp [V,pathNode,ancestor]
    have zero : shKid c s 0 = V a := by rw [left 0 (by omega),Nat.add_zero,meet]
    refine ⟨?_,by omega,by omega,?_,?_,?_⟩
    · intro i hi
      by_cases first : i < shL1 c s
      · rw [left _ first]; exact (pathNode_spec p r um (h := a+i) (by omega)).1
      · rw [right _ (by omega) hi]; exact (pathNode_spec p r vm (Nat.sub_le _ _)).1
    · intro i hi
      rw [left (i+1) hi,left i (by omega)]
      let k := a+i
      have less : k < H u := by dsimp [k]; omega
      have spec := pathNode_spec p r um (h := k+1) (by omega)
      refine ⟨(pathNode_parent p r um less),?_⟩
      change gLabel s (U (k+1)) = 1 ↔ _
      rw [r.evenLabel _ spec.1,spec.2]
      dsimp [k]; omega
    · intro i hi
      rw [left i (by omega),show a+i = H u by omega,endU]
      refine ⟨rfl,?_⟩
      by_cases more : i+1 < shL c s
      · grind only [nextCycleChild, shL]
      · rw [show nextCycleChild (shL c s) i = 0 from ite_eq_right more,zero,show a = H v by omega,endV]
    · intro i hi second
      let k := H v-(i-shL1 c s)-1
      have less : k < H v := by dsimp [k]; omega
      have d : H v-(i-shL1 c s) = k+1 := by dsimp [k]; omega
      rw [right _ second hi,d]
      have next : shKid c s (nextCycleChild (shL c s) i) = V k := by
        by_cases more : i+1 < shL c s <;> (grind only [nextCycleChild, shL])
      rw [next]
      have spec := pathNode_spec p r vm (h := k+1) (by omega)
      refine ⟨pathNode_parent p r vm less,?_⟩
      rw [r.evenLabel _ spec.1,spec.2,← d]
      omega
  have origin : shLca c s = U a := by simp [shLca,U,pathNode,du,u,a]
  have info := pathNode_spec p r um (h := a) (by omega)
  have level : H (shLca c s) = a := origin ▸ info.2
  have geom : ContractionGeometry c s := by
    have read {i} (hi : i < shL c s) : shKid c s i =
        if i < shL1 c s then U (a+i) else V (H v-(i-shL1 c s)) := by
      split
      · exact left i ‹_›
      · exact right i (by omega) hi
    have apartPaths (k) (later : a < k) (bound : k ≤ min (H u) (H v)) : U k ≠ V k := by
      intro e
      grind only
    have inj (i) (hi : i < shL c s) (j) (hj : j < shL c s) (e : shKid c s i = shKid c s j) : i=j := by
      rw [read hi,read hj] at e
      have h := congrArg H e
      have lu (k) (hk : k < shL1 c s) : H (U (a+k)) = a+k := (pathNode_spec p r um (by omega)).2
      have lv (k) : H (V (H v-(k-shL1 c s))) = H v-(k-shL1 c s) := (pathNode_spec p r vm (Nat.sub_le _ _)).2
      split_ifs at h e with first second second
      · rw [lu _ first,lu _ second] at h; omega
      · rw [lu _ first,lv] at h; rw [← h] at e
        exact (apartPaths (a+i) (by omega) (by omega) e).elim
      · rw [lv,lu _ second] at h; rw [h] at e
        exact (apartPaths (a+j) (by omega) (by omega) e.symm).elim
      · rw [lv,lv] at h; omega
    have diff : H u ≠ a ∨ H v ≠ a := by
      by_contra! eq
      exact distinct (by simpa [U,V,pathNode,eq.1,eq.2,ancestor] using meet)
    have roots (i) (hi : i < shL c s) := (trace.marked i hi).1
    exact ⟨⟨by omega,count_distinct_roots p _ roots inj⟩,⟨shL c s / 2,by omega⟩,roots,inj⟩
  refine ⟨geom,origin ▸ info.1,level,?_,parity,trace⟩
  · intro j hj
    rw [level]
    by_cases first : j < shL1 c s
    · rw [left _ first,(pathNode_spec p r um (h := a+j) (by omega)).2]; omega
    · rw [right _ (by omega) hj,(pathNode_spec p r vm (Nat.sub_le _ _)).2]; omega
theorem shrink_base_slot (wf : WellFormed c s) (i : ℕ) (hi : i < c.N) :
    getBase c (shrinkOp c s) (c.N+i) = if i = freeSlot c s then getBase c s (shLca c s)
      else getBase c s (c.N+i) := by
  have slotBase (z : State) : getBase c z (c.N+i) = gBbase z i := by simp [getBase]
  rw [slotBase,slotBase]
  have size : (s.arr aBbase).length = c.N := (wf.2.2 _).1
  exact getD_set_eq _ _ _ _ (size ▸ hi)
def VacantSlots (c : Ctx) (s : State) := ∀ i < c.N, i ∉ activeSlots c s → gBpar s (c.N+i) = 2*c.N
theorem initial_vacant (n t len : ℕ) (a : EdgeTest n) (w : Weights n) :
    VacantSlots (mkCtx n t len) (initialState n t len a w) := by
  let c := mkCtx n t len
  intro i hi _
  change ((List.range (2*c.N)).map _).getD (c.N+i) 0 = 2*c.N
  simp [getD, show c.N+i < 2*c.N by change i < c.N at hi; omega]
  rfl
theorem freeSlot_clear (vacant : VacantSlots c s) (room : freeSlot c s < c.N) :
    gBpar s (contractedId c s) = 2*c.N := by
  apply vacant _ room
  intro active
  exact Nat.zero_ne_one ((freeSlot_empty room).symm.trans (mem_filter.mp active).2)
section
variable (wf : WellFormed c s) (vac : VacantSlots c s)
include wf vac
theorem vacant_expand
    (found : expSlot c s < c.N) : VacantSlots c (expandOp c s) := by
  let b := expSlot c s
  have cap := wf.1.twoN_lt
  have word : (c.N+b)%2^c.B = c.N+b := mod_eq_of_lt (by change b < c.N at found; omega)
  have yes := (firstHit found)
  change isExpSlot c s b = true at yes
  simp [isExpSlot,word,isTop,show ¬c.N+b < c.N by omega,and_eq_true]
     at yes
  intro i hi absent
  have old : gBpar s (c.N+i) = 2*c.N := by
    by_cases eq : i=b
    · exact eq ▸ yes.1.1.2
    · apply vac i hi
      intro active; apply absent
      rw [expand_slots wf]; exact mem_erase.mpr ⟨eq,active⟩
  rw [expand_parent wf.1 found (show c.N+i < 2*c.N by omega),old]
  split <;> rfl
theorem vacant_shrink
    (room : freeSlot c s < c.N) (len : shL c s ≤ c.N)
    (live : ∀ j < shL c s, liveNode c s (shKid c s j)) : VacantSlots c (shrinkOp c s) := by
  intro i hi absent
  rw [shrink_slots wf room,mem_insert,not_or] at absent
  have different : c.N+i ≠ contractedId c s := fun e => absent.1 (Nat.add_left_cancel e)
  have miss : ¬findKidPos c (shrinkOp c s) (freeSlot c s) (c.N+i) < c.N := by
    intro hit
    obtain ⟨j,hj,eq⟩ := (shrink_child_found wf room len _).mp hit
    have hl := live j hj
    rw [eq] at hl
    rcases hl with small | ⟨k,hk,e⟩
    · omega
    · simp_all
  rw [shrink_parent wf room (show c.N+i < 2*c.N by omega),ite_eq_right different,
    ite_eq_right miss,vac i hi absent.2]
end
def originalRoot (c : Ctx) (s : State) (b : ℕ) :=
  if b = contractedId c s then shLca c s else b
structure RootCorrespondence (c : Ctx) (s : State) : Prop where
  live : ∀ b, ForestRoot c (shrinkOp c s) b → ForestRoot c s (originalRoot c s b)
  label : ∀ b, ForestRoot c (shrinkOp c s) b →
    gLabel (shrinkOp c s) b = gLabel s (originalRoot c s b)
  base : ∀ b, ForestRoot c (shrinkOp c s) b →
    getBase c (shrinkOp c s) b = getBase c s (originalRoot c s b)
theorem contract_roots (wf : WellFormed c s) (p : ForestPartition c s)
    (part : ForestPartition c (shrinkOp c s)) (lengthBound : shL c s ≤ c.N)
    (oldFree : gBpar s (contractedId c s) = 2*c.N)
    (roots : ∀ j < shL c s, liveNode c s (shKid c s j) ∧ gBpar s (shKid c s j) = 2*c.N)
    (ancestorRoot : ForestRoot c s (shLca c s)) (even : gLabel s (shLca c s) = 1) :
    RootCorrespondence c s := by
  let id := contractedId c s
  have room := forest_free_slot wf.1.hN p.toBlossomForest
  have lift {b} (hr : ForestRoot c (shrinkOp c s) b) (ne : b ≠ id) : ForestRoot c s b := by
    obtain ⟨x,hx⟩ := part.nonempty _ hr.1
    rw [← topBlock_vertices part hr.1 hr.2] at hx
    obtain ⟨bound,hb⟩ := mem_filter.mp hx
    have small := mem_range.mp bound
    have orig := forest_top_root p small
    have step := shrink_top wf room lengthBound oldFree (fun k hit => by
      obtain ⟨j,hj,rfl⟩ := hit; exact (roots j hj).2) small orig.1 orig.2.2
    rw [hb] at step
    split at step
    · omega
    · exact step ▸ orig.2
  constructor
  · grind only [originalRoot, contractedId]
  · intro b hb
    rw [shrink_label wf room (liveNode_bound hb.1)]
    unfold originalRoot
    split <;> simp [even]
  · intro b hb
    by_cases eq : b = id
    · subst b
      rw [show originalRoot c s id = shLca c s by simp [originalRoot,id]]
      exact (shrink_base_slot wf _ room).trans (ite_eq_left rfl)
    · rw [show originalRoot c s b = b by exact ite_eq_right eq]
      rcases (lift hb eq).1 with small | ⟨i,hi,rfl⟩
      · simp [getBase,small]
      · exact (shrink_base_slot wf _ (range_filter_bound hi)).trans
          (ite_eq_right (fun e => eq (congrArg (c.N+·) e)))
theorem shrink_labels (p : ForestPartition c s) (m : NodeMatch c s)
    (part : ForestPartition c (shrinkOp c s)) (nmatch : NodeMatch c (shrinkOp c s))
    (pr : PrimalState c (shrinkOp c s)) (lab : SearchLabels c s) (corr : RootCorrespondence c s) :
    SearchLabels c (shrinkOp c s) := by
  let out := shrinkOp c s
  let old := originalRoot c s
  have mb (b) (hr : ForestRoot c out b) : baseMate c out b = baseMate c s (old b) :=
    congrArg (gMatch s) (corr.base b hr)
  constructor
  · intro b hb
    rw [corr.label b hb]; exact lab.bound _ (corr.live b hb)
  · intro b hb free
    rw [corr.label b hb]; exact lab.exposed _ (corr.live b hb) (mb b hb ▸ free)
  · intro b hb hm
    let d := mateRoot c out b
    obtain ⟨hr,_,base,_⟩ := baseMate_outside part nmatch pr hb hm
    have y := (corr.base d hr).symm.trans (base.trans (mb b hb))
    have oldD := corr.live d hr
    have mem := (m (old d) oldD.1).1
    rw [← topBlock_vertices p oldD.1 oldD.2,y] at mem
    have target : mateRoot c s (old b) = old d := (mem_filter.mp mem).2
    change gLabel out d = _
    rw [corr.label d hr,corr.label b hb]
    change gLabel s (old d) = _
    rw [← target]
    exact lab.partner _ (corr.live b hb) (mb b hb ▸ hm)
structure SearchDescent (c : Ctx) (s : State) (weight : ℕ → ℕ) : Prop where
  rootEven : ∀ b, markedRoot c s b → treeParent c s b = 2*c.N → gLabel s b = 1
  descends : ∀ b, markedRoot c s b → treeParent c s b ≠ 2*c.N →
    markedRoot c s (treeParent c s b) ∧ weight (treeParent c s b) < weight b ∧
    (gLabel s b = 1 ↔ gLabel s (treeParent c s b) = 2)
private noncomputable def searchHeight {c : Ctx} {s : State} {weight : ℕ → ℕ} (d : SearchDescent c s weight)
    (b : ℕ) : ℕ := by
  classical
  exact if h : markedRoot c s b ∧ treeParent c s b ≠ 2*c.N then
    searchHeight d (treeParent c s b)+1 else 0
termination_by weight b
decreasing_by exact (d.descends b h.1 h.2).2.1
theorem ranked_of_descent {w : ℕ → ℕ} (d : SearchDescent c s w) :
    ∃ H, RankedSearch c s H := by
  classical
  let H := searchHeight d
  have endH {b} (root : treeParent c s b = 2*c.N) : H b = 0 := by
    dsimp only [H]; rw [searchHeight]; simp [root]
  have edgeH {b} (mark : markedRoot c s b) (par : treeParent c s b ≠ 2*c.N) :
      H b = H (treeParent c s b)+1 := by
    unfold H; rw [searchHeight]; simp [dite_eq_left (And.intro mark par)]
  have parity (b) (mark : markedRoot c s b) : gLabel s b = 1 ↔ H b%2 = 0 := by
    induction h : w b using Nat.strong_induction_on generalizing b with
    | ind n ih =>
      by_cases stop : treeParent c s b = 2*c.N
      · simp [endH stop,d.rootEven b mark stop]
      · obtain ⟨ok,less,flip⟩ := d.descends b mark stop
        have prior := ih _ (h ▸ less) _ ok rfl
        rw [edgeH mark stop,flip]
        rcases ok.2 with even | odd <;> (simp_all <;> omega)
  refine ⟨H,?_,?_,parity⟩
  · grind only
  · grind only [treeParent, d.descends]
theorem contract_ranked {H : ℕ → ℕ}
    (p : ForestPartition c s) (part : ForestPartition c (shrinkOp c s))
    (m : NodeMatch c s) (nm : NodeMatch c (shrinkOp c s)) (np : PrimalState c (shrinkOp c s))
    (r : RankedSearch c s H) (corr : RootCorrespondence c s) (even : gLabel s (shLca c s) = 1)
    (edgeBound : ∀ b, ForestRoot c s b → gLabel s b = 2 → gParU s b < c.N)
    (lift : ∀ x < c.N, let d := topOf c (shrinkOp c s) x
      H (originalRoot c s d) ≤ H (topOf c s x) ∧
        (gLabel s (topOf c s x) = 1 → gLabel (shrinkOp c s) d = 1)) :
    ∃ H', RankedSearch c (shrinkOp c s) H' := by
  let out := shrinkOp c s
  let orig := originalRoot c s
  let w := fun x => H (orig x)
  have oldM {x} (mark : markedRoot c out x) : markedRoot c s (orig x) :=
    ⟨corr.live x mark.1,corr.label x mark.1 ▸ mark.2⟩
  have sameMate {b} (hr : ForestRoot c out b) : baseMate c out b = baseMate c s (orig b) :=
    congrArg (gMatch s) (corr.base b hr)
  have oddCase {b} (mark : markedRoot c out b) (lab : gLabel out b = 2) :
      let q := treeParent c out b
      markedRoot c out q ∧ w q < w b ∧ gLabel out q = 1 := by
    have oldLab : gLabel s (orig b) = 2 := (corr.label b mark.1).symm.trans lab
    have ne : b ≠ contractedId c s := by
      intro eq
      have asL : orig b = shLca c s := ite_eq_left eq
      rw [asL,even] at oldLab; contradiction
    have id : orig b = b := ite_eq_right ne
    rw [id] at oldLab
    have rb : ForestRoot c s b := id ▸ corr.live b mark.1
    have old : markedRoot c s b := ⟨rb,Or.inr oldLab⟩
    let x := gParU s b
    have xb : x < c.N := edgeBound b rb oldLab
    have par0 : treeParent c s b = topOf c s x := by simp [treeParent,oldLab,x]
    have par1 : treeParent c out b = topOf c out x := by simp [treeParent,lab,x]; rfl
    obtain ⟨level,flip⟩ := r.odd_parent old oldLab
    have smaller := (lift x xb).1
    have current := (lift x xb).2 (par0 ▸ flip)
    rw [par0] at level
    rw [par1]
    refine ⟨⟨(forest_top_root part xb).2,Or.inl current⟩,?_,current⟩
    change H (originalRoot c s (topOf c (shrinkOp c s) x)) < H (orig b)
    rw [id]; omega
  apply ranked_of_descent (w := w)
  constructor
  · intro b mark stop
    rcases mark.2 with yes | odd
    · exact yes
    · have bounded := liveNode_bound (oddCase mark odd).1.1.1
      change treeParent c out b = 2*c.N at stop
      omega
  · intro b mark nonroot
    rcases mark.2 with lab | lab
    · change gLabel out b = 1 at lab
      have eq1 := even_parent_pair_eq c out b lab
      have matched : baseMate c out b < c.N := by by_contra no; exact nonroot (eq1.trans (ite_eq_right no))
      rw [ite_eq_left matched] at eq1
      let d := mateRoot c out b
      obtain ⟨dr,_,db,_⟩ := baseMate_outside part nm np mark.1 matched
      have y := (corr.base d dr).symm.trans (db.trans (sameMate mark.1))
      have d0 := corr.live d dr
      have dv := (m (orig d) d0.1).1
      rw [← topBlock_vertices p d0.1 d0.2,y] at dv
      have oldLab : gLabel s (orig b) = 1 := (corr.label b mark.1).symm.trans lab
      have small : baseMate c s (orig b) < c.N := sameMate mark.1 ▸ matched
      have eq0 : treeParent c s (orig b) = orig d := by
        have md : mateRoot c s (orig b) = orig d := (mem_filter.mp dv).2
        have small' : gMatch s (getBase c s (orig b)) < c.N := small
        simpa [treeParent,oldLab,small',mateRoot,baseMate] using md
      have de := liveNode_bound d0.1
      have pos : 0 < H (orig b) := by
        by_contra! zero
        have e := (r.endAt _ (oldM mark)).mp (show H (orig b) = 0 by omega)
        change orig d < 2*c.N at de
        omega
      obtain ⟨sr,level⟩ := r.next _ (oldM mark) pos
      have ep := (r.evenLabel _ (oldM mark)).mp oldLab
      have dd : gLabel s (orig d) = 2 := by
        rw [← eq0]
        rcases sr.2 with bad | good
        · have e := (r.evenLabel _ sr).mp bad; omega
        · exact good
      have nextLab := (corr.label d dr).trans dd
      rw [eq0] at level
      rw [eq1]
      exact ⟨⟨dr,Or.inr nextLab⟩,Nat.lt_of_succ_le level.le,⟨fun _ => nextLab,fun _ => lab⟩⟩
    · obtain ⟨valid,smaller,parentLab⟩ := oddCase mark lab
      refine ⟨valid,smaller,?_⟩
      change gLabel out b = 1 ↔ gLabel out (treeParent c out b) = 2
      rw [lab,parentLab]; decide
section
variable {H : ℕ → ℕ} (wf : WellFormed c s) (p : ForestPartition c s)
include wf p
theorem contract_lift (lengthBound : shL c s ≤ c.N)
    (oldFree : gBpar s (contractedId c s) = 2*c.N)
    (roots : ∀ j < shL c s, liveNode c s (shKid c s j) ∧ gBpar s (shKid c s j) = 2*c.N)
    (shallow : ∀ j < shL c s, H (shLca c s) ≤ H (shKid c s j)) (x : ℕ) (hx : x < c.N) :
    let d := topOf c (shrinkOp c s) x
    H (originalRoot c s d) ≤ H (topOf c s x) ∧ (gLabel s (topOf c s x) = 1 → gLabel (shrinkOp c s) d = 1) := by
  let old := topOf c s x
  let b := freeSlot c s
  let id := contractedId c s
  have room : b < c.N := forest_free_slot wf.1.hN p.toBlossomForest
  have depth := forest_top_root p hx
  have rb := depth.2
  have step := shrink_top wf room lengthBound oldFree (fun k hit => by
    obtain ⟨j,hj,rfl⟩ := hit; exact (roots j hj).2) hx depth.1 rb.2
  dsimp only
  rw [step]
  split
  · rename_i hit
    obtain ⟨j,hj,eq⟩ := (shrink_child_found wf room lengthBound _).mp hit
    rw [show originalRoot c s id = shLca c s from ite_eq_left rfl]
    refine ⟨eq ▸ shallow j hj,fun _ => ?_⟩
    have bound : id < 2*c.N := by dsimp [id,contractedId]; change freeSlot c s < c.N at room; omega
    rw [shrink_label wf room bound,ite_eq_left rfl]
  · have ne : old ≠ id := by
      rcases rb.1 with small | ⟨i,hi,eq⟩
      · dsimp [id,contractedId]; omega
      · intro e
        have same : i = b := Nat.add_left_cancel (eq.symm.trans e)
        have flag := (mem_filter.mp hi).2
        rw [same,(freeSlot_empty room)] at flag; contradiction
    rw [show originalRoot c s old = old from ite_eq_right ne]
    refine ⟨le_rfl,fun h => ?_⟩
    rw [shrink_label wf room (liveNode_bound rb.1),ite_eq_right ne]
    exact h
end
def edgeState (c : Ctx) (s : State) : State :=
  let first := {s with reg := update s.reg rSaveU (tightU c s)}
  {first with reg := update first.reg rSaveV (tightV c first)}
theorem tightEdge_choice (c : Ctx) (s : State) :
    tightEdgeOp c s = (if gLabel s (topOf c s (tightV c s)) = 0 then growOp c (edgeState c s)
    else if rootOf c s (topOf c s (tightU c s)) = rootOf c s (topOf c s (tightV c s))
    then shrinkOp c (edgeState c s) else augmentOp c (edgeState c s)) := by
  let t := edgeState c s
  change (if decide (gLabel s (topOf c s (tightV c s)) = 0) then growOp c t
    else if !(decide (rootOf c s (topOf c s (tightU c s)) = rootOf c s (topOf c s (tightV c s))))
    then augmentOp c t else shrinkOp c t) = _
  by_cases fresh : gLabel s (topOf c s (tightV c s)) = 0 <;>
    by_cases same : rootOf c s (topOf c s (tightU c s)) = rootOf c s (topOf c s (tightV c s)) <;>
    simp [t,fresh,same]
theorem edgeState_wf (wf : WellFormed c s) : WellFormed c (edgeState c s) := by
  have op := (setReg rSaveU cpt_tightU).comp (setReg rSaveV cpt_tightV)
  exact (op.preserves wf)
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
theorem member_top (p : ForestPartition c s)
    {b x : ℕ} (hl : liveNode c s b) (mem : x ∈ nodeVertices c s b) :
    topOf c s b = topOf c s x := by
  let f := topStep c s
  obtain ⟨k,atB⟩ := member_reaches_node p x b hl mem
  have rt := (forest_top_root p (range_filter_bound mem)).2.2
  have fix : f (topOf c s x) = topOf c s x := by simp [f,topStep,rt]
  change f^[c.N] b = topOf c s x
  rw [← atB,← iterate_add_apply,Nat.add_comm c.N,iterate_add_apply]
  exact iterate_fixed fix _
theorem cross_separated (p : ForestPartition c s) {u v : ℕ}
    (ne : topOf c s u ≠ topOf c s v) {i : ℕ} (hi : i ∈ activeSlots c s)
    (um : u ∈ blossomVertices c s i) : v ∉ blossomVertices c s i := by
  intro vm
  rw [← vertices_of_slot] at um vm
  have live : liveNode c s (c.N+i) := Or.inr ⟨i,hi,rfl⟩
  exact ne ((member_top p live um).symm.trans (member_top p live vm))
def vertexPrice (c : Ctx) (s : State) (v : ℕ) : ℤ := (gY s v : ℤ)-c.offset
theorem cross_price (p : ForestPartition c s) {u v : ℕ}
    (ne : topOf c s u ≠ topOf c s v) :
    stateSlack c s u v = vertexPrice c s u + vertexPrice c s v - gWe c s u v := by
  unfold stateSlack dualSlack
  rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (fun h => cross_separated p ne hi h.1 h.2)),add_zero]
  rfl
def labelChange (delta lab : ℕ) : ℤ := if lab=1 then -(delta : ℤ) else if lab=2 then delta else 0
def vertexChange (c : Ctx) (s : State) (v : ℕ) := labelChange (deltaVal c s) (gLabel s (topOf c s v))
def slotChange (c : Ctx) (s : State) (i : ℕ) : ℤ :=
  if isTop c s (c.N+i) then -2 * labelChange (deltaVal c s) (gLabel s (c.N+i)) else 0
end
section
open DSL Codec Math DualBudget
variable {c : Ctx} {s : State}
structure PriceBounds (c : Ctx) (s : State) (A : ℕ) : Prop where
  vertex : ∀ u < c.N, -(A : ℤ) ≤ vertexPrice c s u ∧ vertexPrice c s u ≤ A
  blossom : ∀ i < c.N, gBz s i ≤ 2*A
  weight : ∀ u < c.N, ∀ v < c.N, gWe c s u v ≤ A
theorem encoded_price (c : Ctx) (s : State) (v : ℕ) :
    gY s v = encodeY c.offset (vertexPrice c s v) := by
  simp [encodeY,vertexPrice]
section
variable {A : ℕ} (valid : CtxValid c) (bounds : PriceBounds c s A) (room : 8*A ≤ c.offset)
include valid bounds room
theorem bounded_slack {u v : ℕ} (hu : u < c.N) (hv : v < c.N) :
    slackShifted c s u v = (vertexPrice c s u + vertexPrice c s v - gWe c s u v).toNat := by
  unfold slackShifted
  have hb := valid.hB
  rw [encoded_price c s u,encoded_price c s v,valid.twoOffset_eq,modulus_eq c (by omega)]
  exact slack_exact (pow_pos (by decide) _) room (bounds.weight _ hu _ hv) (bounds.vertex _ hu) (bounds.vertex _ hv)
theorem bounded_delta (run : hasDelta c s = true) : deltaVal c s ≤ 2*A := by
  apply candidate_le
  rcases delta_attained run with ⟨u,hu,v,hv,_,eq⟩ | ⟨i,hi,_,eq⟩
  · left
    refine ⟨vertexPrice c s u,vertexPrice c s v,gWe c s u v,(bounds.vertex u hu).2,(bounds.vertex v hv).2,?_⟩
    rw [eq,deltaEdgeVal,bounded_slack valid bounds room hu hv]
    split <;> omega
  · exact Or.inr ⟨_,bounds.blossom i hi,eq.le⟩
theorem dual_price_change (run : hasDelta c s = true)
    {v : ℕ} (hv : v < c.N) : vertexPrice c (dualUpdateOp c s) v = vertexPrice c s v + vertexChange c s v := by
  have step := bounded_delta valid bounds room run
  have value := bounds.vertex v hv
  have read := dual_vertex_exact valid run hv (encoded_price c s v) room value step
  change (gY (dualUpdateOp c s) v : ℤ) - c.offset = _
  rw [read]
  unfold vertexChange labelChange
  split_ifs <;> rw [encodeY_cast (by omega)] <;> omega
theorem dual_slot_change (run : hasDelta c s = true)
    {i : ℕ} (hi : i < c.N) : (gBz (dualUpdateOp c s) i : ℤ) = gBz s i + slotChange c s i := by
  have step := bounded_delta valid bounds room run
  have hb := valid.hB
  have cap := valid.twoN_lt
  have word := modulus_eq c (by omega)
  obtain ⟨twice,plus,minus⟩ := blossom_update_exact (O := c.offset) (pow_pos (by decide) _)
    room (bounds.blossom _ hi) step
  rw [(dual_blossom_word run valid hi),word]
  unfold slotChange labelChange
  by_cases top : isTop c s (c.N+i) = true
  · by_cases even : gLabel s (c.N+i) = 1
    · grind only
    · by_cases odd : gLabel s (c.N+i) = 2
      · have id : (c.N+i)%2^c.B = c.N+i := mod_eq_of_lt (by omega)
        have h := minus (delta_le_blossom hi (by simp [isOddTopBloss,id,top,odd]))
        grind only
      · simp [top,even,odd]
  · simp [top]
end
theorem dual_slack_change {A : ℕ} (valid : CtxValid c) (p : ForestPartition c s)
    (bounds : PriceBounds c s A) (room : 8*A ≤ c.offset) (run : hasDelta c s = true)
    {u v : ℕ} (hu : u < c.N) (hv : v < c.N) (diff : u ≠ v) :
    stateSlack c (dualUpdateOp c s) u v = if topOf c s u = topOf c s v then stateSlack c s u v
      else stateSlack c s u v + vertexChange c s u + vertexChange c s v := by
  let out := dualUpdateOp c s
  have frame : activeSlots c out = activeSlots c s ∧ blossomVertices c out = blossomVertices c s ∧
      gWe c out = gWe c s := by simp [out,dualUpdateOp,run]; exact ⟨rfl,rfl,rfl⟩
  have geometric_adjustment : dualSlack (fun x => vertexPrice c s x + vertexChange c s x) (activeSlots c s) (blossomVertices c s) (fun i => (gBz s i : ℤ) + slotChange c s i) (gWe c s) u v = if topOf c s u = topOf c s v then stateSlack c s u v else stateSlack c s u v + vertexChange c s u + vertexChange c s v := by
    by_cases same : topOf c s u = topOf c s v
    · rw [ite_eq_left same]
      let b := topOf c s u
      have root : ForestRoot c s b := (forest_top_root p hu).2
      have ub : u ∈ nodeVertices c s b := top_contains_vertex p hu
      have vb : v ∈ nodeVertices c s b := by
        change v ∈ nodeVertices c s (topOf c s u)
        rw [same]; exact top_contains_vertex p hv
      rcases root.1 with single | ⟨i,hi,eq⟩
      · rw [singleton_vertices single,mem_singleton] at ub vb
        omega
      · rw [eq,vertices_of_slot] at ub vb
        apply internal_slack_unchanged _ _ _ _ _ _ _ hi ⟨ub,vb⟩
        · grind only [isTop, isTop_root, topOf, slotChange, vertexChange]
        · intro j hj diff uj _
          unfold slotChange
          by_cases jt : isTop c s (c.N+j) = true
          · simp [isTop,show ¬ c.N+j < c.N by omega,and_eq_true] at jt
            have jr : ForestRoot c s (c.N+j) := ⟨Or.inr ⟨j,hj,rfl⟩,jt.2⟩
            rw [← vertices_of_slot,← topBlock_vertices p jr.1 jr.2] at uj
            have jEq := (mem_filter.mp uj).2
            change topOf c s u = c.N+i at eq
            omega
          · exact ite_eq_right jt
    · rw [ite_eq_right same]
      solve_by_elim [crossing_slack_update, cross_separated]
  rw [← geometric_adjustment]
  change vertexPrice c out u + vertexPrice c out v +
    (∑ i ∈ activeSlots c out, if u ∈ blossomVertices c out i ∧ v ∈ blossomVertices c out i then (gBz out i : ℤ) else 0) -
      (gWe c out u v : ℤ) = _
  rw [frame.1,frame.2.1,frame.2.2,show vertexPrice c out u = _ from dual_price_change valid bounds room run hu,
    show vertexPrice c out v = _ from dual_price_change valid bounds room run hv]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [show (gBz out i : ℤ) = _ from dual_slot_change valid bounds room run (range_filter_bound hi)]
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
structure GraphShape (c : Ctx) (s : State) : Prop where
  reverse : ∀ u < c.N, ∀ v < c.N, gAdj c s u v = 1 → gAdj c s v u = 1
  weight : ∀ u < c.N, ∀ v < c.N, gWe c s u v = gWe c s v u
  noLoop : ∀ u < c.N, gAdj c s u u ≠ 1
  evenWeight : ∀ u < c.N, ∀ v < c.N, Even (gWe c s u v)
theorem initial_graph_shape (n t len : ℕ) (a : EdgeTest n) (w : Weights n)
    (ht : 1 ≤ t) (hn : 2*t ≤ n) : GraphShape (mkCtx n t len) (initialState n t len a w) := by
  have adj := @initial_adjacency n t len a w
  have wt := @initial_weight n t len a w
  constructor
  · intro u hu v hv e
    apply (adj ht hn hv hu).mpr
    obtain ⟨ub,vb,h | h | h⟩ := (adj ht hn hu hv).mp e
    · obtain ⟨un,vn,f | b⟩ := h
      · exact ⟨vb,ub,Or.inl ⟨vn,un,Or.inr f⟩⟩
      · exact ⟨vb,ub,Or.inl ⟨vn,un,Or.inl b⟩⟩
    · exact ⟨vb,ub,Or.inr (Or.inr ⟨h.2,h.1⟩)⟩
    · exact ⟨vb,ub,Or.inr (Or.inl ⟨h.2,h.1⟩)⟩
  · intro u hu v hv
    rw [wt ht hn hu hv,wt ht hn hv hu]
    unfold paddedWe; split_ifs <;> first | rfl | omega
  · intro u hu e
    obtain ⟨_,_,h | h | h⟩ := (adj ht hn hu hu).mp e
    · obtain ⟨_,_,h | h⟩ := h <;> exact (Nat.lt_irrefl _) h.1
    · omega
    · omega
  · intro u hu v hv
    rw [wt ht hn hu hv]; unfold paddedWe
    split_ifs <;> simp
variable {A : ℕ} (valid : CtxValid c) (p : ForestPartition c s)
include valid p
private theorem crossing_limit
    (pr : PrimalState c s) (bounds : PriceBounds c s A) (room : 8*A ≤ c.offset) {u v : ℕ}
    (hu : u < c.N) (hv : v < c.N) (adj : gAdj c s u v = 1) (diff : topOf c s u ≠ topOf c s v)
    (even : gLabel s (topOf c s u) = 1) (other : gLabel s (topOf c s v) = 0 ∨ gLabel s (topOf c s v) = 1) :
    0 ≤ stateSlack c s u v + vertexChange c s u + vertexChange c s v := by
  have active : hasDeltaEdge c s u v = true := by rcases other with h | h <;> simp [searchEdge,hasDeltaEdge,adj,even,Ne.symm diff,h]
  have bound : deltaVal c s ≤ deltaEdgeVal c s u v := by
    let h := active
    have hf := (hasDeltaFrom_iff c s u).2 ⟨v, hv, h⟩
    have he := (hasDeltaEdges_iff c s).2 ⟨u, hu, v, hv, h⟩
    have h1 : deltaEdges c s ≤ deltaFrom c s u :=
      ((minOverAux_spec c.N _ _ 0).2 ⟨u, hu, hf⟩).2 u hu hf
    have h2 : deltaFrom c s u ≤ deltaEdgeVal c s u v :=
      ((minOverAux_spec c.N _ _ 0).2 ⟨v, hv, h⟩).2 v hv h
    unfold deltaVal
    cases hasDeltaBloss c s <;> simp [he] <;> (try split_ifs) <;> omega
  have money := bounded_slack valid bounds room hu hv
  have nonneg := pr.feasible u hu v hv adj
  have truePrice := cross_price p diff
  unfold deltaEdgeVal at bound
  rcases other with eq | eq <;> (simp_all [vertexChange, labelChange] <;> omega)
theorem primal_dual_update (m : NodeMatch c s) (pr : PrimalState c s) (lab : SearchLabels c s)
    (graph : GraphShape c s) (bounds : PriceBounds c s A) (room : 8*A ≤ c.offset)
    (run : hasDelta c s = true) : PrimalState c (dualUpdateOp c s) := by
  have feasible (u) (hu : u < c.N) (v) (hv : v < c.N) (adj : gAdj c s u v = 1) :
      0 ≤ stateSlack c (dualUpdateOp c s) u v := by
    have diff : u ≠ v := by intro e; subst v; exact graph.noLoop u hu adj
    rw [dual_slack_change valid p bounds room run hu hv diff]
    split
    · exact pr.feasible u hu v hv adj
    rename_i cross
    have nonneg := pr.feasible u hu v hv adj
    let x := gLabel s (topOf c s u)
    let y := gLabel s (topOf c s v)
    have xb : x ≤ 2 := lab.bound _ (forest_top_root p hu).2
    have yb : y ≤ 2 := lab.bound _ (forest_top_root p hv).2
    by_cases a : x = 1
    · by_cases b : y = 2
      · change 0 ≤ stateSlack c s u v + labelChange (deltaVal c s) x + labelChange (deltaVal c s) y
        simp [a,b,labelChange]; omega
      · exact crossing_limit valid p pr bounds room hu hv adj cross a (show y = 0 ∨ y = 1 by omega)
    by_cases b : y = 1
    · by_cases z : x = 0
      · have rev := crossing_limit valid p pr bounds room hv hu (graph.reverse u hu v hv adj)
          (Ne.symm cross) b (Or.inl z)
        rw [cross_price p (Ne.symm cross),← graph.weight u hu v hv] at rev
        rw [cross_price p cross]; omega
      · have two : x=2 := by omega
        change 0 ≤ stateSlack c s u v + labelChange (deltaVal c s) x + labelChange (deltaVal c s) y
        simp [two,b,labelChange]; omega
    · change 0 ≤ stateSlack c s u v + labelChange (deltaVal c s) x + labelChange (deltaVal c s) y
      simp only [labelChange,ite_eq_right a,ite_eq_right b]; split_ifs <;> omega
  have tight (u) (hu : u < c.N) (hm : gMatch s u < c.N) :
      stateSlack c (dualUpdateOp c s) u (gMatch s u) = 0 := by
    have old := pr.tight u hu hm
    rw [dual_slack_change valid p bounds room run hu hm (Ne.symm (pr.mate u hu hm).1)]
    split
    · exact old
    rename_i cross
    let b := topOf c s u
    have rt := (forest_top_root p hu).2
    have base : u = getBase c s b := by
      by_contra no
      have inside := ((m b rt.1).2 u (top_contains_vertex p hu) no).1
      rw [← topBlock_vertices p rt.1 rt.2] at inside
      exact cross (mem_filter.mp inside).2.symm
    have h : baseMate c s b = gMatch s u := congrArg (gMatch s) base.symm
    have pair := lab.partner _ rt (h ▸ hm)
    change gLabel s (topOf c s (baseMate c s b)) = _ at pair
    rw [h] at pair
    rw [old]
    change 0 + labelChange (deltaVal c s) (gLabel s b) +
      labelChange (deltaVal c s) (gLabel s (topOf c s (gMatch s u))) = 0
    rw [pair]
    have bound := lab.bound b rt
    generalize gLabel s b = l at *
    interval_cases l <;> simp [labelChange,partnerLabel]
  unfold dualUpdateOp at feasible tight ⊢
  simp [run] at feasible tight ⊢
  exact { pr with feasible := feasible, tight := tight }
end
section
open DSL Codec Math DualBudget
variable {c : Ctx} {s : State}
structure PhaseParity (c : Ctx) (s : State) (q : ℤ) : Prop where
  blossom : ∀ i < c.N, Even (gBz s i)
  marked : ∀ u < c.N, gLabel s (topOf c s u) ≠ 0 → vertexPrice c s u % 2 = q%2
theorem parity_after_dual {q : ℤ} {A : ℕ} (valid : CtxValid c)
    (old : PhaseParity c s q) (labels : SearchLabels c s) (p : ForestPartition c s)
    (bd : PriceBounds c s A) (room : 8*A ≤ c.offset) (run : hasDelta c s = true) :
    PhaseParity c (dualUpdateOp c s) (q+deltaVal c s) := by
  have same (v) : gLabel (dualUpdateOp c s) (topOf c (dualUpdateOp c s) v) = gLabel s (topOf c s v) := by
    simp [dualUpdateOp,run]; rfl
  constructor
  · intro i hi
    obtain ⟨k,h⟩ := old.blossom i hi
    have z := dual_slot_change valid bd room run hi
    rw [Nat.even_iff]
    unfold slotChange labelChange at z
    split_ifs at z <;> omega
  · intro u hu marked
    rw [same] at marked
    have par := old.marked u hu marked
    have small := labels.bound _ (forest_top_root p hu).2
    rw [dual_price_change valid bd room run hu]
    unfold vertexChange labelChange
    split_ifs <;> omega
theorem dual_price_bounds {A : ℕ} (valid : CtxValid c)
    (bd : PriceBounds c s A) (room : 8*A ≤ c.offset) (run : hasDelta c s = true) :
    PriceBounds c (dualUpdateOp c s) (4*A) := by
  have step := bounded_delta valid bd room run
  constructor
  · intro u hu
    have old := bd.vertex u hu
    rw [dual_price_change valid bd room run hu]
    unfold vertexChange labelChange
    split_ifs <;> omega
  · intro i hi
    have z := dual_slot_change valid bd room run hi
    have old := bd.blossom i hi
    unfold slotChange labelChange at z
    split_ifs at z <;> omega
  · intro u hu v hv
    have bound := bd.weight u hu v hv
    have same : gWe c (dualUpdateOp c s) u v = gWe c s u v := by simp [dualUpdateOp,run]; rfl
    rw [same]; omega
theorem dual_next_progress {A : ℕ} {q : ℤ} (wf : WellFormed c s)
    (p : ForestPartition c s) (pr : PrimalState c s) (shape : GraphShape c s)
    (parity : PhaseParity c s q) (bd : PriceBounds c s A) (room : 8*A ≤ c.offset)
    (run : hasDelta c s = true) (old : ¬structuralMove c s) :
    structuralMove c (dualUpdateOp c s) ∧ phaseRank c (dualUpdateOp c s) < phaseRank c s := by
  have hb := wf.1.hB
  have word := modulus_eq c (by omega)
  have step := bounded_delta wf.1 bd room run
  have sum (u) (hu : u < c.N) (v) (hv : v < c.N) : gY s u + gY s v < 2^c.B := by
    have up := (bd.vertex u hu).2
    have vp := (bd.vertex v hv).2
    have pos : 0 < c.offset := pow_pos (by decide) _
    unfold vertexPrice at up vp; omega
  have under (u) (hu : u < c.N) : deltaVal c s ≤ gY s u := by
    have lower := (bd.vertex u hu).1
    unfold vertexPrice at lower; omega
  have move := dual_makes_move wf.1 run sum (fun u hu _ => under u hu) (by
    intro u hu v hv e ev
    simp [searchEdge,hasDeltaEdge,and_eq_true] at e
    have up := parity.marked u hu (by rw [e.1.1.2]; decide)
    have vp := parity.marked v hv (by rw [ev]; decide)
    obtain ⟨a,wa⟩ := shape.evenWeight u hu v hv
    have ok := pr.feasible u hu v hv e.1.1.1
    rw [cross_price p (Ne.symm e.1.2)] at ok
    rw [Nat.even_iff,bounded_slack wf.1 bd room hu hv]
    omega) (fun i hi _ => parity.blossom i hi) (fun i hi => by
      have bound := bd.blossom i hi
      have pos : 0 < c.offset := pow_pos (by decide) _
      omega)
  have dual_rank_decreases : phaseRank c (dualUpdateOp c s) < phaseRank c s := by
    obtain ⟨t,l,_,_,_,a,b⟩ := dual_frame run
    have out : outsideEven c (dualUpdateOp c s) = outsideEven c s := by simp only [outsideEven, t, l]
    have pen : pendingBlossoms c (dualUpdateOp c s) = pendingBlossoms c s := by simp only [pendingBlossoms,a,b,out]
    simp [phaseRank, out, pen, move, old]
  exact ⟨move,dual_rank_decreases⟩
def TightPair (c : Ctx) (s : State) (u v : ℕ) := gAdj c s u v = 1 ∧ stateSlack c s u v = 0
structure CycleLinks (c : Ctx) (s : State) : Prop where
  oddLength : ∀ b ∈ activeSlots c s, Odd (gBlen s b)
  edges : ∀ b ∈ activeSlots c s, ∀ i < gBlen s b, let u := gBedgeU c s b i; let v := gBedgeV c s b i
    u ∈ nodeVertices c s (gBkids c s b i) ∧
    v ∈ nodeVertices c s (gBkids c s b (nextCycleChild (gBlen s b) i)) ∧ TightPair c s u v
  base : ∀ b ∈ activeSlots c s, getBase c s (c.N+b) = getBase c s (gBkids c s b 0)
  paired : ∀ b ∈ activeSlots c s, ∀ i < gBlen s b, i%2 = 1 →
    gBedgeU c s b i = getBase c s (gBkids c s b i) ∧
    gBedgeV c s b i = getBase c s (gBkids c s b (i+1)) ∧ gMatch s (gBedgeU c s b i) = gBedgeV c s b i
theorem initial_links (n t len : ℕ) (a : EdgeTest n) (w : Weights n) :
    CycleLinks (mkCtx n t len) (initialState n t len a w) := by
  let c := mkCtx n t len
  have void (b) (h : b ∈ activeSlots c (initialState n t len a w)) : False := by
    have yes := (mem_filter.mp h).2
    change (replicate c.N 0).getD b 0 = 1 at yes
    simp [getD] at yes
  exact ⟨fun b h => (void b h).elim,fun b h => (void b h).elim,
    fun b h => (void b h).elim,fun b h => (void b h).elim⟩
theorem tightPair_symm (graph : GraphShape c s) {u v : ℕ}
    (hu : u < c.N) (hv : v < c.N) (edge : TightPair c s u v) : TightPair c s v u := by
  refine ⟨graph.reverse u hu v hv edge.1,?_⟩
  simpa only [stateSlack,dualSlack,add_comm ((gY s u : ℤ)-c.offset) ((gY s v : ℤ)-c.offset),
    and_comm,graph.weight u hu v hv] using edge.2
theorem tight_pair_parity (graph : GraphShape c s)
    (evenZ : ∀ i < c.N, Even (gBz s i)) {u v : ℕ} (hu : u < c.N) (hv : v < c.N)
    (pair : TightPair c s u v) : vertexPrice c s u % 2 = vertexPrice c s v % 2 := by
  let term := fun i => if u ∈ blossomVertices c s i ∧ v ∈ blossomVertices c s i then (gBz s i : ℤ) else 0
  have all (i) (hi : i ∈ activeSlots c s) : Even (term i) := by
    dsimp only [term]; split
    · obtain ⟨k,h⟩ := evenZ _ (range_filter_bound hi)
      exact ⟨k,by omega⟩
    · exact ⟨0,rfl⟩
  have sum := by
    have gen (S : Finset ℕ) (terms : ∀ i ∈ S, Even (term i)) : Even (∑ i ∈ S, term i) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S miss ih =>
        exact?
    exact gen _ all
  obtain ⟨z,hz⟩ := sum
  obtain ⟨w,hw⟩ := graph.evenWeight u hu v hv
  have tight := pair.2
  change vertexPrice c s u + vertexPrice c s v + (∑ i ∈ activeSlots c s, term i) - gWe c s u v = 0 at tight
  omega
theorem component_parity (p : ForestPartition c s) (links : CycleLinks c s)
    (graph : GraphShape c s) (evenZ : ∀ i < c.N, Even (gBz s i))
    (b : ℕ) (live : liveNode c s b) (x y : ℕ) (hx : x ∈ nodeVertices c s b) (hy : y ∈ nodeVertices c s b) :
    vertexPrice c s x % 2 = vertexPrice c s y % 2 := by
  rcases live with small | ⟨i,hi,rfl⟩
  · rw [singleton_vertices small,mem_singleton] at hx hy
    rw [hx,hy]
  · let L := gBlen s i
    let child := gBkids c s i
    have ib := range_filter_bound hi
    have smaller (j) (hj : j < L) : (nodeVertices c s (child j)).card < (nodeVertices c s (c.N+i)).card := by
      have par := p.childParent i hi j hj
      have step : topStep c s (child j) = c.N+i := by simp [topStep,child,par,show c.N+i < 2*c.N by omega]
      have inc := (forest_parent_grows p (p.childrenLive i hi j hj) (by omega)).2
      rw [step] at inc
      exact card_lt_card inc
    have uniform (j) (hj : j < L) (u v) (um : u ∈ nodeVertices c s (child j)) (vm : v ∈ nodeVertices c s (child j)) :
        vertexPrice c s u % 2 = vertexPrice c s v % 2 := by
      have lt := smaller j hj
      exact component_parity p links graph evenZ _ (p.childrenLive i hi j hj) u v um vm
    have pos : 0 < L := by have := (p.length i hi).1; dsimp [L]; omega
    obtain ⟨start,mem⟩ := p.nonempty _ (p.childrenLive i hi 0 pos)
    have path (j) (hj : j < L) (v) (vm : v ∈ nodeVertices c s (child j)) :
        vertexPrice c s start % 2 = vertexPrice c s v % 2 := by
      induction j generalizing v with
      | zero => exact uniform 0 hj _ _ mem vm
      | succ j ih =>
        obtain ⟨a,d,e⟩ := links.edges i hi j (by omega)
        rw [show nextCycleChild L j = j+1 by simp [nextCycleChild,hj]] at d
        have cross := tight_pair_parity graph evenZ (range_filter_bound a)
          (range_filter_bound d) e
        grind only
    rw [p.parts i hi] at hx hy
    obtain ⟨j,hj,jx⟩ := mem_biUnion.mp hx
    obtain ⟨k,hk,ky⟩ := mem_biUnion.mp hy
    exact (path j (mem_range.mp hj) _ jx).symm.trans (path k (mem_range.mp hk) _ ky)
termination_by (nodeVertices c s b).card
theorem initial_prices (n t : ℕ) (a : EdgeTest n) (w : Weights n)
    (ht : 1 ≤ t) (hn : 2*t ≤ n) :
    let len := (graphTape t a w).length
    let c := mkCtx n t len
    let s := initialState n t len a w
    PrimalState c s ∧ PriceBounds c s (magnitude len 0) ∧ PhaseParity c s 0 ∧
      ∀ x < c.N, vertexPrice c s x = 2*(edgeTapeBound n a w : ℤ) := by
  intro len c s
  let W := edgeTapeBound n a w
  have wb := (tape_price_bounds n t a w).1
  have valid : CtxValid c := mkCtx_valid n t len ht hn
  have cap := offset_room n t len 0 (by omega)
  change 8*magnitude len 0 ≤ c.offset at cap
  have big := magnitude_initial len
  have modulus := modulus_eq c (by have := valid.hB; omega)
  have encoded (x) (hx : x < c.N) : gY s x = W+W+c.offset := by
    change ((List.range c.N).map (fun _ => ((W+W)%2^c.B+c.offset)%2^c.B)).getD x 0 = _
    simp [List.getD,hx,mod_eq_of_lt (show W+W < 2^c.B by omega),
      mod_eq_of_lt (show W+W+c.offset < 2^c.B by omega)]
  have primal := by
    have emptyMate (u) (hu : u < c.N) : gMatch s u = c.N := by
      change ((List.range c.N).map (fun _ => c.N)).getD u 0 = _
      simp [hu]
    have noneAct (i) (_ : i < c.N) : gAct s i = 0 := by
      change (replicate c.N 0).getD i 0 = 0
      simp [List.getD]
    have empty : activeSlots c s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i mem
      obtain ⟨ir,act⟩ := mem_filter.mp mem
      rw [noneAct i (mem_range.mp ir)] at act
      omega
    change PrimalState c s
    constructor
    · have noMatch : matchedVertices c s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u mem
        obtain ⟨ur,matched⟩ := mem_filter.mp mem
        rw [emptyMate _ (mem_range.mp ur)] at matched
        omega
      rw [noMatch]
      rfl
    · intro u hu hit; rw [emptyMate u hu] at hit; omega
    · exact fun u hu _ => emptyMate u hu
    · simp [empty]
    · simp [empty]
    · intro u hu v hv _
      have bd := padded_bound n t a w u v
      have weight : gWe c s u v = paddedWe n t a w u v := initial_weight n t len a w ht hn hu hv
      simp only [stateSlack, dualSlack, empty, Finset.sum_empty, add_zero, encoded u hu, encoded v hv, weight,
        Nat.cast_add]
      change paddedWe n t a w u v ≤ 2*W at bd
      omega
    · intro u hu hit; rw [emptyMate u hu] at hit; omega
  have price (x) (hx : x < c.N) : vertexPrice c s x = 2*(W : ℤ) := by
    rw [vertexPrice,encoded x hx,Nat.cast_add,Nat.cast_add]; ring
  have zero (i) : gBz s i = 0 := by change (replicate c.N 0).getD i 0 = 0; simp [List.getD]
  refine ⟨primal,⟨fun u hu => by rw [price u hu]; omega,fun i _ => by rw [zero]; omega,?_⟩,
    ⟨fun i _ => by rw [zero]; exact ⟨0,rfl⟩,fun u hu _ => by rw [price u hu]; omega⟩,price⟩
  intro u hu v hv
  rw [show gWe c s u v = _ from initial_weight n t len a w ht hn hu hv]
  have b := padded_bound n t a w u v
  omega
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
def ExposedResidue (c : Ctx) (s : State) (q : ℤ) := ∀ u < c.N,
  gMatch s u = c.N → vertexPrice c s u % 2 = q%2
private theorem parity_at_root (p : ForestPartition c s) (links : CycleLinks c s)
    (graph : GraphShape c s) (evenZ : ∀ i < c.N, Even (gBz s i)) {u v : ℕ} (hu : u < c.N)
    (hv : v < c.N) (same : topOf c s u = topOf c s v) : vertexPrice c s u%2 = vertexPrice c s v%2 := by
  have within := top_contains_vertex p hv
  rw [← same] at within
  exact component_parity p links graph evenZ _ (forest_top_root p hu).2.1 _ _ (top_contains_vertex p hu) within
section
variable {q : ℤ} (p : ForestPartition c s) (m : NodeMatch c s)
include p m
theorem phaseStart_parity
    (links : CycleLinks c s) (graph : GraphShape c s) (evenZ : ∀ i < c.N, Even (gBz s i))
    (free : ExposedResidue c s q) : PhaseParity c (phaseSearchStart c s) q := by
  refine ⟨evenZ,?_⟩
  intro u hu mark
  let b := topOf c s u
  have root := (forest_top_root p hu).2
  change gLabel (phaseSearchStart c s) b ≠ 0 at mark
  rw [phaseStart_label b root] at mark
  have unmatched : baseMate c s b = c.N := by by_contra no; simp [no] at mark
  have base := (m b root.1).1
  exact (component_parity p links graph evenZ b root.1 _ _ (top_contains_vertex p hu) base).trans
    (free _ (range_filter_bound base) unmatched)
theorem parity_exposed
    (lab : SearchLabels c s) (par : PhaseParity c s q) : ExposedResidue c s q := by
  intro u hu free
  let b := topOf c s u
  have root := (forest_top_root p hu).2
  have eq : u = getBase c s b := by
    by_contra ne
    have inside := ((m b root.1).2 u (top_contains_vertex p hu) ne).1
    have bound := range_filter_bound inside
    omega
  have out := lab.exposed b root ((congrArg (gMatch s) eq.symm).trans free)
  apply par.marked u hu
  change gLabel s b ≠ 0
  omega
end
theorem parity_grow {q : ℤ} (wf : WellFormed c s) (p : ForestPartition c s)
    (m : NodeMatch c s) (pr : PrimalState c s) (lab : SearchLabels c s) (links : CycleLinks c s)
    (shape : GraphShape c s) (par : PhaseParity c s q)
    (hu : s.reg rSaveU < c.N) (hv : s.reg rSaveV < c.N) (source : gLabel s (topOf c s (s.reg rSaveU)) = 1)
    (entry : gLabel s (growEntry c s) = 0) (edge : TightPair c s (s.reg rSaveU) (s.reg rSaveV)) :
    PhaseParity c (growOp c s) q := by
  let a := growEntry c s
  let d := topOf c s (growMate c s)
  have ar := (forest_top_root p hv).2
  have base := (m a ar.1).1
  have baseSmall := range_filter_bound base
  have matched : growMate c s < c.N := lab.unlabelled_matched m pr ar entry
  have sourcePar := par.marked _ hu (by simp [source])
  have atEntry := (tight_pair_parity shape par.blossom hu hv edge).symm.trans sourcePar
  have atBase := (component_parity p links shape par.blossom a ar.1 _ _ base (top_contains_vertex p hv)).trans atEntry
  have mateEdge : TightPair c s (getBase c s a) (growMate c s) :=
    ⟨(pr.mate _ baseSmall matched).2.2,pr.tight _ baseSmall matched⟩
  have atMate := (tight_pair_parity shape par.blossom baseSmall matched mateEdge).symm.trans atBase
  refine ⟨par.blossom,?_⟩
  intro x hx mark
  let b := topOf c s x
  have br := (forest_top_root p hx).2
  change gLabel (growOp c s) b ≠ 0 at mark
  rw [grow_label wf (liveNode_bound br.1)] at mark
  by_cases bd : b=d
  · exact (parity_at_root p links shape par.blossom hx matched bd).trans atMate
  by_cases ba : b=a
  · exact (parity_at_root p links shape par.blossom hx hv ba).trans atEntry
  rw [ite_eq_right bd,ite_eq_right ba] at mark
  exact par.marked x hx mark
theorem selected_expansion (valid : CtxValid c) (hit : expSlot c s < c.N) :
    expSlot c s ∈ activeSlots c s ∧ ForestRoot c s (expandedId c s) ∧
    gLabel s (expandedId c s) = 2 ∧ gBz s (expSlot c s) = 0 := by
  let b := expSlot c s
  let id := c.N+b
  have cap := valid.twoN_lt
  have modId : (c.N+b)%2^c.B = id := mod_eq_of_lt (by change b < c.N at hit; omega)
  have big : ¬id < c.N := by dsimp [id]; omega
  have yes := (firstHit hit)
  change isExpSlot c s b = true at yes
  simp [isExpSlot,modId,isTop,big,and_eq_true] at yes
  have act : b ∈ activeSlots c s := mem_filter.mpr
    ⟨mem_range.mpr hit,by simpa [id] using yes.1.1.1.2⟩
  exact ⟨act,⟨Or.inr ⟨b,act,rfl⟩,yes.1.1.2⟩,yes.1.2,yes.2⟩
theorem expand_was_live (wf : WellFormed c s) {b : ℕ}
    (live : liveNode c (expandOp c s) b) : liveNode c s b := by
  rcases live with h | ⟨i,hi,rfl⟩
  · exact Or.inl h
  · simp [expand_slots wf] at hi
    exact Or.inr ⟨i,hi.2,rfl⟩
theorem expand_node_match (wf : WellFormed c s) (m : NodeMatch c s) :
    NodeMatch c (expandOp c s) := fun b hb => m b (expand_was_live wf hb)
theorem child_position (p : ForestPartition c s) {b j : ℕ}
    (active : b ∈ activeSlots c s) (hj : j < gBlen s b) :
    findKidPos c s b (gBkids c s b j) = j := by
  let pred := fun k => decide (k < gBlen s b) && decide (gBkids c s b k = gBkids c s b j)
  have small := lt_of_lt_of_le hj (p.length b active).2
  have atJ : pred j = true := by simp [pred,hj]
  have le := findFirstAux_le c.N pred
  have hit : findFirstAux c.N pred < c.N := by
    grind only [findFirstAux_spec c.N pred]
  have yes := (firstHit hit)
  simp [pred,and_eq_true] at yes
  exact p.distinct b active _ yes.1 j hj yes.2
theorem child_of_vertex (p : ForestPartition c s) {b v : ℕ}
    (active : b ∈ activeSlots c s) (inside : v ∈ nodeVertices c s (c.N+b)) :
    let j := findKidIdx c s b v
    j < gBlen s b ∧ v ∈ nodeVertices c s (gBkids c s b j) := by
  intro j
  rw [p.parts b active] at inside
  obtain ⟨i,ir,vm⟩ := mem_biUnion.mp inside
  have ih := mem_range.mp ir
  obtain ⟨vr,mem⟩ := mem_filter.mp vm
  let pred := fun k => decide (k < gBlen s b) && inVerts c s (gBkids c s b k) v
  have yes : pred i = true := by simp [pred,ih,mem]
  have max := findFirstAux_le c.N pred
  have hit : findFirstAux c.N pred < c.N := by
    grind only [findFirstAux_spec c.N pred, (p.length b active).right]
  have atJ := (firstHit hit)
  change (decide (j < gBlen s b) && inVerts c s (gBkids c s b j) v) = true at atJ
  simp [and_eq_true] at atJ
  exact ⟨atJ.1,mem_filter.mpr ⟨vr,atJ.2⟩⟩
section
variable (wf : WellFormed c s) (p : ForestPartition c s) (hit : expSlot c s < c.N)
include wf p hit
theorem expanded_child_root {j : ℕ} (hj : j < gBlen s (expSlot c s)) :
    ForestRoot c (expandOp c s) (gBkids c s (expSlot c s) j) := by
  let b := expSlot c s
  let k := gBkids c s b j
  obtain ⟨act,root,_,_⟩ := selected_expansion wf.1 hit
  have par : gBpar s k = expandedId c s := p.childParent b act j hj
  have ne : k ≠ expandedId c s := by
    intro same
    rw [same,root.2] at par
    unfold expandedId at par; omega
  have live : liveNode c (expandOp c s) k := by
    rcases p.childrenLive b act j hj with small | ⟨i,hi,eq⟩
    · exact Or.inl small
    · refine Or.inr ⟨i,?_,eq⟩
      rw [expand_slots wf,mem_erase]
      exact ⟨fun e => ne (eq.trans (congrArg (c.N+·) e)),hi⟩
  exact ⟨live,by rw [expand_parent wf.1 hit (p.childBound b act j hj),par,ite_eq_left rfl]⟩
theorem expand_child_top {j v : ℕ} (hj : j < gBlen s (expSlot c s))
    (within : v ∈ nodeVertices c s (gBkids c s (expSlot c s) j)) :
    topOf c (expandOp c s) v = gBkids c s (expSlot c s) j := by
  have root := expanded_child_root wf p hit hj
  change v ∈ nodeVertices c (expandOp c s) _ at within
  rw [← topBlock_vertices (partition_expand wf hit p) root.1 root.2] at within
  exact (mem_filter.mp within).2
theorem expand_old_label {b : ℕ} (root : ForestRoot c s b) :
    gLabel (expandOp c s) b = gLabel s b := by
  apply expand_label_other (liveNode_bound root.1)
  intro clash
  have act := (selected_expansion wf.1 hit).1
  have small := lt_of_lt_of_le clash (p.length _ act).2
  have yes := (firstHit small)
  simp at yes
  have par := p.childParent _ act _ yes.1
  rw [yes.2,root.2] at par; omega
end
theorem forest_expand_progress (wf : WellFormed c s)
    (p : ForestPartition c s) (found : expSlot c s < c.N) :
    phaseRank c (expandOp c s) < phaseRank c s := by
  let s' := expandOp c s
  obtain ⟨active,root,oddLab,_⟩ := selected_expansion wf.1 found
  have sub : outsideEven c s' ⊆ outsideEven c s := by
    intro v hv
    obtain ⟨vn,now⟩ := (outside_iff s' v).1 hv
    refine (outside_iff s v).2 ⟨vn,fun even => now ?_⟩
    have diff : topOf c s v ≠ expandedId c s := fun e => by rw [e,oddLab] at even; contradiction
    rw [expand_top_other wf.1 found vn diff root.2,expand_old_label wf p found (forest_top_root p vn).2,even]
  have subset : pendingBlossoms c s' ⊆ pendingBlossoms c s := by
    intro i hi
    obtain ⟨ib, act, v, ouv, vin⟩ := mem_filter.mp hi
    rw [expand_act wf (mem_range.mp ib)] at act
    split at act
    · contradiction
    · exact mem_filter.mpr ⟨ib, act, v, sub ouv, vin⟩
  have strict := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset, ?_⟩)
    intro eq
    obtain ⟨v,member⟩ := p.nonempty _ root.1
    have top := root_of_member p root.1 root.2 member
    change v ∈ nodeVertices c s (c.N + expSlot c s) at member
    rw [vertices_of_slot] at member
    obtain ⟨vn,vin⟩ := mem_filter.mp member
    have old : expSlot c s ∈ pendingBlossoms c s := by
      refine mem_filter.mpr ⟨mem_range.mpr found, ?_, v, (outside_iff s v).2 ⟨mem_range.mp vn, ?_⟩, vin⟩
      · exact (mem_filter.mp active).2
      · rw [top, oddLab]; decide
    rw [← eq] at old
    have still : gAct (expandOp c s) (expSlot c s) = 1 := (mem_filter.mp old).2.1
    simp [expand_act wf found] at still
  exact rank_of_counts (s := s) (t := s') (add_lt_add_of_le_of_lt (card_le_card sub) strict)
def TreeLinks (c : Ctx) (s : State) := ∀ b, ForestRoot c s b → gLabel s b = 2 →
  gParU s b < c.N ∧ gParV s b < c.N ∧ topOf c s (gParV s b) = b ∧ TightPair c s (gParU s b) (gParV s b)
theorem phaseStart_tree_links (c : Ctx) (s : State) : TreeLinks c (phaseSearchStart c s) := by
  intro b hr odd
  rw [phaseStart_label b (show ForestRoot c s b from hr)] at odd
  split at odd <;> contradiction
theorem grow_tree_links (wf : WellFormed c s) (old : TreeLinks c s)
    (hu : s.reg rSaveU < c.N) (hv : s.reg rSaveV < c.N) (edge : TightPair c s (s.reg rSaveU) (s.reg rSaveV)) :
    TreeLinks c (growOp c s) := by
  intro b hr odd
  have small := liveNode_bound hr.1
  have V : gParV (growOp c s) b = if b = growEntry c s then s.reg rSaveV else gParV s b := by
    have len : (s.arr aParV).length = 2*c.N := (wf.2.2 _).1
    exact getD_set_eq _ _ _ _ (len ▸ small)
  rw [grow_parU wf small,V]
  by_cases eq : b = growEntry c s
  · simp [eq]
    exact ⟨hu,hv,rfl,edge⟩
  · simp [ite_eq_right eq]
    rw [grow_label wf small,ite_eq_right eq] at odd
    split at odd
    · contradiction
    · exact old b hr odd
theorem grow_cycle_links (links : CycleLinks c s) : CycleLinks c (growOp c s) :=
  { links with }
theorem expand_cycle_links (wf : WellFormed c s) (hit : expSlot c s < c.N)
    (links : CycleLinks c s) : CycleLinks c (expandOp c s) := by
  have old {i} (hi : i ∈ activeSlots c (expandOp c s)) : i ∈ activeSlots c s := by
    simp [expand_slots wf] at hi
    exact hi.2
  refine ⟨fun b hb => links.oddLength b (old hb),?_,fun b hb => links.base b (old hb),
    fun b hb => links.paired b (old hb)⟩
  intro b hb i hi
  obtain ⟨a,d,adj,tight⟩ := links.edges b (old hb) i hi
  exact ⟨a,d,adj,(expand_slack_unchanged wf hit _ _).trans tight⟩
theorem dual_cycle_links {A : ℕ} (valid : CtxValid c) (p : ForestPartition c s)
    (links : CycleLinks c s) (shape : GraphShape c s) (bd : PriceBounds c s A) (room : 8*A ≤ c.offset)
    (go : hasDelta c s = true) : CycleLinks c (dualUpdateOp c s) := by
  have keep {u v : ℕ} (hu : u < c.N) (hv : v < c.N) (ne : u ≠ v) := dual_slack_change valid p bd room go hu hv ne
  simp [dualUpdateOp,go] at keep ⊢
  refine { links with edges := ?_ }
  intro b hb i hi
  let u := gBedgeU c s b i
  let v := gBedgeV c s b i
  let L := gBlen s b
  obtain ⟨um,vm,adj,tight⟩ := links.edges b hb i hi
  have ub := range_filter_bound um
  have vb := range_filter_bound vm
  have ne : u ≠ v := by
    intro e
    have a : gAdj c s u v = 1 := adj
    rw [← e] at a
    exact shape.noLoop u ub a
  have uIn : u ∈ nodeVertices c s (c.N+b) := by
    rw [p.parts b hb]
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,um⟩
  have vIn : v ∈ nodeVertices c s (c.N+b) := by
    rw [p.parts b hb]
    have jlt : nextCycleChild L i < L := by
      unfold nextCycleChild; split <;> change i < L at hi <;> omega
    exact mem_biUnion.mpr ⟨_,mem_range.mpr jlt,vm⟩
  have live : liveNode c s (c.N+b) := Or.inr ⟨b,hb,rfl⟩
  have same := (member_top p live uIn).symm.trans (member_top p live vIn)
  exact ⟨um,vm,adj,(keep ub vb ne).trans ((ite_eq_left same).trans tight)⟩
theorem dual_tree_links {A : ℕ} {H : ℕ → ℕ} (valid : CtxValid c)
    (p : ForestPartition c s) (tree : TreeLinks c s) (rank : RankedSearch c s H) (bd : PriceBounds c s A) (room : 8*A ≤ c.offset)
    (go : hasDelta c s = true) : TreeLinks c (dualUpdateOp c s) := by
  intro b root odd
  have rt := by simp [dualUpdateOp,go] at root; exact root
  have lab : gLabel s b = 2 := by simp [dualUpdateOp,go] at odd; exact odd
  obtain ⟨ub,vb,atV,edge⟩ := tree b rt lab
  let u := gParU s b
  let v := gParV s b
  have marked : markedRoot c s b := ⟨rt,Or.inr lab⟩
  have parent : treeParent c s b = topOf c s u := by simp [treeParent,lab,u]
  obtain ⟨_,outer⟩ := rank.odd_parent marked lab
  rw [parent] at outer
  have inner : gLabel s (topOf c s v) = 2 := atV ▸ lab
  have ne : u ≠ v := by intro bad; rw [bad] at outer; omega
  have sep : topOf c s u ≠ topOf c s v := by intro bad; rw [bad] at outer; omega
  have newSlack := dual_slack_change valid p bd room go (u := u) (v := v) ub vb ne
  have cancel : vertexChange c s u + vertexChange c s v = 0 := by
    change labelChange _ (gLabel s (topOf c s u)) + labelChange _ (gLabel s (topOf c s v)) = 0
    rw [outer,inner]; simp [labelChange]
  have tight := newSlack.trans (by
    rw [ite_eq_right sep,show stateSlack c s u v = 0 from edge.2,zero_add,cancel])
  simp [dualUpdateOp,go] at tight ⊢
  exact ⟨ub,vb,atV,edge.1,tight⟩
def expansionEntry (c : Ctx) (s : State) :=
  findKidIdx c s (expSlot c s) (gParV s (expandedId c s))
section
variable (wf : WellFormed c s) (p : ForestPartition c s)
include wf p
theorem expand_entry_bound
    (tree : TreeLinks c s) (hit : expSlot c s < c.N) :
    expansionEntry c s < gBlen s (expSlot c s) := by
  obtain ⟨act,root,odd,_⟩ := selected_expansion wf.1 hit
  obtain ⟨_,vb,top,_⟩ := tree _ root odd
  have within := top_contains_vertex p vb
  rw [top] at within
  exact (child_of_vertex p act within).1
theorem expand_label_child
    (hit : expSlot c s < c.N) {i : ℕ} (hi : i < gBlen s (expSlot c s)) :
    gLabel (expandOp c s) (gBkids c s (expSlot c s) i) =
      expLabelVal i (expansionEntry c s) (gBlen s (expSlot c s)) := by
  let b := expSlot c s
  let k := gBkids c s b i
  have act := (selected_expansion wf.1 hit).1
  have sm : k < 2*c.N := p.childBound b act i hi
  have cap := wf.1.twoN_lt
  have noWrap : (c.N+b)%2^c.B = expandedId c s := mod_eq_of_lt (by change b < c.N at hit; omega)
  change ((List.range (2*c.N)).map _).getD k 0 = _
  rw [show ∀ (f : ℕ → ℕ), ((List.range (2*c.N)).map f).getD k 0 = f k from fun f => by simp [getD,sm]]
  change (if decide (findKidPos c s b k < gBlen s b) then
    expLabelVal (findKidPos c s b k) (findKidIdx c s b (gParV s ((c.N+b)%2^c.B))) (gBlen s b)
    else gLabel s k) = _
  have pos := child_position p act hi
  rw [pos,ite_eq_left (decide_eq_true (show i < gBlen s b from hi)),noWrap]; rfl
theorem expanded_roots
    (hit : expSlot c s < c.N) {k : ℕ} (root : ForestRoot c (expandOp c s) k) :
    ForestRoot c s k ∨ ∃ i < gBlen s (expSlot c s), k = gBkids c s (expSlot c s) i := by
  have live := expand_was_live wf root.1
  have top := root.2
  rw [expand_parent wf.1 hit (liveNode_bound live)] at top
  split at top
  · rename_i parent
    rcases p.reverseLink k live with free | ⟨i,hi,j,hj,hk⟩
    · exact Or.inl ⟨live,free⟩
    · have direct := p.childParent i hi j hj
      rw [hk,parent] at direct
      have eq := Nat.add_left_cancel direct
      grind only
  · exact Or.inl ⟨live,top⟩
end
private theorem expansion_zero_label {j L : ℕ} : expLabelVal 0 j L = 2 := by
  by_cases z : 0=j
  · simp [expLabelVal,z]
  · simp [expLabelVal,z,show 0 < j by omega]
theorem expansion_labels (wf : WellFormed c s) (p : ForestPartition c s)
    (m : NodeMatch c s) (pr : PrimalState c s) (links : CycleLinks c s) (tree : TreeLinks c s)
    (lab : SearchLabels c s) (hit : expSlot c s < c.N) : SearchLabels c (expandOp c s) := by
  let b := expSlot c s
  let id := expandedId c s
  let L := gBlen s b
  let kid := gBkids c s b
  let j := expansionEntry c s
  let out := expandOp c s
  obtain ⟨act,root,odd,_⟩ := selected_expansion wf.1 hit
  have jlt : j < L := expand_entry_bound wf p tree hit
  have zero : 0 < L := by omega
  have kb {i} (hi : i < L) : getBase c s (kid i) < c.N :=
    mem_range.mp (mem_filter.mp (m _ (p.childrenLive b act i hi)).1).1
  have top {i} (hi : i < L) : topOf c out (getBase c s (kid i)) = kid i :=
    expand_child_top wf p hit hi (m _ (p.childrenLive b act i hi)).1
  have read {i} (hi : i < L) : gLabel out (kid i) = expLabelVal i j L := expand_label_child wf p hit hi
  have rootBase : getBase c s id = getBase c s (kid 0) := links.base b act
  have l0 : gLabel out (kid 0) = gLabel s id := (read zero).trans ((expansion_zero_label).trans odd.symm)
  have samePartner {x} (r : ForestRoot c s x) (hm : baseMate c s x < c.N) :
      gLabel out (mateRoot c out x) = gLabel s (mateRoot c s x) := by
    obtain ⟨rt,_,base,_⟩ := baseMate_outside p m pr r hm
    by_cases inside : mateRoot c s x = id
    · rw [inside] at base ⊢
      change gLabel out (topOf c out (baseMate c s x)) = _
      rw [← base,rootBase,top zero,l0]
    · change gLabel out (topOf c out (baseMate c s x)) = _
      rw [expand_top_other wf.1 hit hm inside root.2]
      exact expand_old_label wf p hit rt
  have pairs {i} (hi : i < L) (io : i%2=1) : i+1 < L ∧
      baseMate c s (kid i) = getBase c s (kid (i+1)) ∧
      baseMate c s (kid (i+1)) = getBase c s (kid i) := by
    obtain ⟨k,kl⟩ := links.oddLength b act
    change L = _ at kl
    have nxt : i+1 < L := by omega
    obtain ⟨a,d,e⟩ := links.paired b act i hi io
    rw [a,d] at e
    have small : gMatch s (getBase c s (kid i)) < c.N := e ▸ kb nxt
    have back := (pr.mate _ (kb hi) small).2.1
    rw [e] at back
    exact ⟨nxt,e,back⟩
  have pairedLabels {i} (hi : i < L) (io : i%2=1) :
      (baseMate c s (kid i) < c.N ∧ gLabel out (mateRoot c out (kid i)) = partnerLabel (gLabel out (kid i))) ∧
      (baseMate c s (kid (i+1)) < c.N ∧ gLabel out (mateRoot c out (kid (i+1))) = partnerLabel (gLabel out (kid (i+1)))) := by
    obtain ⟨nxt,m1,m2⟩ := pairs hi io
    have labels : expLabelVal (i+1) j L = partnerLabel (expLabelVal i j L) ∧ expLabelVal i j L = partnerLabel (expLabelVal (i+1) j L) := by
      let hj := jlt
      let hi := nxt
      grind only [expLabelVal, partnerLabel]
    refine ⟨⟨m1 ▸ kb nxt,?_⟩,⟨m2 ▸ kb hi,?_⟩⟩
    · change gLabel out (topOf c out (baseMate c s (kid i))) = _
      rw [m1,top nxt,read nxt,read hi]; exact labels.1
    · change gLabel out (topOf c out (baseMate c s (kid (i+1)))) = _
      rw [m2,top hi,read hi,read nxt]; exact labels.2
  have inner {i} (hi : i < L) (nz : i ≠ 0) :
      baseMate c s (kid i) < c.N ∧ gLabel out (mateRoot c out (kid i)) = partnerLabel (gLabel out (kid i)) := by
    by_cases io : i%2=1
    · exact (pairedLabels hi io).1
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
      grind only
  have sameMate : baseMate c s (kid 0) = baseMate c s id := congrArg (gMatch s) rootBase.symm
  constructor
  · intro x r
    rcases expanded_roots wf p hit r with old | ⟨i,hi,rfl⟩
    · rw [expand_old_label wf p hit old]; exact lab.bound x old
    · rw [expand_label_child wf p hit hi]
      unfold expLabelVal; split_ifs <;> decide
  · intro x r unmatched
    rcases expanded_roots wf p hit r with old | ⟨i,hi,rfl⟩
    · rw [expand_old_label wf p hit old]; exact lab.exposed x old unmatched
    · change baseMate c s (kid i) = c.N at unmatched
      by_cases eq : i=0
      · subst i; exact l0.trans (lab.exposed id root (sameMate.symm.trans unmatched))
      · have less := (inner hi eq).1; omega
  · intro x r live
    rcases expanded_roots wf p hit r with old | ⟨i,hi,rfl⟩
    · rw [samePartner old live,expand_old_label wf p hit old]; exact lab.partner x old live
    · by_cases eq : i=0
      · subst i
        change baseMate c s (kid 0) < c.N at live
        have bound : baseMate c s id < c.N := sameMate ▸ live
        change gLabel out (topOf c out (baseMate c s (kid 0))) = partnerLabel (gLabel out (kid 0))
        rw [sameMate,l0]; exact (samePartner root bound).trans (lab.partner id root bound)
      · exact (inner hi eq).2
noncomputable def freeRoots (c : Ctx) (s : State) : Finset ℕ := by
  classical
  exact (Finset.range (2*c.N)).filter (fun b => ForestRoot c s b ∧ c.N ≤ baseMate c s b)
theorem count_free_roots (p : ForestPartition c s) (m : NodeMatch c s) :
    (matchedVertices c s).card + (freeRoots c s).card = c.N := by
  classical
  let U := (Finset.range c.N).filter fun u => ¬gMatch s u < c.N
  have baseMem {b} (r : ForestRoot c s b) : topOf c s (getBase c s b) = b := by
    have mem := (m b r.1).1
    rw [← topBlock_vertices p r.1 r.2] at mem
    exact (mem_filter.mp mem).2
  have base {u} (hu : u ∈ U) : getBase c s (topOf c s u) = u := by
    obtain ⟨un,unmatched⟩ := mem_filter.mp hu
    have small := mem_range.mp un
    by_contra no
    have internal := ((m _ (forest_top_root p small).2.1).2 u (top_contains_vertex p small) (Ne.symm no)).1
    exact unmatched (range_filter_bound internal)
  have image : U.image (topOf c s) = freeRoots c s := by
    ext b
    simp [freeRoots,mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨un,off⟩ := mem_filter.mp hu
      have rt := (forest_top_root p (mem_range.mp un)).2
      exact ⟨liveNode_bound rt.1,rt,by unfold baseMate; rw [base hu]; omega⟩
    · rintro ⟨_,rt,off⟩
      have has := (m b rt.1).1
      exact ⟨getBase c s b,mem_filter.mpr ⟨(mem_filter.mp has).1,not_lt_of_ge off⟩,baseMem rt⟩
  rw [← image,Finset.card_image_of_injOn (fun u hu v hv eq => (base hu).symm.trans ((congrArg (getBase c s) eq).trans (base hv)))]
  change ((Finset.range c.N).filter _).card + ((Finset.range c.N).filter _).card = _
  simpa using Finset.card_filter_add_card_filter_not (s := Finset.range c.N) (p := fun u => gMatch s u < c.N)
theorem count_after_augment {a b : ℕ} (valid : CtxValid c)
    (p : ForestPartition c s) (m : NodeMatch c s) (pr : PrimalState c s)
    (p' : ForestPartition c (augmentOp c s)) (m' : NodeMatch c (augmentOp c s))
    (distinct : a ≠ b) (ha : a ∈ freeRoots c s) (hb : b ∈ freeRoots c s)
    (freed : freeRoots c (augmentOp c s) = ((freeRoots c s).erase a).erase b) :
    (matchedVertices c (augmentOp c s)).card = 2*(augmentOp c s).reg rMatched := by
  have old := count_free_roots p m
  have new := count_free_roots p' m'
  have keep := mem_erase.mpr ⟨distinct.symm,hb⟩
  rw [freed,card_erase_of_mem keep,card_erase_of_mem ha] at new
  have second := Finset.card_pos.mpr ⟨b,keep⟩
  rw [card_erase_of_mem ha] at second
  have cap := valid.twoN_lt
  rw [pr.agrees] at old
  rw [(augment_accounting c s).2.2.1,mod_eq_of_lt (show s.reg rMatched+1 < 2^c.B by omega)]
  omega
theorem node_full_of_involution (m : NodeMatch c s)
    (pairs : ∀ u < c.N, gMatch s u < c.N → gMatch s u ≠ u ∧ gMatch s (gMatch s u) = u)
    {i : ℕ} (hi : i ∈ activeSlots c s) :
    let B := blossomVertices c s i
    (B.filter (fun u => gMatch s u ∈ B)).card = B.card-1 := by
  intro B
  let b := c.N+i
  let x := getBase c s b
  have m' := m b (Or.inr ⟨i,hi,rfl⟩)
  rw [vertices_of_slot] at m'
  have outside : gMatch s x ∉ B := by
    intro inside
    have cert := pairs x (mem_range.mp (mem_filter.mp m'.1).1)
      (range_filter_bound inside)
    exact ((m'.2 _ inside cert.1).2.1) cert.2
  have erase : B.filter (fun u => gMatch s u ∈ B) = B.erase x := by
    ext u
    simp [mem_erase]
    exact ⟨fun h => ⟨fun eq => outside (eq ▸ h.2),h.1⟩,fun h => ⟨h.2,(m'.2 u h.2 h.1).1⟩⟩
  rw [erase,card_erase_of_mem m'.1]
structure CycleGeometry (c : Ctx) (s : State) : Prop where
  oddLength : ∀ b ∈ activeSlots c s, Odd (gBlen s b)
  edges : ∀ b ∈ activeSlots c s, ∀ i < gBlen s b,
    gBedgeU c s b i ∈ nodeVertices c s (gBkids c s b i) ∧
    gBedgeV c s b i ∈ nodeVertices c s (gBkids c s b (nextCycleChild (gBlen s b) i)) ∧
    TightPair c s (gBedgeU c s b i) (gBedgeV c s b i)
theorem CycleLinks.geometry (l : CycleLinks c s) : CycleGeometry c s :=
  { l with }
theorem CycleGeometry.bounds (g : CycleGeometry c s) {b : ℕ} (hb : b ∈ activeSlots c s)
    {i : ℕ} (hi : i < gBlen s b) : gBedgeU c s b i < c.N ∧ gBedgeV c s b i < c.N := by
  obtain ⟨u,v,_⟩ := g.edges b hb i hi
  exact ⟨range_filter_bound u,range_filter_bound v⟩
theorem rot_next {c : Ctx} {i j L : ℕ} (valid : CtxValid c) (hi : i < L) (hj : j < L) (hn : L ≤ c.N) :
    rotIdx c (nextCycleChild L i) j L = nextCycleChild L (rotIdx c i j L) := by
  have cap := valid.twoN_lt
  have nlt : nextCycleChild L i < L := by unfold nextCycleChild; split <;> omega
  simp [rotIdx,mod_eq_of_lt (show i+j < 2^c.B by omega),
    mod_eq_of_lt (show nextCycleChild L i+j < 2^c.B by omega)]
  simp [nextCycleChild]
  split_ifs <;> omega
structure CyclePermutation (c : Ctx) (s out : State) (f : ℕ → ℕ → ℕ) : Prop where
  flags : gAct out = gAct s
  parent : gBpar out = gBpar s
  sets : nodeVertices c out = nodeVertices c s
  lengths : gBlen out = gBlen s
  adjacency : gAdj c out = gAdj c s
  slack : stateSlack c out = stateSlack c s
  inside : ∀ t ∈ activeSlots c s, ∀ i < gBlen s t, f t i < gBlen s t
  onto : ∀ t ∈ activeSlots c s, ∀ k < gBlen s t, ∃ i < gBlen s t, f t i = k
  injective : ∀ t ∈ activeSlots c s, ∀ i < gBlen s t, ∀ j < gBlen s t, f t i = f t j → i = j
  next : ∀ t ∈ activeSlots c s, ∀ i < gBlen s t, f t (nextCycleChild (gBlen s t) i) =
    nextCycleChild (gBlen s t) (f t i)
  tables : ∀ t ∈ activeSlots c s, ∀ i < gBlen s t, gBkids c out t i = gBkids c s t (f t i) ∧
    gBedgeU c out t i = gBedgeU c s t (f t i) ∧ gBedgeV c out t i = gBedgeV c s t (f t i)
theorem permutation_forest {c : Ctx} {s out : State} {f : ℕ → ℕ → ℕ} (p : ForestPartition c s)
    (g : CycleGeometry c s) (e : CyclePermutation c s out f) : ForestPartition c out ∧ CycleGeometry c out := by
  have slots : activeSlots c out = activeSlots c s := by unfold activeSlots; rw [e.flags]
  have lv (b) : liveNode c out b ↔ liveNode c s b := by unfold liveNode; rw [slots]
  have ni {t i} (h : i < gBlen s t) : nextCycleChild (gBlen s t) i < gBlen s t := by unfold nextCycleChild; split <;> omega
  constructor
  · constructor
    · constructor
      · rw [e.flags]; exact p.flag
      · rw [slots,e.lengths]; exact p.length
      · rw [slots,e.lengths]; intro t ht i hi; rw [(e.tables t ht i hi).1]; exact p.childBound t ht _ (e.inside t ht i hi)
      · rw [slots,e.lengths,e.parent]; intro t ht i hi; rw [(e.tables t ht i hi).1]; exact p.childParent t ht _ (e.inside t ht i hi)
      · rw [slots,e.lengths]; intro t ht i hi j hj eq
        rw [(e.tables t ht i hi).1,(e.tables t ht j hj).1] at eq
        exact e.injective t ht i hi j hj (p.distinct t ht _ (e.inside t ht i hi) _ (e.inside t ht j hj) eq)
    · simp_all [e.lengths, e.tables, p.childrenLive, e.inside]
    · rw [slots,e.sets,e.lengths]; intro t ht
      rw [p.parts t ht]
      ext x
      constructor
      · intro mem
        obtain ⟨k,hk,hx⟩ := mem_biUnion.mp mem
        obtain ⟨i,hi,eq⟩ := e.onto t ht k (mem_range.mp hk)
        exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,by simpa [(e.tables t ht i hi).1,eq] using hx⟩
      · intro mem
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp mem
        have small := mem_range.mp hi
        exact mem_biUnion.mpr ⟨_,mem_range.mpr (e.inside t ht i small),by
          simpa [(e.tables t ht i small).1] using hx⟩
    · rw [slots,e.sets,e.lengths]; intro t ht i hi j hj ne
      rw [(e.tables t ht i hi).1,(e.tables t ht j hj).1]
      exact p.apart t ht _ (e.inside t ht i hi) _ (e.inside t ht j hj) (fun eq => ne (e.injective t ht i hi j hj eq))
    · intro v hv; rw [e.sets]; exact p.nonempty v ((lv v).1 hv)
    · rw [e.parent,slots,e.lengths]; intro v hv
      rcases p.reverseLink v ((lv v).1 hv) with done | ⟨t,ht,k,hk,eq⟩
      · exact Or.inl done
      · obtain ⟨i,hi,same⟩ := e.onto t ht k hk
        exact Or.inr ⟨t,ht,i,hi,by rw [(e.tables t ht i hi).1,same,eq]⟩
  · constructor
    · rw [slots,e.lengths]; exact g.oddLength
    · rw [slots,e.lengths,e.sets]; intro t ht i hi
      obtain ⟨kids,u,v⟩ := e.tables t ht i hi
      rw [kids,u,v,(e.tables t ht _ (ni hi)).1,e.next t ht i hi]
      unfold TightPair
      rw [e.adjacency,e.slack]
      exact g.edges t ht _ (e.inside t ht i hi)
theorem expansion_parent_reads (wf : WellFormed c s)
    (hit : expSlot c s < c.N) {b : ℕ} (hb : b < 2*c.N) :
    let slot := expSlot c s
    let id := expandedId c s
    let j := expansionEntry c s
    let pos := findKidPos c s slot b
    let L := gBlen s slot
    gParU (expandOp c s) b = (if pos < L then expParUVal c s slot (gParU s id) pos j L else gParU s b) ∧
    gParV (expandOp c s) b = (if pos < L then expParVVal c s slot (gParV s id) pos j L else gParV s b) := by
  intro slot id j pos L
  have cap := wf.1.twoN_lt
  have noWrap : (c.N+slot)%2^c.B = id := mod_eq_of_lt (by change slot < c.N at hit; omega)
  have read (f : ℕ → ℕ) : ((List.range (2*c.N)).map f).getD b 0 = f b := by simp [getD,hb]
  constructor
  all_goals
    change ((List.range (2*c.N)).map _).getD b 0 = _
    rw [read]
  · change (if decide (pos < L) then expParUVal c s slot (gParU s ((c.N+slot)%2^c.B)) pos
       (findKidIdx c s slot (gParV s ((c.N+slot)%2^c.B))) L else gParU s b) = _
    simp [noWrap]; rfl
  · change (if decide (pos < L) then expParVVal c s slot (gParV s ((c.N+slot)%2^c.B)) pos
       (findKidIdx c s slot (gParV s ((c.N+slot)%2^c.B))) L else gParV s b) = _
    simp [noWrap]; rfl
section
variable (wf : WellFormed c s) (p : ForestPartition c s) (hit : expSlot c s < c.N)
include wf p hit
theorem expanded_old_parents {x : ℕ} (r : ForestRoot c s x) :
    gParU (expandOp c s) x = gParU s x ∧ gParV (expandOp c s) x = gParV s x := by
  obtain ⟨u,v⟩ := expansion_parent_reads wf hit (liveNode_bound r.1)
  let b := expSlot c s
  let i := findKidPos c s b x
  have notChild : ¬i < gBlen s b := by
    intro h
    have act := (selected_expansion wf.1 hit).1
    have found : i < c.N := lt_of_lt_of_le h (p.length b act).2
    obtain ⟨_,eq⟩ := and_eq_true_iff.mp ((firstHit found))
    have par := p.childParent b act i h
    rw [show gBkids c s b i = x from of_decide_eq_true eq,r.2] at par
    change b < c.N at hit; omega
  grind only
theorem expanded_child_parents {i : ℕ} (hi : i < gBlen s (expSlot c s)) :
    let b := expSlot c s
    let kid := gBkids c s b i
    let L := gBlen s b
    let id := expandedId c s
    let j := expansionEntry c s
    gParU (expandOp c s) kid = expParUVal c s b (gParU s id) i j L ∧
    gParV (expandOp c s) kid = expParVVal c s b (gParV s id) i j L := by
  intro b kid L id j
  have act := (selected_expansion wf.1 hit).1
  obtain ⟨u,v⟩ := expansion_parent_reads wf hit (p.childBound b act i hi)
  rw [child_position p act hi,ite_eq_left hi] at u v
  exact ⟨u,v⟩
end
def expansionDistance (j L i : ℕ) := if j % 2 = 0 then j-i else if i=0 then L-j else i-j
theorem odd_expansion_edge (c : Ctx) (s : State) (slot u v j L i : ℕ) (hj : j < L) (hi : i < L)
    (lengthOdd : L%2 = 1) (odd : expLabelVal i j L = 2) (different : i ≠ j) :
    ∃ k < L, expLabelVal k j L = 1 ∧ expansionDistance j L k < expansionDistance j L i ∧
      ((nextCycleChild L i = k ∧ expParUVal c s slot u i j L = gBedgeV c s slot i ∧
          expParVVal c s slot v i j L = gBedgeU c s slot i) ∨
       (nextCycleChild L k = i ∧ expParUVal c s slot u i j L = gBedgeU c s slot k ∧
          expParVVal c s slot v i j L = gBedgeV c s slot k)) := by
  by_cases je : j%2=0
  · have lt : i < j := by by_contra no; simp [expLabelVal,different,je,no] at odd
    have ie : i%2=0 := by by_contra no; simp [expLabelVal,different,je,lt,show i%2=1 by omega] at odd
    have klt : i+1 < j := by omega
    have bound : i+1 < L := by omega
    refine ⟨i+1,bound,?_,?_,Or.inl ?_⟩
    · simp [expLabelVal,ne_of_lt klt,je,klt,show (i+1)%2=1 by omega]
    · simp [expansionDistance,je]; omega
    · simp [nextCycleChild,bound,expParUVal,expParVVal,expansionPort,gBedgeU,gBedgeV,different,je,ie,lt]
  · by_cases zero : i=0
    · subst i
      have jlt : j < L-1 := by omega
      have last : L-1 < L := by omega
      refine ⟨L-1,last,?_,?_,Or.inr ?_⟩
      · simp [expLabelVal,ne_of_gt jlt,je,jlt,last,show (L-1)%2=0 by omega]
      · simp [expansionDistance,je,show L-1 ≠ 0 by omega]; omega
      · simp [nextCycleChild,show ¬L-1+1<L by omega,expParUVal,expParVVal,expansionPort,gBedgeU,gBedgeV,different,je]
    · have lt : j < i := by by_contra no; simp [expLabelVal,different,je,no,zero] at odd
      have io : i%2=1 := by by_contra no; simp [expLabelVal,different,je,lt,hi,show i%2=0 by omega] at odd
      have klt : j < i-1 := by omega
      have bound : i-1 < L := by omega
      refine ⟨i-1,bound,?_,?_,Or.inr ?_⟩
      · simp [expLabelVal,ne_of_gt klt,je,klt,bound,show (i-1)%2=0 by omega]
      · simp [expansionDistance,je,zero,show i-1 ≠ 0 by omega]; omega
      · simp [nextCycleChild,show i-1+1 = i by omega,hi,expParUVal,expParVVal,expansionPort,gBedgeU,gBedgeV,different,je,lt,io]
section
variable (wf : WellFormed c s) (p : ForestPartition c s)
include wf p
theorem expand_tree_links
    (tree : TreeLinks c s) (links : CycleLinks c s) (shape : GraphShape c s) (hit : expSlot c s < c.N) :
    TreeLinks c (expandOp c s) := by
  let b := expSlot c s
  let id := expandedId c s
  let j := expansionEntry c s
  let L := gBlen s b
  obtain ⟨act,root,lab,_⟩ := selected_expansion wf.1 hit
  obtain ⟨openU,openV,topIn,enter⟩ := tree id root lab
  have into := top_contains_vertex p openV
  rw [topIn] at into
  obtain ⟨jlt,entryMem⟩ := child_of_vertex p act into
  have lift {u v} (e : TightPair c s u v) : TightPair c (expandOp c s) u v := ⟨e.1,(expand_slack_unchanged wf hit u v).trans e.2⟩
  intro x after odd
  rcases expanded_roots wf p hit after with old | ⟨i,hi,rfl⟩
  · obtain ⟨u,v⟩ := expanded_old_parents wf p hit old
    have was := (expand_old_label wf p hit old).symm.trans odd
    obtain ⟨hu,hv,top,edge⟩ := tree x old was
    rw [u,v]
    have ne : x ≠ id := by
      intro eq
      obtain small | ⟨z,hz,e⟩ := after.1
      · rw [eq] at small; change c.N+b < c.N at small; omega
      · rw [expand_slots wf,mem_erase] at hz
        exact hz.1 (Nat.add_left_cancel (e.symm.trans eq))
    exact ⟨hu,hv,(expand_top_other wf.1 hit hv (fun eq => ne (top.symm.trans eq)) root.2).trans top,lift edge⟩
  · rw [expand_label_child wf p hit hi] at odd
    obtain ⟨u,v⟩ := expanded_child_parents wf p hit hi
    rw [u,v]
    by_cases eq : i=j
    · subst i
      simp [j, expParUVal, expParVVal, expansionPort, decide_true]
      exact ⟨openU,openV,expand_child_top wf p hit jlt entryMem,lift enter⟩
    · obtain ⟨n,len⟩ := links.oddLength b act
      have lo : L%2=1 := by change L = _ at len; omega
      obtain ⟨k,hk,_,_,fwd | back⟩ := odd_expansion_edge c s b _ _ j L _ jlt hi lo odd eq
      · obtain ⟨_,up,vp⟩ := fwd
        rw [up,vp]
        obtain ⟨um,vm,edge⟩ := links.edges b act i hi
        have ub := range_filter_bound um
        have vb := range_filter_bound vm
        exact ⟨vb,ub,expand_child_top wf p hit hi um,lift (tightPair_symm shape ub vb edge)⟩
      · obtain ⟨same,up,vp⟩ := back
        rw [up,vp]
        obtain ⟨um,vm,edge⟩ := links.edges b act k hk
        rw [same] at vm
        exact ⟨range_filter_bound um,range_filter_bound vm,
          expand_child_top wf p hit hi vm,lift edge⟩
theorem expansion_child_origin
    (hit : expSlot c s < c.N) {i : ℕ} (hi : i < gBlen s (expSlot c s)) :
    topOf c s (gBkids c s (expSlot c s) i) = expandedId c s := by
  obtain ⟨act,root,_,_⟩ := selected_expansion wf.1 hit
  let b := expSlot c s
  have child := p.childrenLive b act i hi
  obtain ⟨x,mem⟩ := p.nonempty _ child
  have within : x ∈ nodeVertices c s (expandedId c s) := by
    rw [show expandedId c s = c.N+b from rfl,p.parts b act]
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem⟩
  rw [← topBlock_vertices p root.1 root.2] at within
  exact (member_top p child mem).trans (mem_filter.mp within).2
theorem expansion_even_parent
    (m : NodeMatch c s) (pr : PrimalState c s) (links : CycleLinks c s)
    (hit : expSlot c s < c.N) {i : ℕ} (hi : i < gBlen s (expSlot c s))
    (even : gLabel (expandOp c s) (gBkids c s (expSlot c s) i) = 1) :
    let b := expSlot c s
    let j := expansionEntry c s
    let L := gBlen s b
    let kid := gBkids c s b
    ∃ k < L, treeParent c (expandOp c s) (kid i) = kid k ∧
      gLabel (expandOp c s) (kid k) = 2 ∧ expansionDistance j L k < expansionDistance j L i := by
  intro b j L kid
  let out := expandOp c s
  change i < L at hi
  have act := (selected_expansion wf.1 hit).1
  have odd : L%2=1 := by obtain ⟨a,h⟩ := links.oddLength b act; change L = _ at h; omega
  have label : expLabelVal i j L = 1 := (expand_label_child wf p hit hi).symm.trans even
  have ne : i ≠ j := by intro eq; simp [expLabelVal,eq] at label
  have paired {q} (hq : q+1 < L) (qo : q%2=1) :
      baseMate c s (kid q) = getBase c s (kid (q+1)) ∧
      baseMate c s (kid (q+1)) = getBase c s (kid q) := by
    have small : q < L := by omega
    obtain ⟨u,v,edge⟩ := links.paired b act q small qo
    rw [u,v] at edge
    have qm := (m _ (p.childrenLive b act q small)).1
    have vm := (m _ (p.childrenLive b act (q+1) hq)).1
    have hm := edge ▸ range_filter_bound vm
    have back := (pr.mate _ (range_filter_bound qm) hm).2.1
    rw [edge] at back; exact ⟨edge,back⟩
  have parent {k} (hk : k < L) (eq : baseMate c s (kid i) = getBase c s (kid k)) :
      treeParent c out (kid i) = kid k := by
    have vm := (m _ (p.childrenLive b act k hk)).1
    have sm := eq ▸ range_filter_bound vm
    change gLabel out (kid i) = 1 at even
    simp [treeParent,even]
    change (if baseMate c s (kid i) < c.N then topOf c out (baseMate c s (kid i)) else 2*c.N) = kid k
    rw [ite_eq_left sm,eq]; exact expand_child_top wf p hit hk vm
  by_cases je : j%2=0
  · have lt : i < j := by by_contra no; simp [expLabelVal,ne,je,no] at label
    have io : i%2=1 := by by_contra no; simp [expLabelVal,ne,je,lt,no] at label
    have hk : i+1 < L := by omega
    refine ⟨i+1,hk,parent hk (paired hk io).1,(expand_label_child wf p hit hk).trans ?_,?_⟩
    · grind only [expLabelVal]
    · simp [expansionDistance,je]; omega
  · have nz : i ≠ 0 := by intro eq; simp [expLabelVal,eq,je] at label
    have lt : j < i := by by_contra no; simp [expLabelVal,ne,je,no,nz] at label
    have ie : i%2=0 := by by_contra no; simp [expLabelVal,ne,je,lt,hi,no] at label
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have hk : k < L := by omega
    refine ⟨k,hk,parent hk (paired hi (by omega)).2,(expand_label_child wf p hit hk).trans ?_,?_⟩
    · grind only [expLabelVal]
    · simp [expansionDistance,je,show k ≠ 0 by omega]; omega
theorem expansion_odd_parent
    (tree : TreeLinks c s) (links : CycleLinks c s) (hit : expSlot c s < c.N) {i : ℕ}
    (hi : i < gBlen s (expSlot c s)) (odd : gLabel (expandOp c s) (gBkids c s (expSlot c s) i) = 2)
    (diff : i ≠ expansionEntry c s) :
    let b := expSlot c s
    let j := expansionEntry c s
    let L := gBlen s b
    let kid := gBkids c s b
    ∃ k < L, treeParent c (expandOp c s) (kid i) = kid k ∧
      gLabel (expandOp c s) (kid k) = 1 ∧ expansionDistance j L k < expansionDistance j L i := by
  intro b j L kid
  have act := (selected_expansion wf.1 hit).1
  have jlt : j < L := expand_entry_bound wf p tree hit
  have parity : L%2=1 := by obtain ⟨z,h⟩ := links.oddLength b act; change L = _ at h; omega
  have label := (expand_label_child wf p hit hi).symm.trans odd
  obtain ⟨k,hk,lk,less,dir⟩ := odd_expansion_edge c s b (gParU s (expandedId c s)) (gParV s (expandedId c s))
    j L i jlt hi parity label diff
  refine ⟨k,hk,?_,(expand_label_child wf p hit hk).trans lk,less⟩
  change gLabel (expandOp c s) (kid i) = 2 at odd
  simp [treeParent,odd]
  rw [(expanded_child_parents wf p hit hi).1]
  rcases dir with ⟨next,u,_⟩ | ⟨_,u,_⟩
  · rw [u]
    have mem := (links.edges b act i hi).2.1
    change _ ∈ nodeVertices c s (kid (nextCycleChild L i)) at mem
    rw [next] at mem
    exact expand_child_top wf p hit hk mem
  · rw [u]; exact expand_child_top wf p hit hk (links.edges b act k hk).1
end
theorem expansion_ranked {H : ℕ → ℕ} (wf : WellFormed c s)
    (p : ForestPartition c s) (m : NodeMatch c s) (pr : PrimalState c s) (lab : SearchLabels c s)
    (tree : TreeLinks c s) (links : CycleLinks c s) (shape : GraphShape c s)
    (rank : RankedSearch c s H) (hit : expSlot c s < c.N) :
    ∃ H', RankedSearch c (expandOp c s) H' := by
  let b := expSlot c s
  let L := gBlen s b
  let j := expansionEntry c s
  let id := expandedId c s
  let kid := gBkids c s b
  let out := expandOp c s
  obtain ⟨act,oldRoot,oddId,_⟩ := selected_expansion wf.1 hit
  have jlt : j < L := expand_entry_bound wf p tree hit
  have part := partition_expand wf hit p
  have newLab := expansion_labels wf p m pr links tree lab hit
  let origin := topOf c s
  let pos := findKidPos c s b
  let dist := fun x => if pos x < L then expansionDistance j L (pos x) else 0
  let measure := fun x => H (origin x)*(L+1)+dist x
  have limited (x) : dist x ≤ L := by dsimp [dist,expansionDistance]; split_ifs <;> omega
  have scale {x y} (less : H (origin x) < H (origin y)) : measure x < measure y := by
    have mul := Nat.mul_le_mul_right (L+1) (show H (origin x)+1 ≤ H (origin y) by omega)
    rw [Nat.add_mul,one_mul] at mul
    have max := limited x; dsimp [measure]; omega
  have rootFix {a} (r : ForestRoot c s a) : origin a = a :=
    iterate_fixed (by simp [topStep,r.2] : topStep c s a = a) _
  have ancestor {v} (hv : v < c.N) : origin (topOf c out v) = topOf c s v := by
    have rt := (forest_top_root part hv).2
    exact member_top p (expand_was_live wf rt.1) (top_contains_vertex part hv)
  have sub {i} (hi : i < L) : origin (kid i) = id := expansion_child_origin wf p hit hi
  have kidDist {i} (hi : i < L) : dist (kid i) = expansionDistance j L i := by
    have atI : pos (kid i) = i := child_position p act hi
    simp [dist,atI,hi]
  let E := fun x => let t := treeParent c out x
    markedRoot c out t ∧ measure t < measure x ∧ (gLabel out x=1 ↔ gLabel out t=2)
  have outside {x a} (xr : markedRoot c out x) (ar : ForestRoot c s a)
      (orig : origin x = a) (label : gLabel out x = gLabel s a)
      (mate : gLabel out x=1 → baseMate c out x = baseMate c s a)
      (up : gParU out x = gParU s a) (moving : treeParent c out x ≠ 2*c.N) : E x := by
    have marked : markedRoot c s a := ⟨ar,label ▸ xr.2⟩
    have descend (edge : treeParent c s a ≠ 2*c.N) :
        markedRoot c s (treeParent c s a) ∧ H (treeParent c s a)+1 = H a :=
      rank.next a marked (Nat.pos_of_ne_zero (fun z => edge ((rank.endAt a marked).1 z)))
    rcases xr.2 with even | odd
    · have prev := label.symm.trans even
      have live : baseMate c out x < c.N := by
        by_contra no
        exact moving (by simp only [treeParent,even,decide_eq_true_eq,ite_true]; exact ite_eq_right no)
      have eq := mate even
      have oldLive := eq ▸ live
      have nxt : treeParent c out x = topOf c out (baseMate c out x) := by
        simp only [treeParent,even,decide_eq_true_eq,ite_true]; exact ite_eq_left live
      have before : treeParent c s a = topOf c s (baseMate c s a) := by
        simp only [treeParent,prev,decide_eq_true_eq,ite_true]; exact ite_eq_left oldLive
      have sm := liveNode_bound (forest_top_root p oldLive).2.1
      obtain ⟨_,depth⟩ := descend (by rw [before]; omega)
      have tag := newLab.partner x xr.1 live
      rw [even] at tag
      change gLabel out (topOf c out (baseMate c out x)) = 2 at tag
      dsimp only [E]; rw [nxt]
      refine ⟨⟨(forest_top_root part live).2,Or.inr tag⟩,scale ?_,by simp [even,tag]⟩
      rw [ancestor live,eq,orig,← before]; omega
    · have was := label.symm.trans odd
      obtain ⟨ub,_,_,_⟩ := tree a ar was
      have before : treeParent c s a = topOf c s (gParU s a) := by simp [treeParent,was]
      obtain ⟨depth,tag⟩ := rank.odd_parent marked was
      rw [before] at tag depth
      have diff : topOf c s (gParU s a) ≠ id := by intro eq; rw [eq] at tag; change gLabel s id=2 at oddId; omega
      have outsideTop := expand_top_other wf.1 hit ub diff oldRoot.2
      have next : treeParent c out x = topOf c s (gParU s a) := by
        simp only [treeParent,odd,decide_eq_true_eq,ite_true,up]; exact outsideTop
      have tag' : gLabel out (topOf c s (gParU s a)) = 1 :=
        (expand_old_label wf p hit (forest_top_root p ub).2).trans tag
      dsimp only [E]; rw [next]
      refine ⟨⟨outsideTop ▸ (forest_top_root part ub).2,Or.inl tag'⟩,scale ?_,by simp [odd,tag']⟩
      rw [rootFix (forest_top_root p ub).2,orig]; omega
  apply ranked_of_descent (w := measure)
  constructor
  · intro x mark stop
    rcases mark.2 with even | odd
    · exact even
    · have oldUb := (expand_tree_links wf p tree links shape hit x mark.1 odd).1
      have small := liveNode_bound (forest_top_root part oldUb).2.1
      change gLabel out x = 2 at odd
      change topOf c out (gParU out x) < 2*c.N at small
      change treeParent c out x = 2*c.N at stop
      have eq : treeParent c out x = topOf c out (gParU out x) := by simp [treeParent,odd]
      rw [eq] at stop; omega
  · intro x mark moving
    change E x
    rcases expanded_roots wf p hit mark.1 with old | ⟨i,hi,rfl⟩
    · exact outside mark old (rootFix old) (expand_old_label wf p hit old) (fun _ => rfl)
        (expanded_old_parents wf p hit old).1 moving
    · by_cases atJ : i=j
      · subst i
        have tag := expand_label_child wf p hit hi
        change gLabel out (kid j) = expLabelVal j j L at tag
        simp only [expLabelVal,decide_true,ite_true] at tag
        apply outside mark oldRoot (sub hi) (tag.trans oddId.symm) (fun e => by
          change gLabel out (kid j) = 1 at e
          omega) _ moving
        have up := (expanded_child_parents wf p hit hi).1
        change gParU out (kid j) = expParUVal c s b (gParU s id) j j L at up
        simpa [expParUVal, expansionPort, decide_true] using up
      · have use {k} (hk : k < L) (par : treeParent c out (kid i) = kid k)
            (flip : (gLabel out (kid i) = 1 ↔ gLabel out (kid k) = 2))
            (mk : gLabel out (kid k)=1 ∨ gLabel out (kid k)=2)
            (less : expansionDistance j L k < expansionDistance j L i) : E (kid i) := by
          dsimp only [E]; rw [par]
          refine ⟨⟨expanded_child_root wf p hit hk,mk⟩,?_,flip⟩
          dsimp only [measure]; rw [sub hk,sub hi,kidDist hk,kidDist hi]; omega
        rcases mark.2 with even | odd
        · obtain ⟨k,hk,par,tag,less⟩ := expansion_even_parent wf p m pr links hit hi even
          exact use hk par ⟨fun _ => tag,fun _ => even⟩ (Or.inr tag) less
        · obtain ⟨k,hk,par,tag,less⟩ := expansion_odd_parent wf p tree links hit hi odd atJ
          change gLabel out (kid i) = 2 at odd
          change gLabel out (kid k) = 1 at tag
          exact use hk par ⟨fun h => by omega,fun h => by omega⟩ (Or.inl tag) less
end
section
open DSL Codec Math DualBudget
variable {c : Ctx} {s : State}
structure MatchingState (c : Ctx) (s : State) (A : ℕ) : Prop where
  wf : WellFormed c s
  forest : ForestPartition c s
  primal : PrimalState c s
  matchNodes : NodeMatch c s
  vacant : VacantSlots c s
  graph : GraphShape c s
  cycles : CycleLinks c s
  price : PriceBounds c s A
structure PhaseInvariant (c : Ctx) (s : State) (A : ℕ) (q : ℤ) : Prop extends MatchingState c s A where
  labels : SearchLabels c s
  ranked : ∃ H, RankedSearch c s H
  edges : TreeLinks c s
  parity : PhaseParity c s q
section
variable {A : ℕ} {q : ℤ} (h : PhaseInvariant c s A q)
include h
theorem phase_valid_expand
    (hit : expSlot c s < c.N) : PhaseInvariant c (expandOp c s) A q ∧ phaseRank c (expandOp c s) < phaseRank c s := by
  obtain ⟨H,r⟩ := h.ranked
  refine ⟨⟨⟨(cpt_expandOp.preserves h.wf),partition_expand h.wf hit h.forest,primal_expand h.wf hit h.primal,
    expand_node_match h.wf h.matchNodes,vacant_expand h.wf h.vacant hit,
    { h.graph with },expand_cycle_links h.wf hit h.cycles,
    { h.price with }⟩,?_,?_,?_,?_⟩,forest_expand_progress h.wf h.forest hit⟩
  · exact expansion_labels h.wf h.forest h.matchNodes h.primal h.cycles h.edges h.labels hit
  · exact expansion_ranked h.wf h.forest h.matchNodes h.primal h.labels h.edges h.cycles h.graph r hit
  · exact expand_tree_links h.wf h.forest h.edges h.cycles h.graph hit
  · let wf := h.wf
    let p := h.forest
    let par := h.parity
    obtain ⟨act,rt,lab,_⟩ := selected_expansion wf.1 hit
    refine ⟨par.blossom,?_⟩
    intro x hx marked
    apply par.marked x hx
    by_cases same : topOf c s x = expandedId c s
    · rw [same,lab]; decide
    · rw [expand_top_other wf.1 hit hx same rt.2,expand_old_label wf p hit (forest_top_root p hx).2] at marked
      exact marked
theorem phase_valid_dual
    (cap : 8*A ≤ c.offset) (go : hasDelta c s = true) (no : ¬structuralMove c s) :
    PhaseInvariant c (dualUpdateOp c s) (4*A) (q+deltaVal c s) ∧ structuralMove c (dualUpdateOp c s) ∧
    phaseRank c (dualUpdateOp c s) < phaseRank c s := by
  obtain ⟨H,r⟩ := h.ranked
  refine ⟨⟨⟨(cpt_dualUpdateOp.preserves h.wf),partition_dual h.forest,
    primal_dual_update h.wf.1 h.forest h.matchNodes h.primal h.labels h.graph h.price cap go,?_,?_,?_,
    dual_cycle_links h.wf.1 h.forest h.cycles h.graph h.price cap go,dual_price_bounds h.wf.1 h.price cap go⟩,
    ?_,?_,dual_tree_links h.wf.1 h.forest h.edges r h.price cap go,
    parity_after_dual h.wf.1 h.parity h.labels h.forest h.price cap go⟩,
    dual_next_progress h.wf h.forest h.primal h.graph h.parity h.price cap go no⟩
  all_goals simp [dualUpdateOp,go]
  · exact h.matchNodes
  · exact h.vacant
  · exact { h.graph with }
  · exact { h.labels with }
  · exact ⟨H,r.endAt,r.next,r.evenLabel⟩
end
theorem physical_tight {A : ℕ} (h : MatchingState c s A) (cap : 8*A ≤ c.offset)
    {u v : ℕ} (hu : u < c.N) (hv : v < c.N) (sel : isTightEdge c s u v = true) : TightPair c s u v := by
  simp [searchEdge, isTightEdge, and_eq_true] at sel
  have adj := sel.1.1.1.1
  have value := cross_price h.forest (Ne.symm sel.1.1.2)
  have nonneg := h.primal.feasible u hu v hv adj
  have zero := sel.2
  rw [bounded_slack h.wf.1 h.price cap hu hv,← value] at zero
  exact ⟨adj,by omega⟩
theorem selected_edge_data {A : ℕ} {q : ℤ} (h : PhaseInvariant c s A q)
    (cap : 8*A ≤ c.offset) (hit : tightU c s < c.N) :
    let u := tightU c s
    let v := tightV c s
    v < c.N ∧ TightPair c s u v ∧ gLabel s (topOf c s u) = 1 ∧
      topOf c s u ≠ topOf c s v ∧ (gLabel s (topOf c s v) ≠ 0 → gLabel s (topOf c s v) = 1) := by
  obtain ⟨hv,tr⟩ := selected_tight hit
  have edge := physical_tight h.toMatchingState cap hit hv tr
  simp [searchEdge,isTightEdge,and_eq_true] at tr
  have bound := h.labels.bound _ (forest_top_root h.forest hv).2
  exact ⟨hv,edge,tr.1.1.1.2,Ne.symm tr.1.1.2,by have := tr.1.2; omega⟩
section
variable {A : ℕ} {q : ℤ} (h : PhaseInvariant c s A q)
include h
theorem edge_state_valid :
    PhaseInvariant c (edgeState c s) A q := by
  obtain ⟨H,r⟩ := h.ranked
  have p := h.forest
  have pr := h.primal
  have l := h.cycles
  exact ⟨⟨edgeState_wf h.wf,{ p with toBlossomForest := { p.toBlossomForest with } },
    { pr with },h.matchNodes,h.vacant,
    { h.graph with },{ l with },
    { h.price with }⟩,{ h.labels with },
    ⟨H,r.endAt,r.next,r.evenLabel⟩,h.edges,{ h.parity with }⟩
theorem phase_valid_grow
    (cap : 8*A ≤ c.offset) (hit : tightU c s < c.N) (fresh : gLabel s (topOf c s (tightV c s)) = 0) :
    PhaseInvariant c (tightEdgeOp c s) A q ∧ phaseRank c (tightEdgeOp c s) < phaseRank c s := by
  let t := edgeState c s
  have eq : tightEdgeOp c s = growOp c t := by
    rw [tightEdge_choice]; simp [t,fresh]
  have ht := edge_state_valid h
  obtain ⟨H,rt⟩ := ht.ranked
  obtain ⟨hv,edge,even,_,_⟩ := selected_edge_data h cap hit
  obtain ⟨labels,less⟩ := grow_labels_progress ht.wf ht.forest ht.matchNodes ht.primal ht.labels hv fresh
  rw [eq]
  exact ⟨⟨⟨(cpt_growOp.preserves ht.wf),partition_grow ht.forest,primal_grow ht.primal,ht.matchNodes,h.vacant,
    { ht.graph with },grow_cycle_links ht.cycles,
    { h.price with }⟩,labels,ranked_grow ht.wf ht.forest ht.matchNodes ht.primal ht.labels rt hit hv even fresh,
    grow_tree_links ht.wf h.edges hit hv edge,parity_grow ht.wf ht.forest ht.matchNodes ht.primal ht.labels ht.cycles ht.graph
      { h.parity with } hit hv even fresh edge⟩,less⟩
end
theorem initial_matching (n t : ℕ) (a : EdgeTest n) (w : Weights n)
    (ht : 1 ≤ t) (hn : 2*t ≤ n) :
    let len := (graphTape t a w).length
    let c := mkCtx n t len
    let s := initialState n t len a w
    MatchingState c s (magnitude len 0) ∧ (∀ i < c.N, Even (gBz s i)) ∧ ExposedResidue c s 0 := by
  intro len c s
  obtain ⟨_,_,cert⟩ := cpt_initGraphOp
  obtain ⟨primal,prices,par,constant⟩ := initial_prices n t a w ht hn
  refine ⟨⟨(cert c _ (mkRawInitBit_spec n t a w ht hn).1).1,initial_partition n t len a w,
    primal,initial_nodeMatch n t len a w,initial_vacant n t len a w,
    initial_graph_shape n t len a w ht hn,initial_links n t len a w,prices⟩,par.blossom,?_⟩
  intro u hu _
  rw [show vertexPrice c s u = _ from constant u hu]
  omega
theorem phase_start_valid {A : ℕ} {q : ℤ}
    (h : MatchingState c s A) (evenZ : ∀ i < c.N, Even (gBz s i)) (free : ExposedResidue c s q) :
    PhaseInvariant c (phaseSearchStart c s) A q := by
  have label := mapArr aLabel (selectWord
    (both (cpt_isTop argA)
      (equalWords (arrayRead aMatch (cpt_getBase argA)) sizeExpr))
    oneExpr zeroExpr)
  have wf := (label.comp (setReg rPhaseDone zeroExpr)).preserves h.wf
  have p := h.forest
  have pr := h.primal
  have l := h.cycles
  exact ⟨⟨wf,{ p with toBlossomForest := { p.toBlossomForest with } },
    { pr with },h.matchNodes,h.vacant,
    { h.graph with },{ l with },
    { h.price with }⟩,phaseStart_labels p h.matchNodes pr,
    ⟨_,phaseStart_ranked c s⟩,phaseStart_tree_links c s,phaseStart_parity p h.matchNodes l h.graph evenZ free⟩
theorem phase_exhausted_result {A : ℕ} {q : ℤ}
    (h : PhaseInvariant c s A q) (openSize : 2*s.reg rMatched < c.N) (run : s.reg rDone = 0)
    (search : s.reg rPhaseDone = 0) (no : ¬structuralMove c s) (endSearch : hasDelta c s = false) :
    let out := phaseStepOp c s
    out.reg rDone = 2 ∧ ¬∃ m, PM c.N (fun u v => gAdj c out u v = 1) m := by
  have impossible : ¬ ∃ q, PM c.N (fun u v => gAdj c s u v = 1) q := by
    let p := h.forest
    let m := h.matchNodes
    let pr := h.primal
    let lab := h.labels
    let partialSize := openSize
    let exhausted := endSearch
    apply forest_failure p pr exhausted (fun v hv => lab.bound _ (forest_top_root p hv).2)
    · intro v hv label
      let b := topOf c s v
      have root : ForestRoot c s b := (forest_top_root p hv).2
      have single := no_delta_forces_singleton h.wf.1 (liveNode_bound root.1) (isTop_root root) label exhausted
      have mem := top_contains_vertex p hv
      change v ∈ nodeVertices c s b at mem
      simp [singleton_vertices single] at mem
      have base : getBase c s b = v := by simp [getBase,single,mem]
      have mv : baseMate c s b = gMatch s v := congrArg (gMatch s) base
      have matched : baseMate c s b < c.N := by
        grind only [gLabel, pr.unmatched, lab.exposed]
      have gc := lab.partner b root matched
      change gLabel s b = 2 at label
      rw [label] at gc
      have bound := mv ▸ matched
      have other : mateRoot c s b = topOf c s (gMatch s v) := congrArg (topOf c s) mv
      refine ⟨bound,other ▸ gc,?_⟩
      rw [← other,(baseMate_outside p m pr root matched).2.2.1,mv]
      exact (pr.mate v hv bound).2.1
    · obtain ⟨u,hu,free⟩ := primal_exposed pr partialSize
      let b := topOf c s u
      have root := (forest_top_root p hu).2
      have base : u = getBase c s b := by
        by_contra ne
        have inside := (m b root.1).2 u (top_contains_vertex p hu) ne
        have := vertex_bound inside.1
        omega
      have freeB := (congrArg (gMatch s) base.symm).trans free
      exact ⟨u,hu,lab.exposed b root freeB,freeB⟩
  have edge : ¬tightU c s < c.N := fun found => no (Or.inl found)
  have ex : ¬expSlot c s < c.N := fun found => no (Or.inr found)
  simp only [phaseStepOp,run,search,decide_true,Bool.and_self,ite_true,decide_eq_true_eq,ite_eq_right edge,
    ite_eq_right ex,dualUpdateOp,endSearch,false_eq_true,ite_false]
  exact ⟨rfl,impossible⟩
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
def JoinsNodes (c : Ctx) (s : State) (b d u v : ℕ) :=
  u ∈ nodeVertices c s b ∧ v ∈ nodeVertices c s d ∧ TightPair c s u v
private theorem node_vertex_bound {b u} (h : u ∈ nodeVertices c s b) : u < c.N :=
  range_filter_bound h
private theorem joins_reverse (shape : GraphShape c s) {b d u v}
    (h : JoinsNodes c s b d u v) : JoinsNodes c s d b v u :=
  ⟨h.2.1,h.1,tightPair_symm shape (node_vertex_bound h.1) (node_vertex_bound h.2.1) h.2.2⟩
private theorem odd_parent_edge (p : ForestPartition c s) (links : TreeLinks c s)
    {b d} (br : ForestRoot c s b) (odd : gLabel s b = 2) (parent : treeParent c s b = d) :
    JoinsNodes c s d b (gParU s b) (gParV s b) := by
  obtain ⟨hu,hv,vt,pair⟩ := links b br odd
  have dest := top_contains_vertex p hv
  rw [vt] at dest
  exact ⟨(by simpa [treeParent,odd] using parent) ▸ top_contains_vertex p hu,dest,pair⟩
private theorem even_parent_edge {H : ℕ → ℕ} (p : ForestPartition c s)
    (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H)
    {b d} (mark : markedRoot c s b) (even : gLabel s b = 1) (dr : ForestRoot c s d)
    (parent : treeParent c s b = d) :
    baseMate c s b = getBase c s d ∧ baseMate c s d = getBase c s b ∧
      JoinsNodes c s b d (getBase c s b) (baseMate c s b) := by
  have bound := liveNode_bound dr.1
  have pos : 0 < H b := by
    by_contra! zero
    have eq := (r.endAt _ mark).mp (by omega)
    omega
  obtain ⟨base,back,_⟩ := even_parent_pair p m pr r mark ((r.evenLabel _ mark).mp even) pos
  rw [parent] at base back
  have inside := (m b mark.1.1).1
  have dest := (m d dr.1).1
  rw [base] at dest
  have ub := node_vertex_bound inside
  have vb := node_vertex_bound dest
  exact ⟨base.symm,back,inside,dest,(pr.mate _ ub vb).2.2,pr.tight _ ub vb⟩
theorem contraction_edges {H : ℕ → ℕ} (wf : WellFormed c s)
    (p : ForestPartition c s) (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H)
    (links : TreeLinks c s) (shape : GraphShape c s) (tr : ContractTrace c s) (small : shL c s ≤ c.N)
    (hu : s.reg rSaveU < c.N) (hv : s.reg rSaveV < c.N) (selected : TightPair c s (s.reg rSaveU) (s.reg rSaveV))
    (i : ℕ) (hi : i < shL c s) :
    let j := nextCycleChild (shL c s) i
    JoinsNodes c s (shKid c s i) (shKid c s j) (shEdgeU c s i) (shEdgeV c s i) ∧
    (i%2 = 1 → shEdgeU c s i = getBase c s (shKid c s i) ∧ shEdgeV c s i = getBase c s (shKid c s j)
      ∧ gMatch s (shEdgeU c s i) = shEdgeV c s i) := by
  let j := nextCycleChild (shL c s) i
  have jb : j < shL c s := by dsimp [j,nextCycleChild]; split <;> omega
  have cap := wf.1.h4N
  have word : (i+1)%2^c.B = i+1 := mod_eq_of_lt (by omega)
  have isOdd {b} (mark : markedRoot c s b) (no : gLabel s b ≠ 1) : gLabel s b = 2 :=
    mark.2.resolve_left no
  have prefixParity := tr.prefixOdd
  dsimp only
  simp [shEdgeU,shEdgeV,shEndpoint,word]
  by_cases left : i+1 < shL1 c s
  · have lcap := tr.prefixBound
    have next : i+1 < shL c s := by omega
    rw [ite_eq_left left,ite_eq_left left,show nextCycleChild (shL c s) i = i+1 from ite_eq_left next]
    obtain ⟨parent,parity⟩ := tr.left i left
    by_cases phase : i%2 = 0
    · simp [ite_eq_left phase]
      exact ⟨odd_parent_edge p links (tr.marked _ next).1
        (isOdd (tr.marked _ next) (fun h => by have := parity.mp h; omega)) parent,
        fun h => by omega⟩
    · have odd : i%2 = 1 := by omega
      rw [ite_eq_right phase,ite_eq_right phase]
      obtain ⟨base,back,pair⟩ := even_parent_edge p m pr r (tr.marked _ next) (parity.mpr odd)
        (tr.marked _ hi).1 parent
      exact ⟨joins_reverse shape pair,fun _ => ⟨base,rfl,by change gMatch s (baseMate c s _) = _; rw [base]; exact back⟩⟩
  · rw [ite_eq_right left,ite_eq_right left]
    by_cases bridge : i+1 = shL1 c s
    · rw [ite_eq_left bridge,ite_eq_left bridge]
      obtain ⟨source,target⟩ := tr.bridge i bridge
      rw [source,target]
      exact ⟨⟨top_contains_vertex p hu,top_contains_vertex p hv,selected⟩,fun h => by omega⟩
    · rw [ite_eq_right bridge,ite_eq_right bridge]
      obtain ⟨parent,parity⟩ := tr.right i hi (by omega)
      by_cases phase : (i-shL1 c s)%2 = 0
      · rw [ite_eq_left phase,ite_eq_left phase]
        obtain ⟨base,_,pair⟩ := even_parent_edge p m pr r (tr.marked _ hi) (parity.mpr (by omega))
          (tr.marked _ jb).1 parent
        exact ⟨pair,fun _ => ⟨rfl,base,rfl⟩⟩
      · rw [ite_eq_right phase,ite_eq_right phase]
        have color := isOdd (tr.marked _ hi) (fun h => by have := parity.mp h; omega)
        exact ⟨joins_reverse shape (odd_parent_edge p links (tr.marked _ hi).1 color parent),fun h => by omega⟩
theorem shrink_read_edges (valid : CtxValid c) {b i} (hb : b < c.N) (hi : i < c.N) :
    let out := shrinkOp c s
    gBedgeU c out b i = (if b = freeSlot c s ∧ i < shL c s then shEdgeU c s i else gBedgeU c s b i) ∧
    gBedgeV c out b i = (if b = freeSlot c s ∧ i < shL c s then shEdgeV c s i else gBedgeV c s b i) := by
  dsimp only
  constructor
  · unfold gBedgeU
    rw [idx2D_eq valid hb hi]
    change ((List.range c.N).flatMap (fun k => (List.range c.N).map (fun j =>
      if decide (k = freeSlot c s) && decide (j < shL c s) then shEdgeU c s j else gBedgeU c s k j))).getD _ 0 = _
    rw [getD_flatMap_range _ _ _ _ hb hi]
    simp [and_eq_true]
    rw [← idx2D_eq valid hb hi]; rfl
  · unfold gBedgeV
    rw [idx2D_eq valid hb hi]
    change ((List.range c.N).flatMap (fun k => (List.range c.N).map (fun j =>
      if decide (k = freeSlot c s) && decide (j < shL c s) then shEdgeV c s j else gBedgeV c s k j))).getD _ 0 = _
    rw [getD_flatMap_range _ _ _ _ hb hi]
    simp [and_eq_true]
    rw [← idx2D_eq valid hb hi]; rfl
theorem shrink_live_data (wf : WellFormed c s) (room : freeSlot c s < c.N)
    {b} (live : liveNode c s b) :
    nodeVertices c (shrinkOp c s) b = nodeVertices c s b ∧ getBase c (shrinkOp c s) b = getBase c s b := by
  rcases live with single | ⟨i,hi,rfl⟩
  · rw [singleton_vertices single,singleton_vertices single]; simp [getBase,single]
  · have bnd := range_filter_bound hi
    have ne : i ≠ freeSlot c s := by
      rintro rfl
      have yes := (mem_filter.mp hi).2
      have no := freeSlot_empty room
      omega
    simp_all [vertices_of_slot, shrink_old_vertices, shrink_base_slot]
theorem shrink_cycle_links {H : ℕ → ℕ} (wf : WellFormed c s) (p : ForestPartition c s)
    (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H) (tree : TreeLinks c s)
    (shape : GraphShape c s) (old : CycleLinks c s) (tr : ContractTrace c s)
    (lengthOK : 3 ≤ shL c s ∧ shL c s ≤ c.N) (odd : Odd (shL c s))
    (hu : s.reg rSaveU < c.N) (hv : s.reg rSaveV < c.N) (selected : TightPair c s (s.reg rSaveU) (s.reg rSaveV)) :
    CycleLinks c (shrinkOp c s) := by
  let b := freeSlot c s
  let out := shrinkOp c s
  let L := shL c s
  have room : b < c.N := forest_free_slot wf.1.hN p.toBlossomForest
  have lengthRead := shrink_len wf room
  have child (i) (hi : i < L) : gBkids c out b i = shKid c s i :=
    shrink_child wf.1 room (lt_of_lt_of_le hi lengthOK.2) hi
  have edges (i) (hi : i < L) : gBedgeU c out b i = shEdgeU c s i ∧ gBedgeV c out b i = shEdgeV c s i := by
    obtain ⟨u,v⟩ := shrink_read_edges (s := s) wf.1 room (lt_of_lt_of_le hi lengthOK.2)
    grind only
  have oldEdges {d} (hd : d ∈ activeSlots c s) {i} (hi : i < gBlen s d) :
      gBedgeU c out d i = gBedgeU c s d i ∧ gBedgeV c out d i = gBedgeV c s d i := by
    have ne : d ≠ b := by
      rintro rfl
      have yes := (mem_filter.mp hd).2
      have no : gAct s b = 0 := freeSlot_empty room
      omega
    obtain ⟨u,v⟩ := shrink_read_edges (s := s) wf.1 (range_filter_bound hd)
      (lt_of_lt_of_le hi (p.length _ hd).2)
    grind only
  have extend {d e u v} (ld : liveNode c s d) (le : liveNode c s e) (edge : JoinsNodes c s d e u v) :
      JoinsNodes c out d e u v := by
    refine ⟨(shrink_live_data wf room ld).1 ▸ edge.1,(shrink_live_data wf room le).1 ▸ edge.2.1,
      edge.2.2.1,?_⟩
    exact (shrink_slack_unchanged wf room _ _).trans edge.2.2.2
  have splitSlot {d} (hd : d ∈ activeSlots c out) : d = b ∨ d ∈ activeSlots c s := by
    rw [show activeSlots c out = _ from shrink_slots wf room,mem_insert] at hd
    exact hd
  have wrap {l i : ℕ} (hi : i < l) : nextCycleChild l i < l := by unfold nextCycleChild; split <;> omega
  have unroll {l i : ℕ} (hi : i < l) (od : Odd l) (take : i%2 = 1) : i+1 < l := by
    obtain ⟨k,h⟩ := od; omega
  constructor
  · intro d hd
    rcases splitSlot hd with rfl | live
    · exact lengthRead ▸ odd
    · exact (shrink_old_tables wf p.toBlossomForest live).1 ▸ old.oddLength _ live
  · intro d hd i hi
    rcases splitSlot hd with rfl | live
    · rw [lengthRead] at hi ⊢
      have next := wrap hi
      rw [(edges _ hi).1,(edges _ hi).2,child _ hi,child _ next]
      exact extend (tr.marked _ hi).1.1 (tr.marked _ next).1.1
        (contraction_edges wf p m pr r tree shape tr lengthOK.2 hu hv selected i hi).1
    · obtain ⟨len,kid⟩ := shrink_old_tables wf p.toBlossomForest live
      rw [len] at hi ⊢
      have next := wrap hi
      rw [(oldEdges live hi).1,(oldEdges live hi).2,kid _ hi,kid _ next]
      exact extend (p.childrenLive _ live _ hi) (p.childrenLive _ live _ next) (old.edges _ live _ hi)
  · intro d hd
    rcases splitSlot hd with rfl | live
    · have pos : 0 < L := by have := lengthOK.1; omega
      have prefixParity := tr.prefixOdd
      have first : shKid c s 0 = shLca c s := by simp [shKid,shLca,show 0 < shL1 c s by omega]
      rw [child 0 pos,(shrink_live_data wf room (tr.marked _ pos).1.1).2,first]
      exact (shrink_base_slot wf _ room).trans (ite_eq_left rfl)
    · have pos : 0 < gBlen s d := by have := (p.length d live).1; omega
      rw [(shrink_old_tables wf p.toBlossomForest live).2 _ pos,(shrink_live_data wf room (Or.inr ⟨d,live,rfl⟩)).2,
        (shrink_live_data wf room (p.childrenLive d live 0 pos)).2]
      exact old.base d live
  · intro d hd i hi take
    rcases splitSlot hd with rfl | live
    · rw [lengthRead] at hi
      have next := unroll hi odd take
      rw [(edges _ hi).1,(edges _ hi).2,child _ hi,child _ next,(shrink_live_data wf room (tr.marked _ hi).1.1).2,
        (shrink_live_data wf room (tr.marked _ next).1.1).2]
      have pair := (contraction_edges wf p m pr r tree shape tr lengthOK.2 hu hv selected i hi).2 take
      rw [show nextCycleChild (shL c s) i = i+1 from ite_eq_left next] at pair
      exact ⟨pair.1,pair.2.1,pair.2.2⟩
    · obtain ⟨len,kid⟩ := shrink_old_tables wf p.toBlossomForest live
      rw [len] at hi
      have next := unroll hi (old.oddLength _ live) take
      rw [(oldEdges live hi).1,(oldEdges live hi).2,kid _ hi,kid _ next,
        (shrink_live_data wf room (p.childrenLive _ live _ hi)).2,(shrink_live_data wf room (p.childrenLive _ live _ next)).2]
      exact old.paired d live i hi take
end
section
open DSL Codec Math DualBudget
variable {c : Ctx} {s : State}
private theorem old_live_ne_free {b} (live : liveNode c s b)
    (room : freeSlot c s < c.N) : b ≠ contractedId c s := by
  rcases live with small | ⟨i,hi,rfl⟩
  · unfold contractedId; omega
  · intro eq
    have flag := (mem_filter.mp hi).2
    have zero := freeSlot_empty room
    rw [(Nat.add_left_cancel eq)] at flag; omega
theorem contract_tree_and_parity {q : ℤ} (wf : WellFormed c s) (p : ForestPartition c s)
    (part : ForestPartition c (shrinkOp c s)) (corr : RootCorrespondence c s)
    (even : gLabel s (shLca c s) = 1) (tr : ContractTrace c s) (len : shL c s ≤ c.N)
    (vac : gBpar s (contractedId c s) = 2*c.N) (tree : TreeLinks c s) (par : PhaseParity c s q) :
    TreeLinks c (shrinkOp c s) ∧ PhaseParity c (shrinkOp c s) q := by
  have room := forest_free_slot wf.1.hN p.toBlossomForest
  constructor
  · intro b root odd
    have oldLab := (corr.label b root).symm.trans odd
    have id : originalRoot c s b = b := by grind only [contractedId, originalRoot, shLca]
    rw [id] at oldLab
    have oldRoot := id ▸ corr.live b root
    obtain ⟨hu,hv,top,edge⟩ := tree b oldRoot oldLab
    have dest := top_contains_vertex p hv
    rw [top] at dest
    rw [← (shrink_live_data wf room oldRoot.1).1,← topBlock_vertices part root.1 root.2] at dest
    exact ⟨hu,hv,(mem_filter.mp dest).2,edge.1,(shrink_slack_unchanged wf room _ _).trans edge.2⟩
  · refine ⟨fun i hi => ?_,?_⟩
    · rw [shrink_z wf hi]; split
      · exact ⟨0,rfl⟩
      · exact par.blossom i hi
    · intro u hu mark
      let b := topOf c s u
      obtain ⟨depth,root⟩ := forest_top_root p hu
      have top := shrink_top wf room len vac (fun _ ⟨i,hi,eq⟩ => eq ▸ (tr.marked _ hi).1.2)
        hu depth root.2
      apply par.marked u hu
      rw [top] at mark
      split at mark
      · rename_i found
        obtain ⟨i,hi,eq⟩ := (shrink_child_found wf room len _).mp found
        have labels := (tr.marked _ hi).2
        rw [eq] at labels
        omega
      · rw [shrink_label wf room (liveNode_bound root.1),ite_eq_right (old_live_ne_free root.1 room)] at mark
        exact mark
theorem contract_prices {A : ℕ} (wf : WellFormed c s) (old : PriceBounds c s A) :
    PriceBounds c (shrinkOp c s) A := by
  refine ⟨old.vertex,fun i hi => ?_,old.weight⟩
  rw [shrink_z wf hi]; split
  · omega
  · exact old.blossom i hi

end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
theorem child_vertices_subset (p : ForestPartition c s) {b i}
    (act : b ∈ activeSlots c s) (hi : i < gBlen s b) :
    nodeVertices c s (gBkids c s b i) ⊆ nodeVertices c s (c.N+b) := by
  rw [p.parts b act]
  exact fun _ mem => mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem⟩
structure CycleBases (c : Ctx) (s : State) : Prop where
  base : ∀ b ∈ activeSlots c s, getBase c s (c.N+b) = getBase c s (gBkids c s b 0)
  endpoints : ∀ b ∈ activeSlots c s, ∀ i < gBlen s b, i%2=1 →
    gBedgeU c s b i = getBase c s (gBkids c s b i) ∧
    gBedgeV c s b i = getBase c s (gBkids c s b (nextCycleChild (gBlen s b) i))
theorem CycleLinks.bases (links : CycleLinks c s) : CycleBases c s := by
  refine ⟨links.base,?_⟩
  intro b h i hi take
  obtain ⟨n,hn⟩ := (links.oddLength b h)
  have next : i+1 < gBlen s b := by omega
  obtain ⟨u,v,_⟩ := links.paired b h i hi take
  rw [show nextCycleChild (gBlen s b) i = i+1 from ite_eq_left next]
  exact ⟨u,v⟩
theorem base_vertex_from_layout (p : ForestPartition c s) (g : CycleGeometry c s)
    (l : CycleBases c s) {d} (live : liveNode c s d) : getBase c s d ∈ nodeVertices c s d := by
  rcases live with small | ⟨b,act,rfl⟩
  · rw [singleton_vertices small]; simp [getBase,small]
  · have hi : 0 < gBlen s b := by have := (p.length b act).1; omega
    have kid := p.childrenLive b act 0 hi
    have par := p.childParent b act 0 hi
    have hb := range_filter_bound act
    have inc := (forest_parent_grows p kid (by rw [par]; omega)).2
    have step : topStep c s (gBkids c s b 0) = c.N+b := by simp [topStep,par,show c.N+b < 2*c.N by omega]
    rw [step] at inc
    have less := card_lt_card inc
    rw [l.base b act]
    exact child_vertices_subset p act hi (base_vertex_from_layout p g l kid)
termination_by (nodeVertices c s d).card
section
open DSL Codec Function Finset
section
variable {c : Ctx} {s : State} (p : ForestPartition c s)
include p
theorem carrier_stops (k d) (live : liveNode c s d) (elapsed : c.N ≤ (nodeVertices c s d).card+k) :
    (baseParent c s)^[k+1] d = (baseParent c s)^[k] d := by
  by_cases fixed : baseParent c s d=d
  · rw [iterate_fixed fixed,iterate_fixed fixed]
  obtain ⟨bound,step⟩ : gBpar s d<2*c.N ∧ baseParent c s d=gBpar s d := by
    by_cases h : gBpar s d<2*c.N ∧ gBkids c s (gBpar s d-c.N) 0=d <;>
      simp_all [baseParent]
  have parent : topStep c s d=baseParent c s d := by simp [topStep,bound,step]
  obtain ⟨active,inc⟩ := forest_parent_grows p live bound.ne
  rw [parent] at active inc
  have grows := card_lt_card inc
  have cap : (nodeVertices c s (baseParent c s d)).card ≤ c.N :=
    (card_le_card (filter_subset _ _)).trans_eq (card_range c.N)
  cases k with
  | zero => omega
  | succ k =>
    exact (iterate_succ_apply _ (k+1) d).trans
      ((carrier_stops k _ active (by omega)).trans (iterate_succ_apply _ k d).symm)
termination_by k
theorem tree_base {d} (layout : CycleBases c s) (live : liveNode c s d) :
    treePartner c s (getBase c s d)=treePartner c s d := by
  rcases live with small | ⟨b,act,rfl⟩
  · simp [getBase,small]
  · have length := (p.length b act).1
    have first : 0<gBlen s b := by omega
    let child := gBkids c s b 0
    have live := p.childrenLive b act 0 first
    have par : gBpar s child=c.N+b := p.childParent b act 0 first
    have bound := range_filter_bound act
    have isSmall : c.N+b<2*c.N := by omega
    have rise : baseParent c s child=c.N+b := by simp [baseParent,par,isSmall,child]
    have inc := (forest_parent_grows p live (by change gBpar s child ≠ _; rw [par]; omega)).2
    have link : topStep c s child=c.N+b := by simp [topStep,par,isSmall]
    change nodeVertices c s child ⊂ nodeVertices c s (topStep c s child) at inc
    rw [link] at inc
    have less := card_lt_card inc
    rw [layout.base b act,tree_base layout live]
    apply congrArg (carrierPartner c s)
    change (baseParent c s)^[c.N] child = (baseParent c s)^[c.N] (c.N+b)
    rw [← carrier_stops p c.N child live (by omega),iterate_succ_apply,rise]
termination_by (nodeVertices c s d).card
theorem tree_paired {b i} (act : b∈activeSlots c s) (hi : i<gBlen s b) (nonzero : i≠0) :
    treePartner c s (gBkids c s b i) =
      if i%2=1 then gBedgeV c s b i else gBedgeU c s b (i-1) := by
  let d := gBkids c s b i
  have par : gBpar s d=c.N+b := p.childParent b act i hi
  have hb := range_filter_bound act
  have diff : gBkids c s b 0≠d := fun eq => nonzero (p.distinct b act 0 (by omega) i hi eq).symm
  have stop : baseParent c s d=d := by simp [baseParent,par,diff,show c.N+b<2*c.N by omega]
  change carrierPartner c s ((baseParent c s)^[c.N] d)=_
  rw [iterate_fixed stop]
  have pos : findKidPos c s b d=i := child_position p act hi
  simp [carrierPartner,par,show c.N+b≠2*c.N by omega,pos]
end
theorem rootPartnerValue {c : Ctx} {s : State} {d} (root : ForestRoot c s d) :
    treePartner c s d=baseMate c s d := by
  have stop : baseParent c s d=d := by simp [baseParent,root.2]
  simp [treePartner,baseCarrier,iterate_fixed stop,carrierPartner,root.2,baseMate]

theorem installed_read {c : Ctx} {s : State} {x} (hx : x<c.N) :
    gMatch (installPartners c s) x=treePartner c s x := by
  change ((List.range c.N).map _).getD x 0=_
  simp [List.getD,hx]
def CycleMates (c : Ctx) (s : State) : Prop :=
  ∀ b ∈ activeSlots c s, ∀ i < gBlen s b, i%2=1 →
    gMatch s (gBedgeU c s b i)=gBedgeV c s b i ∧ gMatch s (gBedgeV c s b i)=gBedgeU c s b i
def InteriorMate (c : Ctx) (s : State) (d x : ℕ) : Prop :=
  gMatch s x ∈ nodeVertices c s d ∧ gMatch s x≠getBase c s d ∧
    gMatch s (gMatch s x)=x ∧ TightPair c s x (gMatch s x)
variable {c : Ctx} {s : State} (p : ForestPartition c s) (links : CycleLinks c s)
    (pairs : CycleMates c s) (graph : GraphShape c s)
include p links
theorem child_interior {b i x} (act : b∈activeSlots c s) (hi : i<gBlen s b)
    (mem : x∈nodeVertices c s (gBkids c s b i)) (away : i=0 → x≠getBase c s (gBkids c s b i)) :
    x∈nodeVertices c s (c.N+b) ∧ x≠getBase c s (c.N+b) := by
  refine ⟨child_vertices_subset p act hi mem,?_⟩
  rw [links.base b act]
  have first : 0<gBlen s b := by omega
  by_cases eq : i=0
  · exact eq ▸ away eq
  intro same
  apply disjoint_left.mp (p.apart b act i hi 0 first eq) mem
  rw [same]
  exact base_vertex_from_layout p links.geometry links.bases (p.childrenLive b act 0 first)
include pairs graph
theorem cycle_neighbors {b i} (act : b∈activeSlots c s) (hi : i<gBlen s b) (odd : i%2=1) :
    InteriorMate c s (c.N+b) (getBase c s (gBkids c s b i)) ∧
    InteriorMate c s (c.N+b) (getBase c s (gBkids c s b (i+1))) := by
  obtain ⟨k,hk⟩ := links.oddLength b act
  have later : i+1<gBlen s b := by omega
  obtain ⟨left,right,_⟩ := links.paired b act i hi odd
  obtain ⟨um,vm,tight⟩ := links.edges b act i hi
  rw [show nextCycleChild (gBlen s b) i=i+1 from ite_eq_left later] at vm
  obtain ⟨uv,vu⟩ := pairs b act i hi odd
  obtain ⟨iu,nu⟩ := child_interior p links act hi um (by omega)
  obtain ⟨iv,nv⟩ := child_interior p links act later vm (by omega)
  rw [← left,← right]
  unfold InteriorMate
  rw [uv,vu]
  exact ⟨⟨iv,nv,rfl,tight⟩,iu,nu,uv,tightPair_symm graph (range_filter_bound um) (range_filter_bound vm) tight⟩
theorem interior_mate {d x} (live : liveNode c s d)
    (mem : x∈nodeVertices c s d) (away : x≠getBase c s d) : InteriorMate c s d x := by
  rcases live with small | ⟨b,act,rfl⟩
  · simp_all [singleton_vertices,getBase]
  · rw [p.parts b act] at mem
    obtain ⟨i,ir,inside⟩ := mem_biUnion.mp mem
    have hi := mem_range.mp ir
    by_cases base : x=getBase c s (gBkids c s b i)
    · rw [base]
      by_cases odd : i%2=1
      · exact (cycle_neighbors p links pairs graph act hi odd).1
      · have nz : i≠0 := by rintro rfl; exact away (base.trans (links.base b act).symm)
        have step : i-1+1=i := by omega
        exact step ▸ (cycle_neighbors p links pairs graph act (show i-1<gBlen s b by omega) (by omega)).2
    · have child := p.childrenLive b act i hi
      have par := p.childParent b act i hi
      have hb := range_filter_bound act
      have inc := (forest_parent_grows p child (by rw [par]; omega)).2
      rw [show topStep c s (gBkids c s b i)=c.N+b by simp [topStep,par,show c.N+b<2*c.N by omega]] at inc
      have less := card_lt_card inc
      obtain ⟨inner,ne,back,tight⟩ := interior_mate child inside base
      obtain ⟨outer,off⟩ := child_interior p links act hi inner (fun _ => ne)
      exact ⟨outer,off,back,tight⟩
termination_by (nodeVertices c s d).card
theorem all_tree_partners
    (outsideMate : ∀ b, ForestRoot c s b → baseMate c s b=c.N ∨
      (baseMate c s b<c.N ∧ gMatch s (baseMate c s b)=getBase c s b ∧ TightPair c s (getBase c s b) (baseMate c s b))) :
    ∀ x<c.N, gMatch s x=c.N ∨ (gMatch s x<c.N ∧ gMatch s (gMatch s x)=x ∧ TightPair c s x (gMatch s x)) := by
  intro x hx
  have root := (forest_top_root p hx).2
  by_cases base : x=getBase c s (topOf c s x)
  · exact base ▸ outsideMate _ root
  · obtain ⟨within,_,back,tight⟩ := interior_mate p links pairs graph root.1 (top_contains_vertex p hx) base
    exact Or.inr ⟨range_filter_bound within,back,tight⟩
end
def OnAugmentPath (c : Ctx) (s : State) (H : ℕ → ℕ) (b d : ℕ) :=
  ∃ k ≤ H b, pathNode c s H b k = d
section
variable {H : ℕ → ℕ} (p : ForestPartition c s)
include p
theorem path_tree (r : RankedSearch c s H)
    {b} (mark : markedRoot c s b) {k} (hk : k ≤ H b) :
    rootOf c s (pathNode c s H b k) = rootOf c s b := by
  obtain ⟨ok,level⟩ := pathNode_spec p r mark hk
  have end' := (ranked_depth p r ok).2.2
  obtain ⟨bound,_,end0⟩ := ranked_depth p r mark
  rw [end',end0,level]
  simp only [pathNode,ancestor,min_eq_left (show k ≤ c.N by omega),
    min_eq_left (show H b-k ≤ c.N by omega),min_eq_left (Nat.le_of_lt bound),
    ← iterate_add_apply,show k+(H b-k)=H b by omega]
theorem two_paths_apart (r : RankedSearch c s H)
    {a b d} (ma : markedRoot c s a) (mb : markedRoot c s b) (apart : rootOf c s a ≠ rootOf c s b)
    (one : OnAugmentPath c s H a d) : ¬ OnAugmentPath c s H b d := by
  obtain ⟨i,hi,rfl⟩ := one
  rintro ⟨k,hk,same⟩
  grind only [path_tree]
theorem path_bottom_free
    (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H)
    {b} (mark : markedRoot c s b) :
    baseMate c s (pathNode c s H b 0) = c.N := by
  let d := pathNode c s H b 0
  obtain ⟨dm,zero⟩ := pathNode_spec p r mark (Nat.zero_le _)
  have color := (r.evenLabel _ dm).mpr (by rw [zero])
  have end' := (r.endAt _ dm).mp zero
  have ub := mem_range.mp (mem_filter.mp (m d dm.1.1).1).1
  apply pr.unmatched _ ub
  intro matched
  have small : baseMate c s d < c.N := matched
  have parent : treeParent c s d = mateRoot c s d := by
    grind only [treeParent, gLabel, mateRoot, baseMate]
  have live := (forest_top_root p small).2.1
  change treeParent c s d = 2*c.N at end'
  have bound : mateRoot c s d < 2*c.N := liveNode_bound live
  omega
theorem path_even_mates
    (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H)
    {b} (mark : markedRoot c s b) {k} (hi : k+1 ≤ H b) (odd : k%2=1) :
    let U := pathNode c s H b
    baseMate c s (U (k+1)) = getBase c s (U k) ∧ baseMate c s (U k) = getBase c s (U (k+1)) := by
  obtain ⟨a,b,_⟩ := path_pair p m pr r mark hi odd
  omega

theorem path_odd_edge
    (r : RankedSearch c s H) (tree : TreeLinks c s) {b} (mark : markedRoot c s b) {k}
    (hi : k+1 ≤ H b) (even : k%2=0) :
    let U := pathNode c s H b
    let d := U (k+1)
    gParU s d ∈ nodeVertices c s (U k) ∧ gParV s d ∈ nodeVertices c s d ∧ TightPair c s (gParU s d) (gParV s d) := by
  intro U d
  obtain ⟨ok,level⟩ := pathNode_spec p r mark hi
  have color := ok.2.resolve_left (fun h => by have := (r.evenLabel _ ok).mp h; rw [level] at this; omega)
  obtain ⟨hu,hv,vt,e⟩ := tree _ ok.1 color
  have ut := by simpa [treeParent,color] using (pathNode_parent p r mark hi)
  have a := top_contains_vertex p hu
  have v := top_contains_vertex p hv
  rw [ut] at a; rw [vt] at v
  exact ⟨a,v,e⟩
end
structure ChainCore (c : Ctx) (s : State) : Prop where
  forest : ForestPartition c s
  graph : GraphShape c s
  cycles : CycleLinks c s
  stored : CycleMates c s
section
open DSL Codec Function Finset
theorem node_partners {c : Ctx} {s : State} (p : ForestPartition c s) (links : CycleLinks c s)
    (graph : GraphShape c s) (pairs : CycleMates c s) : NodeMatch c s := by
  intro d live
  refine ⟨base_vertex_from_layout p links.geometry links.bases live,?_⟩
  intro x mem ne
  obtain ⟨within,off,back,tight⟩ := interior_mate p links pairs graph live mem ne
  refine ⟨within,off,?_,back⟩
  intro eq
  have loop := tight.1
  rw [eq] at loop
  exact graph.noLoop x (range_filter_bound mem) loop
theorem pairs_of_links {c : Ctx} {s : State} (links : CycleLinks c s)
    (inverse : ∀ x<c.N, gMatch s x<c.N → gMatch s (gMatch s x)=x) : CycleMates c s := by
  intro b act i hi odd
  have val := (links.paired b act i hi odd).2.2
  have bounds := links.geometry.bounds act hi
  exact ⟨val, val ▸ inverse _ bounds.1 (val ▸ bounds.2)⟩
end
theorem node_odd {B : Finset ℕ} {x : ℕ} {mate : ℕ → ℕ} (h : MatchesExcept B x mate) : Odd B.card := by
  let T := B.erase x
  have m {u} (hu : u ∈ T) := h.2 u (mem_erase.mp hu).2 (mem_erase.mp hu).1
  obtain ⟨k,hk⟩ := fixed_point_free_involution_even_card (U := T) (m := mate)
    (fun _ hu => mem_erase.mpr ⟨(m hu).2.1,(m hu).1⟩)
    (fun _ hu => (m hu).2.2.1) (fun _ hu => (m hu).2.2.2)
  have count : T.card+1=B.card := Finset.card_erase_add_one h.1
  exact ⟨k,by omega⟩
open DualBudget
theorem phase_valid_shrink {A : ℕ} {q : ℤ} (h : PhaseInvariant c s A q)
    (cap : 8*A ≤ c.offset) (hit : tightU c s < c.N)
    (marked : gLabel s (topOf c s (tightV c s)) ≠ 0)
    (common : rootOf c s (topOf c s (tightU c s)) = rootOf c s (topOf c s (tightV c s))) :
    PhaseInvariant c (tightEdgeOp c s) A q ∧ phaseRank c (tightEdgeOp c s) < phaseRank c s := by
  let t := edgeState c s
  have ht := edge_state_valid h
  have eq : tightEdgeOp c s = shrinkOp c t := by
    rw [tightEdge_choice]; simp [t,marked,common]
  obtain ⟨H,r⟩ := h.ranked
  rw [eq]
  have rt : RankedSearch c t H := { r with }
  obtain ⟨hv,pair,eu,ne,label⟩ := selected_edge_data h cap hit
  have ev := label marked
  have u := (forest_top_root h.forest hit).2
  have v := (forest_top_root h.forest hv).2
  have same := common
  obtain ⟨⟨lengthOK,odd,roots,unique⟩,lca,level,shallow,parity,trace⟩ := contraction_pairs ht.wf ht.forest ht.matchNodes ht.primal rt u v eu ev same ne
  have even := (rt.evenLabel _ lca).mpr (level ▸ parity)
  have room := forest_free_slot ht.wf.1.hN ht.forest.toBlossomForest
  have clear := freeSlot_clear ht.vacant room
  have part := partition_shrink ht.wf ht.forest lengthOK roots unique clear
  have less := ranked_shrink_gain ht.wf ht.forest trace lengthOK roots clear
  let out := shrinkOp c t
  have links := shrink_cycle_links ht.wf ht.forest ht.matchNodes ht.primal rt ht.edges ht.graph ht.cycles trace lengthOK odd hit hv pair
  have inv : ∀ x < c.N, gMatch out x < c.N → gMatch out (gMatch out x) = x :=
    fun x hx hm => (ht.primal.mate x hx hm).2.1
  have graph : GraphShape c out := {ht.graph with}
  have nm := node_partners part links graph (pairs_of_links links inv)
  have slack := shrink_slack_unchanged ht.wf room
  have pr : PrimalState c out := by
    refine ⟨ht.primal.agrees,ht.primal.mate,ht.primal.unmatched,?_,?_,
      fun x hx y hy e => (slack x y).symm ▸ ht.primal.feasible x hx y hy e,
      fun x hx hm => (slack x _).symm ▸ ht.primal.tight x hx hm⟩
    · intro b act
      have cert := nm (c.N+b) (Or.inr ⟨b,act,rfl⟩)
      rw [vertices_of_slot] at cert; exact node_odd cert
    · exact fun _ act => node_full_of_involution nm (fun x hx hm => ⟨(ht.primal.mate x hx hm).1,inv x hx hm⟩) act
  have vac := vacant_shrink ht.wf ht.vacant room lengthOK.2 (fun i hi => (roots i hi).1)
  have corr := contract_roots ht.wf ht.forest part lengthOK.2 clear roots lca.1 even
  have lab := shrink_labels ht.forest ht.matchNodes part nm pr ht.labels corr
  have rank := contract_ranked ht.forest part ht.matchNodes nm pr rt corr even
    (fun b br odd => (ht.edges b br odd).1) (contract_lift ht.wf ht.forest lengthOK.2 clear roots shallow)
  obtain ⟨tree,colors⟩ := contract_tree_and_parity ht.wf ht.forest part corr even trace lengthOK.2 clear ht.edges ht.parity
  exact ⟨⟨⟨(cpt_shrinkOp.preserves ht.wf),part,pr,nm,vac,graph,links,contract_prices ht.wf ht.price⟩,lab,rank,tree,colors⟩,less⟩
structure ReadyForPhase (c : Ctx) (s : State) (A : ℕ) : Prop extends MatchingState c s A where
  evenBlossoms : ∀ i < c.N, Even (gBz s i)
  exposedPrices : ∃ q, ExposedResidue c s q
def ValidAugmentation (c : Ctx) := ∀ (s : State) (A : ℕ) (q : ℤ),
  PhaseInvariant c s A q → 8*A ≤ c.offset → tightU c s < c.N →
  gLabel s (topOf c s (tightV c s)) ≠ 0 →
  rootOf c s (topOf c s (tightU c s)) ≠ rootOf c s (topOf c s (tightV c s)) →
  ReadyForPhase c (tightEdgeOp c s) A
inductive SearchStep (c : Ctx) (s : State) (A : ℕ) (q : ℤ) (out : State) : Prop
  | structural (next : PhaseInvariant c out A q) (progress : phaseRank c out < phaseRank c s)
      (running : out.reg rDone = 0 ∧ out.reg rPhaseDone = 0 ∧ out.reg rMatched = s.reg rMatched)
  | dual (next : PhaseInvariant c out (4*A) (q+deltaVal c s)) (progress : phaseRank c out < phaseRank c s)
      (noneBefore : ¬structuralMove c s) (someAfter : structuralMove c out)
      (running : out.reg rDone = 0 ∧ out.reg rPhaseDone = 0 ∧ out.reg rMatched = s.reg rMatched)
  | augmented (ready : ReadyForPhase c out A) (done : out.reg rDone = 0 ∧ out.reg rPhaseDone = 1)
      (size : out.reg rMatched = s.reg rMatched+1)
  | exhausted (done : out.reg rDone = 2) (noMatching : ¬∃ m, PM c.N (fun u v => gAdj c out u v = 1) m)
theorem machine_search_step {A : ℕ} {q : ℤ}
    (augmentation : ValidAugmentation c) (h : PhaseInvariant c s A q) (cap : 8*A ≤ c.offset)
    (openSize : 2*s.reg rMatched < c.N) (run : s.reg rDone = 0) (search : s.reg rPhaseDone = 0) :
    SearchStep c s A q (phaseStepOp c s) := by
  let t := edgeState c s
  by_cases hit : tightU c s < c.N
  · have eq : phaseStepOp c s = tightEdgeOp c s := by simp [phaseStepOp,run,search,hit]
    rw [eq]
    by_cases fresh : gLabel s (topOf c s (tightV c s)) = 0
    · obtain ⟨inv,less⟩ := phase_valid_grow h cap hit fresh
      apply SearchStep.structural inv less
      have eq : tightEdgeOp c s = growOp c t := by
        rw [tightEdge_choice]; simp [t,fresh]
      rw [eq]; exact ⟨run,search,rfl⟩
    by_cases same : rootOf c s (topOf c s (tightU c s)) = rootOf c s (topOf c s (tightV c s))
    · obtain ⟨inv,less⟩ := phase_valid_shrink h cap hit fresh same
      apply SearchStep.structural inv less
      have eq : tightEdgeOp c s = shrinkOp c t := by
        rw [tightEdge_choice]; simp [t,fresh,same]
      rw [eq]; exact ⟨run,search,rfl⟩
    · apply SearchStep.augmented (augmentation s A q h cap hit fresh same)
      all_goals
        have eq : tightEdgeOp c s = augmentOp c t := by
          rw [tightEdge_choice]; simp [t,fresh,same]
        obtain ⟨_,d,m,f⟩ := augment_accounting c t
        rw [eq]
      · exact ⟨d.trans run,f⟩
      · have bound := h.wf.1.h4N
        exact m.trans (mod_eq_of_lt (show s.reg rMatched+1 < 2^c.B by omega))
  · by_cases hitExp : expSlot c s < c.N
    · obtain ⟨inv,less⟩ := phase_valid_expand h hitExp
      rw [show phaseStepOp c s = expandOp c s by simp [phaseStepOp,run,search,hit,hitExp]]
      exact .structural inv less ⟨run,search,rfl⟩
    have no : ¬structuralMove c s := fun h => h.elim hit hitExp
    cases delta : hasDelta c s with
    | false =>
      obtain ⟨d,n⟩ := phase_exhausted_result h openSize run search no delta
      exact .exhausted d n
    | true =>
      obtain ⟨inv,yes,less⟩ := phase_valid_dual h cap delta no
      rw [show phaseStepOp c s = dualUpdateOp c s by simp [phaseStepOp,run,search,hit,hitExp]]
      apply SearchStep.dual inv less no yes
      simp [dualUpdateOp,delta]
      exact ⟨run,search,rfl⟩
private inductive SearchAt (c : Ctx) (len start size fuel rank : ℕ) (s : State) : Prop
  | running (n : ℕ) (q : ℤ) (inv : PhaseInvariant c s (magnitude len (start+n)) q)
      (count : 2*n ≤ fuel + (if structuralMove c s then 1 else 0))
      (remaining : phaseRank c s + fuel ≤ rank)
      (flags : s.reg rDone = 0 ∧ s.reg rPhaseDone = 0 ∧ s.reg rMatched = size)
  | augmented (n : ℕ) (ready : ReadyForPhase c s (magnitude len (start+n)))
      (count : 2*n ≤ fuel+1) (flags : s.reg rDone = 0 ∧ s.reg rPhaseDone = 1 ∧ s.reg rMatched = size+1)
  | exhausted (done : s.reg rDone = 2) (impossible : ¬∃ m, PM c.N (fun u v => gAdj c s u v = 1) m)
theorem complete_phase {len start : ℕ} (augmentation : ValidAugmentation c)
    (h : ReadyForPhase c s (magnitude len start)) (run : s.reg rDone = 0) (openSize : 2*s.reg rMatched < c.N)
    (room : ∀ n ≤ 2*c.N+2, 8*magnitude len (start+n) ≤ c.offset) :
    let out := phaseOp c s
    (out.reg rDone = 2 ∧ ¬∃ m, PM c.N (fun u v => gAdj c out u v = 1) m) ∨
    (∃ n ≤ 2*c.N+2, ReadyForPhase c out (magnitude len (start+n)) ∧
      out.reg rDone = 0 ∧ out.reg rMatched = s.reg rMatched+1) := by
  let init := phaseSearchStart c s
  let F := 4*c.N+4
  let trace := fun k => (phaseStepOp c)^[k] init
  have nxt (k) : trace (k+1) = phaseStepOp c (trace k) := iterate_succ_apply' _ _ _
  have step (k : ℕ) (small : k ≤ F) :
      SearchAt c len start (s.reg rMatched) k (phaseRank c init) (trace k) := by
    induction k with
    | zero =>
      obtain ⟨q,free⟩ := h.exposedPrices
      exact .running 0 q (phase_start_valid h.toMatchingState h.evenBlossoms free) (Nat.zero_le _) le_rfl ⟨run,rfl,rfl⟩
    | succ k ih =>
      rw [nxt]
      cases ih (by omega) with
      | exhausted done pm =>
        rw [phase_stopped_fixed c _ (Or.inl (by omega))]
        exact .exhausted done pm
      | augmented n ready count flags =>
        rw [phase_stopped_fixed c _ (Or.inr (by have := flags.2.1; omega))]
        exact .augmented n ready (by omega) flags
      | running n q inv count remaining flags =>
        have nbound : n ≤ 2*c.N+2 := by dsimp [F] at small; split at count <;> omega
        have sz := flags.2.2 ▸ openSize
        cases machine_search_step augmentation inv (room n nbound) sz flags.1 flags.2.1 with
        | exhausted done pm => exact .exhausted done pm
        | augmented ready done inc =>
          exact .augmented n ready (by split at count <;> omega) ⟨done.1,done.2,inc.trans (congrArg (·+1) flags.2.2)⟩
        | structural inv' less flag' =>
          exact .running n q inv' (by split at count <;> split <;> omega) (by omega)
            ⟨flag'.1,flag'.2.1,flag'.2.2.trans flags.2.2⟩
        | dual inv' less no yes flag' =>
          rw [ite_eq_right no] at count
          apply SearchAt.running (n+1) (q+deltaVal c (trace k)) <;> (grind only [magnitude_succ])
  have bound := h.wf.1.h4N
  have notFull : (s.reg rMatched+s.reg rMatched)%2^c.B ≠ c.N := by rw [mod_eq_of_lt (by omega)]; omega
  have out : phaseOp c s = trace F := by
    simp only [phaseOp,decide_eq_true_eq,run,notFull,ite_true,ite_false]; rfl
  dsimp only
  rw [out]
  cases step F le_rfl <;> (grind only [flags, phaseRank_bound])
private inductive RoundAt (c : Ctx) (len k : ℕ) (s : State) : Prop
  | running (spent : ℕ) (within : spent ≤ k*(2*c.N+2)) (h : ReadyForPhase c s (magnitude len spent))
      (run : s.reg rDone = 0) (growth : k ≤ s.reg rMatched)
  | complete (pr : PrimalState c s) (done : s.reg rDone ≠ 2) (full : 2*s.reg rMatched = c.N)
  | exhausted (done : s.reg rDone = 2) (impossible : ¬∃ m, PM c.N (fun u v => gAdj c s u v = 1) m)
private theorem phase_already_full (valid : CtxValid c) (pr : PrimalState c s)
    (done : s.reg rDone ≠ 2) (full : 2*s.reg rMatched = c.N) :
    let out := phaseOp c s
    PrimalState c out ∧ out.reg rDone ≠ 2 ∧ 2*out.reg rMatched = c.N := by
  have cap := valid.h4N
  have eq : (s.reg rMatched+s.reg rMatched)%2^c.B = c.N := by rw [mod_eq_of_lt (by omega)]; omega
  simp [phaseOp,eq]
  split
  · exact ⟨{ pr with },by change 1 ≠ (2 : ℕ); decide,full⟩
  · exact ⟨pr,done,full⟩
theorem blossom_correct_of_augmentation
    (augment : ∀ n t len : ℕ, ValidAugmentation (mkCtx n t len)) :
    Certificates.CorrectOnPadded blossomMainOp := by
  apply blossom_correct_of_certificates
  intro n t a w ht hn len c s
  let init := initialState n t len a w
  let trace := fun k => (phaseOp c)^[k] init
  have valid : CtxValid c := mkCtx_valid n t len ht hn
  have initialDone : init.reg rDone = 0 := rfl
  obtain ⟨matchState,evenZ,free⟩ := initial_matching n t a w ht hn
  have iter (k : ℕ) (bound : k ≤ c.N) : RoundAt c len k (trace k) := by
    induction k with
    | zero => exact .running 0 (Nat.zero_le _) ⟨matchState,evenZ,0,free⟩ initialDone (Nat.zero_le _)
    | succ k ih =>
      rw [show trace (k+1) = phaseOp c (trace k) from iterate_succ_apply' _ _ _]
      cases ih (by omega) with
      | complete pr done full =>
        obtain ⟨p,d,f⟩ := phase_already_full valid pr done full
        exact .complete p d f
      | exhausted done pm =>
        rw [show phaseOp c (trace k) = trace k by simp [phaseOp,done]]
        exact .exhausted done pm
      | running spent cost ready run growth =>
        by_cases full : 2*(trace k).reg rMatched = c.N
        · obtain ⟨p,d,f⟩ := phase_already_full valid ready.primal (by omega) full
          exact .complete p d f
        have possible := primal_size_bound ready.primal
        have small : 2*(trace k).reg rMatched < c.N := by omega
        have limit (u) (hu : u ≤ 2*c.N+2) : spent+u ≤ (k+1)*(2*c.N+2) := by
          rw [succ_mul]; omega
        have room (u) (hu : u ≤ 2*c.N+2) : 8*magnitude len (spent+u) ≤ c.offset :=
          offset_room n t len _ ((limit u hu).trans (Nat.mul_le_mul_right _ bound))
        rcases complete_phase (augment n t len) ready run small room with ⟨done,pm⟩ | ⟨u,hu,h,d,g⟩
        · exact .exhausted done pm
        · exact .running (spent+u) (limit u hu) h d (g ▸ Nat.succ_le_succ growth)
  cases iter c.N le_rfl with
  | exhausted done pm => exact ⟨fun _ => pm,fun no => (no done).elim⟩
  | complete pr done full => exact ⟨fun eq => (done eq).elim,fun _ => ⟨pr,full⟩⟩
  | running spent cost ready run growth =>
    have total := primal_size_bound ready.primal
    have pos := valid.hN
    omega
theorem ChainCore.nodes (h : ChainCore c s) : NodeMatch c s :=
  node_partners h.forest h.cycles h.graph h.stored
theorem root_base_top (p : ForestPartition c s) (m : NodeMatch c s)
    {d} (root : ForestRoot c s d) : topOf c s (getBase c s d) = d := by
  have mem := (m d root.1).1
  rw [← topBlock_vertices p root.1 root.2] at mem
  exact (mem_filter.mp mem).2
theorem ChainCore.registers (h : ChainCore c s) (regs : Fin 8 → ℕ) :
    ChainCore c {s with reg := regs} :=
  ⟨{ h.forest with toBlossomForest := { h.forest.toBlossomForest with } },
    { h.graph with },
    { h.cycles with },h.stored⟩
def chainTerrain (c : Ctx) (s : State) :=
  (activeSlots c s,gBpar s,nodeVertices c s,topOf c s,gParU s,gParV s,gAdj c s,gWe c s,stateSlack c s)
def rootView (c : Ctx) (s : State) (b : ℕ) := (getBase c s b, baseMate c s b)
structure SameTerrain (c : Ctx) (s t : State) : Prop where
  terrain : chainTerrain c t = chainTerrain c s
variable {c : Ctx} {s t : State} (fr : SameTerrain c s t)
include fr
theorem SameTerrain.root {b} :
    ForestRoot c t b ↔ ForestRoot c s b := by
  have act : activeSlots c t = activeSlots c s := congrArg Prod.fst fr.terrain
  have par : gBpar t = gBpar s := congrArg (fun f => f.2.1) fr.terrain
  simp only [ForestRoot,liveNode,act,par]
theorem SameTerrain.verts :
    nodeVertices c t = nodeVertices c s := congrArg (fun f => f.2.2.1) fr.terrain
theorem SameTerrain.edge {x y} :
    TightPair c t x y ↔ TightPair c s x y := by
  have adj : gAdj c t = gAdj c s := congrArg (fun f => f.2.2.2.2.2.2.1) fr.terrain
  have slack : stateSlack c t = stateSlack c s := congrArg (fun f => f.2.2.2.2.2.2.2.2) fr.terrain
  simp only [TightPair,adj,slack]
end
section
open DSL Codec Math DualBudget
variable {c : Ctx} {s : State}
section
variable {H : ℕ → ℕ} (p : ForestPartition c s) (m : NodeMatch c s) (pr : PrimalState c s) (r : RankedSearch c s H)
include p m pr r
theorem path_partner_height {a}
    (mark : markedRoot c s a) (even : H a%2=0) {k} (hk : k ≤ H a) (positive : 0 < k) :
    ∃ j ≤ H a, baseMate c s (pathNode c s H a k) = getBase c s (pathNode c s H a j) := by
  by_cases odd : k%2=1
  · have hi : k+1 ≤ H a := by omega
    exact ⟨k+1,hi,(path_even_mates p m pr r mark hi odd).2⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    exact ⟨i,by omega,(path_even_mates p m pr r mark hk (by omega)).1⟩
theorem path_closed_mate {a b}
    (mark : markedRoot c s a) (even : H a%2=0) (onPath : OnAugmentPath c s H a b)
    (matched : baseMate c s b < c.N) : OnAugmentPath c s H a (mateRoot c s b) := by
  obtain ⟨k,hk,rfl⟩ := onPath
  have pos : 0 < k := by
    grind only [path_bottom_free]
  obtain ⟨j,hj,e⟩ := path_partner_height p m pr r mark even hk pos
  refine ⟨j,hj,?_⟩
  unfold mateRoot
  rw [e,root_base_top p m (pathNode_spec p r mark hj).1.1]
theorem path_unmatched_iff {a b}
    (mark : markedRoot c s a) (even : H a%2=0) (onPath : OnAugmentPath c s H a b) :
    c.N ≤ baseMate c s b ↔ b = pathNode c s H a 0 := by
  constructor
  · obtain ⟨k,hk,rfl⟩ := onPath
    intro off
    by_cases z : k=0
    · rw [z]
    obtain ⟨j,hj,e⟩ := path_partner_height p m pr r mark even hk (Nat.pos_of_ne_zero z)
    have small := mem_range.mp (mem_filter.mp (m _ (pathNode_spec p r mark hj).1.1.1).1).1
    omega
  · rintro rfl
    rw [path_bottom_free p m pr r mark]
end
def RootPair (c : Ctx) (s : State) (a b : ℕ) :=
  baseMate c s a = getBase c s b ∧ baseMate c s b = getBase c s a ∧ TightPair c s (getBase c s a) (getBase c s b)
structure AugmentedPaths (c : Ctx) (s t : State) (H : ℕ → ℕ) (a b : ℕ) : Prop where
  core : ChainCore c t
  same : SameTerrain c s t
  paired : ∀ d, (OnAugmentPath c s H a d ∨ OnAugmentPath c s H b d) →
    ∃ z, ForestRoot c t z ∧ RootPair c t d z
  outside : ∀ d, ForestRoot c s d → ¬OnAugmentPath c s H a d → ¬OnAugmentPath c s H b d →
    rootView c t d = rootView c s d

section
variable {c : Ctx} {s : State} {H : ℕ → ℕ}
    (p : ForestPartition c s) (r : RankedSearch c s H)
    (first last : Fin 8) (far : Bool)
    (marked : markedRoot c s (topOf c s (s.reg first)))
include p r marked
theorem onSide_iff {d} :
    onSide first c s d = true ↔ OnAugmentPath c s H (topOf c s (s.reg first)) d := by
  let a := topOf c s (s.reg first)
  have level := (ranked_depth p r marked).2.1
  change depthOf c s a = H a at level
  change (decide (depthOf c s d ≤ depthOf c s a) &&
    decide (ancestor c s a (depthOf c s a-depthOf c s d)=d)) = true ↔ OnAugmentPath c s H a d
  rw [level,Bool.and_eq_true]; simp
  constructor
  · rintro ⟨hi,eq⟩; exact ⟨_,hi,eq⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨mk,atLevel⟩ := pathNode_spec p r marked hi
    have here : depthOf c s (pathNode c s H a i) = i := (ranked_depth p r mk).2.1.trans atLevel
    rw [here]; exact ⟨hi,rfl⟩

theorem sidePort_present {i} (hi : i ≤ H (topOf c s (s.reg first))) :
    let a := topOf c s (s.reg first)
    let u := pathNode c s H a
    sidePort first last far c s (u i) =
      if i=H a then s.reg (if far then last else first)
      else if i%2=1 then edgePort (!far) s (u i) else edgePort far s (u (i+1)) := by
  intro a u
  have h := (ranked_depth p r marked).2.1
  obtain ⟨mk,rank⟩ := pathNode_spec p r marked hi
  have depth : depthOf c s (u i) = i := (ranked_depth p r mk).2.1.trans rank
  change depthOf c s a = H a at h
  change i ≤ H a at hi
  change (if decide (u i=a) then _ else
    if decide (depthOf c s (u i)%2=1) then edgePort (!far) s (u i)
    else edgePort far s (ancestor c s a (depthOf c s a-depthOf c s (u i)-1))) = _
  by_cases top : i=H a
  · have eq : u i = a := by simp [u,pathNode,top,ancestor]
    rw [ite_eq_left (decide_eq_true eq),ite_eq_left top]
  · have ne : u i ≠ a := fun e => top (rank.symm.trans (congrArg H e))
    have next : ancestor c s a (H a-i-1) = u (i+1) := by simp [u,pathNode,Nat.sub_sub]
    simp [ne,depth,h,top,next]
end
structure ChosenEdge (c : Ctx) (s : State) (d e : ℕ) : Prop where
  first : ForestRoot c s d
  last : ForestRoot c s e
  source : pathPort false c s d ∈ nodeVertices c s d
  target : pathPort false c s e ∈ nodeVertices c s e
  forward : pathPort true c s d = pathPort false c s e
  backward : pathPort true c s e = pathPort false c s d
  tight : TightPair c s (pathPort false c s d) (pathPort false c s e)

theorem ChosenEdge.symm {c : Ctx} {s : State} {d e} (edge : ChosenEdge c s d e) (graph : GraphShape c s) :
    ChosenEdge c s e d :=
  ⟨edge.last,edge.first,edge.target,edge.source,edge.backward,edge.forward,
    tightPair_symm graph (range_filter_bound edge.source) (range_filter_bound edge.target) edge.tight⟩

theorem interior_edge {c : Ctx} {s : State} {H : ℕ → ℕ}
    (p : ForestPartition c s) (r : RankedSearch c s H) (edges : TreeLinks c s)
    (start other : Fin 8) (mk : markedRoot c s (topOf c s (s.reg start)))
    (choose : ∀ d, OnAugmentPath c s H (topOf c s (s.reg start)) d →
      ∀ far, pathPort far c s d = sidePort start other far c s d)
    {k} (oddInside : k+1 < H (topOf c s (s.reg start))) (even : k%2=0) :
    let a := topOf c s (s.reg start)
    ChosenEdge c s (pathNode c s H a k) (pathNode c s H a (k+1)) := by
  intro a
  let u := pathNode c s H a
  change k+1 < H a at oddInside
  have root (i) (hi : i ≤ H a) : ForestRoot c s (u i) := (pathNode_spec p r mk hi).1.1
  have ports (i) (lt : i < H a) (f : Bool) :
      pathPort f c s (u i) = if i%2=1 then edgePort (!f) s (u i) else edgePort f s (u (i+1)) := by
    rw [choose _ ⟨i,lt.le,rfl⟩]
    have h := sidePort_present p r start other f mk lt.le
    change sidePort start other f c s (u i) = if i=H a then _ else _ at h
    simpa [ite_eq_right lt.ne] using h
  have odd : (k+1)%2=1 := by omega
  have data := path_odd_edge p r edges mk oddInside.le even
  change ChosenEdge c s (u k) (u (k+1))
  refine ⟨root _ (by omega),root _ oddInside.le,?_,?_,?_,?_,?_⟩ <;>
    simp [ports k (by omega),ports (k+1) oddInside,even,odd,edgePort]
     <;>
    first | exact data.1 | exact data.2.1 | exact data.2.2 | rfl

theorem ports_cover_paths {c : Ctx} {s : State} {H : ℕ → ℕ}
    (p : ForestPartition c s) (r : RankedSearch c s H) (tree : TreeLinks c s) (graph : GraphShape c s)
    (ma : markedRoot c s (shTu c s)) (mb : markedRoot c s (shTv c s))
    (evenA : H (shTu c s)%2=0) (evenB : H (shTv c s)%2=0)
    (hu : s.reg rSaveU<c.N) (hv : s.reg rSaveV<c.N)
    (apart : rootOf c s (shTu c s) ≠ rootOf c s (shTv c s))
    (bridge : TightPair c s (s.reg rSaveU) (s.reg rSaveV)) :
    ∀ d, OnAugmentPath c s H (shTu c s) d ∨ OnAugmentPath c s H (shTv c s) d → ∃ e, ChosenEdge c s d e := by
  let a := shTu c s
  let b := shTv c s
  have chooseA {d} (mem : OnAugmentPath c s H a d) (f) : pathPort f c s d = sidePort rSaveU rSaveV f c s d := by
    simp [pathPort,(onSide_iff p r rSaveU ma).mpr mem]
  have chooseB {d} (mem : OnAugmentPath c s H b d) (f) : pathPort f c s d = sidePort rSaveV rSaveU f c s d := by
    have no := two_paths_apart p r mb ma (Ne.symm apart) mem
    have leftOff : ¬onSide rSaveU c s d = true := fun h => no ((onSide_iff p r rSaveU ma).mp h)
    simp [pathPort,leftOff,(onSide_iff p r rSaveV mb).mpr mem]
  have head (t) : OnAugmentPath c s H t t := ⟨H t,le_rfl,by simp [pathNode,ancestor]⟩
  have direct (i j : Fin 8) (f) : sidePort i j f c s (topOf c s (s.reg i)) =
      s.reg (if f then j else i) := by simp [sidePort]
  have left (f) : pathPort f c s a = s.reg (if f then rSaveV else rSaveU) :=
    (chooseA (head a) f).trans (direct _ _ f)
  have right (f) : pathPort f c s b = s.reg (if f then rSaveU else rSaveV) :=
    (chooseB (head b) f).trans (direct _ _ f)
  have heads : ChosenEdge c s a b := by
    refine ⟨ma.1,mb.1,?_,?_,?_,?_,?_⟩ <;>
      simp [left,right]
     <;> first | exact top_contains_vertex p hu | exact top_contains_vertex p hv | exact bridge | rfl
  have side (i j : Fin 8) (mk : markedRoot c s (topOf c s (s.reg i)))
      (ev : H (topOf c s (s.reg i))%2=0)
      (sel : ∀ d, OnAugmentPath c s H (topOf c s (s.reg i)) d →
        ∀ f, pathPort f c s d = sidePort i j f c s d)
      (last : ∃ e, ChosenEdge c s (topOf c s (s.reg i)) e) {d}
      (one : OnAugmentPath c s H (topOf c s (s.reg i)) d) : ∃ e, ChosenEdge c s d e := by
    let t := topOf c s (s.reg i)
    obtain ⟨k,hk,rfl⟩ := one
    change k ≤ H t at hk
    change H t%2=0 at ev
    by_cases eq : k=H t
    · simpa [t,pathNode,ancestor,eq] using last
    · by_cases even : k%2=0
      · exact ⟨_,interior_edge p r tree i j mk sel (k:=k) (by change k+1 < H t; omega) even⟩
      · have pos : k-1+1=k := by omega
        have e := (interior_edge p r tree i j mk sel (k:=k-1)
          (by change k-1+1 < H t; omega) (by omega)).symm graph
        rw [pos] at e; exact ⟨_,e⟩
  intro d mem
  rcases mem with m | m
  · exact side rSaveU rSaveV ma evenA (fun _ => chooseA) ⟨b,heads⟩ m
  · exact side rSaveV rSaveU mb evenB (fun _ => chooseB) ⟨a,heads.symm graph⟩ m
def PlanValid (c : Ctx) (s : State) := ∀ d, pathPort false c s d = c.N ∨
  (ForestRoot c s d ∧ pathPort false c s d ∈ nodeVertices c s d)
section
open DSL Codec Function Finset
section
variable {c : Ctx} {s : State} (val : CtxValid c) (p : ForestPartition c s)
    {b v : ℕ} (act : b ∈ activeSlots c s) (inside : v ∈ nodeVertices c s (c.N+b))
include val p act inside
theorem turn_inverse :
    (∀ q < gBlen s b, ∃ i < gBlen s b, turnIndex c s b v i = q) ∧
    (∀ i < gBlen s b, turnIndex c s b v i < gBlen s b ∧
      orbitPosition c (findKidIdx c s b v) (gBlen s b) (turnIndex c s b v i) = i) := by
  let j := findKidIdx c s b v
  let L := gBlen s b
  have hj : j<L := (child_of_vertex p act inside).1
  have hn : L ≤ c.N := (p.length b act).2
  have cap := val.twoN_lt
  obtain ⟨back,forth⟩ := rotation_inverse val hj hn
  constructor
  · intro q hq; exact ⟨_,back q hq⟩
  · intro i hi
    obtain ⟨small,orig⟩ := forth i hi
    let pos := turnIndex c s b v i
    change pos < L at small
    change fromBase j L pos = i at orig
    refine ⟨small,?_⟩
    change orbitPosition c j L pos = i
    simpa [orbitPosition,Nat.mod_eq_of_lt (show L-j+pos < 2^c.B by omega),fromBase] using orig
theorem origin_port {i} (hi : i<gBlen s b) :
    inheritedPort c s b v (gBkids c s b (turnIndex c s b v i)) = childPort c s b v i := by
  obtain ⟨small,back⟩ := (turn_inverse val p act inside).2 i hi
  unfold inheritedPort
  rw [child_position p act small,back]
theorem port_inside (g : CycleGeometry c s) {i} (hi : i<gBlen s b) :
    childPort c s b v i ∈ nodeVertices c s (gBkids c s b (turnIndex c s b v i)) := by
  let j := findKidIdx c s b v
  let L := gBlen s b
  obtain ⟨hj,member⟩ := child_of_vertex p act inside
  change j<L at hj
  have hn : L ≤ c.N := (p.length b act).2
  have small := (turn_inverse val p act inside).2
  have cap := val.twoN_lt
  by_cases zero : i=0
  · subst i
    have atZero : turnIndex c s b v 0=j := by
      change rotIdx c 0 j L=j
      simp [rotIdx,Nat.mod_eq_of_lt (show j<2^c.B by omega),hj]
    simpa [atZero,childPort] using member
  · by_cases odd : i%2=1
    · simpa [childPort,zero,odd] using (g.edges b act _ (small i hi).1).1
    · have prev : i-1<L := by change i<L at hi; omega
      have next : nextCycleChild L (i-1)=i := by
        change i<L at hi; simp [nextCycleChild,show i-1+1=i by omega,hi]
      have edge := (g.edges b act _ (small (i-1) prev).1).2.1
      have commute := rot_next val prev hj hn
      rw [next] at commute
      change turnIndex c s b v i = nextCycleChild L (turnIndex c s b v (i-1)) at commute
      simpa [childPort,zero,odd,commute] using edge
theorem inherited_inside (g : CycleGeometry c s) {j} (hj : j<gBlen s b) :
    inheritedPort c s b v (gBkids c s b j) ∈ nodeVertices c s (gBkids c s b j) := by
  obtain ⟨i,hi,rfl⟩ := (turn_inverse val p act inside).1 j hj
  rw [origin_port val p act inside hi]
  exact port_inside val p act inside g hi
end
def demandAt (c : Ctx) (s : State) (k d : ℕ) :=
  if d < c.N then d else (baseRounds c s k).getD (d-c.N) 0
theorem demand_slot (c : Ctx) (s : State) (k t) :
    demandAt c s k (c.N+t) = (baseRounds c s k).getD t 0 := by simp [demandAt]
section
variable {c : Ctx} {s : State} (val : CtxValid c) {t : ℕ} (ht : t<c.N)
include val ht
theorem demand_seed :
    demandAt c s 0 (c.N+t) =
      if pathPort false c s (c.N+t)<c.N then pathPort false c s (c.N+t) else getBase c s (c.N+t) := by
  have cap := val.twoN_lt
  simp [demand_slot,baseRounds,List.getD,seedPort,ht,getBase,Nat.mod_eq_of_lt (show c.N+t<2^c.B by omega)]
theorem rootDemandStep (root : gBpar s (c.N+t)=2*c.N) (k) :
    demandAt c s (k+1) (c.N+t) = demandAt c s k (c.N+t) := by
  have cap := val.twoN_lt
  rw [demand_slot,demand_slot]
  simp [baseRounds,List.getD,List.getElem?_range ht]
  simp [relayPort,root,Nat.mod_eq_of_lt (show c.N+t<2^c.B by omega)]
theorem demand_link_step {b} (hb : b<c.N) (par : gBpar s (c.N+t)=c.N+b) (k) :
    demandAt c s (k+1) (c.N+t) = inheritedPort c s b (demandAt c s k (c.N+b)) (c.N+t) := by
  have cap := val.twoN_lt
  rw [demand_slot,demand_slot]
  simp [baseRounds,List.getD,List.getElem?_range ht]
  simp [relayPort,par,Nat.mod_eq_of_lt (show c.N+t<2^c.B by omega),show c.N+b≠2*c.N by omega]
end
section
variable {c : Ctx} {s : State} (val : CtxValid c) (p : ForestPartition c s)
    (links : CycleLinks c s) (plan : PlanValid c s)
include val p links plan
theorem demand_inside (k d) (live : liveNode c s d) :
    demandAt c s k d ∈ nodeVertices c s d := by
  induction k generalizing d with
  | zero =>
    rcases live with hv | ⟨t,act,rfl⟩
    · simp [demandAt,hv,singleton_vertices hv]
    · rw [demand_seed val (range_filter_bound act)]
      split
      · rename_i hit; exact ((plan _).resolve_left hit.ne).2
      · exact base_vertex_from_layout p links.geometry links.bases (Or.inr ⟨t,act,rfl⟩)
  | succ k ih =>
    rcases live with hv | ⟨t,act,rfl⟩
    · simp [demandAt,hv,singleton_vertices hv]
    · have lt := range_filter_bound act
      have here : liveNode c s (c.N+t) := Or.inr ⟨t,act,rfl⟩
      rcases p.reverseLink _ here with root | ⟨b,ha,z,hz,child⟩
      · rw [rootDemandStep val lt root]; exact ih _ here
      · have par := p.childParent b ha z hz
        rw [child] at par
        rw [demand_link_step val lt (range_filter_bound ha) par,←child]
        exact inherited_inside val p ha (ih _ (Or.inr ⟨b,ha,rfl⟩)) links.geometry hz
end

section
variable {c : Ctx} {s : State} (val : CtxValid c) (p : ForestPartition c s)
include val p
theorem demand_settled (k d) (live : liveNode c s d)
    (elapsed : c.N ≤ (nodeVertices c s d).card+k) : demandAt c s (k+1) d = demandAt c s k d := by
  rcases live with hv | ⟨t,act,rfl⟩
  · simp [demandAt,hv]
  · have ht := range_filter_bound act
    have here : liveNode c s (c.N+t) := Or.inr ⟨t,act,rfl⟩
    rcases p.reverseLink _ here with root | ⟨b,ha,i,hi,child⟩
    · exact rootDemandStep val ht root k
    · have hb := range_filter_bound ha
      have par := p.childParent b ha i hi
      rw [child] at par
      have less := (forest_parent_grows p here (by rw [par]; omega)).2
      have parent : topStep c s (c.N+t)=c.N+b := by simp [topStep,par,show c.N+b<2*c.N by omega]
      rw [parent] at less
      have cards := Finset.card_lt_card less
      have maxSize : (nodeVertices c s (c.N+b)).card ≤ c.N := by
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range c.N)
      cases k with
      | zero => omega
      | succ k =>
        have fixed := demand_settled k (c.N+b) (Or.inr ⟨b,ha,rfl⟩) (by omega)
        rw [demand_link_step val ht hb par (k+1),demand_link_step val ht hb par k,fixed]
termination_by k
end

variable {c : Ctx} {s : State} (val : CtxValid c) (p : ForestPartition c s)
    (links : CycleLinks c s) (plan : PlanValid c s)
include val p links plan
theorem demand_family {b i} (act : b ∈ activeSlots c s) (hi : i<gBlen s b) :
    let v := demandAt c s c.N (c.N+b)
    demandAt c s c.N (gBkids c s b (turnIndex c s b v i)) = childPort c s b v i := by
  intro v
  have mem := demand_inside val p links plan c.N (c.N+b) (Or.inr ⟨b,act,rfl⟩)
  change v ∈ nodeVertices c s (c.N+b) at mem
  let j := turnIndex c s b v i
  have small : j<gBlen s b := ((turn_inverse val p act mem).2 i hi).1
  let d := gBkids c s b j
  have live : liveNode c s d := p.childrenLive b act j small
  change demandAt c s c.N d=_
  rcases live with hv | ⟨t,ha,eq⟩
  · have inside : childPort c s b v i ∈ nodeVertices c s d := port_inside val p act mem links.geometry hi
    rw [singleton_vertices hv,Finset.mem_singleton] at inside
    simp [demandAt,hv,inside]
  · have par : gBpar s d=c.N+b := p.childParent b act j small
    rw [eq] at par
    have ht := range_filter_bound ha
    have fixed := demand_settled val p c.N (c.N+t) (Or.inr ⟨t,ha,rfl⟩) (by omega)
    rw [eq,←fixed,demand_link_step val ht (range_filter_bound act) par,←eq]
    exact origin_port val p act mem hi
omit p links in
theorem rootDemandValue {d} (root : ForestRoot c s d) (k) :
    demandAt c s k d = if pathPort false c s d<c.N then pathPort false c s d else getBase c s d := by
  rcases root.1 with hd | ⟨t,act,rfl⟩
  · have id : getBase c s d=d := by simp [getBase,hd]
    rw [id]; split
    · rename_i hit
      have mem := ((plan d).resolve_left hit.ne).2
      rw [singleton_vertices hd,Finset.mem_singleton] at mem; simp [demandAt,hd,mem]
    · simp [demandAt,hd]
  · have lt := range_filter_bound act
    induction k with
    | zero => exact demand_seed val lt
    | succ k ih => rw [rootDemandStep val lt root.2,ih]
end
section
open DSL Codec Function Finset
section
variable {c : Ctx} {s : State} (p : ForestPartition c s) (g : CycleGeometry c s) (l : CycleBases c s)
include p g l
theorem installed_pairs : CycleMates c (installPartners c s) := by
  intro b act i hi odd
  change b∈activeSlots c s at act
  change i<gBlen s b at hi
  obtain ⟨k,hk⟩ := g.oddLength b act
  have next : i+1<gBlen s b := by omega
  obtain ⟨u,v⟩ := l.endpoints b act i hi odd
  rw [show nextCycleChild (gBlen s b) i=i+1 from ite_eq_left next] at v
  obtain ⟨ub,vb⟩ := g.bounds act hi
  change gMatch (installPartners c s) (gBedgeU c s b i)=gBedgeV c s b i ∧
    gMatch (installPartners c s) (gBedgeV c s b i)=gBedgeU c s b i
  rw [installed_read ub,installed_read vb]
  constructor
  · rw [u,tree_base p l (p.childrenLive b act i hi),tree_paired p act hi (by omega),ite_eq_left odd]
  · rw [v,tree_base p l (p.childrenLive b act (i+1) next),tree_paired p act next (by omega),ite_eq_right (by omega)]
    simp
theorem installed_boundary {d} (r : ForestRoot c s d) :
    baseMate c (installPartners c s) d = baseMate c s d := by
  change gMatch (installPartners c s) (getBase c s d)=_
  rw [installed_read (range_filter_bound (base_vertex_from_layout p g l r.1)),tree_base p l r.1,rootPartnerValue r]
theorem installed_links : CycleLinks c (installPartners c s) := by
  refine ⟨g.oddLength,g.edges,l.base,?_⟩
  intro b act i hi odd
  change i<gBlen s b at hi
  obtain ⟨k,hk⟩ := g.oddLength b act
  obtain ⟨u,v⟩ := l.endpoints b act i hi odd
  rw [show nextCycleChild (gBlen s b) i=i+1 from ite_eq_left (by omega)] at v
  exact ⟨u,v,(installed_pairs p g l b act i hi odd).1⟩
end
theorem restored_structure {c : Ctx} {s : State} (p : ForestPartition c s) (g : CycleGeometry c s)
    (l : CycleBases c s) (graph : GraphShape c s) : ChainCore c (installPartners c s) :=
  ⟨{p with toBlossomForest := {p.toBlossomForest with}},{graph with},installed_links p g l,installed_pairs p g l⟩
end
section
open DSL Codec Function Finset
def finalTurn (c : Ctx) (s : State) (b : ℕ) :=
  turnIndex c s b (demandAt c s c.N (c.N+b))
theorem turn_table {c : Ctx} {s : State} (val : CtxValid c) (id : Fin 17) {b i}
    (hb : b<c.N) (hi : i<c.N) :
    (turnedRow id c (demandStage c s c.N)).getD (idx2D c b i) 0 =
    ((demandStage c s c.N).arr id).getD (idx2D c b (finalTurn c s b i)) 0 := by
  unfold turnedRow finalTurn
  rw [idx2D_eq val hb hi,getD_flatMap_range _ _ _ _ hb hi,demand_slot]
  rfl
theorem oriented_base {c : Ctx} {s : State} {d} (live : liveNode c s d) :
    getBase c (orientForest c s) d = demandAt c s c.N d := by
  rcases live with small | ⟨t,act,rfl⟩
  · simp [getBase,demandAt,small]
  · rw [demand_slot]
    simp [getBase,Nat.not_lt_of_ge (Nat.le_add_right _ _)]
    change ((List.range c.N).map _).getD t 0=_
    simp [List.getD,List.getElem?_range (range_filter_bound act)]
    rfl
section
variable {c : Ctx} {s : State} (val : CtxValid c) (p : ForestPartition c s)
    (links : CycleLinks c s) (plan : PlanValid c s)
include val p links plan
theorem wave_permutation : CyclePermutation c s (orientForest c s) (finalTurn c s) := by
  have mem {b} (act : b∈activeSlots c s) := demand_inside val p links plan c.N (c.N+b) (Or.inr ⟨b,act,rfl⟩)
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · exact fun b act i hi => ((turn_inverse val p act (mem act)).2 i hi).1
  · exact fun b act => (turn_inverse val p act (mem act)).1
  · intro b act i hi j hj eq
    have back := (turn_inverse val p act (mem act)).2
    exact (back i hi).2.symm.trans ((congrArg (orbitPosition c _ _) eq).trans (back j hj).2)
  · intro b act i hi; exact rot_next val hi (child_of_vertex p act (mem act)).1 (p.length b act).2
  · intro b act i hi
    have read := fun id => turn_table val (s:=s) id (range_filter_bound act) (lt_of_lt_of_le hi (p.length b act).2)
    exact ⟨read aBkids,read aBedgeU,read aBedgeV⟩
theorem wave_layout (perm : CyclePermutation c s (orientForest c s) (finalTurn c s)) :
    CycleBases c (orientForest c s) := by
  let out := orientForest c s
  have child {b i} (act : b∈activeSlots c s) (hi : i<gBlen s b) :
      getBase c out (gBkids c out b i) = childPort c s b (demandAt c s c.N (c.N+b)) i := by
    rw [(perm.tables b act i hi).1,oriented_base (p.childrenLive _ act _ (perm.inside b act i hi))]
    exact demand_family val p links plan act hi
  constructor
  · intro b act
    change b ∈ activeSlots c s at act
    have sz := (p.length b act).1
    change getBase c out (c.N+b) = getBase c out (gBkids c out b 0)
    rw [oriented_base (Or.inr ⟨b,act,rfl⟩),child act (by omega)]; rfl
  · intro b act i hi odd
    change b ∈ activeSlots c s at act
    change i<gBlen s b at hi
    obtain ⟨n,len⟩ := links.oddLength b act
    have nxt : i+1<gBlen s b := by omega
    change gBedgeU c out b i = getBase c out (gBkids c out b i) ∧
      gBedgeV c out b i = getBase c out (gBkids c out b (nextCycleChild (gBlen s b) i))
    rw [show nextCycleChild (gBlen s b) i=i+1 from ite_eq_left nxt,child act hi,child act nxt]
    obtain ⟨_,u,v⟩ := perm.tables b act i hi
    change gBedgeU c out b i = _ at u
    change gBedgeV c out b i = _ at v
    rw [u,v]
    simp [childPort,finalTurn,show i≠0 by omega,odd,show (i+1)%2≠1 by omega]
end
theorem batch_effect {c : Ctx} {s : State} (wf : WellFormed c s) (p : ForestPartition c s)
    (links : CycleLinks c s) (graph : GraphShape c s) (plan : PlanValid c s) :
    let out := augmentOp c s
    ChainCore c out ∧ SameTerrain c s out ∧
    ∀ d, ForestRoot c s d → rootView c out d =
      if pathPort false c s d<c.N then (pathPort false c s d,pathPort true c s d) else rootView c s d := by
  intro out
  let mid := orientForest c s
  have perm := wave_permutation wf.1 p links plan
  obtain ⟨part,geom⟩ := permutation_forest p links.geometry perm
  have bases := wave_layout wf.1 p links plan perm
  have terrain : SameTerrain c s out := ⟨rfl⟩
  have midGraph : GraphShape c mid := {graph with}
  refine ⟨(restored_structure part geom bases midGraph).registers _,terrain,?_⟩
  intro d rd
  have midRoot : ForestRoot c mid d := rd
  have base := (oriented_base (s:=s) rd.1).trans (rootDemandValue wf.1 plan rd c.N)
  have mate {x} (hx : x<c.N) : gMatch mid x = plannedMate c s x := by
    change ((List.range c.N).map _).getD x 0=_
    simp [List.getD,hx]
  have top {x} (mem : x ∈ nodeVertices c s d) : topOf c s x=d := by
    rw [←topBlock_vertices p rd.1 rd.2] at mem
    exact (Finset.mem_filter.mp mem).2
  change (getBase c mid d,baseMate c (installPartners c mid) d)=_
  rw [installed_boundary part geom bases midRoot]
  change (getBase c mid d,gMatch mid (getBase c mid d))=_
  change getBase c mid d=_ at base
  rw [base]
  split
  · rename_i hit
    have mem := ((plan d).resolve_left hit.ne).2
    simp [mate (range_filter_bound mem),plannedMate,top mem]
  · rename_i absent
    have mem := base_vertex_from_layout p links.geometry links.bases rd.1
    have bound := range_filter_bound mem
    have ne : pathPort false c s d ≠ getBase c s d := by omega
    simp [mate bound,plannedMate,top mem,ne,rootView,baseMate]
end
theorem paths_free_set {c : Ctx} {s t : State} {H : ℕ → ℕ} {a b}
    (h : MatchingState c s A) (r : RankedSearch c s H) (ma : markedRoot c s a) (mb : markedRoot c s b)
    (ea : H a%2=0) (eb : H b%2=0) (out : AugmentedPaths c s t H a b) :
    freeRoots c t = ((freeRoots c s).erase (pathNode c s H a 0)).erase (pathNode c s H b 0) := by
  classical
  ext d
  simp [freeRoots,mem_erase,out.same.root]
  by_cases rd : ForestRoot c s d
  · have small := liveNode_bound rd.1
    simp [rd, small]
    by_cases visit : OnAugmentPath c s H a d ∨ OnAugmentPath c s H b d
    · obtain ⟨z,rz,actual,_,_⟩ := out.paired d visit
      have bound := mem_range.mp (mem_filter.mp (out.core.nodes _ rz.1).1).1
      have matched : ¬c.N ≤ baseMate c t d := by rw [actual]; omega
      refine ⟨fun yes => (matched yes).elim,?_⟩
      rintro ⟨nb,na,old⟩
      rcases visit with la | lb
      · exact (na ((path_unmatched_iff h.forest h.matchNodes h.primal r ma ea la).mp old)).elim
      · exact (nb ((path_unmatched_iff h.forest h.matchNodes h.primal r mb eb lb).mp old)).elim
    · have na : d ≠ pathNode c s H a 0 := fun e => visit (.inl ⟨0,Nat.zero_le _,e.symm⟩)
      have nb : d ≠ pathNode c s H b 0 := fun e => visit (.inr ⟨0,Nat.zero_le _,e.symm⟩)
      have keep := out.outside d rd (fun v => visit (.inl v)) (fun v => visit (.inr v))
      rw [show baseMate c t d = baseMate c s d from congrArg Prod.snd keep]
      omega
  · simp [rd]
theorem augmentation_ready_of_paths {A : ℕ} {q : ℤ} {H : ℕ → ℕ} {a b}
    (h : PhaseInvariant c s A q) (r : RankedSearch c s H) (ma : markedRoot c s a) (mb : markedRoot c s b)
    (ea : H a%2=0) (eb : H b%2=0) (apart : rootOf c s a ≠ rootOf c s b)
    (out : AugmentedPaths c s (augmentOp c s) H a b) : ReadyForPhase c (augmentOp c s) A := by
  classical
  let t := augmentOp c s
  let ua := pathNode c s H a 0
  have distinct : ua ≠ (pathNode c s H b 0) := fun e => two_paths_apart h.forest r ma mb apart
    (d := ua) ⟨0,Nat.zero_le _,rfl⟩ ⟨0,Nat.zero_le _,e.symm⟩
  have free {head} (mk : markedRoot c s head) : pathNode c s H head 0 ∈ freeRoots c s := by
    have root := (pathNode_spec h.forest r mk (Nat.zero_le _)).1.1
    exact mem_filter.mpr ⟨mem_range.mpr (liveNode_bound root.1),root,
      le_of_eq (path_bottom_free h.forest h.matchNodes h.primal r mk).symm⟩
  let co := out.core
  have count := count_after_augment h.wf.1 h.forest h.matchNodes h.primal co.forest co.nodes distinct (free ma) (free mb)
    (paths_free_set h.toMatchingState r ma mb ea eb out)
  have outside_after_paths : ∀ d, ForestRoot c t d → baseMate c t d = c.N ∨ (baseMate c t d < c.N ∧ gMatch t (baseMate c t d) = getBase c t d ∧ TightPair c t (getBase c t d) (baseMate c t d)) := by
    intro d rd
    have old := out.same.root.mp rd
    by_cases visits : OnAugmentPath c s H a d ∨ OnAugmentPath c s H b d
    · obtain ⟨z,rz,f,back,tight⟩ := out.paired d visits
      rw [f]
      exact Or.inr ⟨mem_range.mp (mem_filter.mp (co.nodes z rz.1).1).1,back,tight⟩
    · have keep := out.outside d old (fun v => visits (.inl v)) (fun v => visits (.inr v))
      have bm : baseMate c t d = baseMate c s d := congrArg Prod.snd keep
      have ba : getBase c t d = getBase c s d := congrArg Prod.fst keep
      rw [bm,ba]
      have small := mem_range.mp (mem_filter.mp (h.toMatchingState.matchNodes d old.1).1).1
      by_cases matched : baseMate c s d < c.N
      · obtain ⟨rz,_,zbase,_,inv⟩ := baseMate_outside h.toMatchingState.forest h.toMatchingState.matchNodes h.toMatchingState.primal old matched
        have partner := h.toMatchingState.primal.mate _ small matched
        have zm : baseMate c s (mateRoot c s d) < c.N := by
          unfold baseMate; rw [zbase]; exact partner.2.1 ▸ small
        have notOn {head} (mk : markedRoot c s head) (ev : H head % 2 = 0) (avoid : ¬OnAugmentPath c s H head d) :
            ¬OnAugmentPath c s H head (mateRoot c s d) :=
          fun yes => avoid (inv ▸ path_closed_mate h.toMatchingState.forest h.toMatchingState.matchNodes h.toMatchingState.primal r mk ev yes zm)
        have kz := out.outside _ rz (notOn ma ea (fun v => visits (.inl v))) (notOn mb eb (fun v => visits (.inr v)))
        have bz := (congrArg Prod.fst kz).trans zbase
        have back : baseMate c t (mateRoot c s d) = getBase c s d := (congrArg Prod.snd kz).trans
          (by change gMatch s (getBase c s (mateRoot c s d)) = _; rw [zbase]; exact partner.2.1)
        exact Or.inr ⟨matched,bz ▸ back,out.same.edge.mpr ⟨partner.2.2,h.toMatchingState.primal.tight _ small matched⟩⟩
      · exact Or.inl (h.toMatchingState.primal.unmatched _ small matched)
  have all := all_tree_partners co.forest co.cycles co.stored co.graph outside_after_paths
  have matched {x} (hx : x<c.N) (hm : gMatch t x < c.N) :
      gMatch t x ≠ x ∧ gMatch t (gMatch t x) = x ∧ TightPair c t x (gMatch t x) := by
    rcases all x hx with off | ⟨_,back,e⟩
    · exact ((Nat.ne_of_lt hm) off).elim
    · grind only [e.left, co.graph.noLoop x hx]
  have eq : spliceRewiring s t = t := augmentation_frame c s
  have primal : PrimalState c t := by
    refine ⟨count,(fun x hx hm => ⟨(matched hx hm).1,(matched hx hm).2.1,(matched hx hm).2.2.1⟩),
      (fun x hx no => (all x hx).resolve_right (fun e => no e.1)),?_,?_,?_,fun _ hx hm => (matched hx hm).2.2.2⟩
    · rw [← eq]; exact h.primal.odd
    · exact fun _ hi => node_full_of_involution co.nodes (fun _ hx hm => ⟨(matched hx hm).1,(matched hx hm).2.1⟩) hi
    · rw [← eq]; exact h.primal.feasible
  refine ⟨⟨(cpt_augmentOp.preserves h.wf),co.forest,primal,co.nodes,?_,co.graph,co.cycles,?_⟩,?_,q,?_⟩
  · rw [← augmentation_frame]; exact h.vacant
  · rw [← augmentation_frame]; exact { h.price with }
  · rw [← augmentation_frame]; exact h.parity.blossom
  · intro x hx vacant
    let d := topOf c t x
    have rd := (forest_top_root co.forest hx).2
    have base : x = getBase c t d := by
      by_contra ne
      have v := ((co.nodes d rd.1).2 x (top_contains_vertex co.forest hx) ne).1
      exact (Nat.ne_of_lt (range_filter_bound v)) vacant
    have fm := (congrArg (gMatch t) base.symm).trans vacant
    have notVisited : ¬(OnAugmentPath c s H a d ∨ OnAugmentPath c s H b d) := by
      intro visited
      obtain ⟨v,rv,paired,_,_⟩ := out.paired d visited
      have small := mem_range.mp (mem_filter.mp (co.nodes v rv.1).1).1
      grind only
    have keep := out.outside d (out.same.root.mp rd) (fun v => notVisited (.inl v)) (fun v => notVisited (.inr v))
    have bx := base.trans (congrArg Prod.fst keep)
    have old := (congrArg Prod.snd keep).symm.trans fm
    change _ = q%2
    change vertexPrice c t x % 2 = q % 2
    rw [← eq]
    exact parity_exposed h.forest h.matchNodes h.labels h.parity x hx ((congrArg (gMatch s) bx).trans old)
end
section
open DSL Codec Math
variable {c : Ctx} {s : State}
theorem augment_paths {c : Ctx} {s : State} {A : ℕ} {q : ℤ} {H : ℕ → ℕ} (h : PhaseInvariant c s A q)
    (r : RankedSearch c s H) (hu : s.reg rSaveU<c.N) (hv : s.reg rSaveV<c.N)
    (eu : gLabel s (shTu c s)=1) (ev : gLabel s (shTv c s)=1)
    (apart : rootOf c s (shTu c s) ≠ rootOf c s (shTv c s)) (edge : TightPair c s (s.reg rSaveU) (s.reg rSaveV)) :
    AugmentedPaths c s (augmentOp c s) H (shTu c s) (shTv c s) := by
  have ma : markedRoot c s (shTu c s) := ⟨(forest_top_root h.forest hu).2,Or.inl eu⟩
  have mb : markedRoot c s (shTv c s) := ⟨(forest_top_root h.forest hv).2,Or.inl ev⟩
  have covered := ports_cover_paths h.forest r h.edges h.graph ma mb ((r.evenLabel _ ma).mp eu)
    ((r.evenLabel _ mb).mp ev) hu hv apart edge
  have missing {d} (left : ¬OnAugmentPath c s H (shTu c s) d) (right : ¬OnAugmentPath c s H (shTv c s) d) :
      pathPort false c s d=c.N := by
    have a : ¬onSide rSaveU c s d=true := fun eq => left ((onSide_iff h.forest r rSaveU ma).mp eq)
    have b : ¬onSide rSaveV c s d=true := fun eq => right ((onSide_iff h.forest r rSaveV mb).mp eq)
    simp [pathPort,a,b]
  have valid : PlanValid c s := by
    intro d
    by_cases onPath : OnAugmentPath c s H (shTu c s) d ∨ OnAugmentPath c s H (shTv c s) d
    · obtain ⟨_,ports⟩ := covered d onPath; exact Or.inr ⟨ports.first,ports.source⟩
    · exact Or.inl (missing (fun m => onPath (Or.inl m)) (fun m => onPath (Or.inr m)))
  obtain ⟨core,fr,view⟩ := batch_effect h.wf h.forest h.cycles h.graph valid
  refine ⟨core,fr,?_,?_⟩
  · intro d onPath
    obtain ⟨e,ports⟩ := covered d onPath
    have src := view d ports.first
    have dst := view e ports.last
    rw [ite_eq_left (range_filter_bound ports.source)] at src
    rw [ite_eq_left (range_filter_bound ports.target)] at dst
    refine ⟨e,fr.root.mpr ports.last,?_,?_,?_⟩
    · exact (congrArg Prod.snd src).trans (ports.forward.trans (congrArg Prod.fst dst).symm)
    · exact (congrArg Prod.snd dst).trans (ports.backward.trans (congrArg Prod.fst src).symm)
    · change TightPair c _ (rootView c _ d).1 (rootView c _ e).1
      rw [src,dst]; exact fr.edge.mpr ports.tight
  · intro d rd left right
    simpa [missing left right] using view d rd
theorem augmentation_valid (c : Ctx) : ValidAugmentation c := by
  intro s A q h cap hit marked apart
  let t := edgeState c s
  have ht := edge_state_valid h
  have eq : tightEdgeOp c s = augmentOp c t := by
    rw [tightEdge_choice]; simp [t,marked,apart]
  obtain ⟨H,r⟩ := ht.ranked
  obtain ⟨hv,e,eu,_,label⟩ := selected_edge_data h cap hit
  have ev := label marked
  have ma : markedRoot c t (shTu c t) := ⟨(forest_top_root ht.forest hit).2,Or.inl eu⟩
  have mb : markedRoot c t (shTv c t) := ⟨(forest_top_root ht.forest hv).2,Or.inl ev⟩
  rw [eq]
  exact augmentation_ready_of_paths ht r ma mb ((r.evenLabel _ ma).mp eu) ((r.evenLabel _ mb).mp ev)
    apart (augment_paths ht r hit hv eu ev apart e)
theorem blossom_correct : Certificates.CorrectOnPadded blossomMainOp :=
  blossom_correct_of_augmentation (fun _ _ _ => augmentation_valid _)
end
end Algo
end PEqualNP.Outside.L_lib_3410
theorem PEqualNP.Outside.L_lib_3410 :
let header := fun z : Nat => List.replicate z true ++ [false]
let pairs := fun n : Nat => (List.finRange n).flatMap (fun i =>
  ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
∃ (M : Turing.TM2ComputableAux Bool Bool) (c : Nat), (∀ i, Finite (M.tm.Γ i)) ∧
∀ (n t : Nat) (allowed : Fin n × Fin n → Bool) (w : Fin n × Fin n → Nat),
  let ends := fun e : Fin n × Fin n => ({e.1, e.2} : Finset (Fin n))
  let matching := fun S : Finset (Fin n × Fin n) =>
    S ⊆ (pairs n).toFinset ∧ (∀ e ∈ S, allowed e = true) ∧
    (∀ e ∈ S, ∀ z ∈ S, e ≠ z → Disjoint (ends e) (ends z)) ∧ S.card = t
  let input := header n ++ header t ++ (pairs n).flatMap (fun e => [allowed e] ++ header (w e))
  ∃ out : List Bool,
    Nonempty (Turing.TM2OutputsInTime M.tm (input.map M.inputAlphabet.invFun)
      (some (out.map M.outputAlphabet.invFun)) ((input.length+2)^c)) ∧
    ((¬ ∃ S, matching S) → out = [false]) ∧
    ((∃ S, matching S) → ∃ S, matching S ∧ (∀ S', matching S' → S'.sum w ≤ S.sum w) ∧
      out = [true] ++ (pairs n).map (fun e => decide (e ∈ S)) ++ header (S.sum w)) :=
  PEqualNP.Outside.L_lib_3410.Certificates.machine_of_padded_solver _
    PEqualNP.Outside.L_lib_3410.Algo.cpt_blossomMainOp PEqualNP.Outside.L_lib_3410.Algo.blossom_correct

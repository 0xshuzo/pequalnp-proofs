import PEqualNP.Outside.L_meta_33636

namespace PEqualNP.Outside.L_meta_33669.BinarySlot
open PEqualNP.Outside.L_meta_33636
open TM TM.Lib TM.Lib.Machines TM.Lib.Universal TM.MachineBits TM.Packed

namespace Padding
open Turing PEqualNP.Library Lib.Machines Lib.Universal
private def pushedSymbols {K:Type} {Γ:K→ Type} {Λ σ:Type}:Turing.TM2.Stmt Γ Λ σ→ Set (Σ k,Γ k)
 | .push k g q=>Set.range (fun v=>(⟨k,g v⟩:Σ k,Γ k))∪ pushedSymbols q
 | .peek _ _ q=>pushedSymbols q
 | .pop _ _ q=>pushedSymbols q
 | .load _ q=>pushedSymbols q
 | .branch _ q₁ q₂=>pushedSymbols q₁∪ pushedSymbols q₂
 | .goto _=>∅
 | .halt=>∅
private lemma pushedSymbols_finite {K:Type} {Γ:K→ Type} {Λ σ:Type} [Finite σ]
  (q:Turing.TM2.Stmt Γ Λ σ):(pushedSymbols q).Finite:=by
 induction q with
 | push _ _ _ ih=>exact (Set.finite_range _).union ih
 | peek _ _ _ ih=>exact ih
 | pop _ _ _ ih=>exact ih
 | load _ _ ih=>exact ih
 | branch _ _ _ ih₁ ih₂=>exact ih₁.union ih₂
 | goto _=>exact Set.finite_empty
 | halt=>exact Set.finite_empty
private def restrictStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
  (T:∀ k,Set (Γ k)) :
  ∀ (q:Turing.TM2.Stmt Γ Λ σ),(∀ k s,(⟨k,s⟩:Σ j,Γ j)∈ pushedSymbols q→ s∈ T k) →
  Turing.TM2.Stmt (fun k=>{s:Γ k // s∈ T k}) Λ σ
 | .push k g q,h=>.push k (fun v=>⟨g v,h k (g v) (Or.inl ⟨v,rfl⟩)⟩)
   (restrictStmt T q (fun j s hs=>h j s (Or.inr hs)))
 | .peek k f q,h=>.peek k (fun v o=>f v (o.map Subtype.val)) (restrictStmt T q h)
 | .pop k f q,h=>.pop k (fun v o=>f v (o.map Subtype.val)) (restrictStmt T q h)
 | .load a q,h=>.load a (restrictStmt T q h)
 | .branch f q₁ q₂,h=>.branch f
   (restrictStmt T q₁ (fun j s hs=>h j s (Or.inl hs)))
   (restrictStmt T q₂ (fun j s hs=>h j s (Or.inr hs)))
 | .goto f,_=>.goto f
 | .halt,_=>.halt
private def forgetCfg {K : Type} {Γ : K → Type} {Λ σ : Type} (T : ∀ k, Set (Γ k))
  (cfg:Turing.TM2.Cfg (fun k=>{s:Γ k // s∈ T k}) Λ σ):Turing.TM2.Cfg Γ Λ σ :=
 ⟨cfg.l,cfg.var,fun k=>(cfg.stk k).map Subtype.val⟩
private lemma forgetCfg_injective {K:Type} {Γ:K→ Type} {Λ σ:Type} (T:∀ k,Set (Γ k)) :
  Function.Injective (forgetCfg (Λ:=Λ) (σ:=σ) T):=by
 rintro ⟨l₁,v₁,S₁⟩ ⟨l₂,v₂,S₂⟩ h
 simp only [forgetCfg,Turing.TM2.Cfg.mk.injEq] at h
 obtain ⟨rfl,rfl,hS⟩:=h
 congr 1
 funext k
 exact List.map_injective_iff.mpr Subtype.val_injective (congrFun hS k)
private lemma map_subtype_update {K:Type} [DecidableEq K] {Γ:K→ Type} (T:∀ k,Set (Γ k))
  (S:∀ k,List {s:Γ k // s∈ T k}) (k:K) (l:List {s:Γ k // s∈ T k}) :
  (fun j=>(Function.update S k l j).map Subtype.val) =
   Function.update (fun j=>(S j).map Subtype.val) k (l.map Subtype.val):=by
 funext j
 by_cases h:j= k
 · subst h; simp
 · simp [h]
private lemma restrictStmt_stepAux {K:Type} [DecidableEq K] {Γ:K→ Type} {Λ σ:Type}
  (T:∀ k,Set (Γ k)) (q:Turing.TM2.Stmt Γ Λ σ)
  (hq:∀ k s,(⟨k,s⟩:Σ j,Γ j)∈ pushedSymbols q→ s∈ T k)
  (v:σ) (S:∀ k,List {s:Γ k // s∈ T k}) :
  forgetCfg T (Turing.TM2.stepAux (restrictStmt T q hq) v S) =
   Turing.TM2.stepAux q v (fun k=>(S k).map Subtype.val):=by
 induction q generalizing v S with
 | push k g q ih =>
  simp only [restrictStmt,Turing.TM2.stepAux]
  rw [ih,map_subtype_update]
  rfl
 | peek k f q ih =>
  simp only [restrictStmt,Turing.TM2.stepAux]
  exact (ih hq _ _).trans (by rw [List.head?_map])
 | pop k f q ih =>
  simp only [restrictStmt,Turing.TM2.stepAux]
  exact (ih hq _ _).trans (by rw [map_subtype_update,List.head?_map,List.map_tail])
 | load a q ih =>
  simp only [restrictStmt,Turing.TM2.stepAux]
  exact ih hq (a v) S
 | branch f q₁ q₂ ih₁ ih₂ =>
  simp only [restrictStmt,Turing.TM2.stepAux]
  cases f v
  · exact ih₂ _ v S
  · exact ih₁ _ v S
 | goto f=>rfl
 | halt=>rfl
lemma restrictFinite33669 (c:Turing.TM2ComputableAux Bool Bool) :
    ∃ c' : Turing.TM2ComputableAux Bool Bool, (∀ j, Finite (c'.tm.Γ j)) ∧
      ∀ (x y : List Bool) (s : ℕ),
        Turing.TM2OutputsInTime c.tm (x.map c.inputAlphabet.invFun)
            (some (y.map c.outputAlphabet.invFun)) s →
        Nonempty (Turing.TM2OutputsInTime c'.tm (x.map c'.inputAlphabet.invFun)
            (some (y.map c'.outputAlphabet.invFun)) s):=by
  classical
  let _:DecidableEq c.tm.K:=c.tm.kDecidableEq
  let _:Fintype c.tm.K:=c.tm.kFin
  let _:Fintype c.tm.Λ:=c.tm.ΛFin
  let _:Fintype c.tm.σ:=c.tm.σFin
  let _:Fintype (c.tm.Γ c.tm.k₀):=c.tm.Γk₀Fin
  let T:∀ k:c.tm.K,Set (c.tm.Γ k):=fun k =>
    {s | k= c.tm.k₀∨ k= c.tm.k₁ ∨
      (⟨k,s⟩:Σ j,c.tm.Γ j)∈ ⋃ l:c.tm.Λ,pushedSymbols (c.tm.m l)}
  let e₀:{s:c.tm.Γ c.tm.k₀ // s∈ T c.tm.k₀} ≃ c.tm.Γ c.tm.k₀ :=
    { toFun := Subtype.val
      invFun:=fun s=>⟨s,Or.inl rfl⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  let e₁:{s:c.tm.Γ c.tm.k₁ // s∈ T c.tm.k₁} ≃ c.tm.Γ c.tm.k₁ :=
    { toFun := Subtype.val
      invFun:=fun s=>⟨s,Or.inr (Or.inl rfl)⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  let hΓ0Fin:Fintype {s:c.tm.Γ c.tm.k₀ // s∈ T c.tm.k₀}:=Fintype.ofEquiv _ e₀.symm
  let tm':Turing.FinTM2 :=
    { K := c.tm.K
      kDecidableEq:=c.tm.kDecidableEq
      kFin:=c.tm.kFin
      k₀:=c.tm.k₀
      k₁:=c.tm.k₁
      Γ:=fun k=>{s:c.tm.Γ k // s∈ T k}
      Λ:=c.tm.Λ
      main:=c.tm.main
      ΛFin:=c.tm.ΛFin
      σ:=c.tm.σ
      initialState:=c.tm.initialState
      σFin:=c.tm.σFin
      Γk₀Fin:=hΓ0Fin
      m := fun l => restrictStmt T (c.tm.m l)
        (fun k s hs=>Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l,hs⟩))) }
  have hFin:∀ j:tm'.K,Finite (tm'.Γ j):=by
    intro j
    by_cases h0:j= c.tm.k₀
    · subst h0; exact Finite.of_fintype _
    · by_cases h1 : j = c.tm.k₁
      · subst h1
        have:Finite (c.tm.Γ c.tm.k₁):=Finite.of_equiv Bool c.outputAlphabet.symm
        exact Finite.of_equiv _ e₁.symm
      · have hUfin:(⋃ l:c.tm.Λ,pushedSymbols (c.tm.m l)).Finite :=
          Set.finite_iUnion fun l=>pushedSymbols_finite (c.tm.m l)
        have:Finite ↥(⋃ l:c.tm.Λ,pushedSymbols (c.tm.m l)):=hUfin.to_subtype
        refine Finite.of_injective (f:=fun x:tm'.Γ j =>
            (⟨⟨j,x.1⟩,by
              rcases x.2 with h | h | h
              · exact (h0 h).elim
              · exact (h1 h).elim
              · exact h⟩:↥(⋃ l:c.tm.Λ,pushedSymbols (c.tm.m l)))) ?_
        intro x y hxy
        have h1':=congrArg (fun z=>z.1) hxy
        exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h1').2)
  have hstep:∀ cfg:tm'.Cfg,
      Option.map (forgetCfg T) (tm'.step cfg)= c.tm.step (forgetCfg T cfg):=by
    rintro ⟨l,v,S⟩
    cases l with
    | none=>rfl
    | some l =>
      change some (forgetCfg T (Turing.TM2.stepAux (restrictStmt T (c.tm.m l) _) v S)) =
        some (Turing.TM2.stepAux (c.tm.m l) v (fun k=>(S k).map Subtype.val))
      exact congrArg some (restrictStmt_stepAux T (c.tm.m l) _ v S)
  have hiter:∀ (steps:ℕ) (cfg:tm'.Cfg),
      Option.map (forgetCfg T) ((flip bind tm'.step)^[steps] (some cfg)) =
        (flip bind c.tm.step)^[steps] (some (forgetCfg T cfg)):=by
    intro steps
    induction steps with
    | zero=>intro cfg; rfl
    | succ steps ih =>
      intro cfg
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      cases hcur:(flip bind tm'.step)^[steps] (some cfg) with
      | none =>
        have hih:=ih cfg
        rw [hcur] at hih
        rw [← hih]; rfl
      | some cfg' =>
        have hih:=ih cfg
        rw [hcur] at hih
        rw [← hih]
        exact hstep cfg'
  refine ⟨⟨tm',e₀.trans c.inputAlphabet,e₁.trans c.outputAlphabet⟩,hFin,?_⟩
  intro x y s h
  refine ⟨{ steps:=h.steps,evals_in_steps:=?_,steps_le_m:=h.steps_le_m }⟩
  have horig:=h.evals_in_steps
  have hinit:forgetCfg T (Turing.initList tm' (x.map (e₀.trans c.inputAlphabet).invFun)) =
      Turing.initList c.tm (x.map c.inputAlphabet.invFun):=by
    simp only [forgetCfg,Turing.initList]
    congr 1; funext k
    by_cases hk:k= c.tm.k₀
    · subst hk
      dsimp only [tm']
      simp only [↓reduceDIte,eq_mpr_eq_cast,cast_eq,List.map_map]
      rfl
    · dsimp only [tm']
      simp only [hk,↓reduceDIte,List.map_nil]
  have hhalt:forgetCfg T (Turing.haltList tm' (y.map (e₁.trans c.outputAlphabet).invFun)) =
      Turing.haltList c.tm (y.map c.outputAlphabet.invFun):=by
    simp only [forgetCfg,Turing.haltList]
    congr 1; funext k
    by_cases hk:k= c.tm.k₁
    · subst hk
      dsimp only [tm']
      simp only [↓reduceDIte,eq_mpr_eq_cast,cast_eq,List.map_map]
      rfl
    · dsimp only [tm']
      simp only [hk,↓reduceDIte,List.map_nil]
  apply Option.map_injective (forgetCfg_injective T)
  rw [hiter,hinit,horig]
  exact (congrArg some hhalt).symm
end Padding
end PEqualNP.Outside.L_meta_33669.BinarySlot
namespace PEqualNP.Outside.L_meta_33669.BinarySlot
open PEqualNP.Outside.L_meta_33636
open TM TM.Lib TM.Lib.Machines TM.Lib.Universal TM.MachineBits TM.Packed

abbrev S := List Bool
def edgeWord (a b : S) : S := a ++ false::(b ++ [false])

lemma cpEdge {a b : S→S} (ha : CPTs a) (hb : CPTs b) :
    CPTs (fun x => edgeWord (a x) (b x)) :=
  cpt_app2 ha (cpCons false (cpt_app2 hb (cpt_const [false])))

def node (base i : S) (h : Nat) : S := base ++ mulU (un 6) i ++ un h
lemma cpNode {b i : S→S} (hb : CPTs b) (hi : CPTs i) (h : Nat) :
    CPTs (fun x => node (b x) (i x) h) :=
  cpt_app2 (cpt_app2 hb (q42 (cpt_const (un 6)) hi)) (cpt_const (un h))

def block (s : S) : S :=
  let i:=left s
  let a:=right s
  let u:=field 0 a
  let v:=field 1 a
  let base:=field 2 a
  let q:=field 3 a
  let tailCell:=dropN' i q.tail
  let L:=sel i u (node base i 0)
  let R:=sel tailCell v (node base i 1)
  let A:=node base i 2
  let B:=node base i 3
  let C:=node base i 4
  let D:=node base i 5
  edgeWord L A ++ edgeWord A B ++ edgeWord B R ++
    edgeWord L C ++ edgeWord C D ++ edgeWord D R ++
    sel tailCell [] (edgeWord (node base i 1) (node base i 6)) ++
    sel i (edgeWord (node base [] 0) (node base q.tail 1)) []

lemma cpBlock : CPTs block := by
  let hi := cpLeft cpt_id
  let ha := cpRight cpt_id
  let hu := cpField 0 ha
  let hv := cpField 1 ha
  let hb := cpField 2 ha
  let hq := cpField 3 ha
  let hq' := cpTail hq
  let hr := cpt_dropN' hi hq'
  let hn := fun t => cpNode hb hi t
  let hL := cpt_sel hi hu (hn 0)
  let hR := cpt_sel hr hv (hn 1)
  let h1 := cpt_app2 (cpEdge hL (hn 2)) (cpEdge (hn 2) (hn 3))
  let h2 := cpt_app2 (cpt_app2 h1 (cpEdge (hn 3) hR)) (cpEdge hL (hn 4))
  let h3 := cpt_app2 (cpt_app2 h2 (cpEdge (hn 4) (hn 5))) (cpEdge (hn 5) hR)
  let h4 := cpt_sel hr (cpt_const []) (cpEdge (hn 1) (hn 6))
  let h5 := cpt_sel hi (cpEdge (cpNode hb (cpt_const []) 0) (cpNode hb hq' 1)) (cpt_const [])
  exact cpt_app2 (cpt_app2 h3 h4) h5

def emit (A cap : S) :=
  sel (field 3 A) (edgeWord (field 0 A) (field 1 A)) (mapRange block cap (field 3 A) A)
lemma cpEmit {A cap : S→S} (hA : CPTs A) (hc : CPTs cap) : CPTs (fun x => emit (A x) (cap x)) :=
  cpt_sel (cpField 3 hA) (cpEdge (cpField 0 hA) (cpField 1 hA))
    (cpMapRange cpBlock hc (cpField 3 hA) hA)

theorem emit_layout (args cap : S) (q : Nat) (hq : (field 3 args).length=q) (pos : 0<q)
    (budget : ∀ i<q, (block (pairB (un i) args)).length ≤ cap.length) :
    emit args cap = (List.range q).flatMap (fun i => block (pairB (un i) args)) := by
  have ne : field 3 args ≠ [] := by intro e; simp [e] at hq; omega
  rw [emit,sel,if_neg ne,mapRange_eq]
  · rw [hq]
  · simpa only [hq] using budget

theorem fastEmit {A cap : S→S} (ha : CPTs A) (hc : CPTs cap) :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : S => x) (fun x : S => x)
      (fun x => emit (A x) (cap x)), ∀ i, Finite (M.tm.Γ i) := by
  classical
  obtain ⟨m⟩ := cpEmit ha hc
  let m0 : Turing.TM2ComputableAux Bool Bool := ⟨m.tm,m.inputAlphabet,m.outputAlphabet⟩
  obtain ⟨n,fin,tr⟩ := Padding.restrictFinite33669 m0
  let result : Turing.TM2ComputableInPolyTime (fun x : S => x) (fun x : S => x)
      (fun x => emit (A x) (cap x)) :=
    { tm := n.tm, inputAlphabet := n.inputAlphabet, outputAlphabet := n.outputAlphabet,
      time := m.time, outputsFun := fun x => Classical.choice (tr x _ _ (m.outputsFun x)) }
  exact ⟨result,fin⟩

end PEqualNP.Outside.L_meta_33669.BinarySlot

namespace PEqualNP.Outside.L_meta_33669.BinarySlot
open PEqualNP.Outside.L_meta_33636
open TM TM.Lib TM.Lib.Machines TM.Lib.Universal TM.MachineBits TM.Packed

def cellBudget (a : S) : S :=
  mulU (un 16) (field 0 a ++ field 1 a ++ field 2 a ++ mulU (un 6) (field 3 a) ++ un 8)

lemma cpCellBudget {a : S→S} (ha : CPTs a) : CPTs (fun x => cellBudget (a x)) :=
  q42 (cpt_const _) (cpt_app2 (cpt_app2 (cpt_app2 (cpt_app2
    (cpField 0 ha) (cpField 1 ha)) (cpField 2 ha)) (q42 (cpt_const _) (cpField 3 ha))) (cpt_const _))

lemma block_fits (a : S) (i : Nat) (hi : i<(field 3 a).length) :
    (block (pairB (un i) a)).length ≤ (cellBudget a).length := by
  simp only [block,field_left_pair,field_right_pair]
  by_cases h0 : un i=[]
  all_goals by_cases h1 : dropN' (un i) (field 3 a).tail = []
  all_goals try simp only [h0] at h1
  all_goals simp only [sel, h0, h1, if_true, if_false, edgeWord, node, cellBudget,
    mulU, un_length, List.length_append, List.length_cons, List.length_nil, List.length_tail]
  all_goals omega

theorem emit_untruncated (a : S) :
    emit a (cellBudget a) = if field 3 a=[] then edgeWord (field 0 a) (field 1 a)
      else (List.range (field 3 a).length).flatMap (fun i => block (pairB (un i) a)) := by
  simp only [emit,sel,mapRange_eq _ _ _ _ (block_fits a)]

theorem fastFullEdge {a : S→S} (ha : CPTs a) :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : S => x) (fun x : S => x)
      (fun x => emit (a x) (cellBudget (a x))), ∀ i, Finite (M.tm.Γ i) :=
  fastEmit ha (cpCellBudget ha)

end PEqualNP.Outside.L_meta_33669.BinarySlot

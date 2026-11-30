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

def format (dim width bits : List Bool) : List Bool :=
  [true] ++ padW dim bits ++ padW width (dropN' dim bits)

theorem cpFormat {dim width bits : List Bool → List Bool}
    (hm : CPTs dim) (hw : CPTs width) (hb : CPTs bits) :
    CPTs (fun x => format (dim x) (width x) (bits x)) := by
  unfold format
  exact cpt_app2 (cpt_app2 (cpt_const [true]) (q13 hm hb))
    (q13 hw (cpt_dropN' hm hb))

theorem fastFormat {dim width bits : List Bool → List Bool}
    (hm : CPTs dim) (hw : CPTs width) (hb : CPTs bits) :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x => format (dim x) (width x) (bits x)),
      ∀ i, Finite (M.tm.Γ i) := by
  classical
  obtain ⟨m⟩ := cpFormat hm hw hb
  let m0 : Turing.TM2ComputableAux Bool Bool := ⟨m.tm,m.inputAlphabet,m.outputAlphabet⟩
  obtain ⟨n,fin,tr⟩ := Padding.restrictFinite33669 m0
  let result : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x => format (dim x) (width x) (bits x)) :=
    { tm := n.tm, inputAlphabet := n.inputAlphabet, outputAlphabet := n.outputAlphabet,
      time := m.time, outputsFun := fun x => Classical.choice (tr x _ _ (m.outputsFun x)) }
  exact ⟨result,fin⟩

theorem dropValue (k : Nat) (xs : List Bool) :
    val (xs.drop k) = val xs / 2^k := by
  by_cases h : k ≤ xs.length
  · have ht : (xs.take k).length = k := by simp [List.length_take, h]
    have hh := q58 (xs.take k) (xs.drop k)
    rw [List.take_append_drop,ht] at hh
    have small : val (xs.take k) < 2^k := by simpa only [ht] using q124 (xs.take k)
    rw [hh,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small,zero_add]
  · have hd : xs.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have small := (q124 xs).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show xs.length≤k by omega))
    rw [hd,Nat.div_eq_of_lt small]
    rfl

theorem readback (dim width bits : List Bool) :
    let mask := padW dim bits
    let score := padW width (dropN' dim bits)
    format dim width bits = [true] ++ mask ++ score ∧
      mask.length = dim.length ∧ score.length = width.length ∧
      val mask = val bits % 2^dim.length ∧
      val score = (val bits / 2^dim.length) % 2^width.length := by
  refine ⟨rfl,q19 _ _,q19 _ _,q26 _ _,?_⟩
  rw [q26,q40,dropValue]

end PEqualNP.Outside.L_meta_33669.BinarySlot

namespace PEqualNP.Outside.L_meta_33669.BinarySlot
open PEqualNP.Outside.L_meta_33636
open TM TM.Lib TM.Lib.Machines TM.Lib.Universal TM.MachineBits TM.Packed

def presentFlag (b : Bool) : List Bool := if b then [true] else []
def active (xs : List Bool) := presentFlag (xs.any id)
theorem cpActive : CPTs active := by
  let δ : Bool → Bool → Bool × Option Bool := fun s b => (s || b,none)
  let stop : Bool → Option Bool := fun s => if s then some true else none
  have run (xs : List Bool) (s : Bool) :
      fstRun δ stop s xs = presentFlag (s || xs.any id) := by
    induction xs generalizing s with
    | nil => cases s <;> rfl
    | cons b xs ih =>
      change fstRun δ stop (s || b) xs = _
      rw [ih]
      cases s <;> cases b <;> simp [presentFlag]
  exact fst_polyTime _ _ _ δ stop false (fun x => by simpa [active] using (run x false).symm)

theorem anyVal (xs : List Bool) : xs.any id = true ↔ 0 < val xs := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp [val,ih]

def threshold (width slot bits : List Bool) : List Bool :=
  active (dropN' (mulU width slot) (false::bits))

theorem cpThreshold {width slot bits : List Bool → List Bool}
    (w : CPTs width) (s : CPTs slot) (b : CPTs bits) :
    CPTs (fun x => threshold (width x) (slot x) (bits x)) := by
  exact cpt_comp (cpt_dropN' (q42 w s) (cpt_app2 (cpt_const [false]) b)) cpActive

theorem fastThreshold {width slot bits : List Bool → List Bool}
    (hw : CPTs width) (hs : CPTs slot) (hb : CPTs bits) :
    ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
        (fun x : List Bool => x) (fun x => threshold (width x) (slot x) (bits x)),
      ∀ i, Finite (M.tm.Γ i) := by
  classical
  obtain ⟨m⟩ := cpThreshold hw hs hb
  let m0 : Turing.TM2ComputableAux Bool Bool := ⟨m.tm,m.inputAlphabet,m.outputAlphabet⟩
  obtain ⟨n,fin,tr⟩ := Padding.restrictFinite33669 m0
  let result : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x => threshold (width x) (slot x) (bits x)) :=
    { tm := n.tm, inputAlphabet := n.inputAlphabet, outputAlphabet := n.outputAlphabet,
      time := m.time, outputsFun := fun x => Classical.choice (tr x _ _ (m.outputsFun x)) }
  exact ⟨result,fin⟩

theorem threshold_iff (width slot bits : List Bool) :
    threshold width slot bits=[true] ↔ 2^(width.length*slot.length) ≤ 2*val bits := by
  change presentFlag ((dropN' (mulU width slot) (false::bits)).any id)=[true] ↔ _
  have flag (b : Bool) : presentFlag b=[true] ↔ b=true := by cases b <;> decide
  rw [flag,anyVal,q40,dropValue]
  simp only [mulU,un,List.length_replicate,val,Bool.toNat_false,zero_add]
  change 1 ≤ _ / _ ↔ _
  rw [Nat.le_div_iff_mul_le (by positivity : 0 < (2:Nat)^(width.length*slot.length)),Nat.one_mul]
end PEqualNP.Outside.L_meta_33669.BinarySlot

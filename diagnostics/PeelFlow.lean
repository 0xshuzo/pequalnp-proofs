import PEqualNP.Outside.L_meta_971

namespace PEqualNP.Outside.L_meta_9792.Rebate
open PEqualNP.Outside.L_meta_971_aux
abbrev FunB (n : Nat) := (Fin n → Bool) → Bool
def Avail {n : Nat} (D : Dag) (f : FunB n) : Prop :=
  ∃ r : Ref, na_ok (n+D.length) r ∧ ∀ x, refVal (wl D (List.ofFn x)) r = f x

theorem raw {n : Nat} (D : Dag) (i : Fin n) : Avail D (fun x => x i) := by
  refine ⟨.inr i.val,?_,fun x => val_input D x _ i.isLt⟩
  change i.val < n+D.length
  omega
theorem literal {n : Nat} (D : Dag) (b : Bool) : Avail (n:=n) D (fun _ => b) :=
  ⟨.inl b,trivial,fun _=>rfl⟩

theorem carry {n : Nat} {D : Dag} {f : FunB n} (g : Bool × Nat × Nat) (h : Avail D f) :
    Avail (D++[g]) f := by
  obtain ⟨r,ok,ev⟩ := h
  refine ⟨r,na_ok_mono (by simp) r ok,?_⟩
  intro x
  change refVal (wl (D++[g]) (List.ofFn x)) r = _
  rw [wl_append]
  change refVal (wstep (wl D (List.ofFn x)) g) r = _
  have hlen : (wl D (List.ofFn x)).length = n+D.length := by simp only [wl_length,List.length_ofFn]
  rw [na_refVal_wstep _ _ _ (hlen.symm ▸ ok),ev]

theorem binary {n : Nat} {D : Dag} (hs : Strict n D) (t : Bool) {a b : FunB n}
    (ha : Avail D a) (hb : Avail D b) :
    ∃ D' : Dag, Strict n D' ∧ D'.length ≤ D.length+1 ∧
      (∀ f : FunB n, Avail D f → Avail D' f) ∧ Avail D' (fun x => gop t (a x) (b x)) := by
  obtain ⟨u,ou,eu⟩ := ha
  obtain ⟨v,ov,ev⟩ := hb
  cases h : na_comb t u v with
  | inl r =>
    refine ⟨D,hs,by omega,fun _ w=>w,r,na_comb_ok _ _ _ _ _ ou ov h,?_⟩
    intro x
    rw [na_comb_inl t _ u v r h,eu,ev]
  | inr ij =>
    obtain ⟨hu,hv,diff⟩ := na_comb_inr _ _ _ _ h
    subst u; subst v
    let g : Bool × Nat × Nat := (t,ij.1,ij.2)
    refine ⟨D++[g],na_strict_snoc hs _ _ _ ou ov diff,by simp,fun _ w => carry g w,
      .inr (n+D.length),?_,?_⟩
    · change n+D.length < n+(D++[g]).length
      simp
    · intro x
      change (wl (D++[g]) (List.ofFn x)).getD (n+D.length) false = _
      rw [wl_append]
      have hlen : (wl D (List.ofFn x)).length=n+D.length := by simp only [wl_length,List.length_ofFn]
      change (wstep (wl D (List.ofFn x)) g).getD (n+D.length) false = _
      rw [←hlen, wstep_getD_last]
      exact congrArg₂ (gop t) (eu x) (ev x)

def Cheap {n : Nat} (F : Nat → FunB n) (w : Nat) : Prop :=
  (∃ b : Bool, ∀ x,F w x=b) ∨ ∃ v < w, ∀ x,F w x=F v x

theorem vacant {n : Nat} {F : Nat → FunB n} {D : Dag} {w : Nat}
    (cost : Cheap F w) (past : ∀ v<w,Avail D (F v)) : Avail D (F w) := by
  rcases cost with ⟨b,eq⟩|⟨v,lt,eq⟩
  · rw [show F w = (fun _=>b) from funext eq]
    exact literal D b
  · rw [show F w = F v from funext eq]
    exact past v lt

theorem compile {n m : Nat} (F : Nat → FunB n) (D : Dag) (hs : Strict m D)
    (initial : ∀ w<m, Avail ([] : Dag) (F w)) (free : Finset Nat)
    (cheap : ∀ j∈free, Cheap F (m+j))
    (step : ∀ j<D.length,∀ x, F (m+j) x = gop (tag D j) (F (opA D j) x) (F (opB D j) x)) :
    ∀ k≤D.length, ∃ D' : Dag, Strict n D' ∧ D'.length + ((Finset.range k) ∩ free).card ≤ k ∧
      ∀ w<m+k, Avail D' (F w) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[],by intro j hj; simp at hj,by simp,by simpa using initial⟩
  | succ k ih =>
    intro len
    have small : k < D.length := by omega
    obtain ⟨P,ps,paid,past⟩ := ih (by omega)
    by_cases special : k∈free
    · have now := vacant (cheap k special) past
      refine ⟨P,ps,?_,?_⟩
      · have stepSet : Finset.range (k+1) ∩ free = insert k (Finset.range k ∩ free) := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_range,Finset.mem_insert]
          constructor
          · rintro ⟨hi,mem⟩
            by_cases eq : i=k
            · exact Or.inl eq
            · exact Or.inr ⟨by omega,mem⟩
          · rintro (rfl|⟨hi,mem⟩)
            · exact ⟨by omega,special⟩
            · exact ⟨by omega,mem⟩
        rw [stepSet,Finset.card_insert_of_notMem (by simp)]
        omega
      · intro w ww
        by_cases h : w=m+k
        · subst w; exact now
        · exact past w (by omega)
    · obtain ⟨a,b,-⟩ := hs k small
      obtain ⟨Q,qs,fee,keep,on⟩ := binary ps (tag D k) (past _ a) (past _ b)
      refine ⟨Q,qs,?_,?_⟩
      · have stepSet : Finset.range (k+1) ∩ free = Finset.range k ∩ free := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_range]
          constructor
          · rintro ⟨hi,mem⟩
            have ne : i≠k := fun eq => special (eq ▸ mem)
            exact ⟨by omega,mem⟩
          · rintro ⟨hi,mem⟩
            exact ⟨by omega,mem⟩
        rw [stepSet]
        omega
      · intro w ww
        by_cases h : w=m+k
        · subst w
          rw [show F (m+k) = _ from funext (step k small)]
          exact on
        · exact keep _ (past w (by omega))
def Essential {n : Nat} (f : FunB n) :=
  ∀ i : Fin n,∃ x y : Fin n → Bool,(∀ k,k≠i → x k=y k) ∧ f x≠f y

theorem realize {n : Nat} (mn : 2 ≤ n) {D : Dag} (hs : Strict n D)
    (f : FunB n) (ess : Essential f) (here : Avail D f) :
    ∃ Q : Dag, StrictLive n Q ∧ Q.length ≤ D.length ∧ ∀ x, val Q x (outW n Q)=f x := by
  obtain ⟨r,ok,ev⟩ := here
  cases r with
  | inl b =>
    obtain ⟨x,y,-,ne⟩ := ess ⟨0,by omega⟩
    exact False.elim (ne ((ev x).symm.trans (ev y)))
  | inr w =>
    have small : w < n+D.length := ok
    change ∀ x,val D x w=f x at ev
    by_cases h : w<n
    · let j : Fin n := if w=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have different : (⟨w,h⟩ : Fin n) ≠ j := by
        intro eq
        have eqv := congrArg Fin.val eq
        by_cases z : w=0 <;> simp [j,z] at eqv <;> omega
      obtain ⟨x,y,fix,ne⟩ := ess j
      apply False.elim
      apply ne
      rw [←ev x,←ev y,val_input D x w h,val_input D y w h]
      exact fix _ different
    · let k := w-n+1
      have le : k ≤ D.length := by dsimp [k]; omega
      have len : (D.take k).length=k := by rw [List.length_take]; omega
      have last : outW n (D.take k)=w := by unfold outW; rw [len]; dsimp [k]; omega
      have ne : D.take k≠[] := by
        intro eq
        rw [eq] at len
        simp [k] at len
      obtain ⟨Q,sq,price,correct⟩ := na_live_aux f ess _ (D.take k) len
        (na_strict_take hs k) ne (fun x => by
          rw [last,val_take D x k w (by dsimp [k]; omega) le,ev])
      exact ⟨Q,sq,price.trans le,correct⟩

theorem falsePin {m n : Nat} {D : Dag} (live : StrictLive m D) (p : Fin m)
    (chart : (Fin n → Bool) → Fin m → Bool) (off : ∀ x,chart x p=false)
    (ins : ∀ i : Fin m,Avail ([] : Dag) (fun x=>chart x i)) :
    ∃ R : Dag,Strict n R ∧ R.length+1 ≤ D.length ∧
      Avail R (fun x => val D (chart x) (outW m D)) := by
  classical
  have pos := List.length_pos_iff.mpr live.2.2
  have use := live.2.1 p.val (by have := p.isLt; omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (readers D p.val).card from use)
  obtain ⟨bound,side⟩ := Finset.mem_filter.mp hj
  have lj := Finset.mem_range.mp bound
  let F : Nat → FunB n := fun w x=>val D (chart x) w
  have e (x) : F p.val x=false := (val_input D (chart x) _ p.isLt).trans (off x)
  have st (k : Nat) (hk : k < D.length) (x) :
      F (m+k) x = gop (tag D k) (F (opA D k) x) (F (opB D k) x) := val_gate live.1 _ k hk
  have cj : Cheap F (m+j) := by
    obtain ⟨a,b,-⟩ := live.1 j lj
    rcases side with left|right
    · cases t : tag D j with
      | false => exact Or.inr ⟨_,b,fun x => by rw [st j lj,t,left,e]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st j lj,t,left,e]; simp⟩
    · cases t : tag D j with
      | false => exact Or.inr ⟨_,a,fun x => by rw [st j lj,t,right,e]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st j lj,t,right,e]; simp⟩
  have rs (w : Nat) (hw : w<m) : Avail ([] : Dag) (F w) := by
    rw [show F w = (fun x => chart x ⟨w,hw⟩) from funext (fun x => val_input D _ w hw)]
    exact ins _
  obtain ⟨Q,sq,price,all⟩ := compile F D live.1 rs {j} (by
    intro k mem; have eq := Finset.mem_singleton.mp mem; subst k; exact cj) st D.length le_rfl
  have inter : Finset.range D.length ∩ {j} = {j} := Finset.inter_eq_right.mpr (by simpa using lj)
  rw [inter,Finset.card_singleton] at price
  exact ⟨Q,sq,price,all _ (by unfold outW; omega)⟩

structure Board where
  n : Nat
  eval : FunB n
def Admissible (b : Board) := 2 ≤ b.n ∧ Essential b.eval
inductive Erasures : Board → Nat → Board → Prop where
  | stop (a : Board) : Erasures a 0 a
  | pin {a b c : Board} {r : Nat} (p : Fin a.n)
    (chart : (Fin b.n → Bool) → Fin a.n → Bool) (off : ∀ x,chart x p=false)
    (inputs : ∀ i : Fin a.n,Avail ([] : Dag) (fun x=>chart x i))
    (eqv : ∀ x,a.eval (chart x)=b.eval x) (hb : Admissible b)
    (rest : Erasures b r c) : Erasures a (r+1) c

theorem eraseMany {a c : Board} {r : Nat} (path : Erasures a r c) :
    ∀ {D : Dag}, StrictLive a.n D → (∀ x,val D x (outW a.n D)=a.eval x) →
      ∃ Q : Dag,StrictLive c.n Q ∧ Q.length+r ≤ D.length ∧
        ∀ x,val Q x (outW c.n Q)=c.eval x := by
  induction path with
  | stop a =>
    intro D live correct
    exact ⟨D,live,by omega,correct⟩
  | @pin a b c r p chart off inputs eqv hb rest ih =>
    intro D live correct
    obtain ⟨S,ss,save,sa⟩ := falsePin live p chart off inputs
    have eq : (fun x=>val D (chart x) (outW a.n D))=b.eval := funext (fun x=>(correct _).trans (eqv x))
    rw [eq] at sa
    obtain ⟨P,pl,lp,pc⟩ := realize hb.1 ss b.eval hb.2 sa
    obtain ⟨Q,ql,lq,qc⟩ := ih pl pc
    exact ⟨Q,ql,by omega,qc⟩

end PEqualNP.Outside.L_meta_9792.Rebate

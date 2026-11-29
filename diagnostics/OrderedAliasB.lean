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


variable {n : Nat}
abbrev Point (n : Nat) := Fin n → Bool
def Fits (P N : Point n → Prop) (f g : FunB n) : Prop :=
  (∀ x, P x → f x=true → g x=true) ∧ (∀ x,N x → g x=true → f x=true)

theorem fitsRefl (P N : Point n → Prop) (f : FunB n) : Fits P N f f :=
  ⟨fun _ _ h=>h,fun _ _ h=>h⟩
theorem fitsTrans {P N : Point n → Prop} {f g h : FunB n}
    (a : Fits P N f g) (b : Fits P N g h) : Fits P N f h :=
  ⟨fun x hx z => b.1 x hx (a.1 x hx z),fun x hx z => a.2 x hx (b.2 x hx z)⟩

theorem monoton (t a b c d : Bool) (u : a=true → c=true) (v : b=true → d=true) :
    gop t a b=true → gop t c d=true := by
  cases t <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [gop]

theorem fitsGate {P N : Point n → Prop} {f g f' g' : FunB n}
    (a : Fits P N f f') (b : Fits P N g g') (t : Bool) :
    Fits P N (fun x=>gop t (f x) (g x)) (fun x=>gop t (f' x) (g' x)) :=
  ⟨fun x hx => monoton t _ _ _ _ (a.1 x hx) (b.1 x hx),
   fun x hx => monoton t _ _ _ _ (a.2 x hx) (b.2 x hx)⟩

def Approx (P N : Point n → Prop) (D : Dag) (f : FunB n) :=
  ∃ g : FunB n, Avail D g ∧ Fits P N f g

theorem transport {P N : Point n → Prop} {D : Dag} {f g : FunB n}
    (a : Fits P N f g) (b : Approx P N D g) : Approx P N D f := by
  obtain ⟨v,av,res⟩ := b
  exact ⟨v,av,fitsTrans a res⟩

theorem approximateGate {P N : Point n → Prop} {D : Dag} (hs : Strict n D) (t : Bool)
    {a b : FunB n} (ha : Approx P N D a) (hb : Approx P N D b) :
    ∃ D' : Dag, Strict n D' ∧ D'.length ≤ D.length+1 ∧
      (∀ f : FunB n, Approx P N D f → Approx P N D' f) ∧
      Approx P N D' (fun x=>gop t (a x) (b x)) := by
  obtain ⟨u,hu,fu⟩ := ha
  obtain ⟨v,hv,fv⟩ := hb
  obtain ⟨Q,qs,price,keep,used⟩ := binary hs t hu hv
  refine ⟨Q,qs,price,?_,_,used,fitsGate fu fv t⟩
  rintro f ⟨w,aw,fw⟩
  exact ⟨w,keep _ aw,fw⟩
theorem compress {n m : Nat} (Pos Neg : Point n → Prop) (F : Nat → FunB n) (D : Dag) (hs : Strict m D)
    (initial : ∀ w<m, Approx Pos Neg ([] : Dag) (F w)) (free : Finset Nat)
    (cheap : ∀ j∈free, ∃ v<m+j, Fits Pos Neg (F (m+j)) (F v))
    (step : ∀ j<D.length,∀ x, F (m+j) x = gop (tag D j) (F (opA D j) x) (F (opB D j) x)) :
    ∀ k≤D.length, ∃ D' : Dag, Strict n D' ∧ D'.length + ((Finset.range k) ∩ free).card ≤ k ∧
      ∀ w<m+k, Approx Pos Neg D' (F w) := by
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
    · obtain ⟨v,prior,ok⟩ := cheap k special
      have now := transport ok (past v prior)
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
      obtain ⟨Q,qs,fee,keep,on⟩ := approximateGate ps (tag D k) (past _ a) (past _ b)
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

theorem testInputs {n : Nat} (P N : Point n → Prop) {D : Dag} (hs : Strict n D)
    (free : Finset Nat) (sub : free ⊆ Finset.range D.length)
    (priorWire : ∀ j∈free, ∃ v<n+j, Fits P N (fun x=>val D x (n+j)) (fun x=>val D x v))
    (w : Nat) (hw : w<n+D.length) :
    ∃ Q : Dag, Strict n Q ∧ Q.length+free.card ≤ D.length ∧
      Approx P N Q (fun x=>val D x w) := by
  let F : Nat → FunB n := fun v x=>val D x v
  have initial (v : Nat) (hv : v<n) : Approx P N ([] : Dag) (F v) := by
    have eq : F v=(fun x=> x ⟨v,hv⟩) := funext (fun x=>val_input D x v hv)
    rw [eq]
    exact ⟨_,raw [] _,fitsRefl _ _ _⟩
  obtain ⟨Q,qs,fee,output⟩ := compress P N F D hs initial free priorWire
    (fun j hj x=>val_gate hs x j hj) D.length (by omega)
  rw [Finset.inter_eq_right.mpr sub] at fee
  exact ⟨Q,qs,fee,output w hw⟩

theorem andDrop {P N : Point n → Prop} {a b : FunB n}
    (onN : ∀ x,N x → a x=true → b x=true) :
    Fits P N (fun x=>gop true (a x) (b x)) a := by
  constructor
  · intro x _ h
    exact (Bool.and_eq_true_iff.mp h).1
  · intro x hx ha
    exact Bool.and_eq_true_iff.mpr ⟨ha,onN x hx ha⟩

theorem orDrop {P N : Point n → Prop} {a b : FunB n}
    (onP : ∀ x,P x → b x=true → a x=true) :
    Fits P N (fun x=>gop false (a x) (b x)) a := by
  constructor
  · intro x hx h
    cases ea : a x <;> cases eb : b x <;> simp_all [gop]
  · intro x _ h
    simp [h]
end PEqualNP.Outside.L_meta_9792.Rebate

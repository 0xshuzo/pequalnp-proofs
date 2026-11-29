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
variable {n : Nat} {G : Fin n → Fin n → Prop} {D : Dag}
end PEqualNP.Outside.L_meta_9792.Rebate
namespace PEqualNP.Outside.L_meta_9737_aux.TwoDelete
open PEqualNP.Outside.L_meta_971_aux PEqualNP.Outside.L_meta_9792.Rebate
def reads (D : Dag) (j w : Nat) : Prop := opA D j = w ∨ opB D j = w
theorem twoFree {m n : Nat} {D : Dag} (live : StrictLive m D)
    (chart : (Fin n → Bool) → Fin m → Bool) (p : Fin m) (off : ∀x,chart x p=false)
    (ins : ∀ i : Fin m, Avail ([] : Dag) (fun x=>chart x i))
    (nonzero : ∃x,val D (chart x) (outW m D)=true)
    (j : Nat) (hj : j<D.length) (use : reads D j p.val)
    (split : tag D j = true ∨ ∃ k < D.length,k≠j ∧ reads D k p.val) :
    ∃ Q : Dag, Strict n Q ∧ Q.length+2≤D.length ∧
      Avail Q (fun x=>val D (chart x) (outW m D)) := by
  classical
  have pos := List.length_pos_iff.mpr live.2.2
  let F : Nat → FunB n := fun w x=>val D (chart x) w
  have e (x) : F p.val x=false := (val_input D (chart x) _ p.isLt).trans (off x)
  have st (k : Nat) (hk : k < D.length) (x) :
      F (m+k) x = gop (tag D k) (F (opA D k) x) (F (opB D k) x) := val_gate live.1 _ k hk
  have cut {k w : Nat} (hk : k<D.length) (s : reads D k w) (zero : ∀x,F w x=false) :
      Cheap F (m+k) := by
    obtain ⟨a,b,-⟩ := live.1 k hk
    rcases s with left|right
    · cases t : tag D k with
      | false => exact Or.inr ⟨_,b,fun x => by rw [st k hk,t,left,zero]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st k hk,t,left,zero]; simp⟩
    · cases t : tag D k with
      | false => exact Or.inr ⟨_,a,fun x => by rw [st k hk,t,right,zero]; simp⟩
      | true => exact Or.inl ⟨false,fun x => by rw [st k hk,t,right,zero]; simp⟩
  have cj := cut hj use e
  have second : ∃ k < D.length,k≠j ∧ Cheap F (m+k) := by
    rcases split with t|⟨k,hk,ne,r⟩
    · have zero (x) : F (m+j) x=false := by
        rw [st j hj,t]; rcases use with a|b
        · simp [a,e,gop]
        · simp [b,e,gop]
      have inside : m+j < outW m D := by
        have le : m+j ≤ outW m D := by unfold outW; omega
        by_contra! no
        have eq : m+j=outW m D := by omega
        obtain ⟨x,on⟩ := nonzero
        have z := zero x
        change val D (chart x) (m+j)=false at z
        rw [eq,on] at z
        contradiction
      have more := live.2.1 (m+j) (by unfold outW at inside; omega)
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (readers D (m+j)).card from more)
      obtain ⟨lim,r⟩ := Finset.mem_filter.mp hk
      have kl := Finset.mem_range.mp lim
      have ne : k≠j := by
        intro eq; subst k
        obtain ⟨a,b,-⟩ := live.1 j hj
        rcases r with e|e <;> omega
      exact ⟨k,kl,ne,cut kl r zero⟩
    · exact ⟨k,hk,ne,cut hk r e⟩
  obtain ⟨k,hk,ne,ck⟩ := second
  have rs (w : Nat) (hw : w<m) : Avail ([] : Dag) (F w) := by
    rw [show F w = (fun x => chart x ⟨w,hw⟩) from funext (fun x => val_input D _ w hw)]
    exact ins _
  obtain ⟨Q,sq,price,all⟩ := compile F D live.1 rs {j,k} (by
    intro l mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h|h
    · simpa only [h] using cj
    · simpa only [h] using ck) st D.length le_rfl
  have incl : ({j,k} : Finset Nat) ⊆ Finset.range D.length := by
    intro z h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact Finset.mem_range.mpr hj
    · exact Finset.mem_range.mpr hk
  rw [Finset.inter_eq_right.mpr incl,Finset.card_pair (Ne.symm ne)] at price
  exact ⟨Q,sq,price,all _ (by unfold outW; omega)⟩
end PEqualNP.Outside.L_meta_9737_aux.TwoDelete

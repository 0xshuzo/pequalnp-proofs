import Mathlib
namespace MatchingRectangleFloor.PerfectColor
variable {V : Type} [Fintype V]

def walk (f : V → V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => f (walk f v n)
theorem commutes (f : V → V) (v : V) (n : ℕ) : walk f (f v) n=f (walk f v n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,ih]
theorem join (f : V → V) (v : V) (l n : ℕ) : walk f (walk f v l) n=walk f v (l+n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih
theorem inj_walk {f : V → V} (inj : Function.Injective f) (n : ℕ) : Function.Injective (fun v => walk f v n) := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ n ih => exact inj.comp ih

def orbit (f : V → V) : Setoid V where
  r x y := ∃ l r,walk f x l=walk f y r
  iseqv := {
    refl := fun x => ⟨0,0,rfl⟩
    symm := fun ⟨l,r,e⟩ => ⟨r,l,e.symm⟩
    trans := by
      rintro x y z ⟨l,r,e⟩ ⟨i,j,d⟩
      refine ⟨l+i,j+r,?_⟩
      rw [←join,e,join,Nat.add_comm r i,←join,d,join]
  }
theorem apart {a b : V → V} (aa : ∀ x,a (a x)=x) (bb : ∀ x,b (b x)=x)
    (na : ∀ x,a x≠x) (nb : ∀ x,b x≠x) (v : V) :
    ¬ (orbit (b ∘ a)).r (a v) v := by
  let f := b ∘ a
  have ai : Function.Injective a := fun x y e => by simpa only [aa] using congrArg a e
  have bi : Function.Injective b := fun x y e => by simpa only [bb] using congrArg b e
  have fi : Function.Injective f := bi.comp ai
  have flip (x) : f (a (f x))=a x := by simp [f,aa,bb]
  have never (n : ℕ) (x : V) : a x≠walk f x n := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      intro hit
      rcases n with _|n
      · exact na x hit
      rcases n with _|n
      · exact nb (a x) hit.symm
      apply ih n (by omega) (f x)
      apply fi
      rw [flip,hit,commutes]
      rfl
  rintro ⟨l,r,e⟩
  change walk f (a v) l=walk f v r at e
  by_cases le : l≤r
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le le
    rw [hu,Nat.add_comm l u,←join] at e
    exact never u v (inj_walk fi l e)
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : r≤l)
    rw [hu,Nat.add_comm r u,←join] at e
    apply never u (a v)
    rw [aa];exact (inj_walk fi r e).symm

def Good (a b : V → V) (z : V → Bool) := (∀ x,z (a x)= !(z x)) ∧ (∀ x,z (b x)= !(z x))

theorem colorable {a b : V → V} (aa : ∀ x,a (a x)=x) (bb : ∀ x,b (b x)=x)
    (na : ∀ x,a x≠x) (nb : ∀ x,b x≠x) : ∃ z, Good a b z := by
  classical
  let f := b ∘ a
  let O := Quotient (orbit f)
  let orb : V → O := Quotient.mk _
  letI : Fintype O := Fintype.ofSurjective orb (fun x => Quotient.inductionOn x (fun v => ⟨v,rfl⟩))
  let rank := (Fintype.equivFin O) ∘ orb
  have tick (v) : rank (f v)=rank v := congrArg (Fintype.equivFin O) (Quotient.sound ⟨0,1,rfl⟩)
  have distinct (v) : rank (a v)≠rank v := by
    intro h;exact apart aa bb na nb v (Quotient.exact ((Fintype.equivFin O).injective h))
  let z := fun v => decide (rank v < rank (a v))
  have yes (v) : z (a v)= !(z v) := by
    dsimp only [z];rw [aa]
    by_cases e : rank v < rank (a v)
    · simp [e,not_lt_of_ge e.le]
    · simp [e,lt_of_le_of_ne (le_of_not_gt e) (distinct v)]
  have flip (v) : f (a (f v))=a v := by simp [f,aa,bb]
  have pass (v) : z (f v)=z v := by
    have er := tick (a (f v))
    rw [flip] at er
    dsimp only [z];rw [tick,←er]
  refine ⟨z,yes,?_⟩
  intro v
  have h := pass (a v)
  simpa only [f,Function.comp_apply,aa,yes] using h

def incident (a b : V → V) (v w : V) : Prop := w=a v ∨ w=b v
abbrev Parts (a b : V → V) := Quot (incident a b)
noncomputable instance partFinite (a b : V → V) : Fintype (Parts a b) := by
  classical
  exact Fintype.ofSurjective (Quot.mk (incident a b)) (fun x => Quot.inductionOn x (fun v => ⟨v,rfl⟩))

noncomputable def colorEquiv (a b : V → V) (z : V → Bool) (valid : Good a b z) :
    {f : V → Bool // Good a b f} ≃ (Parts a b → Bool) where
  toFun g := Quot.lift (fun v => xor (g.val v) (z v)) (by
    intro x y e
    rcases e with rfl|rfl
    · rw [g.property.1,valid.1];cases g.val x <;> cases z x <;> rfl
    · rw [g.property.2,valid.2];cases g.val x <;> cases z x <;> rfl)
  invFun g := ⟨fun v => xor (g (Quot.mk _ v)) (z v),by
    constructor
    · intro v
      have eq : (Quot.mk _ v : Parts a b)=Quot.mk _ (a v) := Quot.sound (Or.inl rfl)
      dsimp only
      rw [←eq,valid.1];cases g (Quot.mk _ v) <;> cases z v <;> rfl
    · intro v
      have eq : (Quot.mk _ v : Parts a b)=Quot.mk _ (b v) := Quot.sound (Or.inr rfl)
      dsimp only
      rw [←eq,valid.2];cases g (Quot.mk _ v) <;> cases z v <;> rfl⟩
  left_inv g := by
    apply Subtype.ext;funext v
    change xor (xor (g.val v) (z v)) (z v)=g.val v
    cases g.val v <;> cases z v <;> rfl
  right_inv g := by
    funext x
    induction x using Quot.ind with
    | _ v =>
      change xor (xor (g (Quot.mk _ v)) (z v)) (z v)=g (Quot.mk _ v)
      cases g (Quot.mk _ v) <;> cases z v <;> rfl

theorem exact_count {a b : V → V} (aa : ∀ x,a (a x)=x) (bb : ∀ x,b (b x)=x)
    (na : ∀ x,a x≠x) (nb : ∀ x,b x≠x) :
    Nat.card {z : V → Bool // Good a b z}=2^Fintype.card (Parts a b) := by
  classical
  obtain ⟨z,h⟩ := colorable aa bb na nb
  rw [Nat.card_congr (colorEquiv a b z h),Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
end MatchingRectangleFloor.PerfectColor
namespace MatchingRectangleFloor.Mismatch
open PerfectColor
variable {V : Type} [Fintype V]
def Side (a : V→V) (x : V→Bool) := ∀ v,x (a v)= !(x v)
abbrev Fiber (a b : V→V) (m : V→Bool) := {x : V→Bool // Side a x ∧ Side b (fun v => xor (x v) (m v))}
private theorem flipdiff : ∀ x y u v k l : Bool,
    xor x k= !(xor y l) → xor u k= !(xor v l) → xor x u=xor y v := by decide
private theorem putdiff : ∀ x u k l d : Bool,
    xor x k= !(xor u l) → xor (xor d x) k = !(xor (xor d u) l) := by decide

noncomputable def torsor (a b : V→V) (m : V→Bool) (start : Fiber a b m) :
    Fiber a b m ≃ (Parts a b → Bool) where
  toFun y := Quot.lift (fun v => xor (y.val v) (start.val v)) (by
    intro v w e
    rcases e with rfl|rfl
    · rw [y.property.1,start.property.1];cases y.val v <;> cases start.val v <;> rfl
    · exact (flipdiff _ _ _ _ _ _ (y.property.2 v) (start.property.2 v)).symm)
  invFun g := ⟨fun v => xor (g (Quot.mk _ v)) (start.val v),by
    constructor
    · intro v
      have eq : (Quot.mk _ v : Parts a b)=Quot.mk _ (a v) := Quot.sound (Or.inl rfl)
      dsimp only
      rw [←eq,start.property.1]
      cases g (Quot.mk _ v) <;> cases start.val v <;> rfl
    · intro v
      have eq : (Quot.mk _ v : Parts a b)=Quot.mk _ (b v) := Quot.sound (Or.inr rfl)
      dsimp only
      rw [←eq]
      exact putdiff _ _ _ _ _ (start.property.2 v)⟩
  left_inv y := by
    apply Subtype.ext;funext v
    change xor (xor (y.val v) (start.val v)) (start.val v)=y.val v
    cases y.val v <;> cases start.val v <;> rfl
  right_inv g := by
    funext z
    induction z using Quot.ind with | _ v =>
      change xor (xor (g (Quot.mk _ v)) (start.val v)) (start.val v)=g (Quot.mk _ v)
      cases g (Quot.mk _ v) <;> cases start.val v <;> rfl

abbrev Masks (a b : V→V) := {m : V→Bool // Nonempty (Fiber a b m)}
abbrev Sides (a b : V→V) := {x : V→Bool // Side a x} × {y : V→Bool // Side b y}

def encode {a b : V→V} (c : Sides a b) : V→Bool := fun v => xor (c.1.val v) (c.2.val v)
def original {a b : V→V} (c : Sides a b) : Fiber a b (encode c) :=
  ⟨c.1.val,c.1.property,by
    have eq : (fun v => xor (c.1.val v) (encode c v))=c.2.val := by
      funext v;unfold encode;cases c.1.val v <;> cases c.2.val v <;> rfl
    rw [eq];exact c.2.property⟩

private theorem fiber_eq {a b : V→V} {m n : V→Bool} (e : m=n)
    (x : Fiber a b m) (y : Fiber a b n) (v : x.val=y.val) : HEq x y := by
  subst n;exact heq_of_eq (Subtype.ext v)

def indexed (a b : V→V) : Sides a b ≃ (Σ m : Masks a b,Fiber a b m.val) where
  toFun c := ⟨⟨encode c,⟨original c⟩⟩,original c⟩
  invFun z := (⟨z.2.val,z.2.property.1⟩,⟨fun v => xor (z.2.val v) (z.1.val v),z.2.property.2⟩)
  left_inv c := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext;funext v
      change xor (c.1.val v) (xor (c.1.val v) (c.2.val v))=c.2.val v
      cases c.1.val v <;> cases c.2.val v <;> rfl
  right_inv z := by
    rcases z with ⟨⟨m,hm⟩,⟨x,hx⟩⟩
    apply Sigma.ext
    · apply Subtype.ext;funext v
      change xor (x v) (xor (x v) (m v))=m v
      cases x v <;> cases m v <;> rfl
    · apply fiber_eq (a:=a) (b:=b)
      · funext v
        change xor (x v) (xor (x v) (m v))=m v
        cases x v <;> cases m v <;> rfl
      · rfl

theorem fiber_card {a b : V→V} {m : V→Bool} (w : Fiber a b m) :
    Nat.card (Fiber a b m)=2^Fintype.card (Parts a b) := by
  classical
  rw [Nat.card_congr (torsor a b m w),Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]

theorem masks_times_fibers (a b : V→V) :
    Nat.card (Masks a b)*2^Fintype.card (Parts a b)=Nat.card (Sides a b) := by
  classical
  letI : Fintype (Masks a b) := Fintype.ofFinite _
  letI (m : Masks a b) : Fintype (Fiber a b m.val) := Fintype.ofFinite _
  rw [Nat.card_congr (indexed a b)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have exactCard (m : Masks a b) : Fintype.card (Fiber a b m.val)=2^Fintype.card (Parts a b) := by
    rw [←Nat.card_eq_fintype_card];exact fiber_card m.property.some
  simp [exactCard,Nat.card_eq_fintype_card,nsmul_eq_mul]
end MatchingRectangleFloor.Mismatch
namespace MatchingRectangleFloor.Mismatch
open Finset PerfectColor
variable {V : Type} [Fintype V] [DecidableEq V]

theorem split_half (S : Finset V) (a : V→V) (inv : ∀v,a (a v)=v)
    (closed : ∀v∈S,a v∈S) (x : V→Bool) (hx : Side a x) :
    2*(S.filter fun v => x v=true).card=S.card := by
  classical
  let P := S.filter (fun v => x v=true)
  let N := S.filter (fun v => ¬x v=true)
  let turn : ↥P ≃ ↥N := {
    toFun := fun v => ⟨a v,by
      obtain ⟨hv,tx⟩ := mem_filter.mp v.property
      exact mem_filter.mpr ⟨closed v hv,by simp [hx v,tx]⟩⟩
    invFun := fun v => ⟨a v,by
      obtain ⟨hv,tx⟩ := mem_filter.mp v.property
      exact mem_filter.mpr ⟨closed v hv,by simp [hx v,tx]⟩⟩
    left_inv := fun v => Subtype.ext (inv v)
    right_inv := fun v => Subtype.ext (inv v) }
  have e : P.card=N.card := by simpa only [Fintype.card_coe] using Fintype.card_congr turn
  have total : P.card+N.card=S.card := card_filter_add_card_filter_not _
  change 2*P.card=_
  omega

def field (S : Finset V) (x y : V→Bool) (p q : Bool) := (S.filter fun v => x v=p ∧ y v=q).card

theorem equal_even (S : Finset V) (x y : V→Bool)
    (eq : (S.filter fun v => x v=true).card=(S.filter fun v => y v=true).card) :
    Even ((S.filter fun v => x v≠y v).card) := by
  classical
  have rows : field S x y true true+field S x y true false=(S.filter fun v => x v=true).card := by
    have z := card_filter_add_card_filter_not (s:=S.filter fun v => x v=true) (fun v => y v=true)
    simpa only [field,filter_filter,Bool.not_eq_true] using z
  have cols : field S x y true true+field S x y false true=(S.filter fun v => y v=true).card := by
    have z := card_filter_add_card_filter_not (s:=S.filter fun v => y v=true) (fun v => x v=true)
    simpa only [field,filter_filter,Bool.not_eq_true,and_comm] using z
  let D := S.filter fun v => x v≠y v
  have l : (D.filter fun v => x v=true).card=field S x y true false := by
    apply congrArg Finset.card
    ext v
    cases hx : x v <;> cases hy : y v <;> simp [field,D,hx,hy]
  have r : (D.filter fun v => ¬x v=true).card=field S x y false true := by
    apply congrArg Finset.card
    ext v
    cases hx : x v <;> cases hy : y v <;> simp [field,D,hx,hy]
  have sum : (D.filter fun v => x v=true).card+(D.filter fun v => ¬x v=true).card=D.card := card_filter_add_card_filter_not _
  rw [l,r] at sum
  refine ⟨field S x y true false,?_⟩
  change D.card=_
  omega

open scoped Classical in
theorem every_component_even (a b : V→V) (aa : ∀v,a (a v)=v) (bb : ∀v,b (b v)=v)
    (m : V→Bool) (w : Fiber a b m) (C : Parts a b) :
    Even ((Finset.univ.filter fun v => (Quot.mk (incident a b) v=C) ∧ m v=true).card) := by
  classical
  let S := Finset.univ.filter (fun v : V => Quot.mk (incident a b) v=C)
  let y := fun v => xor (w.val v) (m v)
  have stableA : ∀v∈S,a v∈S := by
    intro v hv
    have e : (Quot.mk _ v : Parts a b)=Quot.mk _ (a v) := Quot.sound (Or.inl rfl)
    simpa only [S,mem_filter,mem_univ,true_and,←e] using hv
  have stableB : ∀v∈S,b v∈S := by
    intro v hv
    have e : (Quot.mk _ v : Parts a b)=Quot.mk _ (b v) := Quot.sound (Or.inr rfl)
    simpa only [S,mem_filter,mem_univ,true_and,←e] using hv
  have ax := split_half S a aa stableA w.val w.property.1
  have bys := split_half S b bb stableB y w.property.2
  have ev := equal_even S w.val y (by omega)
  have e : (S.filter fun v => w.val v≠y v)=Finset.univ.filter (fun v => (Quot.mk (incident a b) v=C) ∧ m v=true) := by
    ext v
    cases x : w.val v <;> cases z : m v <;> simp [y,S,x,z]
  rwa [e] at ev
end MatchingRectangleFloor.Mismatch
namespace MatchingRectangleFloor.BlockMasks
open Finset
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
abbrev Rest (q : V→C) (r : C→V) := {v : V // v≠r (q v)}
def observed (q : V→C) (m : V→Bool) (c : C) := univ.filter (fun v => q v=c ∧ m v=true)
def Balanced (q : V→C) (m : V→Bool) := ∀c,Even (observed q m c).card
def put (q : V→C) (r : C→V) (x : Rest q r→Bool) (y : C→Bool) (v : V) :=
  if h : v=r (q v) then y (q v) else x ⟨v,h⟩
def keep (q : V→C) (r : C→V) (m : V→Bool) : Rest q r→Bool := fun v => m v

theorem restore (q : V→C) (r : C→V) (m : V→Bool) : put q r (keep q r m) (fun c=>m (r c))=m := by
  funext v
  by_cases e : v=r (q v)
  · simp only [put,dif_pos e];exact congrArg m e.symm
  · simp [put,e,keep]

theorem keep_put (q : V→C) (r : C→V) (x : Rest q r→Bool) (y : C→Bool) : keep q r (put q r x y)=x := by
  funext v
  simp [keep,put,v.property]

theorem rep_put (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c)
    (x : Rest q r→Bool) (y : C→Bool) (c : C) : put q r x y (r c)=y c := by
  have atRep : r c=r (q (r c)) := congrArg r (sec c).symm
  unfold put
  split
  · rw [sec]
  · contradiction

def fullEquiv (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c) :
    ((Rest q r→Bool) × (C→Bool)) ≃ (V→Bool) where
  toFun z := put q r z.1 z.2
  invFun m := (keep q r m,fun c=>m (r c))
  left_inv z := Prod.ext (keep_put _ _ _ _) (funext (rep_put q r sec _ _))
  right_inv m := restore q r m

theorem block_count (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c)
    (x : Rest q r→Bool) (y : C→Bool) (c : C) :
    (observed q (put q r x y) c).card =
    (observed q (put q r x (fun _=>false)) c).card+(if y c then 1 else 0) := by
  let base := observed q (put q r x (fun _=>false)) c
  have missing : r c∉base := by simp [base,observed,rep_put q r sec]
  have e : observed q (put q r x y) c=if y c then insert (r c) base else base := by
    ext v
    by_cases cl : q v=c
    · by_cases rep : v=r c
      · subst v;cases b : y c <;> simp [base,observed,sec,rep_put q r sec,b]
      · have far : v≠r (q v) := by simpa only [cl] using rep
        cases b : y c <;> simp [base,observed,cl,put,far,rep,b]
    · have far : v≠r c := fun e => cl ((congrArg q e).trans (sec c))
      cases b : y c <;> simp [base,observed,cl,far,b]
  rw [e]
  cases b : y c <;> simp [b,missing,base]

def correct (q : V→C) (r : C→V) (x : Rest q r→Bool) (c : C) :=
  decide ((observed q (put q r x (fun _=>false)) c).card % 2 = 1)

theorem balanced_iff (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c)
    (x : Rest q r→Bool) (y : C→Bool) : Balanced q (put q r x y) ↔ y=correct q r x := by
  constructor
  · intro h
    funext c
    have e := h c
    rw [block_count q r sec,Nat.even_iff] at e
    unfold correct
    cases b : y c <;> simp [b] at e ⊢ <;> omega
  · rintro rfl c
    rw [block_count q r sec,Nat.even_iff]
    unfold correct
    split_ifs <;> simp_all <;> omega

def evenEquiv (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c) :
    (Rest q r→Bool) ≃ {m : V→Bool // Balanced q m} where
  toFun x := ⟨put q r x (correct q r x),(balanced_iff q r sec _ _).mpr rfl⟩
  invFun m := keep q r m.val
  left_inv x := keep_put _ _ _ _
  right_inv m := by
    apply Subtype.ext
    have b : Balanced q (put q r (keep q r m.val) (fun c=>m.val (r c))) := by
      rw [restore];exact m.property
    have y := (balanced_iff q r sec _ _).mp b
    change put q r (keep q r m.val) (correct q r (keep q r m.val))=m.val
    rw [←y,restore]

theorem exact_card (q : V→C) (r : C→V) (sec : ∀c,q (r c)=c) :
    Nat.card {m : V→Bool // Balanced q m}*2^(Fintype.card C)=2^(Fintype.card V) := by
  classical
  have c := Nat.card_congr (fullEquiv q r sec)
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=C→Bool),Nat.card_eq_fintype_card (α:=V→Bool)] at c
  rw [←Nat.card_congr (evenEquiv q r sec)]
  simpa only [Fintype.card_fun,Fintype.card_bool] using c
end MatchingRectangleFloor.BlockMasks
namespace MatchingRectangleFloor.Mismatch
open PerfectColor BlockMasks Finset
variable {V I : Type} [Fintype I] [Fintype V] [DecidableEq V]
def flipOf (e : I×Bool ≃ V) (v : V) : V := e ((e.symm v).1,!(e.symm v).2)
theorem flipOf_twice (e : I×Bool ≃ V) (v : V) : flipOf e (flipOf e v)=v := by simp [flipOf]

def sideBits (e : I×Bool ≃ V) : {x : V→Bool // Side (flipOf e) x} ≃ (I→Bool) where
  toFun x i := x.val (e (i,false))
  invFun f := ⟨fun v => xor (e.symm v).2 (f (e.symm v).1),by
    intro v
    simp only [flipOf,Equiv.symm_apply_apply]
    cases (e.symm v).2 <;> cases f (e.symm v).1 <;> rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective v
    change xor (e.symm (e (i,b))).2 (x.val (e ((e.symm (e (i,b))).1,false)))=x.val (e (i,b))
    rw [Equiv.symm_apply_apply]
    cases b
    · simp
    · have h := x.property (e (i,false))
      simpa [flipOf] using h.symm
  right_inv f := by funext i;simp

theorem physical_side_count (q r : I×Bool ≃ V) :
    Nat.card (Sides (flipOf q) (flipOf r))=2^Fintype.card V := by
  classical
  have z := Nat.card_congr ((sideBits q).prodCongr (sideBits r))
  change Nat.card (Sides (flipOf q) (flipOf r))=Nat.card ((I→Bool)×(I→Bool)) at z
  rw [z,←Fintype.card_congr q,Fintype.card_prod,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Nat.mul_two,pow_add]

open scoped Classical in
theorem exact_masks (a b : V→V) (aa : ∀v,a (a v)=v) (bb : ∀v,b (b v)=v)
    (card : Nat.card (Sides a b)=2^Fintype.card V) (m : V→Bool) :
    Nonempty (Fiber a b m) ↔ ∀C : Parts a b,Even (univ.filter fun v => Quot.mk (incident a b) v=C ∧ m v=true).card := by
  classical
  let q : V→Parts a b := Quot.mk _
  let Z := {z : V→Bool // Balanced q z}
  have sur : Function.Surjective q := fun C => Quot.inductionOn C (fun v => ⟨v,rfl⟩)
  let r := fun C => (sur C).choose
  have sec : ∀C,q (r C)=C := fun C => (sur C).choose_spec
  letI : Fintype (Masks a b) := Fintype.ofFinite _
  letI : Fintype Z := Fintype.ofFinite _
  have right := BlockMasks.exact_card q r sec
  have left := (masks_times_fibers a b).trans card
  have cards : Fintype.card (Masks a b)=Fintype.card Z := by
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right (show 0<2^Fintype.card (Parts a b) by positivity) (left.trans right.symm)
  let inc : Masks a b→Z := fun z => ⟨z.val,every_component_even a b aa bb z.val z.property.some⟩
  have inj : Function.Injective inc := fun i j e => Subtype.ext (congrArg (fun z : Z => z.val) e)
  have bi : Function.Bijective inc := by
    rw [Fintype.bijective_iff_injective_and_card];exact ⟨inj,cards⟩
  constructor
  · intro h;exact every_component_even a b aa bb m h.some
  · intro h
    obtain ⟨z,hz⟩ := bi.2 ⟨m,h⟩
    have e : z.val=m := congrArg Subtype.val hz
    rw [←e];exact z.property

end MatchingRectangleFloor.Mismatch

namespace MatchingRectangleFloor.Mismatch
open PerfectColor Finset
open scoped Classical
variable {V I : Type} [Fintype I] [Fintype V] [DecidableEq V]
theorem physical_mask_iff (q r : I×Bool ≃ V) (m : V→Bool) :
    Nonempty (Fiber (flipOf q) (flipOf r) m) ↔
      ∀ C : Parts (flipOf q) (flipOf r),Even (univ.filter fun v =>
        Quot.mk (incident (flipOf q) (flipOf r)) v=C ∧ m v=true).card :=
  exact_masks _ _ (flipOf_twice q) (flipOf_twice r) (physical_side_count q r) m
end MatchingRectangleFloor.Mismatch
namespace MatchingRectangleFloor.Mismatch
open Finset PerfectColor BlockMasks
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

theorem sum_fibers (a b : V→V) (F : (V→Bool)→ℚ) :
    (∑ z : Sides a b,F (encode z)) =
    (2:ℚ)^Fintype.card (Parts a b) * ∑ m : Masks a b,F m.val := by
  classical
  letI (m : Masks a b) : Fintype (Fiber a b m.val) := Fintype.ofFinite _
  have grow : (∑ z : Sides a b,F (encode z))=∑ s : Σm : Masks a b,Fiber a b m.val,F s.1.val :=
    Fintype.sum_equiv (indexed a b) _ _ (fun _ => rfl)
  rw [grow,Fintype.sum_sigma' (fun (m : Masks a b) (_ : Fiber a b m.val) => F m.val),mul_sum]
  apply sum_congr rfl
  intro m _
  have cap := fiber_card m.property.some
  rw [Nat.card_eq_fintype_card] at cap
  simp [cap,nsmul_eq_mul]

theorem physical_filter (q r : I×Bool ≃ V) (F : (V→Bool)→ℚ) :
    (∑ z : Sides (flipOf q) (flipOf r),F (encode z)) =
      (2:ℚ)^Fintype.card (Parts (flipOf q) (flipOf r)) *
      ∑ m : V→Bool,if Balanced (Quot.mk (incident (flipOf q) (flipOf r))) m then F m else 0 := by
  classical
  rw [sum_fibers]
  congr 1
  let T := univ.filter (fun m : V→Bool => Nonempty (Fiber (flipOf q) (flipOf r) m))
  have z : (∑ m : Masks (flipOf q) (flipOf r),F m.val)=∑ m∈T,F m := by
    let e : Masks (flipOf q) (flipOf r) ≃ ↥T := {
      toFun := fun m => ⟨m.val,mem_filter.mpr ⟨mem_univ _,m.property⟩⟩
      invFun := fun m => ⟨m.val,(mem_filter.mp m.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [←sum_attach T]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [z]
  simp only [T,sum_filter]
  apply sum_congr rfl
  intro m _
  change (if Nonempty (Fiber (flipOf q) (flipOf r) m) then _ else _)=(if ∀C,Even _ then _ else _)
  rw [physical_mask_iff]

variable {C : Type} [Fintype C] [DecidableEq C]
theorem expand {R : Type} [CommSemiring R] (S : Finset C) (f : C→R) :
    (∑ D∈S.powerset,∏ c∈D,f c)=∏ c∈S,(1+f c) := by
  classical
  symm
  first
  | simpa [add_comm] using (Finset.prod_add f (fun _ => (1:R)) S)
  | simpa [add_comm] using (Finset.prod_add (s:=S) f (fun _ => (1:R)))
  | simpa [add_comm] using (Finset.prod_add (s:=S) (f:=f) (g:=fun _ => (1:R)))

def character (q : V→C) (D : Finset C) (m : V→Bool) : ℚ :=
  ∏ c∈D,(-1:ℚ)^(observed q m c).card

theorem complete_character (q : V→C) (m : V→Bool) :
    (∑ D : Finset C,character q D m)=if Balanced q m then (2:ℚ)^(Fintype.card C) else 0 := by
  classical
  have expand' := expand (univ : Finset C) (fun c => (-1:ℚ)^(observed q m c).card)
  simp only [powerset_univ] at expand'
  unfold character
  rw [expand']
  by_cases h : Balanced q m
  · rw [if_pos h]
    have one (c : C) : (-1:ℚ)^(observed q m c).card=1 := by
      obtain ⟨z,hz⟩ := h c
      rw [hz,←Nat.two_mul,pow_mul];norm_num
    simp [one]
  · rw [if_neg h]
    obtain ⟨c,hc⟩ := Classical.not_forall.mp h
    apply prod_eq_zero (mem_univ c)
    have rem : (observed q m c).card = 2*((observed q m c).card/2)+1 := by
      rw [Nat.even_iff] at hc;omega
    nth_rw 1 [rem]
    rw [pow_succ,pow_mul];norm_num

/-- Unrestricted signed-mask transform of the physical sum over the two independent
transversal choices. D ranges over unions of entire matching components. -/
theorem walsh_physical (q r : I×Bool ≃ V) (F : (V→Bool)→ℚ) :
    (∑ z : Sides (flipOf q) (flipOf r),F (encode z)) =
    ∑ D : Finset (Parts (flipOf q) (flipOf r)),∑ m : V→Bool,
      character (Quot.mk (incident (flipOf q) (flipOf r))) D m * F m := by
  classical
  let tag := Quot.mk (incident (flipOf q) (flipOf r))
  rw [physical_filter,mul_sum,sum_comm]
  apply sum_congr rfl
  intro m _
  rw [←sum_mul,complete_character]
  split_ifs <;> simp
end MatchingRectangleFloor.Mismatch

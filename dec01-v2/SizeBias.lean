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

namespace MatchingRectangleFloor.SheetPairs
open Finset
variable {I : Type} [Fintype I]
abbrev Board (I : Type) := I × Bool

def twist (x : I → Bool) : Equiv.Perm (Board I) where
  toFun w := (w.1,xor w.2 (x w.1))
  invFun w := (w.1,xor w.2 (x w.1))
  left_inv w := by rcases w with ⟨i,b⟩;cases b <;> cases h : x i <;> simp [h]
  right_inv w := by rcases w with ⟨i,b⟩;cases b <;> cases h : x i <;> simp [h]

def mate (w : Board I) : Board I := (w.1, !w.2)
theorem twist_self (x : I→Bool) (w : Board I) : twist x (twist x w)=w := (twist x).left_inv w
theorem mate_twice (w : Board I) : mate (mate w)=w := by simp [mate]
theorem mate_diff (w : Board I) : mate w≠w := by
  rintro e;have z := congrArg Prod.snd e;cases h : w.2 <;> simp [mate,h] at z
theorem twist_mate (x : I→Bool) (w : Board I) : twist x (mate w)=mate (twist x w) := by
  rcases w with ⟨i,b⟩;cases b <;> cases h : x i <;> simp [mate,twist,h]

def sheets (p : Equiv.Perm (Board I)) := ∀ w,(p w).2=w.2
def norm (p : Equiv.Perm (Board I)) (x y : I→Bool) := (twist x).trans (p.trans (twist y))
def twin (a b : Equiv.Perm I) : Equiv.Perm (Board I) where
  toFun w := (if w.2 then b w.1 else a w.1,w.2)
  invFun w := (if w.2 then b.symm w.1 else a.symm w.1,w.2)
  left_inv w := by rcases w with ⟨i,b⟩;cases b <;> simp
  right_inv w := by rcases w with ⟨i,b⟩;cases b <;> simp

theorem keep_inv (p : Equiv.Perm (Board I)) (keep : sheets p) : sheets p.symm := by
  intro w
  have z := keep (p.symm w)
  simpa only [Equiv.apply_symm_apply] using z.symm

def onSheet (p : Equiv.Perm (Board I)) (keep : sheets p) (b : Bool) : Equiv.Perm I where
  toFun i := (p (i,b)).1
  invFun i := (p.symm (i,b)).1
  left_inv i := by
    have er : ((p (i,b)).1,b)=p (i,b) := Prod.ext rfl (keep (i,b)).symm
    dsimp only
    rw [er,Equiv.symm_apply_apply]
  right_inv i := by
    have er : ((p.symm (i,b)).1,b)=p.symm (i,b) := Prod.ext rfl (keep_inv p keep (i,b)).symm
    dsimp only
    rw [er,Equiv.apply_symm_apply]

theorem twin_rec (p : Equiv.Perm (Board I)) (h : sheets p) :
    twin (onSheet p h false) (onSheet p h true)=p := by
  apply Equiv.ext
  intro w
  rcases w with ⟨i,b⟩
  cases b <;> apply Prod.ext
  all_goals first | rfl | exact (h _).symm

theorem toggle_rec (p : Equiv.Perm (Board I)) (x y : I→Bool) : norm (norm p x y) x y=p := by
  apply Equiv.ext
  intro w
  change twist y (twist y (p (twist x (twist x w))))=p w
  rw [twist_self,twist_self]

abbrev Triple (I : Type) := Equiv.Perm (Board I) × (I→Bool) × (I→Bool)
def OK (z : Triple I) := sheets (norm z.1 z.2.1 z.2.2)
abbrev Params (I : Type) := (I→Bool) × (I→Bool) × Equiv.Perm I × Equiv.Perm I
def physical (p : Params I) : Triple I := (norm (twin p.2.2.1 p.2.2.2) p.1 p.2.1,p.1,p.2.1)
theorem ok_physical (p : Params I) : OK (physical p) := by
  change sheets (norm (norm (twin p.2.2.1 p.2.2.2) p.1 p.2.1) p.1 p.2.1)
  rw [toggle_rec]
  intro w;rfl

def markedEquiv : Params I ≃ {z : Triple I // OK z} where
  toFun p := ⟨physical p,ok_physical p⟩
  invFun z := (z.val.2.1,z.val.2.2,onSheet _ z.property false,onSheet _ z.property true)
  left_inv p := by
    rcases p with ⟨x,y,a,b⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext i
      change ((norm (norm (twin a b) x y) x y) (i,false)).1=a i
      rw [toggle_rec];rfl
    · ext i
      change ((norm (norm (twin a b) x y) x y) (i,true)).1=b i
      rw [toggle_rec];rfl
  right_inv z := by
    rcases z with ⟨⟨p,x,y⟩,h⟩
    apply Subtype.ext
    change (norm (twin (onSheet (norm p x y) h false) (onSheet (norm p x y) h true)) x y,x,y)=(p,x,y)
    rw [twin_rec,toggle_rec]
end MatchingRectangleFloor.SheetPairs

namespace MatchingRectangleFloor.SheetPairs
open PerfectColor
variable {I : Type} [Fintype I]
def second (p : Equiv.Perm (Board I)) (v : Board I) := p.symm (mate (p v))
theorem second_twice (p : Equiv.Perm (Board I)) (v : Board I) : second p (second p v)=v := by simp [second,mate_twice]
theorem second_diff (p : Equiv.Perm (Board I)) (v : Board I) : second p v≠v := by
  intro h
  have z := congrArg p h
  exact mate_diff _ (by simpa only [second,Equiv.apply_symm_apply] using z)

def flag (x : I→Bool) (v : Board I) := (twist x v).2
theorem flag_mate (x : I→Bool) (v : Board I) : flag x (mate v)= !(flag x v) := by
  change (twist x (mate v)).2=_
  rw [twist_mate];rfl
theorem flag_zero (x : I→Bool) (i : I) : flag x (i,false)=x i := by
  dsimp only [flag,twist];cases x i <;> rfl

theorem norm_iff (p : Equiv.Perm (Board I)) (x y : I→Bool) :
    sheets (norm p x y) ↔ ∀ w,flag y (p w)=flag x w := by
  constructor
  · intro h w
    have e := h (twist x w)
    change flag y (p (twist x (twist x w)))=flag x w at e
    rwa [twist_self] at e
  · intro h w
    have e := h (twist x w)
    change _=(twist x (twist x w)).2 at e
    simpa only [twist_self] using e

theorem flag_of_function (z : Board I→Bool) (m : ∀ w,z (mate w)= !(z w)) (v : Board I) :
    flag (fun i=>z (i,false)) v=z v := by
  rcases v with ⟨i,b⟩
  cases b
  · exact flag_zero _ _
  · change flag (fun j=>z (j,false)) (mate (i,false))=z (mate (i,false))
    rw [flag_mate,m,flag_zero]

abbrev Picks (p : Equiv.Perm (Board I)) := {v : (I→Bool) × (I→Bool) // sheets (norm p v.1 v.2)}
def count (p : Equiv.Perm (Board I)) := Fintype.card (Parts mate (second p))

theorem add_pick (p : Equiv.Perm (Board I)) (z : Board I→Bool) (g : Good mate (second p) z) :
    sheets (norm p (fun i=>z (i,false)) (fun i=>z (p.symm (i,false)))) := by
  apply (norm_iff _ _ _).mpr
  intro w
  have g' (w : Board I) : z (p.symm (mate w))= !(z (p.symm w)) := by simpa only [second,Equiv.apply_symm_apply] using g.2 (p.symm w)
  rw [flag_of_function z g.1]
  simpa using flag_of_function (fun v=>z (p.symm v)) g' (p w)

def pickEquiv (p : Equiv.Perm (Board I)) : Picks p ≃ {z : Board I→Bool // Good mate (second p) z} where
  toFun xy := ⟨flag xy.val.1,flag_mate _,by
    intro v
    have h := (norm_iff _ _ _).mp xy.property
    rw [←h (second p v),←h v]
    simp [second,flag_mate]⟩
  invFun f := ⟨(fun i=>f.val (i,false),fun i=>f.val (p.symm (i,false))),add_pick p f.val f.property⟩
  left_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · funext i;exact flag_zero _ _
    · funext i
      have e := (norm_iff _ _ _).mp xy.property (p.symm (i,false))
      simpa only [Equiv.apply_symm_apply,flag_zero] using e.symm
  right_inv g := by apply Subtype.ext;funext v;exact flag_of_function g.val g.property.1 v

theorem pick_count (p : Equiv.Perm (Board I)) : Nat.card (Picks p)=2^(count p) :=
  (Nat.card_congr (pickEquiv p)).trans (exact_count mate_twice (second_twice p) mate_diff (second_diff p))
end MatchingRectangleFloor.SheetPairs

namespace MatchingRectangleFloor.SheetPairs
open PerfectColor
variable {I : Type} [Fintype I]

def partCongr {A B : Type} (e : A ≃ B) (a b : A→A) (a' b' : B→B)
    (ea : ∀v,e (a v)=a' (e v)) (eb : ∀v,e (b v)=b' (e v)) : Parts a b ≃ Parts a' b' where
  toFun := Quot.lift (fun v => Quot.mk _ (e v)) (by
    intro x y h
    apply Quot.sound
    rcases h with rfl|rfl
    · exact Or.inl (ea x)
    · exact Or.inr (eb x))
  invFun := Quot.lift (fun v => Quot.mk _ (e.symm v)) (by
    intro x y h
    apply Quot.sound
    rcases h with rfl|rfl
    · left;apply e.injective;simpa only [Equiv.apply_symm_apply] using (ea (e.symm x)).symm
    · right;apply e.injective;simpa only [Equiv.apply_symm_apply] using (eb (e.symm x)).symm)
  left_inv := by intro x;induction x using Quot.ind with | _ x => change Quot.mk _ (e.symm (e x))=_;rw [Equiv.symm_apply_apply]
  right_inv := by intro x;induction x using Quot.ind with | _ x => change Quot.mk _ (e (e.symm x))=_;rw [Equiv.apply_symm_apply]

theorem norm_count (p : Equiv.Perm (Board I)) (x y : I→Bool) : count (norm p x y)=count p := by
  have e := partCongr (twist x) mate (second p) mate (second (norm p x y)) (twist_mate x) (fun v => by
    change twist x (p.symm (mate (p v))) =
      twist x (p.symm (twist y (mate (twist y (p (twist x (twist x v)))))))
    rw [twist_self,←twist_mate,twist_self])
  exact (Fintype.card_congr e).symm

abbrev Orbit (s : Equiv.Perm I) := Quot (fun i j => j=s i)
noncomputable instance orbitFin (s : Equiv.Perm I) : Fintype (Orbit s) := by
  classical
  exact Fintype.ofSurjective (Quot.mk (fun i j => j=s i)) (fun q => Quot.inductionOn q (fun i => ⟨i,rfl⟩))

def cycles (s : Equiv.Perm I) := Fintype.card (Orbit s)

def twinOrbits (a b : Equiv.Perm I) : Parts mate (second (twin a b)) ≃ Orbit (a.trans b.symm) where
  toFun := Quot.lift (fun w : Board I => Quot.mk _ w.1) (by
    intro v w e
    rcases e with rfl|rfl
    · rfl
    · rcases v with ⟨i,c⟩
      cases c
      · apply Quot.sound
        rfl
      · symm;apply Quot.sound
        change i=b.symm (a (a.symm (b i)))
        simp)
  invFun := Quot.lift (fun i : I => (Quot.mk _ (i,false) : Parts mate (second (twin a b)))) (by
    intro i j e
    subst j
    have a1 : (Quot.mk _ (i,false) : Parts mate (second (twin a b)))=Quot.mk _ (b.symm (a i),true) :=
      Quot.sound (Or.inr rfl)
    have a2 : (Quot.mk _ (b.symm (a i),true) : Parts mate (second (twin a b)))=Quot.mk _ (b.symm (a i),false) :=
      Quot.sound (Or.inl rfl)
    exact a1.trans a2)
  left_inv z := by
    induction z using Quot.ind with
    | _ v =>
      rcases v with ⟨i,c⟩
      cases c
      · rfl
      · exact Quot.sound (Or.inl rfl)
  right_inv z := by induction z using Quot.ind with | _ v => rfl

theorem twin_count (a b : Equiv.Perm I) : count (twin a b)=cycles (a.trans b.symm) :=
  Fintype.card_congr (twinOrbits a b)
end MatchingRectangleFloor.SheetPairs

namespace MatchingRectangleFloor.SheetPairs
open Finset PerfectColor
variable {I : Type} [Fintype I]

def bundle : (Σ p : Equiv.Perm (Board I),Picks p) ≃ {z : Triple I // OK z} where
  toFun z := ⟨(z.1,z.2.val.1,z.2.val.2),z.2.property⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
  left_inv z := by rcases z with ⟨p,⟨⟨a,b⟩,h⟩⟩;rfl
  right_inv z := by rcases z with ⟨⟨p,a,b⟩,h⟩;rfl

def transInv (a : Equiv.Perm I) : Equiv.Perm (Equiv.Perm I) where
  toFun b := a.trans b.symm
  invFun b := (a.symm.trans b).symm
  left_inv b := by ext i;simp
  right_inv b := by ext i;simp

/-- Size bias by the number of common transversals gives the exact cycle-count law
of a uniform ordinary permutation, for every test function of the component count. -/
theorem size_bias (F : ℕ → ℕ) :
    (∑ p : Equiv.Perm (Board I),2^(count p)*F (count p)) =
    (4:ℕ)^(Fintype.card I)*(Fintype.card I).factorial * ∑ a : Equiv.Perm I,F (cycles a) := by
  classical
  have lhs : (∑ z : {z : Triple I // OK z},F (count z.val.1)) =
      ∑ p : Equiv.Perm (Board I),2^(count p)*F (count p) := calc
    _ = ∑ s : Σ p : Equiv.Perm (Board I),Picks p,F (count s.1) :=
      Fintype.sum_equiv bundle.symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma']
      apply sum_congr rfl
      intro p _
      have cc := pick_count p
      rw [Nat.card_eq_fintype_card] at cc
      simp [cc,nsmul_eq_mul]
  have rhs : (∑ z : {z : Triple I // OK z},F (count z.val.1)) =
      ∑ w : Params I,F (cycles (w.2.2.1.trans w.2.2.2.symm)) := by
    symm
    apply Fintype.sum_equiv markedEquiv
    intro w
    change F (cycles _) = F (count (norm (twin w.2.2.1 w.2.2.2) w.1 w.2.1))
    rw [norm_count,twin_count]
  rw [←lhs,rhs]
  simp only [Fintype.sum_prod_type]
  have inner (a : Equiv.Perm I) : (∑ b : Equiv.Perm I,F (cycles (a.trans b.symm)))=∑ b : Equiv.Perm I,F (cycles b) :=
    Fintype.sum_equiv (transInv a) _ _ (fun _ => rfl)
  simp only [inner,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_perm]
  have base : (2^(Fintype.card I))^2=(4:ℕ)^(Fintype.card I) := by
    rw [←pow_mul,Nat.mul_comm (Fintype.card I) 2,pow_mul];norm_num
  rw [←base];ring
end MatchingRectangleFloor.SheetPairs

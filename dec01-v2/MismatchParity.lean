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

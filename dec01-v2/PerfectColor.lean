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
  | succ n ih => simp only [walk,Nat.add_succ,ih]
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
noncomputable instance partFinite (a b : V → V) : Fintype (Parts a b) :=
  Fintype.ofSurjective (Quot.mk (incident a b)) (fun x => Quot.inductionOn x (fun v => ⟨v,rfl⟩))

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
      rw [←eq,valid.1];cases g (Quot.mk _ v) <;> cases z v <;> rfl
    · intro v
      have eq : (Quot.mk _ v : Parts a b)=Quot.mk _ (b v) := Quot.sound (Or.inr rfl)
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
  obtain ⟨z,h⟩ := colorable aa bb na nb
  rw [Nat.card_congr (colorEquiv a b z h),Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
end MatchingRectangleFloor.PerfectColor

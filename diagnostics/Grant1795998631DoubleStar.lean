import PEqualNP.Defs
namespace Grant9792.ThreeDyads
abbrev I := Fin 3
def good {V : Type} (feature : I → V → Bool) (x y : V) :=
  ∀ k, feature k x=true ∨ feature k y=true
def owns {V : Type} (feature : I → V → Bool) (k : I) (x : V) :=
  ∀ t, t≠k → feature t x=true
theorem majority : ∀ a b : I → Bool, (∀ k, a k=true ∨ b k=true) →
    ∃ k : I, (∀ t, t≠k → a t=true) ∨ (∀ t, t≠k → b t=true) := by decide +kernel


theorem endpoint {V : Type} (G : SimpleGraph V) (f : I→V→Bool)
    (sound : ∀x y,good f x y → G.Adj x y) (x y : V) (h : good f x y) :
    ∃ k : I, ∃ a b : V, ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) ∧ owns f k a ∧ f k b=true := by
  have kill {t : V} {k : I} (o : owns f k t) (bit : f k t=true) : False := by
    apply (fun e : G.Adj t t => (G.ne_of_adj e) rfl)
    apply sound
    intro i
    by_cases eq : i=k
    · exact Or.inl (by simpa only [eq] using bit)
    · exact Or.inl (o i eq)
  obtain ⟨k,o|o⟩ := majority (fun i=>f i x) (fun i=>f i y) h
  · refine ⟨k,x,y,Or.inl ⟨rfl,rfl⟩,o,(h k).resolve_left (kill o)⟩
  · exact ⟨k,y,x,Or.inr ⟨rfl,rfl⟩,o,(h k).resolve_right (kill o)⟩

theorem doubleStar {V : Type} (G : SimpleGraph V) (f : I→V→Bool)
    (sound : ∀ x y, good f x y → G.Adj x y)
    (tri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False)
    (square : ∀ a b u v, a≠b → u≠v → G.Adj a u → G.Adj a v → G.Adj b u → G.Adj b v → False)
    (x y z w : V) (sep : x≠z ∧ x≠w ∧ y≠z ∧ y≠w) (g : good f x y) (h : good f z w) :
    ∃ a b : V, good f a b ∧ (a=x ∨ a=y) ∧ (b=z ∨ b=w) ∧
      ∀ p q, good f p q → p=a ∨ q=a ∨ p=b ∨ q=b := by
  classical
  obtain ⟨i,a,A,s,oa,tagA⟩ := endpoint G f sound x y g
  obtain ⟨j,b,B,t,ob,tagB⟩ := endpoint G f sound z w h
  have sep' : a≠b ∧ A≠B ∧ A≠b ∧ B≠a := by
    rcases s with ⟨a1,a2⟩|⟨a1,a2⟩ <;> rcases t with ⟨b1,b2⟩|⟨b1,b2⟩ <;>
      rw [a1,a2,b1,b2] <;> grind
  have ownBit {k : I} {u v : V} (O : owns f k u) (T : f k v=true) : good f u v := by
    intro i
    by_cases eq : i=k
    · exact Or.inr (by simpa only [eq] using T)
    · exact Or.inl (O i eq)
  have different {k l : I} {u v : V} (O : owns f k u) (P : owns f l v) (ne : k≠l) : good f u v := by
    intro i
    by_cases eq : i=k
    · exact Or.inr (P i (fun h=>ne (eq.symm.trans h)))
    · exact Or.inl (O i eq)
  have ij : i≠j := by
    intro eq
    subst j
    exact square a b A B sep'.1 sep'.2.1 (sound _ _ (ownBit oa tagA))
      (sound _ _ (ownBit oa tagB)) (sound _ _ (ownBit ob tagA)) (sound _ _ (ownBit ob tagB))
  have ab := different oa ob ij
  refine ⟨a,b,ab,?_,?_,?_⟩
  · rcases s with ss|ss
    · exact Or.inl ss.1
    · exact Or.inr ss.1
  · rcases t with tt|tt
    · exact Or.inl tt.1
    · exact Or.inr tt.1
  · intro p q hg
    obtain ⟨k,c,d,orient,oc,_⟩:=endpoint G f sound p q hg
    have center : c=a ∨ c=b := by
      by_cases hi : k=i
      · left
        subst k
        by_contra ne
        exact square c a A b ne sep'.2.2.1 (sound _ _ (ownBit oc tagA))
          (sound _ _ (different oc ob ij)) (sound _ _ (ownBit oa tagA)) (sound _ _ ab)
      by_cases hj : k=j
      · right
        subst k
        by_contra ne
        exact square c b B a ne sep'.2.2.2 (sound _ _ (ownBit oc tagB))
          (sound _ _ (different oc oa (Ne.symm ij))) (sound _ _ (ownBit ob tagB)) (sound _ _ ab).symm
      exact False.elim (tri a b c (sound _ _ ab) (sound _ _ (different oa oc (Ne.symm hi)))
        (sound _ _ (different ob oc (Ne.symm hj))))
    rcases orient with ⟨pp,_⟩|⟨qq,_⟩ <;> grind

end Grant9792.ThreeDyads

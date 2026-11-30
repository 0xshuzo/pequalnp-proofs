import PEqualNP.Defs
namespace Grant9792.ThreeDyads
abbrev I := Fin 3
def good {V : Type} (feature : I → V → Bool) (x y : V) :=
  ∀ k, feature k x=true ∨ feature k y=true
def owns {V : Type} (feature : I → V → Bool) (k : I) (x : V) :=
  ∀ t, t≠k → feature t x=true
theorem majority : ∀ a b : I → Bool, (∀ k, a k=true ∨ b k=true) →
    ∃ k : I, (∀ t, t≠k → a t=true) ∨ (∀ t, t≠k → b t=true) := by decide +kernel

theorem avoidThree {V : Type} (G : SimpleGraph V) (feature : I → V → Bool)
    (sound : ∀ x y, good feature x y → G.Adj x y)
    (tri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False)
    (square : ∀ a b u v, a≠b → u≠v → G.Adj a u → G.Adj a v →
      G.Adj b u → G.Adj b v → False)
    (p q : I → V)
    (dis : ∀ i j, i≠j → p i≠p j ∧ p i≠q j ∧ q i≠p j ∧ q i≠q j)
    (hit : ∀ i, good feature (p i) (q i)) : False := by
  classical
  have select (i : I) : ∃ k : I, ∃ a b : V,
      ((a=p i ∧ b=q i) ∨ (a=q i ∧ b=p i)) ∧ owns feature k a ∧ feature k b=true := by
    obtain ⟨k,own|own⟩ := majority (fun t=>feature t (p i)) (fun t=>feature t (q i)) (hit i)
    · refine ⟨k,p i,q i,Or.inl ⟨rfl,rfl⟩,own,?_⟩
      rcases hit i k with hk|hk
      · exfalso
        apply (fun adj : G.Adj (p i) (p i) => (G.ne_of_adj adj) rfl)
        apply sound
        intro t
        by_cases e : t=k
        · exact Or.inl (by simpa only [e] using hk)
        · exact Or.inl (own t e)
      · exact hk
    · refine ⟨k,q i,p i,Or.inr ⟨rfl,rfl⟩,own,?_⟩
      rcases hit i k with hk|hk
      · exact hk
      · exfalso
        apply (fun adj : G.Adj (q i) (q i) => (G.ne_of_adj adj) rfl)
        apply sound
        intro t
        by_cases e : t=k
        · exact Or.inl (by simpa only [e] using hk)
        · exact Or.inl (own t e)
  choose k a b side own tag using select
  have dis' (i j : I) (ne : i≠j) : a i≠a j ∧ b i≠b j := by
    obtain ⟨pp,pq,qp,qq⟩:=dis i j ne
    rcases side i with ⟨ai,bi⟩|⟨ai,bi⟩ <;> rcases side j with ⟨aj,bj⟩|⟨aj,bj⟩ <;> rw [ai,bi,aj,bj] <;> tauto
  have same (i j : I) (e : k i=k j) : G.Adj (a i) (b j) := by
    apply sound
    intro t
    by_cases eq : t=k i
    · exact Or.inr (by simpa only [eq,e] using tag j)
    · exact Or.inl (own i t eq)
  have diff (i j : I) (ne : k i≠k j) : G.Adj (a i) (a j) := by
    apply sound
    intro t
    by_cases eq : t=k i
    · exact Or.inr (own j t (fun h=>ne (eq.symm.trans h)))
    · exact Or.inl (own i t eq)
  have inj : Function.Injective k := by
    intro i j eq
    by_contra ne
    have d:=dis' i j ne
    exact square _ _ _ _ d.1 d.2 (same i i rfl) (same i j eq)
      (same j i eq.symm) (same j j rfl)
  exact tri _ _ _ (diff 0 1 (fun e=>(by decide : (0:I)≠1) (inj e)))
    (diff 0 2 (fun e=>(by decide : (0:I)≠2) (inj e)))
    (diff 1 2 (fun e=>(by decide : (1:I)≠2) (inj e)))
end Grant9792.ThreeDyads

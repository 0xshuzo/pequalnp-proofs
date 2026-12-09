import Mathlib

namespace ComplementPath

def path : SimpleGraph (Fin 4) where
  Adj i j := i.val+1 = j.val ∨ j.val+1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h|h <;> omega⟩

private def middle (i : Fin 4) := i = 1 ∨ i = 2

private instance : DecidableRel path.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val+1=j.val ∨ j.val+1=i.val))
private instance (i : Fin 4) : Decidable (middle i) :=
  inferInstanceAs (Decidable (i=1 ∨ i=2))

variable {V W K K' : Type}

def rel (G : SimpleGraph V) : V ⊕ Fin 4 → V ⊕ Fin 4 → Prop
  | .inl v,.inl w => G.Adj v w
  | .inl _,.inr j | .inr j,.inl _ => middle j
  | .inr i,.inr j => path.Adj i j

def lift (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 4) where
  Adj := rel G
  symm := ⟨by rintro (v|i) (w|j) h
              · exact G.adj_symm h
              · exact h
              · exact h
              · exact path.adj_symm h⟩
  loopless := ⟨by rintro (v|i) h
                  · exact G.loopless.irrefl v h
                  · exact path.loopless.irrefl i h⟩

private def perm : Equiv.Perm (Fin 4) :=
  ⟨![2,0,3,1],![1,3,0,2],by decide,by decide⟩

private theorem path_comp (i j : Fin 4) :
    (perm i ≠ perm j ∧ ¬ path.Adj (perm i) (perm j)) ↔ path.Adj i j :=
  (by decide : ∀ i j : Fin 4,
    (perm i ≠ perm j ∧ ¬ ((perm i).val+1=(perm j).val ∨ (perm j).val+1=(perm i).val)) ↔
       (i.val+1=j.val ∨ j.val+1=i.val)) i j

private theorem midd_comp (i : Fin 4) : ¬middle (perm i) ↔ middle i :=
  (by decide : ∀ i : Fin 4, ¬(perm i=1 ∨ perm i=2) ↔ i=1 ∨ i=2) i

def complementIso (G : SimpleGraph V) : lift Gᶜ ≃g (lift G)ᶜ where
  toEquiv := Equiv.sumCongr (Equiv.refl V) perm
  map_rel_iff' := by
    rintro (v|i) (w|j)
    · change (Sum.inl v ≠ (Sum.inl w : V ⊕ Fin 4) ∧ ¬ G.Adj v w) ↔ v ≠ w ∧ ¬ G.Adj v w
      simp
    · change (Sum.inl v ≠ (Sum.inr (perm j) : V ⊕ Fin 4) ∧ ¬ middle (perm j)) ↔ middle j
      simpa using midd_comp j
    · change (Sum.inr (perm i) ≠ (Sum.inl w : V ⊕ Fin 4) ∧ ¬ middle (perm i)) ↔ middle i
      simpa using midd_comp i
    · change (Sum.inr (perm i) ≠ (Sum.inr (perm j) : V ⊕ Fin 4) ∧ ¬ path.Adj (perm i) (perm j)) ↔ path.Adj i j
      simpa using path_comp i j

def Colour (G : SimpleGraph V) (K : Type) :=
  {c : V → K // ∀ i j, G.Adj i j → c i ≠ c j}

private def palette (G : SimpleGraph V) (e : K ≃ K') : Colour G K ≃ Colour G K' where
  toFun c := ⟨e ∘ c.val,fun i j hij eqn => c.property i j hij (e.injective eqn)⟩
  invFun c := ⟨e.symm ∘ c.val,fun i j hij eqn => c.property i j hij (e.symm.injective eqn)⟩
  left_inv c := by apply Subtype.ext;funext x;simp
  right_inv c := by apply Subtype.ext;funext x;simp

private def free (s : Colour path K) := {x : K // x ≠ s.val 1 ∧ x ≠ s.val 2}

private def pathColour (G : SimpleGraph V) (c : Colour (lift G) K) : Colour path K :=
  ⟨fun i => c.val (.inr i),fun i j h => c.property _ _ h⟩

private def pieces (G : SimpleGraph V) :
    Colour (lift G) K ≃ (Σ s : Colour path K, Colour G (free s)) where
  toFun c := ⟨pathColour G c,⟨fun v => ⟨c.val (.inl v),
    c.property _ _ (show (lift G).Adj (.inl v) (.inr 1) from Or.inl rfl),
    c.property _ _ (show (lift G).Adj (.inl v) (.inr 2) from Or.inr rfl)⟩,
    fun i j h eqn => c.property _ _ (show (lift G).Adj (.inl i) (.inl j) from h) (congrArg Subtype.val eqn)⟩⟩
  invFun p := ⟨Sum.elim (fun v => (p.2.val v).val) p.1.val,by
    rintro (v|i) (w|j) h
    · exact fun eqn => p.2.property _ _ h (Subtype.ext eqn)
    · rcases h with h|h <;> subst j
      · exact (p.2.val v).property.1
      · exact (p.2.val v).property.2
    · rcases h with h|h <;> subst i
      · exact (p.2.val w).property.1.symm
      · exact (p.2.val w).property.2.symm
    · exact p.1.property _ _ h⟩
  left_inv c := by apply Subtype.ext;funext x;cases x <;> rfl
  right_inv p := by rcases p with ⟨⟨s,h⟩,⟨c,hc⟩⟩;rfl

def SameCounts (G : SimpleGraph V) (J : SimpleGraph W) :=
  ∀ q : ℕ, Nat.card (Colour G (Fin q)) = Nat.card (Colour J (Fin q))

private instance finiteColour (G : SimpleGraph V) (K : Type) [Finite V] [Finite K] :
    Finite (Colour G K) := inferInstanceAs (Finite {c : V → K // ∀ i j, G.Adj i j → c i ≠ c j})

private instance finiteFree [Finite K] (s : Colour path K) : Finite (free s) :=
  inferInstanceAs (Finite {x : K // x ≠ s.val 1 ∧ x ≠ s.val 2})

theorem lift_counts [Finite V] [Finite W] (G : SimpleGraph V) (J : SimpleGraph W) (same : SameCounts G J) :
    SameCounts (lift G) (lift J) := by
  classical
  intro q
  letI (s : Colour path (Fin q)) : Fintype (free s) := Fintype.ofFinite _
  have each (s : Colour path (Fin q)) : Nat.card (Colour G (free s)) = Nat.card (Colour J (free s)) := by
    let e := Fintype.equivFin (free s)
    exact (Nat.card_congr (palette G e)).trans
      ((same _).trans (Nat.card_congr (palette J e)).symm)
  rw [Nat.card_congr (pieces (K:=Fin q) G),Nat.card_congr (pieces (K:=Fin q) J)]
  letI : Fintype (Colour path (Fin q)) := Fintype.ofFinite _
  rw [Nat.card_sigma,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun s _ => each s)

def Leaf (G : SimpleGraph V) (i : V) :=
  ∃ j, G.Adj i j ∧ ∀ w, G.Adj i w → w=j

def Old (G : SimpleGraph V) (i : V) :=
  ¬ Leaf G i ∧ ∀ j, G.Adj i j → ¬ Leaf G j

private theorem inl_many (G : SimpleGraph V) (v : V) : ¬ Leaf (lift G) (.inl v) := by
  rintro ⟨j,_,only⟩
  have h := (only (.inr 1) (Or.inl rfl)).trans (only (.inr 2) (Or.inr rfl)).symm
  exact (by decide : (1 : Fin 4) ≠ 2) (Sum.inr.inj h)

private theorem middle_many (G : SimpleGraph V) (i : Fin 4) (h : middle i) : ¬ Leaf (lift G) (.inr i) := by
  rintro ⟨j,_,only⟩
  rcases h with h|h <;> subst i
  · have eqn := (only (.inr 0) (Or.inr rfl)).trans (only (.inr 2) (Or.inl rfl)).symm
    exact (by decide : (0 : Fin 4) ≠ 2) (Sum.inr.inj eqn)
  · have eqn := (only (.inr 1) (Or.inr rfl)).trans (only (.inr 3) (Or.inl rfl)).symm
    exact (by decide : (1 : Fin 4) ≠ 3) (Sum.inr.inj eqn)

private theorem inl_old (G : SimpleGraph V) (v : V) : Old (lift G) (.inl v) := by
  refine ⟨inl_many G v,?_⟩
  rintro (w|j) h
  · exact inl_many G w
  · exact middle_many G j h

private theorem endpoint (G : SimpleGraph V) (i j : Fin 4) (cold : ¬ middle i)
    (adj : path.Adj i j) (uniq : ∀ k, path.Adj i k → k=j) : Leaf (lift G) (.inr i) := by
  refine ⟨.inr j,adj,?_⟩
  rintro (v|k) h
  · exact (cold h).elim
  · exact congrArg Sum.inr (uniq k h)

private theorem no_new_old (G : SimpleGraph V) (i : Fin 4) : ¬ Old (lift G) (.inr i) := by
  have a := endpoint G 0 1 (by decide) (Or.inl rfl) (by decide)
  have d := endpoint G 3 2 (by decide) (Or.inr rfl) (by decide)
  intro h
  fin_cases i
  · exact h.1 a
  · exact h.2 (.inr 0) (Or.inr rfl) a
  · exact h.2 (.inr 3) (Or.inl rfl) d
  · exact h.1 d

private theorem leafMap {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J) {i : V} :
    Leaf G i → Leaf J (e i) := by
  rintro ⟨j,h,only⟩
  refine ⟨e j,e.map_rel_iff.mpr h,?_⟩
  intro w hw
  obtain ⟨v,rfl⟩ := e.surjective w
  exact congrArg e (only v (e.map_rel_iff.mp hw))

private theorem oldMap {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J) {i : V}
    (h : Old G i) : Old J (e i) := by
  constructor
  · intro leaf
    exact h.1 (by simpa using leafMap e.symm leaf)
  · intro j adj leaf
    obtain ⟨v,rfl⟩ := e.surjective j
    exact h.2 v (e.map_rel_iff.mp adj) (by simpa using leafMap e.symm leaf)

private def extractOld (G : SimpleGraph V) (x : V ⊕ Fin 4) (old : Old (lift G) x) : V :=
  match x with
  | .inl v => v
  | .inr i => (no_new_old G i old).elim

private theorem putBack (G : SimpleGraph V) (x : V ⊕ Fin 4) (old : Old (lift G) x) :
    Sum.inl (extractOld G x old) = x := by
  cases x with
  | inl => rfl
  | inr i => exact (no_new_old G i old).elim

/-- Every isomorphism of the lifted graphs restricts to one of the original graphs. -/
def recoverIso (G : SimpleGraph V) (J : SimpleGraph W) (e : lift G ≃g lift J) : G ≃g J := by
  let f (v : V) := extractOld J (e (.inl v)) (oldMap e (inl_old G v))
  let g (w : W) := extractOld G (e.symm (.inl w)) (oldMap e.symm (inl_old J w))
  have fpos (v : V) : Sum.inl (f v) = e (.inl v) := putBack _ _ _
  have gpos (w : W) : Sum.inl (g w) = e.symm (.inl w) := putBack _ _ _
  let p : V ≃ W := ⟨f,g,fun v => Sum.inl.inj (by rw [gpos,fpos];simp),
                          fun w => Sum.inl.inj (by rw [fpos,gpos];simp)⟩
  refine { toEquiv := p, map_rel_iff' := ?_ }
  intro v w
  change (lift J).Adj (.inl (f v)) (.inl (f w)) ↔ (lift G).Adj (.inl v) (.inl w)
  rw [fpos,fpos,e.map_rel_iff]

end ComplementPath

namespace ComplementPath

variable {V W K : Type} {G : SimpleGraph V} {J : SimpleGraph W}

private def colourIso (e : G ≃g J) (K : Type) : Colour G K ≃ Colour J K where
  toFun c := ⟨c.val ∘ e.symm,fun i j h => c.property _ _ (e.symm.map_rel_iff.mpr h)⟩
  invFun c := ⟨c.val ∘ e,fun i j h => c.property _ _ (e.map_rel_iff.mpr h)⟩
  left_inv c := by apply Subtype.ext;funext x;simp
  right_inv c := by apply Subtype.ext;funext x;simp

def AtOrder (n : Nat) : Prop :=
  ∃ (X : Type) (t : Fintype X) (G : SimpleGraph X),
    @Fintype.card X t = n ∧ SameCounts G Gᶜ ∧ IsEmpty (G ≃g Gᶜ)

theorem four_more {n : Nat} (one : AtOrder n) : AtOrder (n+4) := by
  obtain ⟨X,t,G,card,counts,no⟩ := one
  letI := t
  refine ⟨X ⊕ Fin 4,inferInstance,lift G,?_,?_,?_⟩
  · simpa [card] using Fintype.card_sum (α:=X) (β:=Fin 4)
  · intro q
    exact (lift_counts G Gᶜ counts q).trans (Nat.card_congr (colourIso (complementIso G) (Fin q)))
  · refine ⟨fun e => no.false (recoverIso _ _ (e.trans (complementIso G).symm))⟩

theorem progression {n : Nat} (seed : AtOrder n) (k : Nat) : AtOrder (n+4*k) := by
  induction k with
  | zero => simpa using seed
  | succ k ih => simpa [Nat.mul_succ,Nat.add_assoc] using four_more ih

end ComplementPath

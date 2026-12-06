import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_694_aux
def OnLocal {I J : Type} {d : ℕ} (τ : I → J → Fin d → Bool) (R : I → Prop) (C : J → Prop) :=
  ∀ (t : Fin d) (w : Fin d → Bool),
    (∀ r y y', R r → C y → C y' → (∀ u<t,τ r y u=w u) → (∀ u<t,τ r y' u=w u) →
       τ r y t=τ r y' t) ∨
    (∀ x x' c, R x → R x' → C c → (∀ u<t,τ x c u=w u) → (∀ u<t,τ x' c u=w u) →
       τ x c t=τ x' c t)

inductive Plays {I J O : Type} (W : I → J → O → Prop) :
    ℕ → (I → Prop) → (J → Prop) → Prop
  | leaf {R C} (z : O) (win : ∀i j,R i → C j → W i j z) : Plays W 0 R C
  | alice {k R C} (b : I → Bool)
      (zero : Plays W k (fun i => R i ∧ b i=false) C)
      (one : Plays W k (fun i => R i ∧ b i=true) C) : Plays W (k+1) R C
  | bob {k R C} (b : J → Bool)
      (zero : Plays W k R (fun j => C j ∧ b j=false))
      (one : Plays W k R (fun j => C j ∧ b j=true)) : Plays W (k+1) R C

private theorem tailLocal {I J : Type} {k : ℕ} {τ : I → J → Fin (k+1) → Bool}
    {R R' : I → Prop} {C C' : J → Prop} {b : Bool} (locality : OnLocal τ R C)
    (rr : ∀i,R' i → R i) (cc : ∀j,C' j → C j)
    (head : ∀i j,R' i → C' j → τ i j 0=b) :
    OnLocal (fun i j => Fin.tail (τ i j)) R' C' := by
  intro t w
  let w' : Fin (k+1) → Bool := Fin.cons b w
  have past {i : I} {j : J} (ri : R' i) (cj : C' j)
      (hp : ∀u<t,Fin.tail (τ i j) u=w u) : ∀u<t.succ,τ i j u=w' u := by
    intro u
    refine Fin.cases ?_ (fun v => ?_) u
    · intro _;exact head i j ri cj
    · intro vlt
      exact hp v (Fin.succ_lt_succ_iff.mp vlt)
  rcases locality t.succ w' with ha|hb
  · left; intro r y y' ri cy cy' h h'
    exact ha r y y' (rr _ ri) (cc _ cy) (cc _ cy') (past ri cy h) (past ri cy' h')
  · right; intro x x' c rx rx' cj h h'
    exact hb x x' c (rr _ rx) (rr _ rx') (cc _ cj) (past rx cj h) (past rx' cj h')

private theorem emptyPlay {I J O : Type} {W : I → J → O → Prop} (z : O) (k : ℕ)
    (R : I → Prop) (C : J → Prop) (empty : ∀i j,R i → C j → False) : Plays W k R C := by
  induction k generalizing R C with
  | zero => exact .leaf z (fun i j ri cj => (empty i j ri cj).elim)
  | succ k ih =>
    exact .alice (fun _ => false)
      (ih _ _ (fun i j ri cj => empty i j ri.1 cj))
      (ih _ _ (fun i j ri cj => empty i j ri.1 cj))

theorem toPlays {I J O : Type} (z : O) (W : I → J → O → Prop) {d : ℕ}
    (R : I → Prop) (C : J → Prop) (τ : I → J → Fin d → Bool) (o : (Fin d → Bool) → O)
    (locality : OnLocal τ R C) (correct : ∀i j,R i → C j → W i j (o (τ i j))) :
    Plays W d R C := by
  classical
  induction d generalizing R C with
  | zero =>
    apply Plays.leaf (o Fin.elim0)
    intro i j ri cj
    have eq : τ i j = Fin.elim0 := funext (fun t => t.elim0)
    simpa only [eq] using correct i j ri cj
  | succ k ih =>
    by_cases er : ∃i,R i
    · by_cases ec : ∃j,C j
      · obtain ⟨r,rr⟩ := er
        obtain ⟨c,cc⟩ := ec
        rcases locality 0 (fun _ => false) with ha|hb
        · let p (i : I) := τ i c 0
          have a (i : I) (j : J) (ri : R i) (cj : C j) : τ i j 0=p i :=
            ha i j c ri cj cc (by intro u h; have hn : u.val < (0 : Fin (k+1)).val := h; rw [Fin.val_zero] at hn;exact (Nat.not_lt_zero u.val hn).elim)
              (by intro u h; have hn : u.val < (0 : Fin (k+1)).val := h; rw [Fin.val_zero] at hn;exact (Nat.not_lt_zero u.val hn).elim)
          have branch (b : Bool) : Plays W k (fun i => R i ∧ p i=b) C := by
            have hd (i : I) (j : J) (ri : R i ∧ p i=b) (cj : C j) : τ i j 0=b :=
              (a _ _ ri.1 cj).trans ri.2
            apply ih _ _ (fun i j => Fin.tail (τ i j)) (fun w => o (Fin.cons b w))
              (tailLocal locality (fun _ h => h.1) (fun _ h => h) hd)
            intro i j ri cj
            have eta : Fin.cons b (Fin.tail (τ i j))=τ i j := by
              funext t; refine Fin.cases ?_ (fun _ => rfl) t;exact (hd i j ri cj).symm
            simpa only [eta] using correct i j ri.1 cj
          exact .alice p (branch false) (branch true)
        · let p (j : J) := τ r j 0
          have a (i : I) (j : J) (ri : R i) (cj : C j) : τ i j 0=p j :=
            hb i r j ri rr cj (by intro u h; have hn : u.val < (0 : Fin (k+1)).val := h; rw [Fin.val_zero] at hn;exact (Nat.not_lt_zero u.val hn).elim)
              (by intro u h; have hn : u.val < (0 : Fin (k+1)).val := h; rw [Fin.val_zero] at hn;exact (Nat.not_lt_zero u.val hn).elim)
          have branch (b : Bool) : Plays W k R (fun j => C j ∧ p j=b) := by
            have hd (i : I) (j : J) (ri : R i) (cj : C j ∧ p j=b) : τ i j 0=b :=
              (a _ _ ri cj.1).trans cj.2
            apply ih _ _ (fun i j => Fin.tail (τ i j)) (fun w => o (Fin.cons b w))
              (tailLocal locality (fun _ h => h) (fun _ h => h.1) hd)
            intro i j ri cj
            have eta : Fin.cons b (Fin.tail (τ i j))=τ i j := by
              funext t;refine Fin.cases ?_ (fun _ => rfl) t;exact (hd i j ri cj).symm
            simpa only [eta] using correct i j ri cj.1
          exact .bob p (branch false) (branch true)
      · exact emptyPlay z _ R C (fun _ j _ cj => ec ⟨j,cj⟩)
    · exact emptyPlay z _ R C (fun i _ ri _ => er ⟨i,ri⟩)
end PEqualNP.Outside.L_clb_694_aux

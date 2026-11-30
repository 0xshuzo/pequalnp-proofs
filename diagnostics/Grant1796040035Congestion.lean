import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32582.Routing

variable {E : Type*}
abbrev Bank (E : Type*) := E → Bool

def diff (I F : Bank E) : Bank E := fun e => xor (I e) (F e)
def matching (conflict : E → E → Prop) (I : Bank E) : Prop :=
  ∀ a b, conflict a b → I a = true → I b = true → False
def next (conflict : E → E → Prop) (D : Bank E) (a b : E) : Prop :=
  conflict a b ∧ D a = true ∧ D b = true
def active (conflict : E → E → Prop) (D : Bank E) (v x : E) : Prop :=
  Relation.ReflTransGen (next conflict D) v x

private theorem toggles {c : E → E → Prop} {I F : Bank E} (hi : matching c I)
    (hf : matching c F) {a b : E} (h : next c (diff I F) a b) : I b = !(I a) := by
  obtain ⟨hab,ha,hb⟩ := h
  have h1 := hi a b hab
  have h2 := hf a b hab
  change xor (I a) (F a) = true at ha
  change xor (I b) (F b) = true at hb
  cases hia : I a <;> cases hfa : F a <;> cases hib : I b <;> cases hfb : F b <;>
    simp_all

/-- All inactive components have already been processed or are untouched. The
choice depends only on the symmetric difference and the marked transition. -/
def outsideAgrees (c : E → E → Prop) (before : Bank E → E → E → Bool)
    (M I F : Bank E) (v : E) : Prop :=
  (∀ x, diff I F x = false → I x = M x) ∧
  (∀ x, diff I F x = true → ¬active c (diff I F) v x →
    I x = if before (diff I F) v x then !(M x) else M x)

theorem recover {c : E → E → Prop} {before : Bank E → E → E → Bool}
    {M I F J G : Bank E} {v : E}
    (hi : matching c I) (hf : matching c F) (hj : matching c J) (hg : matching c G)
    (one : outsideAgrees c before M I F v) (two : outsideAgrees c before M J G v)
    (d : diff I F = diff J G) (seed : I v = J v) : I = J ∧ F = G := by
  have on : ∀ x, active c (diff I F) v x → I x = J x := by
    intro x path
    induction path with
    | refl => exact seed
    | tail pre step ih =>
      have step' := step
      rw [d] at step'
      exact (toggles hi hf step).trans ((congrArg Bool.not ih).trans (toggles hj hg step').symm)
  have src : I = J := by
    funext x
    cases eq : diff I F x with
    | false =>
      exact (one.1 x eq).trans (two.1 x (d ▸ eq)).symm
    | true =>
      by_cases h : active c (diff I F) v x
      · exact on x h
      · have ha := one.2 x eq h
        rw [d] at eq h ha
        exact ha.trans (two.2 x eq h).symm
  refine ⟨src,?_⟩
  funext x
  have dd := congrFun d x
  change xor (I x) (F x) = xor (J x) (G x) at dd
  rw [src] at dd
  cases jj : J x <;> cases ff : F x <;> cases gg : G x <;> simp_all


/-- The three frontier positions are recorded as edge labels, in addition to one
valid defect matching and one bit indicating the source color of the moved edge. -/
theorem marked_congestion {S E : Type*} [Fintype E] [Fintype S] [DecidableEq E]
    (bank : S → Bank E) (bank_inj : Function.Injective bank) (c : E → E → Prop)
    (isMatch : ∀ s, matching c (bank s))
    (before : Bank E → E → E → Bool) (M : Bank E) (v : E)
    (pass : S × S → Prop) [DecidablePred pass]
    (outside : ∀ p : {q : S×S // pass q},
      outsideAgrees c before M (bank p.val.1) (bank p.val.2) v)
    (clean : {q : S×S // pass q} → S)
    (removed : {q : S×S // pass q} → Fin 3 → Option E)
    (repair : ∀ p : {q : S×S // pass q}, ∀ e,
      xor (diff (bank p.val.1) (bank p.val.2) e) (M e) =
      ((bank (clean p) e) || decide (∃ j, removed p j = some e))) :
    Fintype.card {q : S×S // pass q} ≤ Fintype.card S * ((Fintype.card E+1)^3*2) := by
  classical
  let code (p : {q : S×S // pass q}) : S × (Fin 3 → Option E) × Bool :=
    (clean p,removed p,bank p.val.1 v)
  have injective : Function.Injective code := by
    intro p q eq
    have eclean : clean p = clean q := congrArg Prod.fst eq
    have etags : removed p = removed q := congrArg (fun z => z.2.1) eq
    have ebit : bank p.val.1 v = bank q.val.1 v := congrArg (fun z => z.2.2) eq
    have d : diff (bank p.val.1) (bank p.val.2) = diff (bank q.val.1) (bank q.val.2) := by
      funext e
      have hp := repair p e
      rw [eclean,etags] at hp
      have hx := hp.trans (repair q e).symm
      cases hm : M e <;>
        cases ha : diff (bank p.val.1) (bank p.val.2) e <;>
        cases hb : diff (bank q.val.1) (bank q.val.2) e <;> simp_all
    have ends := recover (isMatch _) (isMatch _) (isMatch _) (isMatch _)
      (outside p) (outside q) d ebit
    exact Subtype.ext (Prod.ext (bank_inj ends.1) (bank_inj ends.2))
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_option] using
    Fintype.card_le_of_injective code injective

end PEqualNP.Outside.L_meta_32582.Routing

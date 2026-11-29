import PEqualNP.Defs
namespace PEqualNP.Outside.Lpcx119GridAction
open PEqualNP.ProofComplexity
variable {V K : Type} [DecidableEq V]

def move (e : V ≃ V) (a : V → Bool) : V → Bool := fun v => a (e.symm v)
def pullEq (e : V ≃ V) (q : LinEq V) : LinEq V := (q.1.map e.symm.toEmbedding, q.2)
def pullClause (e : V ≃ V) (D : LinClause V) : LinClause V := D.image (pullEq e)

theorem eqSat (e : V ≃ V) (a : V → Bool) (q : LinEq V) :
    LinEqSat a (pullEq e q) ↔ LinEqSat (move e a) q := by
  unfold LinEqSat pullEq move
  simp only [Finset.filter_map,Finset.card_map,Function.comp_def,Equiv.toEmbedding_apply]

theorem clauseSat (e : V ≃ V) (a : V → Bool) (D : LinClause V) :
    LinClauseSat a (pullClause e D) ↔ LinClauseSat (move e a) D := by
  constructor
  · rintro ⟨q,hq,ok⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨p,hp,(eqSat e a p).mp ok⟩
  · rintro ⟨p,hp,ok⟩
    exact ⟨_,Finset.mem_image.mpr ⟨p,hp,rfl⟩,(eqSat e a p).mpr ok⟩

/-- Mandatory points, chronological suppliers and a compulsory-root route for one proof. -/
structure Owners (bad : (V → Bool) → K → Prop) (home : K → Nat)
    (site : Nat → LinClause V) (outside : (V → Bool) → Prop) (root : Nat) : Prop where
  forced : ∀ a i, i < root → (∀ k, bad a k → home k = i) → ¬ LinClauseSat a (site i)
  paid : ∀ a i, i < root → ¬ LinClauseSat a (site i) →
    ∃ k, bad a k ∧ (home k = i ∨ (home k < i ∧ ¬ LinClauseSat a (site (home k))))
  route : ∀ a, outside a → ∃ k, bad a k ∧ home k < root ∧ ¬ LinClauseSat a (site (home k))

/-- All sites and their dependence on earlier false sites transform together. -/
theorem transport {bad : (V → Bool) → K → Prop} {home : K → Nat}
    {site : Nat → LinClause V} {outside : (V → Bool) → Prop} {root : Nat}
    (sys : Owners bad home site outside root) (e : V ≃ V) (s : K ≃ K)
    (rename : ∀ a k, bad a k ↔ bad (move e a) (s k)) :
    Owners bad (fun k => home (s k)) (fun i => pullClause e (site i))
      (fun a => outside (move e a)) root := by
  constructor
  · intro a i hi h
    apply mt (clauseSat e a (site i)).mp
    apply sys.forced _ i hi
    intro j badj
    have bj : bad a (s.symm j) := (rename a _).mpr (by simpa using badj)
    simpa using h (s.symm j) bj
  · intro a i hi dead
    obtain ⟨j,bj,hj⟩ := sys.paid _ i hi (mt (clauseSat e a (site i)).mpr dead)
    refine ⟨s.symm j,(rename a _).mpr (by simpa using bj),?_⟩
    simp only [Equiv.apply_symm_apply]
    exact hj.imp_right (fun h => ⟨h.1, mt (clauseSat e a (site (home j))).mp h.2⟩)
  · intro a hx
    obtain ⟨j,bj,lt,dead⟩ := sys.route (move e a) hx
    refine ⟨s.symm j,(rename a _).mpr (by simpa using bj),?_⟩
    simpa only [Equiv.apply_symm_apply] using
      And.intro lt (mt (clauseSat e a (site (home j))).mp dead)

end PEqualNP.Outside.Lpcx119GridAction


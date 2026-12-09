import Mathlib

namespace MatchingRectangleFloor.TripleSockets

def alice (x : Bool) : Fin 3 := if x then 2 else 0
def bob (y : Bool) : Fin 3 := if y then 2 else 1
def mate (x : Bool) : Equiv.Perm (Fin 3) := if x then Equiv.swap 0 1 else Equiv.swap 1 2

theorem atoms : (∀ x t, mate x (mate x t) = t) ∧
    (∀ x t, mate x t = t ↔ t = alice x) ∧
    (∀ x y, alice x = bob y ↔ x = true ∧ y = true) ∧
    (∀ x y t, mate x t ≠ t → ((bob y = t ∨ bob y = mate x t) ↔ ¬ (x = true ∧ y = true))) := by
  decide

variable {K : Type} [DecidableEq K]

def matching (x : K → Bool) : Equiv.Perm (K × Fin 3) :=
  { toFun := fun p => (p.1,mate (x p.1) p.2)
    invFun := fun p => (p.1,mate (x p.1) p.2)
    left_inv := by rintro ⟨i,t⟩; exact Prod.ext rfl (atoms.1 _ _)
    right_inv := by rintro ⟨i,t⟩; exact Prod.ext rfl (atoms.1 _ _) }

def pool (y : K → Bool) (r : K) (p : K × Fin 3) := p.1 = r ∨ p.2 ≠ bob (y p.1)

theorem exposed (x y : K → Bool) (r : K) (p : K × Fin 3)
    (edge : matching x p ≠ p) (u : pool y r p) (v : pool y r (matching x p)) :
    p.1 = r ∨ x p.1 = true ∧ y p.1 = true := by
  rcases p with ⟨j,t⟩
  have act : mate (x j) t ≠ t := fun e => edge (Prod.ext rfl e)
  by_cases jr : j = r
  · exact Or.inl jr
  · right
    change j = r ∨ t ≠ bob (y j) at u
    change j = r ∨ mate (x j) t ≠ bob (y j) at v
    by_contra miss
    rcases (atoms.2.2.2 (x j) (y j) t act).mpr miss with a|b
    · exact (u.resolve_left jr) a.symm
    · exact (v.resolve_left jr) b.symm

/-- The deletion is accepted on an exposed edge exactly when that edge's
triple is the deleted one and the deleted triple is not a shared bit. -/
theorem accepts (x y : K → Bool) (r : K) (p : K × Fin 3) (edge : matching x p ≠ p) :
    ((r,bob (y r)) = p ∨ (r,bob (y r)) = matching x p) ↔
      p.1 = r ∧ ¬ (x r = true ∧ y r = true) := by
  rcases p with ⟨j,t⟩
  have act : mate (x j) t ≠ t := fun e => edge (Prod.ext rfl e)
  change (((r,bob (y r)) = (j,t)) ∨ ((r,bob (y r)) = (j,mate (x j) t))) ↔ _
  by_cases jr : j = r
  · subst j
    simpa [Prod.mk.injEq] using atoms.2.2.2 (x r) (y r) t act
  · simp [Prod.mk.injEq,jr,Ne.symm jr]

theorem disjoint_forces_accept (x y : K → Bool) (r : K) (p : K × Fin 3)
    (disj : ∀ i, ¬ (x i = true ∧ y i = true))
    (edge : matching x p ≠ p) (u : pool y r p) (v : pool y r (matching x p)) :
    (r,bob (y r)) = p ∨ (r,bob (y r)) = matching x p := by
  apply (accepts x y r p edge).mpr
  exact ⟨(exposed x y r p edge u v).resolve_right (disj _), disj _⟩

end MatchingRectangleFloor.TripleSockets

namespace MatchingRectangleFloor.MatchBoard
open Finset TripleSockets
variable {K : Type} [DecidableEq K] [Fintype K]

def retained (y : K → Bool) (r : K) : Finset (K × Fin 3) :=
  (univ.erase r).image (fun j => (j,bob (y j)))

theorem retained_card (y : K → Bool) (r : K) :
    (retained y r).card + 1 = Fintype.card K := by
  have inj : Function.Injective (fun j => (j,bob (y j))) := fun _ _ h => congrArg Prod.fst h
  have pos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [retained,card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem pool_mem (y : K → Bool) (r : K) (z : K × Fin 3) :
    z∈(retained y r)ᶜ ↔ pool y r z := by
  rcases z with ⟨j,t⟩
  by_cases jr : j = r <;> by_cases jt : t = bob (y j) <;>
    simp_all [pool,retained,Prod.mk.injEq,eq_comm]

theorem pool_card (y : K → Bool) (r : K) :
    ((retained y r)ᶜ).card = 2*Fintype.card K+1 := by
  have hr := retained_card y r
  rw [card_compl,Fintype.card_prod,Fintype.card_fin]
  omega

def fixed_equiv (x : K → Bool) : {p // matching x p = p} ≃ K where
  toFun p := p.val.1
  invFun j := ⟨(j,alice (x j)),Prod.ext rfl ((atoms.2.1 _ _).mpr rfl)⟩
  left_inv := by
    rintro ⟨⟨j,t⟩,h⟩
    apply Subtype.ext
    change (j,alice (x j)) = (j,t)
    exact Prod.ext rfl (((atoms.2.1 _ _).mp (congrArg Prod.snd h)).symm)
  right_inv := by intro j; rfl

/-- A raw involution and the same involution after a public relabeling
have equally many fixed points. Completion can thus be chosen as a function
of the physical f alone, avoiding a seed-dependent splitting of the fiber. -/
def fixed_transport {R V : Type} (e : R ≃ V) (m : Equiv.Perm R) (f : Equiv.Perm V)
    (commute : ∀ r, e (m r) = f (e r)) : {r // m r = r} ≃ {v // f v = v} where
  toFun r := ⟨e r, (commute r).symm.trans (congrArg e r.property)⟩
  invFun v := ⟨e.symm v, e.injective (by rw [commute,e.apply_symm_apply]; exact v.property)⟩
  left_inv := by intro r; apply Subtype.ext; simp
  right_inv := by intro v; apply Subtype.ext; simp

/-- Transport the exact crossing hypothesis and answer along an arbitrary
public ground equivalence, in particular from the padded board into Fin m. -/
theorem relabel_game {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {L : Type} (e : U ≃ V)
    (leaf : Equiv.Perm V → Finset V × Finset V → L) (ans : L → V)
    (rect : ∀ a b (p q : Finset V × Finset V), p.1.card+p.2.card=Fintype.card V+1 →
      q.1.card+q.2.card=Fintype.card V+1 → leaf a p=leaf b q → leaf a q=leaf a p)
    (answer : ∀ a (p : Finset V × Finset V), p.1.card+p.2.card=Fintype.card V+1 →
        ans (leaf a p)∈p.1 ∧ a (ans (leaf a p))∈p.2) :
    ∃ (l : Equiv.Perm U → Finset U × Finset U → L) (s : L → U),
      (∀ a b (p q : Finset U × Finset U), p.1.card+p.2.card=Fintype.card U+1 →
        q.1.card+q.2.card=Fintype.card U+1 → l a p=l b q → l a q=l a p) ∧
      (∀ a (p : Finset U × Finset U), p.1.card+p.2.card=Fintype.card U+1 →
        s (l a p)∈p.1 ∧ a (s (l a p))∈p.2) := by
  let c (p : Finset U × Finset U) := (p.1.map e.toEmbedding,p.2.map e.toEmbedding)
  let t (a : Equiv.Perm U) := (e.symm.trans a).trans e
  have hc (p : Finset U × Finset U) (v : p.1.card+p.2.card=Fintype.card U+1) :
      (c p).1.card+(c p).2.card=Fintype.card V+1 := by
    simpa [c,← Fintype.card_congr e] using v
  refine ⟨fun a p => leaf (t a) (c p),fun i => e.symm (ans i),?_,?_⟩
  · intro a b p q hp hq eq
    exact rect _ _ _ _ (hc p hp) (hc q hq) eq
  · intro a p hp
    obtain ⟨x,y⟩ := answer (t a) (c p) (hc p hp)
    obtain ⟨z,hz,he⟩ := mem_map.mp x
    have link : e.symm (ans (leaf (t a) (c p))) = z := by rw [← he]; simp
    change e.symm (ans (leaf (t a) (c p))) ∈ p.1 ∧ a (e.symm (ans (leaf (t a) (c p)))) ∈ p.2
    rw [link]
    refine ⟨hz,?_⟩
    obtain ⟨z',hz',e'⟩ := mem_map.mp y
    have eq : z' = a z := e.injective (by simpa [t,link] using e')
    exact eq ▸ hz'

end MatchingRectangleFloor.MatchBoard

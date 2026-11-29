import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397.Ramsey
structure Word where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq

def word (f : Fin 5 → Bool) : Word := ⟨f 0,f 1,f 2,f 3,f 4⟩
def atRow (w : Word) (i : Fin 5) : Bool := ![w.a,w.b,w.c,w.d,w.e] i
theorem readWord (f : Fin 5 → Bool) (i : Fin 5) : atRow (word f) i = f i := by
  fin_cases i <;> rfl

def words : List Word := [⟨false,false,false,false,false⟩,
  ⟨false,false,false,false,true⟩,
  ⟨false,false,false,true,false⟩,
  ⟨false,false,false,true,true⟩,
  ⟨false,false,true,false,false⟩,
  ⟨false,false,true,false,true⟩,
  ⟨false,false,true,true,false⟩,
  ⟨false,false,true,true,true⟩,
  ⟨false,true,false,false,false⟩,
  ⟨false,true,false,false,true⟩,
  ⟨false,true,false,true,false⟩,
  ⟨false,true,false,true,true⟩,
  ⟨false,true,true,false,false⟩,
  ⟨false,true,true,false,true⟩,
  ⟨false,true,true,true,false⟩,
  ⟨false,true,true,true,true⟩,
  ⟨true,false,false,false,false⟩,
  ⟨true,false,false,false,true⟩,
  ⟨true,false,false,true,false⟩,
  ⟨true,false,false,true,true⟩,
  ⟨true,false,true,false,false⟩,
  ⟨true,false,true,false,true⟩,
  ⟨true,false,true,true,false⟩,
  ⟨true,false,true,true,true⟩,
  ⟨true,true,false,false,false⟩,
  ⟨true,true,false,false,true⟩,
  ⟨true,true,false,true,false⟩,
  ⟨true,true,false,true,true⟩,
  ⟨true,true,true,false,false⟩,
  ⟨true,true,true,false,true⟩,
  ⟨true,true,true,true,false⟩,
  ⟨true,true,true,true,true⟩]

theorem covers (w : Word) : w∈words := by
  rcases w with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

def pairs : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
theorem pairNe : ∀ x ∈ pairs, x.1 ≠ x.2 := by decide
def legal (u v : Word) : Bool := pairs.all fun p =>
  !(atRow u p.1 == atRow v p.1 && atRow u p.2 == atRow v p.2 && atRow u p.1 == atRow u p.2)

def search : Nat → List Word → Bool
  | 0, _ => true
  | k+1, ws => ws.any fun u => search k (ws.filter (legal u))

theorem complete {k : Nat} (ws : List Word) (f : Fin k → Word)
    (m : ∀ i, f i ∈ ws) (ok : ∀ i j, i ≠ j → legal (f i) (f j) = true) :
    search k ws = true := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
    rw [search,List.any_eq_true]
    refine ⟨f 0,m 0,ih _ (fun i => f i.succ) ?_ ?_⟩
    · intro i
      exact List.mem_filter.mpr ⟨m i.succ,ok 0 i.succ (Fin.succ_ne_zero i).symm⟩
    · intro i j ne
      exact ok _ _ (fun h => ne (Fin.succ_injective _ h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem noFive : search 5 words = false := by decide +kernel

theorem rectangle (F : Fin 5 → Fin 5 → Bool) :
    ∃ a b i j, a ≠ b ∧ i ≠ j ∧ F a i=F a j ∧ F b i=F b j ∧ F a i=F b i := by
  by_contra h
  let f (j : Fin 5) := word (fun a => F a j)
  have ok (i j : Fin 5) (ne : i ≠ j) : legal (f i) (f j) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ mem
    have notAll : ¬ (F a i=F a j ∧ F b i=F b j ∧ F a i=F b i) :=
      fun t => h ⟨a,b,i,j,pairNe _ mem,ne,t⟩
    change (!(atRow (f i) a == atRow (f j) a && atRow (f i) b == atRow (f j) b &&
        atRow (f i) a == atRow (f i) b)) = true
    simp only [f,readWord]
    have check : ∀ (u v w z : Bool), ¬(u=v ∧ w=z ∧ u=w) →
        (!(u == v && w == z && u == w)) = true := by decide
    exact check _ _ _ _ notAll
  have bad := complete words f (fun j => covers _) ok
  rw [noFive] at bad
  contradiction

end PEqualNP.Outside.L_meta_18397.Ramsey

import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121.Erase
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev C (V : Type) [DecidableEq V] := LinClause V
abbrev Setting (V : Type) := Finset V → Option Bool

def survives (s : Setting V) (c : C V) : Prop :=
  ∀ e∈c,s e.1 ≠ some e.2

def body (s : Setting V) (c : C V) : C V :=
  c.filter (fun e => (s e.1).isNone)

inductive Pure (F : Set (C V)) : List (C V) → Prop
 | nil : Pure F []
 | ax {t c} : Pure F t → c∈F → Pure F (c::t)
 | res {t a b c} : Pure F t → a∈t → b∈t → IsLinResolvent a b c → Pure F (c::t)

theorem Pure.sound {F : Set (C V)} {t} (d : Pure F t) : IsLinDerivation F t := by
  induction d with
  | nil => exact .nil
  | ax _ rule ih => exact .ax ih rule
  | res _ a b r ih => exact .res ih a b r

inductive Trace (F : Set (C V)) (s : Setting V) : List (C V) → ℕ → Prop
 | nil : Trace F s [] 0
 | ax {t n c} : Trace F s t n → c∈F → body s c=c → Trace F s (c::t) n
 | weak {t n a c} : Trace F s t n → a∈t →
     (∀ x,LinClauseSat x a → LinClauseSat x c) → ¬survives s c → Trace F s (c::t) (n+1)
 | res {t n a b f} : Trace F s t n → a∈t → b∈t → (f,false)∈a → (f,true)∈b →
     Trace F s ((a.erase (f,false) ∪ b.erase (f,true))::t) (n + if (s f).isSome then 1 else 0)

structure Out (F : Set (C V)) (s : Setting V) (pi rho : List (C V)) (n : ℕ) : Prop where
 pure : Pure F rho
 bound : rho.length+n≤pi.length
 cover : ∀ c∈pi,survives s c → ∃ d∈rho,d⊆body s c

theorem advance {F : Set (C V)} {s t u n m c} (r : Out F s t u n)
    (bound : u.length+m≤(c::t).length) (fresh : survives s c → ∃ d∈u,d⊆body s c) :
    Out F s (c::t) u m := by
  refine ⟨r.pure,bound,?_⟩
  intro y hy alive
  rcases List.mem_cons.mp hy with rfl | old
  · exact fresh alive
  · exact r.cover _ old alive

theorem extend {F : Set (C V)} {s t u n c d} (r : Out F s t u n)
    (proof : Pure F (d::u)) (sub : d⊆body s c) : Out F s (c::t) (d::u) n := by
  refine ⟨proof,by have := r.bound; simp only [List.length_cons]; omega,?_⟩
  intro y hy alive
  rcases List.mem_cons.mp hy with rfl | old
  · exact ⟨_,List.mem_cons_self,sub⟩
  · obtain ⟨j,hj,sj⟩ := r.cover _ old alive
    exact ⟨_,List.mem_cons_of_mem _ hj,sj⟩

theorem parent_survives (s : Setting V) (a c : C V) (e : LinEq V)
    (remaining : a.erase e ⊆ c) (pivot : s e.1 ≠ some e.2)
    (alive : survives s c) : survives s a := by
  intro q hq
  by_cases eq : q=e
  · exact eq ▸ pivot
  · exact alive q (remaining (Finset.mem_erase.mpr ⟨eq,hq⟩))

theorem remainder (s : Setting V) {a c x : C V} {e : LinEq V}
    (remaining : a.erase e ⊆ c) (sub : x⊆body s a) : x.erase e ⊆body s c := by
  intro v hv
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
  obtain ⟨hin,hkeep⟩ := Finset.mem_filter.mp (sub mem)
  exact Finset.mem_filter.mpr ⟨remaining (Finset.mem_erase.mpr ⟨ne,hin⟩),hkeep⟩

theorem compressed {F : Set (C V)} {s t n} (d : Trace F s t n) : ∃ u,Out F s t u n := by
  classical
  induction d with
  | nil => exact ⟨[],⟨.nil,by simp,by simp⟩⟩
  | ax _ input same ih =>
    obtain ⟨u,r⟩ := ih
    exact ⟨_,extend r (.ax r.pure input) (by rw [same])⟩
  | weak _ _ _ dead ih =>
    obtain ⟨u,r⟩ := ih
    exact ⟨_,advance r (by have := r.bound; simp only [List.length_cons]; omega)
      (fun h => False.elim (dead h))⟩
  | @res t n a b f _ ha hb pa pb ih =>
    obtain ⟨u,r⟩ := ih
    let c := a.erase (f,false) ∪ b.erase (f,true)
    have left : a.erase (f,false) ⊆ c := Finset.subset_union_left
    have right : b.erase (f,true) ⊆ c := Finset.subset_union_right
    by_cases alive : survives s c
    · cases h : s f with
      | none =>
        have aa := parent_survives s a c (f,false) left (by simp [h]) alive
        have ab := parent_survives s b c (f,true) right (by simp [h]) alive
        obtain ⟨x,hx,sx⟩ := r.cover _ ha aa
        obtain ⟨y,hy,sy⟩ := r.cover _ hb ab
        have la := remainder s left sx
        have lb := remainder s right sy
        simp only [h,Option.isSome_none,Bool.false_eq_true,if_false,Nat.add_zero]
        by_cases px : (f,false)∈x
        · by_cases py : (f,true)∈y
          · exact ⟨_,extend r (.res r.pure hx hy ⟨f,px,py,rfl⟩) (Finset.union_subset la lb)⟩
          · rw [Finset.erase_eq_of_notMem py] at lb
            exact ⟨_,advance r (by have := r.bound; simp only [List.length_cons];omega) (fun _ => ⟨_,hy,lb⟩)⟩
        · rw [Finset.erase_eq_of_notMem px] at la
          exact ⟨_,advance r (by have := r.bound; simp only [List.length_cons];omega) (fun _ => ⟨_,hx,la⟩)⟩
      | some v =>
        simp only [h,Option.isSome_some,if_true]
        refine ⟨u,advance r (by have := r.bound;simp only [List.length_cons];omega) (fun _ => ?_)⟩
        cases v
        · have ab := parent_survives s b c (f,true) right (by simp [h]) alive
          obtain ⟨y,hy,sy⟩ := r.cover _ hb ab
          have lb := remainder s right sy
          have py : (f,true)∉y := by
            intro mem
            have hh := (Finset.mem_filter.mp (sy mem)).2
            simpa [h] using hh
          rw [Finset.erase_eq_of_notMem py] at lb
          exact ⟨_,hy,lb⟩
        · have aa := parent_survives s a c (f,false) left (by simp [h]) alive
          obtain ⟨x,hx,sx⟩ := r.cover _ ha aa
          have la := remainder s left sx
          have px : (f,false)∉x := by
            intro mem
            have hh := (Finset.mem_filter.mp (sx mem)).2
            simpa [h] using hh
          rw [Finset.erase_eq_of_notMem px] at la
          exact ⟨_,hx,la⟩
    · exact ⟨_,advance r (by have := r.bound;simp only [List.length_cons];split <;> omega)
        (fun h => False.elim (alive h))⟩

theorem refutation {F : Set (C V)} {s t n} (d : Trace F s t n) (root : (∅ : C V)∈t) :
    ∃ u,Pure F u ∧ (∅ : C V)∈u ∧ u.length+n≤t.length := by
  obtain ⟨u,r⟩ := compressed d
  obtain ⟨j,mem,sub⟩ := r.cover _ root (by simp [survives])
  have sj : j=∅ := Finset.Subset.antisymm (by simpa [body] using sub) (Finset.empty_subset _)
  exact ⟨_,r.pure,sj ▸ mem,r.bound⟩

end PEqualNP.Outside.L_pcx_121.Erase

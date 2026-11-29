import PEqualNP.Outside.L_meta_971
namespace PrivateFanout
open Finset PEqualNP.Outside.L_meta_971_aux
variable {n : Nat} {D : Dag} {x : Fin n} {B : Finset (Fin n)}

def sole (D : Dag) (B : Finset (Fin n)) (x : Fin n) (w : Nat) :=
  ∀ y ∈ B, y ∈ supp n D w → y = x

inductive Path (D : Dag) (B : Finset (Fin n)) (x : Fin n) : Nat → Prop
  | raw : Path D B x x.val
  | advance {j : Nat} {s : Bool} : j < D.length → Path D B x (src D (j,s)) →
      x ∈ supp n D (n+j) → sole D B x (n+j) → Path D B x (n+j)

theorem onPath {w : Nat} (h : Path D B x w) : x ∈ supp n D w ∧ sole D B x w := by
  cases h with
  | raw =>
    constructor
    · rw [supp_input]; simp
    · intro y _ hy; simpa only [supp_input,Finset.mem_singleton] using hy
  | advance _ _ on alone => exact ⟨on,alone⟩

theorem darkParent (hs : Strict n D) (R : Fin n → Bool) {j : Nat}
    (hj : j < D.length) (on : x ∈ supp n D (n+j)) (dark : val D R (n+j)=false) :
    ∃ s, x ∈ supp n D (src D (j,s)) ∧ val D R (src D (j,s))=false := by
  cases ht : tag D j
  · rw [sem_supp_or hs hj ht, Finset.mem_union] at on
    have h : val D R (opA D j)=false ∧ val D R (opB D j)=false := by
      simpa [val_gate hs R j hj,ht,gop] using dark
    rcases on with a|b
    · exact ⟨false,by simpa [src] using a,by simpa [src] using h.1⟩
    · exact ⟨true,by simpa [src] using b,by simpa [src] using h.2⟩
  · rw [sem_supp_and hs hj ht, Finset.mem_inter] at on
    cases h : val D R (opA D j)
    · exact ⟨false,by simpa [src] using on.1,by simpa [src] using h⟩
    · have z : val D R (opB D j)=false := by simpa [val_gate hs R j hj,ht,gop,h] using dark
      exact ⟨true,by simpa [src] using on.2,by simpa [src] using z⟩

theorem trace (hs : Strict n D) (R : Fin n → Bool) (w : Nat) (on : x∈supp n D w)
    (dark : val D R w=false) :
    Path D B x w ∨ ∃ j s, j < D.length ∧ Path D B x (src D (j,s)) ∧
      ¬sole D B x (n+j) ∧ x∈supp n D (n+j) ∧ val D R (n+j)=false := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases h : w<n
    · let v : Fin n := ⟨w,h⟩
      have eq : x=v := by
        have h1 : x∈supp n D v.val := on
        simpa only [supp_input,Finset.mem_singleton] using h1
      left
      have hv := congrArg Fin.val eq
      exact hv ▸ (Path.raw : Path D B x x.val)
    · have bound := sem_supp_lt on
      obtain ⟨j,rfl⟩ : ∃ j,w=n+j := ⟨w-n,by omega⟩
      have hj : j<D.length := by omega
      obtain ⟨s,xp,dp⟩ := darkParent hs R hj on dark
      rcases ih _ (sem_src_lt hs hj s) xp dp with path|cross
      · by_cases p : sole D B x (n+j)
        · exact Or.inl (.advance hj path on p)
        · exact Or.inr ⟨j,s,hj,path,p,on,dark⟩
      · exact Or.inr cross

noncomputable def tunnel (n : Nat) (D : Dag) (B : Finset (Fin n)) (x : Fin n) : Finset Nat := by
  classical exact (inner n D).filter (Path D B x)

theorem boundary (graph : sem_Gr G) (live : StrictLive n D) (sem : sem_Comp n G D)
    (B : Finset (Fin n)) (x : Fin n) :
    (exitArcs n D (tunnel n D B x)).card ≤ 1 + surplusOn D (tunnel n D B x) := by
  classical
  let K := tunnel n D B x
  have member {w : Nat} (p : Path D B x w) : w∈K := by
    have h1 := (onPath p).1
    have h2 := sem_supp_lt h1
    have hn : w ≠ outW n D := by
      rintro rfl
      rw [sem_supp_out graph sem] at h1
      exact Finset.notMem_empty _ h1
    have inn : w∈inner n D := sb_mem_inner.mpr (by unfold outW at hn; omega)
    exact Finset.mem_filter.mpr ⟨inn,p⟩
  have pred : ∀ j,j<D.length → n+j∈K → opA D j∈K ∨ opB D j∈K := by
    intro j hj mk
    have path : Path D B x (n+j) := (Finset.mem_filter.mp mk).2
    generalize eq : n+j = w at path
    cases path with
    | raw => have := x.isLt; omega
    | @advance l s hl path _ _ =>
      have e : j=l := by omega
      subst l
      cases s
      · exact Or.inl (by simpa [src] using member path)
      · exact Or.inr (by simpa [src] using member path)
  have srcs : sources n K ⊆ {x.val} := by
    intro w hw
    obtain ⟨hk,lt⟩ := Finset.mem_filter.mp hw
    have p : Path D B x w := (Finset.mem_filter.mp hk).2
    cases p with
    | raw => simp
    | advance => omega
  have c := Finset.card_le_card srcs
  rw [Finset.card_singleton] at c
  have flow := carrier_flow live K (Finset.filter_subset _ _) pred
  change (exitArcs n D K).card ≤ 1 + surplusOn D K
  omega
end PrivateFanout

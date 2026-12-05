import PEqualNP.Defs

namespace PositiveBudget
open PEqualNP.ProofComplexity Finset
variable {V : Type} [DecidableEq V]
abbrev C (V : Type) := Clause V
def hasSub (π : List (C V)) (c : C V) := ∃ d ∈ π, d ⊆ c
def extendsTape (π τ : List (C V)) := ∀ c ∈ π, c ∈ τ

theorem carry {π τ : List (C V)} {c : C V} (s : extendsTape π τ)
    (h : hasSub π c) : hasSub τ c := by
  obtain ⟨d,mem,sub⟩ := h
  exact ⟨d,s _ mem,sub⟩

theorem one {F : Set (C V)} {π : List (C V)} (d : IsDerivation F π)
    {p n z : C V} (hp : hasSub π p) (hn : hasSub π n) (v : V)
    (pos : p.erase (v,true) ⊆ z) (neg : n.erase (v,false) ⊆ z) :
    ∃ τ, IsDerivation F τ ∧ extendsTape π τ ∧ τ.length ≤ π.length+1 ∧ hasSub τ z := by
  obtain ⟨a,ma,sa⟩ := hp
  obtain ⟨b,mb,sb⟩ := hn
  by_cases pa : (v,true) ∈ a
  · by_cases nb : (v,false) ∈ b
    · let c := a.erase (v,true) ∪ b.erase (v,false)
      refine ⟨c::π, IsDerivation.res d ma mb ⟨v,pa,nb,rfl⟩,
        fun j hj => List.mem_cons_of_mem _ hj, by simp,
        c, List.mem_cons_self, ?_⟩
      intro l hl
      rcases Finset.mem_union.mp hl with hl | hl
      · exact pos (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, sa (Finset.mem_erase.mp hl).2⟩)
      · exact neg (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, sb (Finset.mem_erase.mp hl).2⟩)
    · refine ⟨π,d,fun _ h => h,by omega,b,mb,?_⟩
      intro l hl
      exact neg (Finset.mem_erase.mpr ⟨fun eq => nb (eq ▸ hl),sb hl⟩)
  · refine ⟨π,d,fun _ h => h,by omega,a,ma,?_⟩
    intro l hl
    exact pos (Finset.mem_erase.mpr ⟨fun eq => pa (eq ▸ hl),sa hl⟩)

def tidy (Z : Finset V) (c : C V) := ∀ w ∈ Z, (w,false) ∉ c
def debt (Z : Finset V) : C V := Z.image fun w => (w,true)
noncomputable def cost (Z : Finset V) (π : List (C V)) : Nat := by
  classical
  exact (π.filter fun c => decide (tidy Z c)).length
def safe (Z : Finset V) (F : Set (C V)) : Set (C V) := fun c => c∈F ∧ tidy Z c
def holds (Z : Finset V) (π τ : List (C V)) := ∀ c∈π, tidy Z c → hasSub τ (c∪debt Z)

private theorem stay {π τ υ : List (C V)} {Z : Finset V} {c : C V}
    (old : holds Z π τ) (ext : extendsTape τ υ) (here : tidy Z c → hasSub υ (c∪debt Z)) :
    holds Z (c::π) υ := by
  intro z mem hz
  rcases List.mem_cons.mp mem with rfl|before
  · exact here hz
  · exact carry ext (old _ before hz)

theorem filterProof {F : Set (C V)} (Z : Finset V) {π : List (C V)} (der : IsDerivation F π) :
    ∃ τ, IsDerivation (safe Z F) τ ∧ τ.length ≤ cost Z π ∧ holds Z π τ := by
  classical
  induction der with
  | nil => exact ⟨[],.nil,by simp [cost],by simp [holds]⟩
  | @ax t c h inc ih =>
    obtain ⟨τ,dt,lt,old⟩ := ih
    by_cases hc : tidy Z c
    · refine ⟨c::τ,.ax dt ⟨inc,hc⟩,?_,?_⟩
      · simpa [cost,hc] using lt
      · apply stay old (fun j hj => List.mem_cons_of_mem _ hj)
        exact fun _ => ⟨c,List.mem_cons_self,Finset.subset_union_left⟩
    · exact ⟨τ,dt,by simpa [cost,hc] using lt,stay old (fun _ h => h) (fun h => (hc h).elim)⟩
  | @res t p n e hd mp mn res ih =>
    obtain ⟨τ,dt,lt,old⟩ := ih
    by_cases hc : tidy Z e
    · obtain ⟨w,pw,nw,rfl⟩ := res
      have cleanP : tidy Z p := by
        intro u hu hp
        apply hc u hu
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp,hp⟩)
      have lsub : ∀ l∈p, l≠(w,true) → l∈p.erase (w,true) ∪ n.erase (w,false) := by
        intro l hl hne;exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,hl⟩)
      have rsub : ∀ l∈n, l≠(w,false) → l∈p.erase (w,true) ∪ n.erase (w,false) := by
        intro l hl hne;exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne,hl⟩)
      by_cases hz : w ∈ Z
      · obtain ⟨d,mem,sub⟩ := old p mp cleanP
        have rep : hasSub τ ((p.erase (w,true) ∪ n.erase (w,false)) ∪ debt Z) := by
          refine ⟨d,mem,?_⟩
          intro l hl
          rcases Finset.mem_union.mp (sub hl) with h|h
          · by_cases eq : l=(w,true)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,hz,eq.symm⟩)
            · exact Finset.mem_union_left _ (lsub l h eq)
          · exact Finset.mem_union_right _ h
        exact ⟨τ,dt,by simpa [cost,hc] using (Nat.le.step lt),stay old (fun _ h => h) (fun _ => rep)⟩
      · have cleanN : tidy Z n := by
          intro u hu hn
          apply hc u hu
          exact rsub _ hn (by rintro eq; have uw : u=w := congrArg Prod.fst eq; exact hz (uw ▸ hu))
        obtain ⟨υ,du,ext,lu,rep⟩ := one dt (old p mp cleanP) (old n mn cleanN) w
          (z:=(p.erase (w,true) ∪ n.erase (w,false)) ∪ debt Z)
          (by intro l h; obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
              rcases Finset.mem_union.mp hm with a|b
              · exact Finset.mem_union_left _ (lsub _ a hne)
              · exact Finset.mem_union_right _ b)
          (by intro l h; obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
              rcases Finset.mem_union.mp hm with a|b
              · exact Finset.mem_union_left _ (rsub _ a hne)
              · exact Finset.mem_union_right _ b)
        have bound : υ.length ≤ cost Z t+1 := by omega
        exact ⟨υ,du,by simpa [cost,hc] using bound,stay old ext (fun _ => rep)⟩
    · exact ⟨τ,dt,by simpa [cost,hc] using lt,stay old (fun _ h => h) (fun h => (hc h).elim)⟩

theorem oneOutput {F : Set (C V)} (Z : Finset V) {π : List (C V)}
    (der : IsDerivation F π) (atEnd : debt Z∈π) :
    ∃ τ, IsDerivation (safe Z F) τ ∧ τ.length ≤ cost Z π ∧ hasSub τ (debt Z) := by
  obtain ⟨τ,dt,lt,old⟩ := filterProof Z der
  have cl : tidy Z (debt Z) := by
    intro w hw bad
    obtain ⟨r,_,eq⟩ := Finset.mem_image.mp bad
    cases eq
  exact ⟨τ,dt,lt,by simpa using old _ atEnd cl⟩
end PositiveBudget

import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_179.FourColumn
open PEqualNP.ProofComplexity
abbrev V := Fin 5
abbrev S := Fin 32
abbrev E := LinEq V
abbrev C := LinClause V

def board (x : S) (v : V) := x.val.testBit v.val
def good : Finset S := {0,1,2,4,8,16}
def unit (i : V) : S := Fin.ofNat 32 (2 ^ i.val)
def hits (x : S) (q : E) := decide (Odd (q.1.filter (fun v => board x v = true)).card ↔ q.2=true)
theorem hit_iff (x : S) (q : E) : hits x q = true ↔ LinEqSat (board x) q := by
  simp only [hits,decide_eq_true_eq,LinEqSat]

def pairFail (q r : E) : Finset S := Finset.univ.filter fun x => hits x q=false ∧ hits x r=false

theorem unit_good : ∀ i : V,unit i∈good := by decide +kernel

theorem first_eq : ∀ q : E, hits 0 q=true → (∀ x : S,hits x q=true) ∨ ∃ i : V,hits (unit i) q=false := by
  decide +kernel

-- A second equation which rescues a missed singleton can jointly exclude
-- at most eight words with the first equation.
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem second_eq : ∀ q r : E, hits 0 q=true → (∃ i : V,hits (unit i) q=false ∧ hits (unit i) r=true) →
    (pairFail q r).card ≤ 8 := by decide +kernel

noncomputable def failed (c : C) : Finset S := by
  classical
  exact Finset.univ.filter (fun x => ¬LinClauseSat (board x) c)

theorem mem_failed {x : S} {c : C} : x∈failed c ↔ ¬LinClauseSat (board x) c := by simp [failed]

theorem one (c : C) (safe : ∀x∈good,LinClauseSat (board x) c) : (failed c).card ≤ 8 := by
  have hz : (0 : S) ∈ good := by decide
  obtain ⟨q,hq,q0⟩ := safe 0 hz
  rcases first_eq q ((hit_iff _ _).mpr q0) with all | ⟨i,hi⟩
  · have eq : failed c=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      exact (mem_failed.mp hx) ⟨q,hq,(hit_iff _ _).mp (all x)⟩)
    simp [eq]
  · obtain ⟨r,hr,ri⟩ := safe _ (unit_good i)
    have bound := second_eq q r ((hit_iff _ _).mpr q0) ⟨i,hi,(hit_iff _ _).mpr ri⟩
    have contained : failed c ⊆ pairFail q r := by
      intro x hx
      have no := mem_failed.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · cases h : hits x q with
        | false => rfl
        | true => exact False.elim (no ⟨q,hq,(hit_iff _ _).mp h⟩)
      · cases h : hits x r with
        | false => rfl
        | true => exact False.elim (no ⟨r,hr,(hit_iff _ _).mp h⟩)
    exact (Finset.card_le_card contained).trans bound

theorem four (bank : Finset C) (exactMenu : ∀x : S, (∀c∈bank,LinClauseSat (board x) c) ↔ x∈good) :
    4 ≤ bank.card := by
  classical
  have cover : (Finset.univ \ good) ⊆ bank.biUnion failed := by
    intro x hx
    have hn := (Finset.mem_sdiff.mp hx).2
    by_contra absent
    apply hn
    apply (exactMenu x).mp
    intro c hc
    by_contra no
    exact absent (Finset.mem_biUnion.mpr ⟨c,hc,mem_failed.mpr no⟩)
  have size : (Finset.univ \ good).card = 26 := by decide +kernel
  have upper : (bank.biUnion failed).card ≤ bank.card * 8 := calc
    _ ≤ ∑ c ∈ bank,(failed c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ bank,8 := Finset.sum_le_sum (fun c hc => one c (fun x hx => (exactMenu x).mpr hx c hc))
    _ = _ := by simp
  have lower := Finset.card_le_card cover
  omega

end PEqualNP.Outside.L_pcx_179.FourColumn

import PEqualNP.Defs
open Finset
namespace TorusCrown10007
abbrev V := Fin 31
abbrev B := Finset V × Finset V
abbrev P := V × V
def ink (r c : V) := (([1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736] : List Nat).getD r.val 0).testBit c.val
def lawful (b : B) := ∀r∈b.1,∀c∈b.2, ink r c=false
def hit (b : B) (p : P) : Prop := p.1∈b.1 ∧ p.2∈b.2
def conflict (p q : P) := ink p.1 q.2 || ink q.1 p.2
def joined (i j : Fin 8) : Bool := decide (i≠j ∧
    (i.val < 3 ∨ j.val < 3 ∨ i.val+1=j.val ∨ j.val+1=i.val ∨
    (i.val=3 ∧ j.val=7) ∨ (i.val=7 ∧ j.val=3)))
theorem separates (b : B) (ok : lawful b) (p q : P) (c : conflict p q = true) :
    hit b p → ¬hit b q := by
  intro hp hq
  simp [conflict,ok _ hp.1 _ hq.2,ok _ hq.1 _ hp.2] at c

-- With three distinct universal vertices deleted, five colors leave only two for an odd cycle.
theorem noFive (f : Fin 8 → Fin 5) (sep : ∀i j, joined i j = true → f i ≠ f j) : False := by
  let A : Finset (Fin 5) := {f 0,f 1,f 2}
  have h01 := sep 0 1 (by decide)
  have h02 := sep 0 2 (by decide)
  have h12 := sep 1 2 (by decide)
  have hc : A.card=3 := by simp [A,h01,h02,h12]
  let C := Finset.univ \ A
  have cc : C.card=2 := by
    simp [C,Finset.card_sdiff_of_subset (Finset.subset_univ A),hc]
  have hs (j : Fin 8) (high : 3≤j.val) : f j ∈ C := by
    have a : joined 0 j=true := by simp [joined]; omega
    have b : joined 1 j=true := by simp [joined]; omega
    have c : joined 2 j=true := by simp [joined]; omega
    simp [C,A,Ne.symm (sep 0 j a),Ne.symm (sep 1 j b),Ne.symm (sep 2 j c)]
  have cd := sep 3 4 (by decide)
  have limit : ({f 3,f 4} : Finset (Fin 5))=C := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hs 3 (by decide)
      · exact hs 4 (by decide)
    · simp [cc,cd]
  have options (j : Fin 8) (h : 3≤j.val) : f j=f 3 ∨ f j=f 4 := by
    have m := hs j h
    rw [← limit] at m
    simpa using m
  have e45 := sep 4 5 (by decide)
  have e56 := sep 5 6 (by decide)
  have e67 := sep 6 7 (by decide)
  have e73 := sep 7 3 (by decide)
  rcases options 5 (by decide) with h5|h5 <;>
    rcases options 6 (by decide) with h6|h6 <;>
    rcases options 7 (by decide) with h7|h7 <;> simp_all

theorem physical (pts : Fin 8 → P) (edges : ∀i j, joined i j=true → conflict (pts i) (pts j)=true)
    (L : Fin 5 → B) (law : ∀ i, lawful (L i)) :
    ¬∀j, ∃i, hit (L i) (pts j) := by
  intro cov
  choose f hf using cov
  apply noFive f
  intro i j hij eq
  have both := hf j
  rw [← eq] at both
  exact separates _ (law _) _ _ (edges i j hij) (hf i) both

def pt : Fin 4 → Fin 8 → P := ![![(0,8),(1,14),(19,0),(5,7),(8,26),(27,7),(15,26),(25,4)],![(0,1),(1,30),(26,28),(2,0),(24,6),(2,21),(22,7),(25,21)],![(0,0),(2,26),(27,27),(1,9),(5,22),(23,6),(1,22),(20,7)],![(0,8),(1,14),(19,0),(5,7),(8,26),(27,7),(15,26),(25,4)]]
def bank : Fin 4 → Fin 12 → Nat × Nat := ![![(43073225,304087048),(908725515,4728832),(288687477,539230212),(162949641,18466),(1385059363,268469252),(246452533,8527904),(1330062081,134481408),(1099547051,16973826),(725668893,167809024),(1147172801,29360129),(623745155,536875528),(885342301,606209)],![(5312,871399705),(606078976,617118600),(268763200,1882014533),(9439240,305228090),(302121984,374123908),(3146016,1625694566),(151388160,672452402),(1082146848,360957318),(167809024,1518515040),(1145045248,164964113),(16875648,654775178),(541081608,1246351683)],![(49472,1803749701),(20977664,189813564),(335560832,893982113),(537989120,1646425417),(67240008,408832281),(68640,1026040206),(404750344,1093466464),(1075053568,280239383),(10649600,67283887),(38010912,1217234284),(142606720,62523186),(1660944384,207855488)],![(16485411,8206),(442892477,819232),(1754539937,10486786),(1806336067,166400),(1111804277,142671876),(432061313,50332192),(2002272387,4264960),(538169813,570556417),(625097321,138428424),(470371555,822607872),(2016483357,2125824),(1410770505,268699649)]]

def inside (b : Nat × Nat) (x : P) := b.1.testBit x.1.val && b.2.testBit x.2.val
theorem board : ∀ k j, ink (pt k j).1 (pt k j).2 = false := by decide +kernel
theorem edgeRow (k : Fin 4) : ∀ i j, joined i j = true → conflict (pt k i) (pt k j) = true := by
  fin_cases k <;> decide +kernel
theorem avoidBank (k : Fin 4) : ∀ s j, inside (bank k s) (pt k j) = false := by
  fin_cases k <;> decide +kernel
theorem fixedTwelve (k : Fin 4) (L : Fin 5 → B) (law : ∀ i,lawful (L i))
    (cover : ∀ p : P, ink p.1 p.2 = false →
      (∃ s,inside (bank k s) p = true) ∨ ∃ i,hit (L i) p) : False := by
  apply physical (pt k) (edgeRow k) L law
  intro j
  rcases cover (pt k j) (board k j) with ⟨s,hs⟩|h
  · rw [avoidBank k s j] at hs
    contradiction
  · exact h
end TorusCrown10007

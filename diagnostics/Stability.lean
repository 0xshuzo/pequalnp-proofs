import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.Stability
set_option maxHeartbeats 0
set_option maxRecDepth 20000
abbrev E := Fin 45
abbrev R := Fin 1024
def graph : Finset E := {3,4,9,13,17,21,24,28,34,36,37,40,41,43}
def masks : Array Nat := #[3,5,9,17,33,65,129,257,513,6,10,18,34,66,130,258,514,12,20,36,68,132,260,516,24,40,72,136,264,520,48,80,144,272,528,96,160,288,544,192,320,576,384,640,768]
def pairRow (e : E) : R := Fin.ofNat 1024 masks[e.val]!
def hit (r : R) (e : E) : Prop := r.val &&& masks[e.val]! = masks[e.val]!
instance (r : R) (e : E) : Decidable (hit r e) := inferInstanceAs (Decidable (_ = _))
def val (H : Finset E) (r : R) := ∃ e ∈ H, hit r e
instance (H : Finset E) (r : R) : Decidable (val H r) := inferInstanceAs (Decidable (∃ e∈H,hit r e))
def err (H : Finset E) : Finset R := Finset.univ.filter fun r => decide (val H r) != decide (val graph r)
theorem mismatch (H : Finset E) (r : R) : r ∈ err H ↔ ¬ (val H r ↔ val graph r) := by
  by_cases a : val H r <;> by_cases b : val graph r <;> simp [err,a,b]
theorem justPair : ∀ i j : E, hit (pairRow i) j ↔ i=j := by decide +kernel
theorem pairVal (H : Finset E) (i : E) : val H (pairRow i) ↔ i∈H := by
  constructor
  · rintro ⟨j,hj,h⟩
    exact (justPair i j).mp h ▸ hj
  · intro h
    exact ⟨i,h,(justPair i i).mpr rfl⟩
def addedTable : Array (Finset R) := #[{3,11,131,139,259,387,515,523,771},{5,69,261,517,773},{9,11,73,137,139,201,521,523},∅,∅,{65,69,73,193,201},{129,131,137,139,193,201,385,387},{257,259,261,385,387,769,771,773},{513,515,517,521,523,769,771,773},∅,{10,11,42,138,139,522,523,554},{18,50,146,274,402},{34,42,50,546,554},∅,{130,131,138,139,146,386,387,402},{258,259,274,386,387,402,770,771},{514,515,522,523,546,554,770,771},∅,{20,52,84,116,276},{36,52,100,116,548},{68,69,84,100,116},∅,{260,261,276,772,773},{516,517,548,772,773},∅,{40,42,104,552,554},{72,73,104,200,201},{136,137,138,139,200,201},∅,{520,521,522,523,552,554},{48,50,52,112,116},{80,84,112,116,208},{144,146,208,400,402},{272,274,276,400,402},∅,{96,100,104,112,116},∅,∅,{544,546,548,552,554},{192,193,200,201,208},∅,∅,{384,385,386,387,400,402},∅,{768,769,770,771,772,773}]
def removedTable : Array (Finset R) := #[∅,∅,∅,{17,19,21,81,85,145,147,209,273,275,277,401,403},{33,35,37,41,43,97,101,105,545,547,549,553,555},∅,∅,∅,∅,{6,7,22,38,54,262,263,278,518,519,550,774,775},∅,∅,∅,{66,67,74,75,82,98,106,114,194,195,202,203,210},∅,∅,∅,{12,13,44,76,77,108,524,525,556},∅,∅,∅,{132,133,148,196,197,212,388,389,404},∅,∅,{24,26,56,58,88,120,152,154,216},∅,∅,∅,{264,265,266,267,392,393,394,395,776,777,778,779},∅,∅,∅,∅,∅,{528,530,532,560,562,564,784,786,788},∅,{160,162,168,170,176,178,224,232,240},{288,290,292,304,306,308,800,802,804},∅,∅,{320,321,324,325,336,340,448,449,464},{576,577,580,581,584,585,608,612,616},∅,{640,641,642,643,648,649,650,651,896,897,898,899},∅]
def added (e : E) : Finset R := addedTable[e.val]!
def removed (e : E) : Finset R := removedTable[e.val]!
theorem a_size : ∀ e : E, e ∉ graph → 5 ≤ (added e).card := by decide +kernel
theorem d_size : ∀ e : E, e ∈ graph → 9 ≤ (removed e).card := by decide +kernel
theorem a_rows : ∀ e : E, ∀ r ∈ added e, hit r e ∧ ¬val graph r := by decide +kernel
theorem d_rows : ∀ e : E, ∀ r ∈ removed e, val graph r ∧ ∀ j ∈ graph, hit r j → e=j := by decide +kernel
theorem added_error {H : Finset E} {e : E} (h : e∈H) : added e ⊆ err H := by
  intro r hr
  obtain ⟨a,b⟩ := a_rows e r hr
  exact (mismatch H r).mpr fun eq => b (eq.mp ⟨e,h,a⟩)
theorem removed_error {H : Finset E} {e : E} (sub : H⊆graph) (h : e∉H) : removed e ⊆ err H := by
  intro r hr
  obtain ⟨a,b⟩ := d_rows e r hr
  apply (mismatch H r).mpr
  intro eq
  obtain ⟨j,hj,z⟩ := eq.mpr a
  exact h ((b j (sub hj) z) ▸ hj)

theorem distance {H : Finset E} (diff : H≠graph) : 5 ≤ (err H).card := by
  classical
  by_cases sub : H ⊆ graph
  · have off : ∃ e∈graph,e∉H := by
      by_contra! h
      exact diff (Finset.Subset.antisymm sub h)
    obtain ⟨e,he,abs⟩ := off
    have := (d_size e he).trans (Finset.card_le_card (removed_error sub abs))
    omega
  · have off : ∃ e∈H,e∉graph := by simpa [Finset.subset_iff] using sub
    obtain ⟨e,he,abs⟩ := off
    exact (a_size _ abs).trans (Finset.card_le_card (added_error he))

theorem equality_shape {H : Finset E} (exactFive : (err H).card = 5) :
    ∃ e ∉ graph, H=insert e graph ∧ (added e).card=5 := by
  classical
  have nsub : ¬ H⊆graph := by
    intro sub
    by_cases eq : H=graph
    · subst H
      simp [err] at exactFive
    · have off : ∃ e∈graph,e∉H := by
        by_contra! h
        exact eq (Finset.Subset.antisymm sub h)
      obtain ⟨e,he,abs⟩ := off
      have := (d_size e he).trans (Finset.card_le_card (removed_error sub abs))
      omega
  obtain ⟨e,he,abs⟩ : ∃ e∈H,e∉graph := by simpa [Finset.subset_iff] using nsub
  have le := a_size e abs
  have sub := added_error he
  have cem : (added e).card=5 := by have := Finset.card_le_card sub; omega
  have same : added e = err H := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨e,abs,?_,cem⟩
  ext j
  by_cases je : j=e
  · subst j
    simp [he]
  · have outside : pairRow j ∉ err H := by
      intro bad
      have hr : pairRow j ∈ added e := same.symm ▸ bad
      exact je ((justPair j e).mp (a_rows e _ hr).1)
    have agree := (mismatch H (pairRow j)).not.mp outside
    simpa [pairVal,je] using (not_not.mp agree)
end PEqualNP.Outside.L_meta_9755.Stability

import PEqualNP.Defs

namespace CoverFlow
open Finset PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]
abbrev C (V : Type) := Clause V

/-- A trimmed physical DAG with oriented pivot parents. True values of shadow are the
satisfied lines in a fixed partial assignment; tainted additionally marks the satisfied
subcircuits which have a path from an unsatisfied ancestor. -/
structure Chart (V : Type) [DecidableEq V] (n : Nat) where
  label : Fin n → C V
  step : Fin n → Prop
  pos : Fin n → Fin n
  neg : Fin n → Fin n
  pivot : Fin n → V
  shadow : Fin n → Prop
  tainted : Fin n → Prop
  law : ∀ j, step j → label j =
    (label (pos j)).erase (pivot j,true) ∪ (label (neg j)).erase (pivot j,false)
  posPivot : ∀ j, step j → (pivot j,true) ∈ label (pos j)
  negPivot : ∀ j, step j → (pivot j,false) ∈ label (neg j)
  posOld : ∀ j, step j → (pos j).val < j.val
  negOld : ∀ j, step j → (neg j).val < j.val
  raw : ∀ j, ¬step j → shadow j → ¬tainted j
  inherited : ∀ j, step j → shadow j →
    (tainted j ↔ (¬shadow (pos j) ∨ tainted (pos j)) ∨ (¬shadow (neg j) ∨ tainted (neg j)))
  live : ∀ i, shadow i → ∃ j, step j ∧ (pos j=i ∨ neg j=i)

namespace Chart

variable {n : Nat} (G : Chart V n)
def openSide (i : Fin n) := ¬G.shadow i ∨ G.tainted i
def paid (j : Fin n) := G.step j ∧
  ((G.shadow j ∧ G.openSide (G.pos j) ∧ G.openSide (G.neg j)) ∨
   (¬G.shadow j ∧ ((G.shadow (G.pos j) ∧ G.tainted (G.pos j)) ∨
                   (G.shadow (G.neg j) ∧ G.tainted (G.neg j)))))

theorem pure_positive {K : Finset V}
    (rawSafe : ∀ i, ¬G.step i → G.shadow i → ∀ v∈K, (v,true) ∉ G.label i)
    (i : Fin n) (si : G.shadow i) (ti : ¬G.tainted i) :
    ∀ v∈K, (v,true) ∉ G.label i := by
  classical
  have aux : ∀ t : Nat, ∀ u : Fin n, u.val=t → G.shadow u → ¬G.tainted u →
      ∀ v∈K, (v,true) ∉ G.label u := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro u hu su tu
      by_cases d : G.step u
      · have a : ¬G.openSide (G.pos u) := fun hx => tu ((G.inherited u d su).mpr (Or.inl hx))
        have b : ¬G.openSide (G.neg u) := fun hx => tu ((G.inherited u d su).mpr (Or.inr hx))
        simp only [openSide,not_or,not_not] at a b
        intro v hv mem
        rw [G.law u d] at mem
        rcases Finset.mem_union.mp mem with z|z
        · exact ih _ (by simpa [←hu] using G.posOld u d) _ rfl a.1 a.2 v hv (Finset.mem_erase.mp z).2
        · exact ih _ (by simpa [←hu] using G.negOld u d) _ rfl b.1 b.2 v hv (Finset.mem_erase.mp z).2
      · exact rawSafe u d su
  exact aux i.val i rfl si ti

theorem survive {j i : Fin n} (step : G.step j) (edge : G.pos j=i ∨ G.neg j=i)
    {v : V} (mem : (v,false) ∈ G.label i) (hne : G.pivot j ≠ v) :
    (v,false) ∈ G.label j := by
  rw [G.law j step]
  rcases edge with e|e
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, by simpa [e] using mem⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_erase.mpr
    exact ⟨fun h => hne (congrArg Prod.fst h).symm, by simpa [e] using mem⟩

/-- Each protected negative collision must meet the pivot cover consisting of the
two-open-parent joins and the tainted exits. All other joins may be freely reused. -/
theorem hit {K : Finset V}
    (rawSafe : ∀ i, ¬G.step i → G.shadow i → ∀ v∈K, (v,true) ∉ G.label i)
    (marks : ∀ i, ∀ v∈K, (v,false) ∈ G.label i → G.shadow i)
    {a b : V} (ak : a∈K) (bk : b∈K) (ab : a≠b) (s : Fin n)
    (source : G.label s = {(a,false),(b,false)}) :
    ∃ j, G.paid j ∧ (G.pivot j=a ∨ G.pivot j=b) := by
  classical
  by_contra missed
  have avoid : ∀ j, G.paid j → G.pivot j≠a ∧ G.pivot j≠b := by
    intro j hj
    exact ⟨fun ha=>missed ⟨j,hj,Or.inl ha⟩,fun hb=>missed ⟨j,hj,Or.inr hb⟩⟩
  have blocked : ∀ (v : V), v∈K → (v=a ∨ v=b) → ∀ (i : Fin n),
      G.tainted i → (v,false) ∉ G.label i := by
    intro v vk endpoints
    have recu : ∀ t : Nat, ∀ (i : Fin n), n-i.val=t → G.tainted i → (v,false) ∉ G.label i := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro i ht ti mi
        have si := marks i v vk mi
        obtain ⟨j,d,edge⟩ := G.live i si
        have later : i.val < j.val := by
          rcases edge with e|e
          · simpa [e] using G.posOld j d
          · simpa [e] using G.negOld j d
        have lower : n-j.val < t := by omega
        by_cases sj : G.shadow j
        · have tx : G.tainted j := (G.inherited j d sj).mpr (by
            rcases edge with e|e
            · exact Or.inl (Or.inr (by simpa [e] using ti))
            · exact Or.inr (Or.inr (by simpa [e] using ti)))
          apply ih _ lower j rfl tx
          by_cases ne : G.pivot j=v
          · rcases edge with e|e
            · rw [G.law j d]
              exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp,by simpa [e] using mi⟩)
            · have pm : (v,true) ∈ G.label (G.pos j) := by simpa [ne] using G.posPivot j d
              have op : G.openSide (G.pos j) := by
                by_contra hn
                simp only [openSide,not_or,not_not] at hn
                exact G.pure_positive rawSafe _ hn.1 hn.2 v vk pm
              have pd : G.paid j := ⟨d,Or.inl ⟨sj,op,Or.inr (by simpa [e] using ti)⟩⟩
              rcases endpoints with h|h
              · exact False.elim ((avoid j pd).1 (ne.trans h))
              · exact False.elim ((avoid j pd).2 (ne.trans h))
          · exact G.survive d edge mi ne
        · have pd : G.paid j := ⟨d,Or.inr ⟨sj,by
            rcases edge with e|e
            · exact Or.inl (by simpa [e] using And.intro si ti)
            · exact Or.inr (by simpa [e] using And.intro si ti)⟩⟩
          have ne : G.pivot j ≠ v := by
            rcases endpoints with h|h
            · simpa [h] using (avoid j pd).1
            · simpa [h] using (avoid j pd).2
          exact sj (marks j v vk (G.survive d edge mi ne))
    exact fun i => recu _ i rfl
  have ma : (a,false)∈G.label s := by simp [source]
  have mb : (b,false)∈G.label s := by simp [source]
  obtain ⟨j,d,edge⟩ := G.live s (marks s a ak ma)
  have neg : G.neg j=s := by
    rcases edge with e|e
    · have p := G.posPivot j d
      simp [e,source] at p
    · exact e
  have p := G.negPivot j d
  rw [neg,source] at p
  have pick : G.pivot j=a ∨ G.pivot j=b := by simpa using p
  have op : G.openSide (G.pos j) := by
    by_contra hn
    simp only [openSide,not_or,not_not] at hn
    have k : G.pivot j∈K := pick.elim (fun e=>by simpa [e] using ak) (fun e=>by simpa [e] using bk)
    exact G.pure_positive rawSafe _ hn.1 hn.2 _ k (G.posPivot j d)
  rcases pick with pa|pb
  · have m := G.survive d (Or.inr neg) mb (fun e=>ab (pa.symm.trans e))
    exact blocked b bk (Or.inr rfl) j ((G.inherited j d (marks j b bk m)).mpr (Or.inl op)) m
  · have m := G.survive d (Or.inr neg) ma (fun e=>ab (e.symm.trans pb))
    exact blocked a ak (Or.inl rfl) j ((G.inherited j d (marks j a ak m)).mpr (Or.inl op)) m

end Chart
end CoverFlow

import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8259_aux.Cut
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (x : List Bool) : List Bool := (Circuit.mk gs 0).wires x
def value (g : Gate) (z : List Bool) := g.op.eval (g.inputs.map (fun i => z.getD i false))

lemma run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x = run gs (x ++ [value g x]) := rfl
lemma run_append (pre post : List Gate) (x : List Bool) :
    run (pre++post) x = run post (run pre x) := by simp [run,Circuit.wires,List.foldl_append]
lemma run_length (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run,Circuit.wires]
  | cons g gs ih =>
    rw [run_cons,ih]
    simp
    omega

lemma append_wire (x y t : List Bool) (size : x.length = y.length) (i : ℕ)
    (same : i < x.length → x.getD i false = y.getD i false) :
    (x++t).getD i false = (y++t).getD i false := by
  by_cases h : i < x.length
  · have h' : i < y.length := size ▸ h
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,h,h'] using same h
  · have h' : ¬ i < y.length := size ▸ h
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,h,h',size]

lemma commonSuffix (gs : List Gate) (x y : List Bool) (size : x.length = y.length)
    (same : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < x.length → x.getD i false = y.getD i false)
    (t : List Bool) :
    ∃ u, run gs (x++t) = x++u ∧ run gs (y++t) = y++u := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    have e : value g (x++t) = value g (y++t) := by
      unfold value
      apply congrArg _
      apply List.map_congr_left
      intro i hi
      exact append_wire x y t size i (same g (by simp) i hi)
    obtain ⟨u,a,b⟩ := ih (fun h hh => same h (List.mem_cons_of_mem g hh)) (t++[value g (x++t)])
    refine ⟨u,?_,?_⟩
    · simpa only [run_cons,List.append_assoc] using a
    · rw [run_cons,←e]
      simpa only [List.append_assoc] using b

lemma baseRead (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i<x.length) :
    (run gs x).getD i false = x.getD i false := by
  obtain ⟨v,h,_⟩ := commonSuffix gs x x rfl (by simp) []
  simp only [List.append_nil] at h
  rw [h]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,hi]

def observed (tail : List Gate) (output i : ℕ) : Prop := i = output ∨ ∃ g ∈ tail, i ∈ g.inputs

lemma suffixOutput (tail : List Gate) (output : ℕ) (x y : List Bool) (sz : x.length=y.length)
    (agree : ∀ i, observed tail output i → i<x.length → x.getD i false = y.getD i false) :
    (run tail x).getD output false = (run tail y).getD output false := by
  obtain ⟨v,h,j⟩ := commonSuffix tail x y sz (fun g hg i hi => agree i (.inr ⟨g,hg,hi⟩)) []
  simp only [List.append_nil] at h j
  rw [h,j]
  exact append_wire _ _ _ sz output (agree output (.inl rfl))

/-- For a row and a probe, variation of the probe is invisible to the prefix.
    Variation of a row can enter the suffix only through the finite interface Q. -/
theorem profile {Row Col : Type} (pre post : List Gate) (output n : ℕ)
    (raw : Row → Col → List Bool) (blank : Row → List Bool) (Q : Finset ℕ)
    (len : ∀ r t, (raw r t).length=n) (base : ∀ r, (blank r).length=n)
    (early : ∀ r t g, g ∈ pre → ∀ i ∈ g.inputs, i < n → (raw r t).getD i false = (blank r).getD i false)
    (coded : ∀ r t i, i ∈ Q → i < n → (raw r t).getD i false = (blank r).getD i false)
    (later : ∀ r s t i, observed post output i → i ∉ Q → i < n →
      (raw r t).getD i false = (raw s t).getD i false)
    (exhaust : ∀ i, observed post output i → n ≤ i → i < n + pre.length → i ∈ Q) :
    let code := fun r (i : Q) => (run pre (blank r)).getD i.val false
    ∀ r s, code r = code s → ∀ t,
      (Circuit.mk (pre++post) output).eval (raw r t) =
      (Circuit.mk (pre++post) output).eval (raw s t) := by
  dsimp only
  intro r s eq t
  have stable (z : Row) (i : ℕ) (hi : i ∈ Q) :
      (run pre (raw z t)).getD i false = (run pre (blank z)).getD i false := by
    have sz : (raw z t).length=(blank z).length := (len z t).trans (base z).symm
    obtain ⟨v,h,j⟩ := commonSuffix pre (raw z t) (blank z) sz
      (fun g hg k hk e => early z t g hg k hk (by simpa [len] using e)) []
    simp only [List.append_nil] at h j
    rw [h,j]
    exact append_wire _ _ _ sz i (fun e => coded z t i hi (by simpa [len] using e))
  change (run (pre++post) (raw r t)).getD output false = (run (pre++post) (raw s t)).getD output false
  rw [run_append,run_append]
  apply suffixOutput _ _ _ _ (by simp [run_length,len])
  intro i hi bound
  by_cases iQ : i ∈ Q
  · exact (stable r i iQ).trans ((congrFun eq (⟨i,iQ⟩ : Q)).trans (stable s i iQ).symm)
  · have hn : i < n := by
      by_contra h
      apply iQ
      exact exhaust i hi (by omega) (by simpa [run_length,len] using bound)
    rw [baseRead _ _ _ (by simpa [len] using hn),baseRead _ _ _ (by simpa [len] using hn)]
    exact later r s t i hi iQ hn

end PEqualNP.Outside.L_meta_8259_aux.Cut

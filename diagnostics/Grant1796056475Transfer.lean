import PEqualNP.Defs
namespace PEqualNP.Outside.Grant1796056475Pin.Shrink

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def route (n m : Nat) (π : Nat → Nat) (wire : Nat) : Nat :=
  if wire<n then π wire else wire-n+m

def replace (n m : Nat) (π : Nat → Nat) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (route n m π)⟩

def Rel (n m : Nat) (π : Nat → Nat) (a b : List Bool) : Prop :=
  n ≤ a.length ∧ b.length+n=a.length+m ∧ ∀ t, b.getD (route n m π t) false=a.getD t false

theorem step_rel {n m S : Nat} {π : Nat → Nat} (valid : ∀ i<n, π i<m ∨ π i=S)
    {a b : List Bool} (rel : Rel n m π a b) (bound : b.length < S) (g : Gate) :
    Rel n m π (step a g) (step b (replace n m π g)) := by
  obtain ⟨ha,hb,hh⟩ := rel
  have hv : (replace n m π g).op.eval ((replace n m π g).inputs.map fun i => b.getD i false) =
      g.op.eval (g.inputs.map fun i => a.getD i false) := by
    simp only [replace,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact hh i
  refine ⟨by simp [step]; omega,by simp [step]; omega,?_⟩
  intro t
  simp only [step,hv]
  rcases Nat.lt_trichotomy t a.length with h|h|h
  · rw [List.getD_append _ _ _ _ h]
    have loc : route n m π t < b.length ∨ route n m π t = S := by
      by_cases small : t<n
      · rw [route,if_pos small]
        rcases valid t small with hv|hv
        · exact Or.inl (by omega)
        · exact Or.inr hv
      · exact Or.inl (by simp [route,small]; omega)
    rcases loc with l|l
    · rw [List.getD_append _ _ _ _ l]; exact hh t
    · have k := hh t
      rw [l,List.getD_eq_default _ _ (by omega)] at k
      rw [l,List.getD_eq_default _ _ (by simp; omega)]
      exact k
  · have loc : route n m π t = b.length := by
      rw [route,if_neg (by omega)]; omega
    rw [loc,h]
    simp
  · have loc : b.length+1 ≤ route n m π t := by
      rw [route,if_neg (by omega)]; omega
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem fold_rel {n m S : Nat} {π : Nat → Nat} (valid : ∀ i<n, π i<m ∨ π i=S) (gs : List Gate) :
    ∀ (a b : List Bool), Rel n m π a b → b.length+gs.length≤S →
      Rel n m π (gs.foldl step a) ((gs.map (replace n m π)).foldl step b) := by
  induction gs with
  | nil => intro a b h _; exact h
  | cons g gs ih =>
    intro a b h bound
    simp only [List.length_cons] at bound
    apply ih
    · exact step_rel valid h (by omega) g
    · simp [step]; omega

def reduced (n m : Nat) (π : Nat → Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (replace n m π),route n m π C.output⟩

theorem cost (n m : Nat) (π : Nat → Nat) (C : Circuit) : (reduced n m π C).size = C.size := by
  simp [Circuit.size,reduced]

theorem mono (n m : Nat) (π : Nat → Nat) {C : Circuit} (hm : Monotone2 C) :
    Monotone2 (reduced n m π C) := by
  intro g hg
  change g ∈ C.gates.map (replace n m π) at hg
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hg
  simpa [replace] using hm old ho

theorem evaluation {n m S : Nat} (π : Nat → Nat) (valid : ∀ i<n, π i<m ∨ π i=S)
    (C : Circuit) (cover : m+C.gates.length ≤ S) (a b : List Bool)
    (la : a.length=n) (lb : b.length=m)
    (hr : ∀ i<n, a.getD i false = b.getD (π i) false) :
    (reduced n m π C).eval b = C.eval a := by
  have r : Rel n m π a b := by
    refine ⟨by omega,by omega,?_⟩
    intro t
    by_cases h : t<n
    · simpa [route,h] using (hr t h).symm
    · rw [route,if_neg h,List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
  exact (fold_rel valid C.gates a b r (by omega)).2.2 C.output

end PEqualNP.Outside.Grant1796056475Pin.Shrink
namespace PEqualNP.Outside.Grant1796056475Transfer
open PEqualNP.CircuitLowerBounds
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    change wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) = _
    rw [ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

def run : List Gate → ℕ → (ℕ → Bool) → ℕ → Bool
  | [], _, x => x
  | g :: gs, t, x => run gs (t + 1) (Function.update x t (g.op.eval (g.inputs.map x)))

theorem run_eq (gs : List Gate) : ∀ w : List Bool, ∀ i,
    (wiresFrom gs w).getD i false = run gs w.length (fun j => w.getD j false) i := by
  induction gs with
  | nil => intro w i; rfl
  | cons g gs ih =>
    intro w i
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD i false = _
    rw [ih, List.length_append, List.length_singleton, run]
    congr 2; funext j
    rw [getD_snoc, Function.update_apply]

def Depends (F:(Nat→Bool)→Bool) (K:Finset Nat) := ∀x y, (∀i∈K,x i=y i)→F x=F y
theorem own (n o:Nat) (gs:List Gate) (hh:∀g∈gs,g.inputs.length≤2):
    ∃ K:Finset Nat, K.card≤1+gs.length ∧ Depends (fun x=>run gs n x o) K := by
  induction gs generalizing n with
  | nil => exact ⟨{o},by simp,fun x y h=>h o (by simp)⟩
  | cons g gs ih =>
    obtain ⟨K,hK,dep⟩ := ih (n+1) (fun u hu=>hh u (by simp [hu]))
    by_cases hn:n∈K
    · refine ⟨K.erase n∪g.inputs.toFinset,?_,?_⟩
      · have h1:=Finset.card_union_le (K.erase n) g.inputs.toFinset
        have h2:=Finset.card_erase_of_mem hn
        have h3:=List.toFinset_card_le g.inputs
        have h4:=hh g (by simp)
        have h5:=Finset.card_pos.mpr ⟨n,hn⟩
        simp only [List.length_cons];omega
      · intro x y eqn
        apply dep
        intro i hi
        by_cases t:i=n
        · subst i
          simp only [Function.update_self]
          have eqm : g.inputs.map x = g.inputs.map y := by
            apply List.ext_getElem
            · simp
            · intro j hj hj'
              simp only [List.getElem_map]
              exact eqn _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)))
          rw [eqm]
        · simpa only [Function.update_of_ne t] using eqn i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨t,hi⟩))
    · refine ⟨K,by simp only [List.length_cons];omega,?_⟩
      intro x y e
      apply dep
      intro i hi
      have ne:i≠n:=fun t=>hn (t ▸ hi)
      simpa only [Function.update_of_ne ne] using e i hi

theorem circuitDepends (C:Circuit) (hm:PEqualNP.MetaComplexity.Monotone2 C) (n:Nat) :
  ∃ K:Finset Nat, K.card≤1+C.size ∧ ∀ a b:List Bool,a.length=n→b.length=n→
  (∀ w∈K,a.getD w false=b.getD w false)→C.eval a=C.eval b := by
  obtain ⟨K,hK,dep⟩:=own n C.output C.gates (fun g h=>(hm g h).2)
  refine ⟨K,hK,?_⟩
  intro a b ha hb e
  change (wiresFrom C.gates a).getD C.output false=(wiresFrom C.gates b).getD C.output false
  rw [run_eq,run_eq,ha,hb]
  exact dep _ _ e

private def fict (n:Nat) (π:Nat→Nat) (b:List Bool) : List Bool :=
  List.ofFn (fun i:Fin n=>b.getD (π i.val) false)

private theorem fict_read {n i:Nat} (h:i<n) (π:Nat→Nat) (b:List Bool) :
    (fict n π b).getD i false=b.getD (π i) false := by
  simp only [fict,List.getD_eq_getElem?_getD,List.getElem?_ofFn,h,dif_pos,Option.getD_some]

open PEqualNP.Outside.Grant1796056475Pin
open PEqualNP.MetaComplexity
theorem circuitProjection {I:Type} (C:Circuit) (hm:Monotone2 C) (K:Finset Nat)
    (dep:∀ a b:List Bool,a.length=78→b.length=78→
      (∀ w∈K,a.getD w false=b.getD w false)→C.eval a=C.eval b)
    (a b:I→List Bool) (la:∀i,(a i).length=78) (lb:∀i,(b i).length=10)
    (π:Nat→Nat) (valid:∀w<78,π w<10 ∨ π w=10+C.size)
    (agreement:∀ i w,w∈K→w<78→(a i).getD w false=(b i).getD (π w) false) :
    ∃ D:Circuit,Monotone2 D ∧ D.size=C.size ∧ ∀ i,D.eval (b i)=C.eval (a i) := by
  let D:=Shrink.reduced 78 10 π C
  refine ⟨D,Shrink.mono 78 10 π hm,Shrink.cost 78 10 π C,?_⟩
  intro i
  have l:(fict 78 π (b i)).length=78:=List.length_ofFn
  have e:=Shrink.evaluation (n:=78) (m:=10) (S:=10+C.size) π valid C (Nat.le_refl _)
        (fict 78 π (b i)) (b i) l (lb i) (fun j hj=>fict_read hj π (b i))
  apply e.trans
  apply dep _ _ l (la i)
  intro w hw
  by_cases small:w<78
  · exact (fict_read small π (b i)).trans (agreement i w hw small).symm
  · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by have:=la i;omega)]
end PEqualNP.Outside.Grant1796056475Transfer

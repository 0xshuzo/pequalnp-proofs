import PEqualNP.Defs

namespace PEqualNP.Outside.Grant136590
namespace PendantHelpers.PermInputs

theorem zzb {α : Type} (L : List α) (s d : α) : (L++[s]).getD L.length d=s := by simp


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m:ℕ) (π:Fin n → Fin m) (w:ℕ):ℕ:=
  if h:w < n then (π ⟨w,h⟩ :ℕ) else w - n + m

def relGate (n m:ℕ) (π:Fin n → Fin m) (g:Gate):Gate:=
  ⟨g.op,g.inputs.map (wmap n m π)⟩

def relabel (n m:ℕ) (π:Fin n → Fin m) (C:Circuit):Circuit:=
  ⟨C.gates.map (relGate n m π),wmap n m π C.output⟩

def step (w:List Bool) (g:Gate):List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]

def Rel (n m:ℕ) (π:Fin n → Fin m) (W W':List Bool):Prop:=
  n ≤ W.length ∧ W'.length + n=W.length + m ∧
    ∀ w:ℕ,W'.getD (wmap n m π w) false=W.getD w false

theorem rel_step (n m:ℕ) (π:Fin n → Fin m) (W W':List Bool) (g:Gate)
    (h:Rel n m π W W'):Rel n m π (step W g) (step W' (relGate n m π g)):=by
  obtain ⟨h1,h2,h3⟩ :=h
  have hv:(relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i=> W'.getD i false)
      =g.op.eval (g.inputs.map fun i=> W.getD i false):=by
    simp only [relGate,List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega,by simp [step]; omega, ?_⟩
  intro w
  simp only [step,hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt:wmap n m π w < W'.length:=by
      unfold wmap
      split
      · have:=(π ⟨w,by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he:wmap n m π w=W'.length:=by
      unfold wmap
      split
      · omega
      · omega
    rw [he,hw,zzb,zzb]
  · have hge:W'.length + 1 ≤ wmap n m π w:=by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m:ℕ) (π:Fin n → Fin m) (gs:List Gate):
    ∀ W W':List Bool,Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W'):=by
  induction gs with
  | nil=> intro W W' h; exact h
  | cons g gs ih=>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m:ℕ) (π:Fin n → Fin m) (x:Fin m → Bool):
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
  refine ⟨by simp,by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp),List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m:ℕ} (π:Fin n → Fin m) (h:(Fin n → Bool) → Bool) (s:ℕ)
    (hc:HasCircuitSize n h s):HasCircuitSize m (fun x=> h (x ∘ π)) s:=by
  obtain ⟨C,ok,hsz,hev⟩ :=hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩ :=List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1,by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel,Circuit.size] using hsz
  · intro x
    show _=h (x ∘ π)
    rw [← hev (x ∘ π)]
    have:=(rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PendantHelpers.PermInputs
def targetG (x : Fin 10 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 6) || (x 2 && x 5) || (x 3 && x 8) || (x 3 && x 9) || (x 4 && x 7) || (x 4 && x 9) || (x 5 && x 6) || (x 5 && x 8) || (x 6 && x 7) || (x 7 && x 9) || (x 8 && x 9)


open PEqualNP.MetaComplexity
def face (i : Fin 10) (b : Bool) (x : Fin 10 → Bool) := targetG (Function.update x i b)
theorem zero15 (donor : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 9 (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 1 && x 8) || (x 2 && x 8) || (x 5 && x 8) || (x 6 && x 8)) t → 15 ≤ t) (t : Nat) (hc : HasCircuitSize 10 (face 0 false) t) : 15 ≤ t := by
  let pi : Fin 10 → Fin 9 := ![0,3,4,2,5,0,7,1,6,8]
  let base : (Fin 9 → Bool) → Bool := fun x : Fin 9 → Bool => (x 0 && x 4) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 1 && x 8) || (x 2 && x 8) || (x 5 && x 8) || (x 6 && x 8)
  have h := PendantHelpers.PermInputs.relabel_size pi (face 0 false) t hc
  have eq : (fun x : Fin 9 → Bool => face 0 false (x ∘ pi)) = base := by
    funext x
    exact (by decide +kernel : ∀ y : Fin 9 → Bool, face 0 false (y ∘ pi) = base y) x
  rw [eq] at h
  exact donor t h

theorem sharp (donor : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 9 (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 1 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 1 && x 8) || (x 2 && x 8) || (x 5 && x 8) || (x 6 && x 8)) t → 15 ≤ t)
    (reach : ∃ i : Fin 10, (i=0 ∨ i=1 ∨ i=2) ∧
       ((∃ s, s+3≤17 ∧ HasCircuitSize 10 (face i false) s) ∨
        (∃ s, s+4≤17 ∧ HasCircuitSize 10 (face i true) s)))
    (f1 : ∀ s, HasCircuitSize 10 (face 1 false) s → 15≤s)
    (f2 : ∀ s, HasCircuitSize 10 (face 2 false) s → 15≤s)
    (t0 : ∀ s, HasCircuitSize 10 (face 0 true) s → 14≤s)
    (t1 : ∀ s, HasCircuitSize 10 (face 1 true) s → 13≤s)
    (t2 : ∀ s, HasCircuitSize 10 (face 2 true) s → 13≤s) :
    HasCircuitSize 10 (face 1 true) 13 ∨ HasCircuitSize 10 (face 2 true) 13 := by
  obtain ⟨i,hi,h⟩ := reach
  rcases hi with rfl | rfl | rfl
  · rcases h with ⟨s,hs,hh⟩ | ⟨s,hs,hh⟩
    · have := zero15 donor s hh
      omega
    · have := t0 s hh
      omega
  · rcases h with ⟨s,hs,hh⟩ | ⟨s,hs,hh⟩
    · have := f1 s hh
      omega
    · have := t1 s hh
      have e : s=13 := by omega
      exact Or.inl (e ▸ hh)
  · rcases h with ⟨s,hs,hh⟩ | ⟨s,hs,hh⟩
    · have := f2 s hh
      omega
    · have := t2 s hh
      have e : s=13 := by omega
      exact Or.inr (e ▸ hh)
end PEqualNP.Outside.Grant136590

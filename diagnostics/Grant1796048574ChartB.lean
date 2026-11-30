import PEqualNP.Defs
-- Physical arity rewrite derived from pinned L_meta_5670, PermInputs.
namespace Perm8953
private theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) :
    (L ++ [S]).getD L.length d = S := by simp


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

 

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

 
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

 
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

 
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

 
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

 
theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

 
end Perm8953
namespace Active8953
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

variable {m n : Nat}
def Lift (i : Fin m → Fin n) (f : (Fin m → Bool) → Bool) (x : Fin n → Bool) := f (x ∘ i)
def pin2 {k : Nat} (a b : Fin k) (x : Fin k → Bool) :=
  Function.update (Function.update x a false) b false

theorem samePrice (i : Fin m → Fin n) (r : Fin n → Fin m) (hr : Function.LeftInverse r i)
    (f : (Fin m → Bool) → Bool) (s : Nat) :
    HasCircuitSize n (Lift i f) s ↔ HasCircuitSize m f s := by
  constructor
  · intro h
    have red := Perm8953.relabel_size r (Lift i f) s h
    have eqn : (fun x : Fin m → Bool => Lift i f (x ∘ r)) = f := by
      funext x
      unfold Lift
      congr 1
      funext a
      exact congrArg x (hr a)
    rwa [eqn] at red
  · exact Perm8953.relabel_size i f s

theorem pinsCommute (i : Fin m → Fin n) (hi : Function.Injective i) (a b : Fin m)
    (x : Fin n → Bool) : pin2 (i a) (i b) x ∘ i = pin2 a b (x ∘ i) := by
  funext j
  by_cases jb : j=b
  · subst j
    simp [pin2]
  by_cases ja : j=a
  · subst j
    have ij : i a ≠ i b := fun e => jb (hi e)
    simp [pin2,jb,ij]
  · have jia : i j ≠ i a := fun e => ja (hi e)
    have jib : i j ≠ i b := fun e => jb (hi e)
    simp [pin2,ja,jb,jia,jib]

def saves {k : Nat} (H : SimpleGraph (Fin k)) (f : (Fin k → Bool) → Bool) (s : Nat) :=
  ∃ a b, H.Adj a b ∧ ∃ t, t + 7 ≤ s ∧ HasCircuitSize k (fun x => f (pin2 a b x)) t

theorem core (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (i : Fin m → Fin n) (r : Fin n → Fin m) (hr : Function.LeftInverse r i)
    (edges : ∀ a b, H.Adj a b ↔ G.Adj (i a) (i b))
    (onto : ∀ a b, G.Adj a b → ∃ u v, i u = a ∧ i v = b) (s : Nat) :
    (HasCircuitSize n (graphFun G ∅) s ↔ HasCircuitSize m (graphFun H ∅) s) ∧
    (saves G (graphFun G ∅) s ↔ saves H (graphFun H ∅) s) := by
  have src (x : Fin n → Bool) : graphFun G ∅ x=true ↔ ∃ a b,G.Adj a b ∧ x a=true ∧ x b=true := by
    simp [graphFun]
  have dst (x : Fin m → Bool) : graphFun H ∅ x=true ↔ ∃ a b,H.Adj a b ∧ x a=true ∧ x b=true := by
    simp [graphFun]
  have same : graphFun G ∅ = Lift i (graphFun H ∅) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [src]
    change _ ↔ graphFun H ∅ (x ∘ i)=true
    rw [dst]
    constructor
    · rintro ⟨a,b,h,ha,hb⟩
      obtain ⟨u,v,rfl,rfl⟩ := onto a b h
      exact ⟨u,v,(edges u v).mpr h,ha,hb⟩
    · rintro ⟨u,v,h,hu,hv⟩
      exact ⟨i u,i v,(edges u v).mp h,hu,hv⟩
  have cp (a b : Fin m) (t : Nat) :
      HasCircuitSize n (fun x => graphFun G ∅ (pin2 (i a) (i b) x)) t ↔
      HasCircuitSize m (fun x => graphFun H ∅ (pin2 a b x)) t := by
    have e : (fun x => graphFun G ∅ (pin2 (i a) (i b) x)) =
        Lift i (fun x => graphFun H ∅ (pin2 a b x)) := by
      funext x
      rw [same]
      simp only [Lift,pinsCommute i hr.injective]
    rw [e]
    exact samePrice i r hr _ t
  constructor
  · rw [same]
    exact samePrice i r hr _ s
  · constructor
    · rintro ⟨a,b,h,t,price,ht⟩
      obtain ⟨u,v,rfl,rfl⟩ := onto a b h
      exact ⟨u,v,(edges u v).mpr h,t,price,(cp u v t).mp ht⟩
    · rintro ⟨u,v,h,t,price,ht⟩
      exact ⟨i u,i v,(edges u v).mp h,t,price,(cp u v t).mpr ht⟩

end Active8953
namespace Active8953
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n : Nat}
theorem chart (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (iso : ∀ a b, G.Adj a b → a ∉ A) (edge : ∃ a b,G.Adj a b) :
    ∃ (m : Nat) (i : Fin m → Fin n) (r : Fin n → Fin m),
      m = n-A.card ∧ Function.LeftInverse r i ∧
      (∀ a, i a ∉ A) ∧ (∀ a, a ∉ A → i (r a) = a) ∧
      (∀ a b,G.Adj a b → ∃ u v, i u = a ∧ i v = b) := by
  classical
  obtain ⟨a,b,ab⟩ := edge
  let S : Finset (Fin n) := Aᶜ
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let i : Fin S.card → Fin n := fun t => (e.symm t).val
  have aS : a ∈ S := Finset.mem_compl.mpr (iso a b ab)
  let r : Fin n → Fin S.card := fun j => if h : j∈S then e ⟨j,h⟩ else e ⟨a,aS⟩
  have sec : Function.LeftInverse r i := by
    intro t
    have h : i t ∈ S := (e.symm t).property
    simp [r,h,i]
  have cover (j : Fin n) (hj : j ∉ A) : i (r j) = j := by
    have h : j ∈ S := Finset.mem_compl.mpr hj
    simp [r,i,h]
  exact ⟨S.card,i,r,by simp [S,Finset.card_compl],sec,
    fun t => Finset.mem_compl.mp (e.symm t).property,cover,
    fun u v uv => ⟨r u,r v,cover u (iso u v uv),cover v (iso v u uv.symm)⟩⟩

theorem neighbours {m n : Nat} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (i : Fin m → Fin n) (hi : Function.Injective i) (r : Fin n → Fin m)
    (ed : ∀ a b, H.Adj a b ↔ G.Adj (i a) (i b))
    (covers : ∀ a b,G.Adj a b → i (r b) = b) (t : Fin m) :
    (H.neighborSet t).ncard = (G.neighborSet (i t)).ncard := by
  classical
  have eqn : (H.neighborFinset t).image i = G.neighborFinset (i t) := by
    ext j
    simp only [Finset.mem_image,SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨a,ad,rfl⟩
      exact (ed t a).mp ad
    · intro ad
      have h := covers _ _ ad
      refine ⟨r j,(ed t (r j)).mpr ?_,h⟩
      rwa [h]
  have h := congrArg Finset.card eqn
  rw [Finset.card_image_of_injective _ hi] at h
  simpa only [← Set.ncard_coe_finset,SimpleGraph.coe_neighborFinset] using h
end Active8953

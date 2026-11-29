import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9822.PaidMass
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

inductive Build {R : Type} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
| start : Build roots 0 roots
| two {p bank a b} (op : Bool) (h : Build roots p bank)
    (ha : Available false bank a) (hb : Available false bank b) :
    Build roots (p+1) (combine op a b :: bank)
| one {p bank a} (h : Build roots p bank) (ha : Available false bank a) :
    Build roots (p+1) (inv a :: bank)

inductive Job {R : Type} (goal : Wire R) : Nat → List (Wire R) → Prop
| stop : Job goal 0 [goal]
| shuffle {s xs zs} (p : List.Perm xs zs) (h : Job goal s xs) : Job goal s zs
| one {s a rest} (ka : Bool) (h : Job goal s (inv a :: kept ka a rest)) :
    Job goal (s+1) (a::rest)
| two {s a b rest} (op ka kb : Bool)
    (h : Job goal s (combine op a b :: kept ka a (kept kb b rest))) :
    Job goal (s+1) (a::b::rest)

theorem extend_two {R} (roots : List (Wire R)) {p bank a b} (op) (hp : Build roots p bank)
    (ha : Available false bank a) (hb : Available false bank b) :
    ∃ q next, Build roots q next ∧ Available false next (combine op a b) ∧
        (∀ v, Available false bank v → Available false next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Build.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩

theorem contract {R : Type} {goal : Wire R} (nc : ¬Constant goal)
    {s ws} (h : Job goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Build roots p bank) (hs : supply false bank ws) :
    ∃ q next, Build roots q next ∧ Available false next goal ∧ q + mass ws ≤ p+s := by
  classical
  induction h generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | shuffle eq _ ih =>
    have hsub : supply false bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    have source : Available false bank a := hs a (by simp)
    have step : Build roots (p+1) (inv a::bank) := Build.one hp source
    have stock : supply false (inv a::bank) (inv a :: kept ka a rest) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact Or.inl List.mem_cons_self
      · exact available_cons _ (hs _ (List.mem_cons.mpr (mem_kept hv)))
    obtain ⟨q,W,hW,hv,hl⟩ := ih step stock
    have le := mass_kept a rest ka
    rw [mass_cons,cost_inv] at hl
    exact ⟨q,W,hW,hv,by rw [mass_cons]; omega⟩
  | @two s a b rest op ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_two roots op hp (hs a (by simp)) (hs b (by simp))
    have ht : supply false T (combine op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    exact ⟨q,W,hW,hv,by rw [mass_cons,mass_cons]; omega⟩
end PEqualNP.Outside.L_meta_9822.PaidMass

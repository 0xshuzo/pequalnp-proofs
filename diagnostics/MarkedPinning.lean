import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_42696.MarkedPinning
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

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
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

def project {R : Type} (p : R → R) (w : Wire R) : Wire R := w ∘ p
def Simple {R : Type} (p : R → R) (x w : Wire R) : Prop :=
  project p w = w ∨ w = x ∨ w = inv x

private theorem project_inv {R : Type} (p : R → R) (a : Wire R) :
    project p (inv a) = inv (project p a) := rfl

private theorem project_combine {R : Type} (p : R → R) (op : Bool) (a b : Wire R) :
    project p (combine op a b) = combine op (project p a) (project p b) := by
  cases op <;> rfl

private theorem simple_inv {R : Type} {p : R → R} {x w : Wire R} (h : Simple p x w) :
    Simple p x (inv w) := by
  rcases h with h | rfl | rfl
  · exact Or.inl ((project_inv p w).trans (congrArg inv h))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (inv_inv' x))

private theorem available_simple {R : Type} {p : R → R} {x w : Wire R} {bank : List (Wire R)}
    (hh : ∀ a ∈ bank, Simple p x a) (hw : Available true bank w) : Simple p x w := by
  rcases hw with hw | ⟨b,rfl⟩ | ⟨_,hw⟩
  · exact hh w hw
  · exact Or.inl rfl
  · simpa only [inv_inv'] using simple_inv (hh _ hw)

private theorem lift_available {R : Type} {p : R → R} {bank next : List (Wire R)}
    (sub : ∀ w ∈ bank, Available true next (project p w)) :
    ∀ w, Available true bank w → Available true next (project p w) := by
  intro w hh
  rcases hh with hh | ⟨b,rfl⟩ | ⟨_,hh⟩
  · exact sub w hh
  · exact Or.inr (Or.inl ⟨b,rfl⟩)
  · have h := avail_inv rfl (sub _ hh)
    simpa only [project_inv,inv_inv'] using h

theorem pin_bookkeeping {R : Type} (p : R → R) (x : Wire R) (hx : Constant (project p x))
    (roots : List (Wire R)) (init : ∀ w ∈ roots, Simple p x w) {k bank}
    (h : Reach true roots k bank) :
    ∃ q next, Reach true (roots.map (project p)) q next ∧ q ≤ k ∧
      (∀ w, Available true bank w → Available true next (project p w)) ∧
      (q < k ∨ ∀ w ∈ bank, Simple p x w) := by
  classical
  induction h using Reach.ind with
  | start =>
    refine ⟨0,_,Reach.start,le_rfl,lift_available ?_,Or.inr init⟩
    exact fun w hw => Or.inl (List.mem_map_of_mem hw)
  | @two k bank a b op old ha hb ih =>
    obtain ⟨q,next,hq,le,sub,pay⟩ := ih
    let c := combine op a b
    let c' := combine op (project p a) (project p b)
    have ec : project p c = c' := project_combine p op a b
    have stay (hc : Available true next c') :
        ∀ w, Available true (c :: bank) w → Available true next (project p w) := by
      apply lift_available
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hh
      · exact ec.symm ▸ hc
      · exact sub w (Or.inl hh)
    by_cases prior : q < k
    · refine ⟨q+1,c'::next, Reach.two op hq (sub a ha) (sub b hb),by omega,?_,Or.inl (by omega)⟩
      apply lift_available
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hh
      · exact ec.symm ▸ Or.inl (List.mem_cons_self)
      · exact available_cons _ (sub _ (Or.inl hh))
    have cheap := pay.resolve_left prior
    have sa := available_simple cheap ha
    have sb := available_simple cheap hb
    by_cases fixed : project p a = a ∧ project p b = b
    · refine ⟨q+1,c'::next,Reach.two op hq (sub a ha) (sub b hb),by omega,?_,Or.inr ?_⟩
      · apply lift_available
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hh
        · exact ec.symm ▸ Or.inl (List.mem_cons_self)
        · exact available_cons _ (sub _ (Or.inl hh))
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hh
        · exact Or.inl (ec.trans (congrArg₂ (combine op) fixed.1 fixed.2))
        · exact cheap _ hh
    have constantOf {w : Wire R} (sw : Simple p x w) (nw : project p w ≠ w) : Constant (project p w) := by
      rcases sw.resolve_left nw with rfl | rfl
      · exact hx
      · exact inv_constant hx
    have ca : Constant (project p a) ∨ Constant (project p b) := by
      by_cases e : project p a = a
      · exact Or.inr (constantOf sb (fun f => fixed ⟨e,f⟩))
      · exact Or.inl (constantOf sa e)
    exact ⟨q,next,hq,by omega,stay (from_constant op ca (sub a ha) (sub b hb)),Or.inl (by omega)⟩

theorem eliminate_pin {R : Type} (p : R → R) (x : Wire R) (hx : Constant (project p x))
    (roots : List (Wire R)) (init : ∀ w ∈ roots, Simple p x w) {k bank}
    (h : Reach true roots k bank) (f : Wire R) (hf : Available true bank f)
    (essential : ¬ Simple p x f) :
    ∃ q next, Reach true (roots.map (project p)) q next ∧ q < k ∧
      ∀ w, Available true bank w → Available true next (project p w) := by
  obtain ⟨q,next,hq,_,sub,cases⟩ := pin_bookkeeping p x hx roots init h
  exact ⟨q,next,hq,cases.resolve_right (fun hs => essential (available_simple hs hf)),sub⟩

end PEqualNP.Outside.L_meta_42696.MarkedPinning

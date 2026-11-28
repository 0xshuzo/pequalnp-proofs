import PEqualNP.Defs

namespace PEqualNP.Outside.PrivatePort9838

private theorem injBool {f : Bool → Bool} {a b : Bool} (h : f a ≠ f b) :
    Function.Injective f := by
  intro u v huv
  cases a <;> cases b <;> cases u <;> cases v <;> simp_all

private theorem surjBool {f : Bool → Bool} (h : f false ≠ f true) :
    Function.Surjective f := by
  intro b
  cases a : f false <;> cases d : f true <;> cases b <;> first
    | exact ⟨false,a⟩
    | exact ⟨true,d⟩
    | simp_all

/-- One operand must change if a two-input node transmits a second independent
variable on both data rows but switches from ignoring the first to reading it.
The node and both external unary contexts may be arbitrary Boolean functions. -/
theorem distinguish (u₀ u₁ v₀ v₁ h₀ h₁ : Bool → Bool) (g : Bool → Bool → Bool)
    (minus : ∀ a b, h₀ (g (u₀ a) (v₀ b)) = b)
    (plus : ∀ a b, h₁ (g (u₁ a) (v₁ b)) = (a || b)) : u₀ ≠ u₁ := by
  rintro rfl
  have hj : h₀ (g (u₀ false) (v₀ false)) ≠ h₀ (g (u₀ false) (v₀ true)) := by
    simp [minus]
  have vi : v₀ false ≠ v₀ true := by
    intro hv
    apply hj
    rw [hv]
  have eq (d : Bool) : g (u₀ false) d = g (u₀ true) d := by
    obtain ⟨b,rfl⟩ := surjBool vi d
    apply injBool hj
    rw [minus,minus]
  have bad := congrArg h₁ (eq (v₁ false))
  rw [plus,plus] at bad
  contradiction

abbrev V := Fin 20
def rows : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]

def adj (p i : V) := ((rows[p.val]?).getD 0).testBit i.val
def base (i : V) (p : V) := !adj p i
def bump (i t : V) (p : V) := decide (p=t) || base i p
def coefficient (x : V → Bool) (i : V) := (List.finRange 20).any (fun p => x p && adj p i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem board : (∀ i j : V, i ≠ j → coefficient (base i) j = true) ∧
    (∀ i : V, coefficient (base i) i = false) ∧
    (∀ i t j : V, adj t i = true → coefficient (bump i t) j = true) ∧
    (∑ i : V, ((Finset.univ : Finset V).filter (fun p => adj p i)).card) = 95 := by
  decide +kernel


/-- Each selector has its own incoming operand at a two-controlled fork. The
sibling and the outer context may depend arbitrarily on all point inputs. -/
theorem privateLeaves
    (visible : V → Finset V) (u : V → (V → Bool) → Bool → Bool)
    (locality : ∀ i x y, (∀ t ∈ visible i, x t = y t) → u i x = u i y)
    (factor : ∀ i : V, ∃ j : V, j ≠ i ∧
      ∃ (v h : (V → Bool) → Bool → Bool) (g : Bool → Bool → Bool),
      ∀ x a b, h x (g (u i x a) (v x b)) =
        ((a && coefficient x i) || (b && coefficient x j))) :
    (∀ i t, adj t i = true → t ∈ visible i) ∧ 95 ≤ ∑ i, (visible i).card := by
  have privateInput (i t : V) (hit : adj t i = true) : t ∈ visible i := by
    obtain ⟨j,ne,v,h,g,model⟩ := factor i
    apply Classical.byContradiction
    intro ht
    apply distinguish (u i (base i)) (u i (bump i t))
        (v (base i)) (v (bump i t)) (h (base i)) (h (bump i t)) g
    · intro a b
      rw [model, board.2.1 i,board.1 i j (Ne.symm ne)]
      simp
    · intro a b
      rw [model,board.2.2.1 i t i hit,board.2.2.1 i t j hit]
      simp
    · apply locality
      intro p hp
      have different : p ≠ t := by
        rintro rfl
        exact ht hp
      simp [bump,different]
  refine ⟨privateInput,?_⟩
  rw [←board.2.2.2]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro t ht
  exact privateInput i t (Finset.mem_filter.mp ht).2

abbrev X := V → Bool
inductive T where
| leaf (i : V)
| fork (outer : X → Bool → Bool) (gate : Bool → Bool → Bool) (l r : T)

def ids : T → List V
  | .leaf i => [i]
  | .fork _ _ l r => ids l ++ ids r

def sep : T → Prop
  | .leaf _ => True
  | .fork _ _ l r => sep l ∧ sep r ∧ ∀ i ∈ ids l, i ∉ ids r

def ev (u : V → X → Bool → Bool) : T → X → X → Bool
  | .leaf i, x,z => u i x (z i)
  | .fork h g l r,x,z => h x (g (ev u l x z) (ev u r x z))

theorem agree (u : V → X → Bool → Bool) (t : T) (x z y : X)
    (eqn : ∀ i ∈ ids t, z i = y i) : ev u t x z = ev u t x y := by
  induction t with
  | leaf i => simp [ev,eqn i (by simp [ids])]
  | fork h g l r il ir =>
    simp only [ev]
    rw [il (fun i hi => eqn i (by simp [ids,hi])),ir (fun i hi => eqn i (by simp [ids,hi]))]

theorem present (t : T) : ∃ i, i ∈ ids t := by
  induction t with
  | leaf i => exact ⟨i,by simp [ids]⟩
  | fork h g l r il ir =>
    obtain ⟨i,hi⟩ := il
    exact ⟨i,by simp [ids,hi]⟩

def input2 (i j : V) (a b : Bool) (k : V) :=
  if k=i then a else if k=j then b else false

def fact (u : V → X → Bool → Bool) (run : X → X → Bool) (i j : V) :=
  ∃ (v h : X → Bool → Bool) (g : Bool → Bool → Bool),
    ∀ x a b, run x (input2 i j a b) = h x (g (u i x a) (v x b))

def forkRun (h : X → Bool → Bool) (g : Bool → Bool → Bool)
    (a b : X → X → Bool) (x z : X) := h x (g (a x z) (b x z))

theorem advance (u : V → X → Bool → Bool) (l r : T) (i : V)
    (hi : i ∈ ids l) (dis : ∀ k ∈ ids l, k ∉ ids r)
    (ih : (∀ x z, ev u l x z = u i x (z i)) ∨
      ∃ j ∈ ids l, j ≠ i ∧ fact u (ev u l) i j)
    (h : X → Bool → Bool) (g : Bool → Bool → Bool) :
    ∃ j ∈ ids l ++ ids r, j ≠ i ∧ fact u (forkRun h g (ev u l) (ev u r)) i j := by
  rcases ih with leaf|⟨j,hj,ne,v,ctx,gate,model⟩
  · obtain ⟨j,hj⟩ := present r
    have ne : j ≠ i := fun e => dis i hi (e ▸ hj)
    refine ⟨j,by simp [hj],ne,fun x b => ev u r x (fun k => if k=j then b else false),h,g,?_⟩
    intro x a b
    have same := agree u r x (input2 i j a b) (fun k => if k=j then b else false) (by
      intro k hk
      have ni : k ≠ i := fun e => dis i hi (e ▸ hk)
      simp [input2,ni])
    simp [forkRun,leaf,same,input2]
  · refine ⟨j,by simp [hj],ne,v,fun x val => h x (g (ctx x val) (ev u r x (fun _ => false))),gate,?_⟩
    intro x a b
    have same := agree u r x (input2 i j a b) (fun _ => false) (by
      intro k hk
      have ni : k ≠ i := fun e => dis i hi (e ▸ hk)
      have nj : k ≠ j := fun e => dis j hj (e ▸ hk)
      simp [input2,ni,nj])
    simp only [forkRun,model,same]

theorem treeFactor (u : V → X → Bool → Bool) (t : T) (ok : sep t) (i : V) (hi : i ∈ ids t) :
    (∀ x z, ev u t x z = u i x (z i)) ∨
    ∃ j ∈ ids t, j ≠ i ∧ fact u (ev u t) i j := by
  induction t with
  | leaf k =>
    have e : i=k := by simpa [ids] using hi
    subst k
    exact Or.inl (by intros; rfl)
  | fork h g l r il ir =>
    right
    obtain ⟨okl,okr,dis⟩ := ok
    rcases List.mem_append.mp hi with hl|hr
    · exact advance u l r i hl dis (il okl hl) h g
    · have dis' : ∀ k ∈ ids r, k ∉ ids l := fun k hk e => dis k e hk
      obtain ⟨j,hj,ne,v,ctx,gate,model⟩ :=
        advance u r l i hr dis' (ir okr hr) h (fun a b => g b a)
      refine ⟨j,?_,ne,v,ctx,gate,?_⟩
      · rcases List.mem_append.mp hj with hj|hj
        · exact List.mem_append_right _ hj
        · exact List.mem_append_left _ hj
      · exact model

/-- An arbitrary binary tree with a read-once selector skeleton. Every fork may
have an additional arbitrary data-dependent unary function on its output. -/
theorem treeCost (u : V → X → Bool → Bool) (t : T) (ok : sep t)
    (all : ∀ i, i ∈ ids t) (visible : V → Finset V)
    (support : ∀ i x y, (∀ p ∈ visible i, x p = y p) → u i x = u i y)
    (model : ∀ i j, j ≠ i → ∀ x a b, ev u t x (input2 i j a b) =
      ((a && coefficient x i) || (b && coefficient x j))) :
    95 ≤ ∑ i, (visible i).card := by
  apply (privateLeaves visible u support ?_).2
  intro i
  rcases treeFactor u t ok i (all i) with only|⟨j,hj,ne,v,h,g,f⟩
  · have j : ∃ j : V, j ≠ i := by
      by_cases e : i = 0
      · exact ⟨1,by rw [e]; decide⟩
      · exact ⟨0,Ne.symm e⟩
    obtain ⟨j,ne⟩ := j
    have ff := model i j ne (base i) false false
    have tt := model i j ne (base i) false true
    simp [only,input2,board.1 i j (Ne.symm ne)] at ff tt
    simp_all
  · exact ⟨j,ne,v,h,g,fun x a b => (f x a b).symm.trans (model i j ne x a b)⟩
end PEqualNP.Outside.PrivatePort9838

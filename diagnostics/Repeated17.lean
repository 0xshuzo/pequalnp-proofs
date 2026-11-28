import PEqualNP.Defs

namespace PEqualNP.Outside.Repeated9743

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

abbrev V := Fin 21
def rows : Array Nat := #[1179808,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
def direct (p l : V) : Bool := rows[p.val]!.testBit l.val
def adj (rev : Bool) (p l : V) := if rev then direct l p else direct p l
def base (rev : Bool) (i : V) (p : V) := !adj rev p i
def bump (rev : Bool) (i t : V) (p : V) := decide (p=t) || base rev i p
def cf (rev : Bool) (x : V → Bool) (i : V) := (List.finRange 21).any (fun p => x p && adj rev p i)
def degree (rev : Bool) (i : V) := ((Finset.univ : Finset V).filter (fun p => adj rev p i)).card
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem board (rev : Bool) : (∀ i j : V, i ≠ j → cf rev (base rev i) j = true) ∧
    (∀ i : V, cf rev (base rev i) i = false) ∧
    (∀ i t j : V, adj rev t i = true → cf rev (bump rev i t) j = true) ∧
    (∀ i : V, degree rev i = if i=0 then 4 else 5) := by
  cases rev <;> decide +kernel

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


theorem privateAt (rev : Bool) (u : V → X → Bool → Bool) (t : T) (ok : sep t)
    (clean : Finset V) (many : ∀ i ∈ clean, ∃ j ∈ clean, j ≠ i)
    (same : ∀ i, i ∈ ids t ↔ i ∈ clean)
    (visible : V → Finset V)
    (support : ∀ i ∈ clean, ∀ x y, (∀ p ∈ visible i, x p = y p) → u i x = u i y)
    (model : ∀ i ∈ clean, ∀ j ∈ clean, j ≠ i → ∀ x a b, ev u t x (input2 i j a b) =
      ((a && cf rev x i) || (b && cf rev x j))) :
    ∀ i ∈ clean, degree rev i ≤ (visible i).card := by
  intro i hi
  have data := board rev
  rcases treeFactor u t ok i ((same i).2 hi) with only|⟨j,hj,ne,v,ctx,gate,f⟩
  · obtain ⟨j,hj,ne⟩ := many i hi
    have ff := model i hi j hj ne (base rev i) false false
    have tt := model i hi j hj ne (base rev i) false true
    simp [only,input2,data.1 i j (Ne.symm ne)] at ff tt
    simp_all
  · apply Finset.card_le_card
    intro vtx hv
    have hit : adj rev vtx i = true := (Finset.mem_filter.mp hv).2
    by_contra absent
    apply distinguish (u i (base rev i)) (u i (bump rev i vtx))
      (v (base rev i)) (v (bump rev i vtx)) (ctx (base rev i)) (ctx (bump rev i vtx)) gate
    · intro a b
      rw [←f,model i hi j ((same j).1 hj) ne,data.2.1 i,data.1 i j (Ne.symm ne)]
      simp
    · intro a b
      rw [←f,model i hi j ((same j).1 hj) ne,data.2.2.1 i vtx i hit,data.2.2.1 i vtx j hit] <;> simp
    · apply support i hi
      intro p hp
      have nn : p ≠ vtx := fun h => absent (h ▸ hp)
      simp [bump,nn]

theorem degreeSum (rev : Bool) (s : Finset V) :
    (∑ i ∈ s,degree rev i) + (if 0 ∈ s then 1 else 0) = 5 * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh,(board rev).2.2.2]
    by_cases e : i=0
    · subst i
      simp_all <;> omega
    · by_cases z : (0 : V) ∈ s <;> simp_all [Finset.mem_insert,eq_comm] <;> omega

theorem repeated (a b : Finset V) (pointLeaves lineLeaves : Nat)
    (leftPrice : (∑ i ∈ a,degree false i) ≤ pointLeaves)
    (rightPrice : (∑ i ∈ b,degree true i) ≤ lineLeaves)
    (budget : pointLeaves + lineLeaves ≤ 124) :
    17 ≤ (21-a.card) + (21-b.card) := by
  have ha := degreeSum false a
  have hb := degreeSum true b
  split at ha <;> split at hb <;> omega

end PEqualNP.Outside.Repeated9743

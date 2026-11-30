import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9829.Read
abbrev V := Fin 2
abbrev X := V → Bool
def flip (x : X) (i : V) : X := Function.update x i (!x i)
def dep (f : X → Bool) (i : V) : Prop := ∃ x, f (flip x i) ≠ f x
def gate (kind a b : Bool) := if kind then (a && b) else (a || b)
inductive T where
  | raw (v : V)
  | ext (p : Bool → Bool)
  | neg (a : T)
  | bin (kind : Bool) (a b : T)
def ev : T → Bool → X → Bool
  | .raw v, _, x => x v
  | .ext p, e, _ => p e
  | .neg a, e, x => !ev a e x
  | .bin k a b, e, x => gate k (ev a e x) (ev b e x)
def owns : T → V → Prop
  | .raw v, i => i=v
  | .ext _, _ => False
  | .neg a, i => owns a i
  | .bin _ a b, i => owns a i ∨ owns b i
def unique : T → Prop
  | .raw _ | .ext _ => True
  | .neg a => unique a
  | .bin _ a b => unique a ∧ unique b ∧ ∀ i, owns a i → owns b i → False

theorem agree (t : T) (e : Bool) (x y : X)
    (eqn : ∀ i, owns t i → x i = y i) : ev t e x = ev t e y := by
  induction t with
  | raw i => exact eqn i rfl
  | ext p => rfl
  | neg a ih => exact congrArg Bool.not (ih eqn)
  | bin k a b ia ib =>
    exact congrArg₂ (gate k) (ia fun i hi => eqn i (Or.inl hi)) (ib fun i hi => eqn i (Or.inr hi))

theorem quiet (t : T) (e : Bool) (i : V) (hi : ¬ owns t i) (x : X) :
    ev t e (flip x i) = ev t e x := by
  apply agree
  intro j hj
  have ne : j ≠ i := fun eq => hi (eq ▸ hj)
  simp [flip,Function.update_of_ne ne]
theorem liveLeft {k a b e i} (m : dep (ev (.bin k a b) e) i) (s : ¬owns b i) :
    dep (ev a e) i := by
  obtain ⟨x,h⟩ := m
  refine ⟨x,fun eq => h ?_⟩
  exact congrArg₂ (gate k) eq (quiet b e i s x)
theorem liveRight {k a b e i} (m : dep (ev (.bin k a b) e) i) (s : ¬owns a i) :
    dep (ev b e) i := by
  obtain ⟨x,h⟩ := m
  refine ⟨x,fun eq => h ?_⟩
  exact congrArg₂ (gate k) (quiet a e i s x) eq

theorem neutralL {k c p q : Bool} (h : gate k c p ≠ gate k c q) :
    ∀ z, gate k c z = z := by cases k <;> cases c <;> simp_all [gate]
theorem neutralR {k c p q : Bool} (h : gate k p c ≠ gate k q c) :
    ∀ z, gate k z c = z := by cases k <;> cases c <;> simp_all [gate]

theorem invariant (t : T) (u : unique t) (nonempty : ∃ i, owns t i)
    (allLive : ∀ i, owns t i → ∀ e, dep (ev t e) i) : ev t false = ev t true := by
  induction t with
  | raw i => rfl
  | ext p => obtain ⟨i,h⟩ := nonempty; exact h.elim
  | neg a ih =>
    have equal := ih u nonempty (by
      intro i h e
      obtain ⟨r,ne⟩ := allLive i h e
      exact ⟨r,fun eq => ne (congrArg Bool.not eq)⟩)
    funext x; exact congrArg Bool.not (congrFun equal x)
  | bin k a b ia ib =>
    obtain ⟨ua,ub,dis⟩ := u
    have la : ∀ i, owns a i → ∀ e, dep (ev a e) i :=
      fun i h e => liveLeft (allLive i (Or.inl h) e) (dis i h)
    have lb : ∀ i, owns b i → ∀ e, dep (ev b e) i :=
      fun i h e => liveRight (allLive i (Or.inr h) e) (fun h' => dis i h' h)
    by_cases pa : ∃ i, owns a i
    · have ea := ia ua pa la
      by_cases pb : ∃ i, owns b i
      · have eb := ib ub pb lb
        funext x; exact congrArg₂ (gate k) (congrFun ea x) (congrFun eb x)
      · obtain ⟨i,hi⟩ := pa
        have pass (e : Bool) (x : X) : ev (.bin k a b) e x = ev a e x := by
          obtain ⟨r,ne⟩ := allLive i (Or.inl hi) e
          change gate k _ _ ≠ gate k _ _ at ne
          have fixed (s : X) : ev b e s = ev b e x := agree b e s x fun j hj => (pb ⟨j,hj⟩).elim
          rw [fixed (flip r i),fixed r] at ne
          exact neutralR ne _
        funext x; exact (pass false x).trans ((congrFun ea x).trans (pass true x).symm)
    · have pb : ∃ i, owns b i := by
        obtain ⟨i,h⟩ := nonempty
        exact ⟨i,Or.resolve_left h (fun z => pa ⟨i,z⟩)⟩
      have eb := ib ub pb lb
      obtain ⟨i,hi⟩ := pb
      have pass (e : Bool) (x : X) : ev (.bin k a b) e x = ev b e x := by
        obtain ⟨r,ne⟩ := allLive i (Or.inr hi) e
        change gate k _ _ ≠ gate k _ _ at ne
        have fixed (s : X) : ev a e s = ev a e x := agree a e s x fun j hj => (pa ⟨j,hj⟩).elim
        rw [fixed (flip r i),fixed r] at ne
        exact neutralL ne _
      funext x; exact (pass false x).trans ((congrFun eb x).trans (pass true x).symm)

abbrev Board := Fin 24 → Bool
def graph (x : Board) : Bool := (x 0 && x 15) || (x 0 && x 21) || (x 0 && x 23) || (x 1 && x 16) || (x 1 && x 22) || (x 2 && x 13) || (x 2 && x 17) || (x 2 && x 23) || (x 3 && x 13) || (x 3 && x 14) || (x 3 && x 18) || (x 4 && x 14) || (x 4 && x 15) || (x 4 && x 19) || (x 5 && x 13) || (x 5 && x 15) || (x 5 && x 16) || (x 5 && x 20) || (x 6 && x 14) || (x 6 && x 16) || (x 6 && x 17) || (x 6 && x 21) || (x 7 && x 15) || (x 7 && x 17) || (x 7 && x 18) || (x 7 && x 22) || (x 8 && x 16) || (x 8 && x 18) || (x 8 && x 19) || (x 8 && x 23) || (x 9 && x 17) || (x 9 && x 19) || (x 9 && x 20) || (x 10 && x 18) || (x 10 && x 20) || (x 10 && x 21) || (x 11 && x 13) || (x 11 && x 19) || (x 11 && x 21) || (x 11 && x 22) || (x 12 && x 14) || (x 12 && x 20) || (x 12 && x 22) || (x 12 && x 23)
abbrev K := Fin 44
abbrev I := Fin 24
def leftPin (k : K) : I := (#[0,0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8,9,9,9,10,10,10,11,11,11,11,12,12,12,12] : Array I)[k.val]!
def rightPin (k : K) : I := (#[15,21,23,16,22,13,17,23,13,14,18,14,15,19,13,15,16,20,14,16,17,21,15,17,18,22,16,18,19,23,17,19,20,18,20,21,13,19,21,22,14,20,22,23] : Array I)[k.val]!
def extraPt (k : K) : I := (#[4,6,2,5,7,3,6,0,2,4,7,3,0,8,2,0,1,9,3,1,2,0,0,2,3,1,1,3,4,0,2,4,5,3,5,0,2,4,0,1,3,5,1,0] : Array I)[k.val]!
def extraLn (k : K) : I := (#[21,15,15,22,16,17,13,13,14,13,13,15,14,14,15,13,13,13,16,14,14,14,17,15,15,15,18,16,16,16,19,17,17,20,18,18,19,13,13,13,20,14,14,14] : Array I)[k.val]!

def point (k : K) (i : V) := if i=0 then leftPin k else rightPin k
def setting (k : K) (e : Bool) (r : X) : Board := fun i =>
  if i=leftPin k then r 0 else if i=rightPin k then r 1 else
    e && decide (i=extraPt k ∨ i=extraLn k)
def desired (e : Bool) (r : X) := if e then (r 0 || r 1) else (r 0 && r 1)
def assignment (a b : Bool) : X := fun i => if i=0 then a else b
theorem audit : ∀ (k : K) (e a b : Bool), graph (setting k e (assignment a b))=desired e (assignment a b) := by decide +kernel
theorem distinct : ∀k, leftPin k ≠ rightPin k := by decide +kernel
theorem model (k : K) (e : Bool) (r : X) : graph (setting k e r)=desired e r := by
  have h : r=assignment (r 0) (r 1) := by funext i; fin_cases i <;> rfl
  rw [h]
  exact audit _ _ _ _
theorem needs (e : Bool) (i : V) : dep (desired e) i := by
  refine ⟨fun _ => !e,?_⟩
  fin_cases i <;> cases e <;> decide
theorem different (k : K) (t : T) (h : ∀e r, ev t e r=graph (setting k e r)) : ¬unique t := by
  intro u
  have eqn (e : Bool) : ev t e=desired e := funext (fun r => (h e r).trans (model k e r))
  have l (e : Bool) (i : V) : dep (ev t e) i := by rw [eqn]; exact needs e i
  have touch : owns t 0 := by
    by_contra ns
    obtain ⟨r,ne⟩ := l false 0
    exact ne (quiet _ _ _ ns _)
  have eq := invariant t u ⟨0,touch⟩ (fun i _ e => l e i)
  rw [eqn,eqn] at eq
  have bad := congrFun eq (assignment true false)
  exact Bool.false_ne_true bad
end PEqualNP.Outside.L_meta_9829.Read

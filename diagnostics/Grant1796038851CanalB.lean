import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9815.Canal

abbrev V := Fin 7
abbrev X := V → Bool
def edge (i j : V) : Bool := (([10,69,66,49,88,44,22] : List ℕ).getD i.val 0).testBit j.val
def off : X := fun _ => false
def one (u : V) : X := fun i => decide (i = u)
def both (u v : V) : X := fun i => (one u i || one v i)
def erase (u : V) (x : X) : X := fun i => if i = u then false else x i
def act (a b : X) : Prop := ∃ i j, a i = true ∧ b j = true ∧ edge i j = true

structure Basis (A : X → X) : Prop where
  empty : A off = off
  single : ∀ u, A (one u) = one u

def phase (a x : Bool) : Bool := if a then !x else x
def gate (op na nb nc : Bool) (a b : Bool) : Bool :=
  phase nc (if op then phase na a && phase nb b else phase na a || phase nb b)

private theorem topbit (x : Bool) (h : true ≤ x) : x = true := by
  cases x
  · exact False.elim ((by decide : ¬ (true ≤ false)) h)
  · rfl

private theorem idem : ∀ op na nb nc : Bool,
    let f := gate op na nb nc
    f true false ≠ f false false → f false true ≠ f false false →
    f true true = f false true ∧ f true true = f true false := by decide

private theorem clear (u : V) : erase u (one u) = off := by
  funext i
  by_cases h : i = u <;> simp [erase,one,off,h]

private theorem clear0 (u : V) : erase u off = off := by
  funext i
  by_cases h : i = u <;> simp [erase,off,h]

theorem cannot_merge {A B : X → X} (ba : Basis A) (bb : Basis B) (u v : V)
    (nonedge : edge u v = false) (op na nb nc : Bool)
    (receive : X → X → Bool → Bool)
    (fits : ∀ x y, receive (erase u (A x)) (erase v (B y))
        (gate op na nb nc (A x u) (B y v)) = true ↔ act x y)
    (monotoneShore : Monotone A ∨ Monotone B) : False := by
  let f := gate op na nb nc
  have rightHas : ∀ a : V, ∃ b : V, edge a b = true := by decide
  have leftHas : ∀ b : V, ∃ a : V, edge a b = true := by decide
  obtain ⟨i,hi⟩ := leftHas v
  obtain ⟨j,hj⟩ := rightHas u
  have ni : u ≠ i := by rintro rfl; simp_all
  have nj : v ≠ j := by rintro rfl; simp_all
  have noL (y : X) : ¬ act off y := by simp [act,off]
  have noR (x : X) : ¬ act x off := by simp [act,off]
  have lo : f true false ≠ f false false := by
    intro eq
    have yes := (fits (one u) (one j)).mpr ⟨u,j,by simp [one],by simp [one],hj⟩
    have bad := (fits off (one j)).not.mpr (noL _)
    simp [ba.single,bb.single,ba.empty,clear,clear0,one,nj,off] at yes bad
    change gate op na nb nc _ _ = gate op na nb nc _ _ at eq
    rw [eq] at yes
    exact Bool.noConfusion (bad.symm.trans yes)
  have ro : f false true ≠ f false false := by
    intro eq
    have yes := (fits (one i) (one v)).mpr ⟨i,v,by simp [one],by simp [one],hi⟩
    have bad := (fits (one i) off).not.mpr (noR _)
    simp [ba.single,bb.single,bb.empty,clear,clear0,one,ni,off] at yes bad
    change gate op na nb nc _ _ = gate op na nb nc _ _ at eq
    rw [eq] at yes
    exact Bool.noConfusion (bad.symm.trans yes)
  obtain ⟨toR,toL⟩ := idem op na nb nc lo ro
  rcases monotoneShore with ma | mb
  · have le : one u ≤ both u i := by intro k; cases h : one u k <;> simp [both,h]
    have hot := ma le u
    have oneBit : A (both u i) u = true := topbit _ (by simpa [ba.single,one] using hot)
    have yes := (fits (both u i) (one v)).mpr
      ⟨i,v,by simp [both,one],by simp [one],hi⟩
    have bad := (fits (both u i) off).not.mpr (noR _)
    simp [bb.single,bb.empty,clear,clear0,one,off,oneBit] at yes bad
    rw [toL] at yes
    exact Bool.noConfusion (bad.symm.trans yes)
  · have le : one v ≤ both v j := by intro k; cases h : one v k <;> simp [both,h]
    have hot := mb le v
    have oneBit : B (both v j) v = true := topbit _ (by simpa [bb.single,one] using hot)
    have yes := (fits (one u) (both v j)).mpr
      ⟨u,j,by simp [one],by simp [both,one],hj⟩
    have bad := (fits off (both v j)).not.mpr (noL _)
    simp [ba.single,ba.empty,clear,clear0,one,off,oneBit] at yes bad
    rw [toR] at yes
    exact Bool.noConfusion (bad.symm.trans yes)

end PEqualNP.Outside.L_meta_9815.Canal

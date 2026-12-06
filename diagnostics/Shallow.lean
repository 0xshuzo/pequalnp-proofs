import PEqualNP.Defs

namespace CliqueShallow
open PEqualNP.CircuitLowerBounds
variable {X : Type} (R : X → X → X → Prop)
abbrev Fn (X : Type) := X → Bool

def closed (b : Bool) (f : Fn X) := ∀ x y z, R x y z → f x=b → f y=b → f z=b
def cover (K : List (Fn X)) (b : Bool) (f : Fn X) :=
  ∀ x, f x=b → ∃ q∈K, q x=b ∧ (∀ z, q z=b → f z=b) ∧ closed R b q

theorem cover_mono {K L : List (Fn X)} {b : Bool} {f : Fn X} (s : ∀ q∈K,q∈L)
    (h : cover R K b f) : cover R L b f := by
  intro x hx
  obtain ⟨q,hq,more⟩ := h x hx
  exact ⟨q,s q hq,more⟩

theorem direct {K : List (Fn X)} {b : Bool} {f : Fn X} (mem : f∈K) (h : closed R b f) :
    cover R K b f := fun x hx => ⟨f,mem,hx,fun _ hh => hh,h⟩

structure Wire (X : Type) where
  val : Fn X
  depth : Nat

def zeroWire : Wire X := ⟨fun _ => false,0⟩
def keys (w : List (Wire X)) := (zeroWire : Wire X).val :: w.map Wire.val

def invariant (K : List (Fn X)) (u : Wire X) : Prop :=
  (u.depth=0 → ∀ b, closed R b u.val) ∧
  (u.depth≤1 → ∀ b, cover R K b u.val) ∧
  (u.depth≤2 → ∃ b, cover R K b u.val)

theorem inv_mono {K L : List (Fn X)} {u : Wire X} (s : ∀ q∈K,q∈L)
    (h : invariant R K u) : invariant R L u :=
  ⟨h.1,fun z b => cover_mono R s (h.2.1 z b),fun z => by
    obtain ⟨b,hb⟩ := h.2.2 z
    exact ⟨b,cover_mono R s hb⟩⟩

theorem raw {K : List (Fn X)} (u : Wire X) (mem : u.val∈K) (h : ∀ b,closed R b u.val) :
    invariant R K u :=
  ⟨fun _ => h,fun _ b => direct R mem (h b),fun _ => ⟨true,direct R mem (h true)⟩⟩

def next (w : List (Wire X)) (g : Gate) : Wire X :=
  let v := g.inputs.map (fun i => w.getD i zeroWire)
  ⟨fun x => g.op.eval (v.map fun u => u.val x), (v.map Wire.depth).foldr max 0 + 1⟩

theorem depth_mem (w : List (Wire X)) (u : Wire X) (h : u∈w) :
    u.depth ≤ (w.map Wire.depth).foldr max 0 := by
  induction w with
  | nil => simp at h
  | cons v w ih =>
    rcases List.mem_cons.mp h with he|he
    · subst u; exact Nat.le_max_left _ _
    · exact (ih he).trans (Nat.le_max_right _ _)

theorem read_mem_default {α : Type} (w : List α) (i : Nat) (u : α) :
    w.getD i u∈u::w := by
  by_cases h : i<w.length
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
    exact List.mem_cons_of_mem _ (List.getElem_mem _)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : w.length≤i)]

theorem key_of_mem (w : List (Wire X)) (u : Wire X) (h : u∈zeroWire::w) :
    u.val∈keys w := by
  rcases List.mem_cons.mp h with he|he
  · subst u; simp [keys]
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,he,rfl⟩)

theorem key_append (w : List (Wire X)) (u : Wire X) :
    ∀ q∈keys w, q∈keys (w++[u]) := by
  intro q h
  rcases List.mem_cons.mp h with h|h
  · exact List.mem_cons.mpr (Or.inl h)
  · apply List.mem_cons_of_mem
    simpa only [List.map_append] using List.mem_append_left ([u].map Wire.val) h

theorem local_next (w : List (Wire X)) (g : Gate) (ops : g.op=.and ∨ g.op=.or)
    (prev : ∀ u∈zeroWire::w,invariant R (keys w) u) :
    invariant R (keys (w++[next w g])) (next w g) := by
  let A := g.inputs.map (fun i => w.getD i zeroWire)
  let f := (next w g).val
  let d := (A.map Wire.depth).foldr max 0
  let K := keys (w++[next w g])
  have self : f∈K := key_of_mem _ _ (List.mem_cons_of_mem _ (by simp))
  have ins {u : Wire X} (hu : u∈A) : u∈zeroWire::w := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact read_mem_default w i zeroWire
  have num {u : Wire X} (hu : u∈A) : u.depth≤d := depth_mem A u hu
  have input {u : Wire X} (hu : u∈A) : invariant R K u :=
    inv_mono R (key_append w _) (prev u (ins hu))
  have eval (x : X) : f x=g.op.eval (A.map fun u => u.val x) := rfl
  have phase : ∃ b : Bool, (∀ x, f x=b ↔ ∃ u∈A, u.val x=b) ∧
      (∀ x, f x=(!b) ↔ ∀ u∈A, u.val x=(!b)) := by
    rcases ops with h|h
    · refine ⟨false,?_,?_⟩ <;> intro x <;>
        simp [eval,h,GateOp.eval,List.all_eq_true,List.all_eq_false]
    · refine ⟨true,?_,?_⟩ <;> intro x <;>
        simp [eval,h,GateOp.eval,List.any_eq_true,List.any_eq_false]
  obtain ⟨b,hit,all⟩ := phase
  have child (h : ∀ u∈A, cover R K b u.val) : cover R K b f := by
    intro x hx
    obtain ⟨u,hu,v⟩ := (hit x).mp hx
    obtain ⟨q,hq,ax,sound,cl⟩ := h u hu x v
    exact ⟨q,hq,ax,fun z hz => (hit z).mpr ⟨u,hu,sound z hz⟩,cl⟩
  change (d+1=0 → _) ∧ (d+1≤1 → ∀ b', cover R K b' f) ∧ (d+1≤2 → ∃ b',cover R K b' f)
  refine ⟨by omega,?_,?_⟩
  · intro h t
    by_cases same : t=b
    · subst t
      exact child (fun u hu => (input hu).2.1 (by have := num hu; omega) b)
    · have eq : t=(!b) := by cases t <;> cases b <;> simp_all
      rw [eq]
      apply direct R self
      intro x y z rel hv hw
      apply (all z).mpr
      intro u hu
      exact (input hu).1 (by have := num hu; omega) (!b) x y z rel
        ((all x).mp hv u hu) ((all y).mp hw u hu)
  · intro h
    exact ⟨b,child (fun u hu => (input hu).2.1 (by have := num hu; omega) b)⟩

theorem built (w : List (Wire X)) (gs : List Gate)
    (ops : ∀ g∈gs,g.op=.and ∨ g.op=.or)
    (start : ∀ u∈zeroWire::w,invariant R (keys w) u) :
    let out := gs.foldl (fun v g => v++[next v g]) w
    ∀ u∈zeroWire::out,invariant R (keys out) u := by
  induction gs generalizing w with
  | nil => exact start
  | cons g gs ih =>
    apply ih
    · intro v hv; exact ops v (by simp [hv])
    · intro u hu
      have split : u∈zeroWire::w ∨ u=next w g := by simpa [List.mem_append,or_assoc] using hu
      rcases split with old|new
      · exact inv_mono R (key_append _ _) (start u old)
      · subst u; exact local_next R w g (ops g (by simp)) start

theorem pack {I : Type} [Fintype I] {K : List (Fn X)} {b : Bool} {f : Fn X}
    (h : cover R K b f) (p : I → X) (good : ∀ i, f (p i)=b)
    (sep : ∀ i j, i≠j → ∃ z, R (p i) (p j) z ∧ f z≠b) :
    Fintype.card I ≤ K.length := by
  classical
  choose q mem acc sound clo using fun i => h (p i) (good i)
  have inj : Function.Injective q := by
    intro i j same
    by_contra ne
    obtain ⟨z,hz,nz⟩ := sep i j ne
    exact nz (sound i z (clo i (p i) (p j) z hz (acc i) (by rw [same]; exact acc j)))
  let embed := fun i : I => (⟨q i,List.mem_toFinset.mpr (mem i)⟩ : ↥K.toFinset)
  have cc := Fintype.card_le_of_injective embed (fun _ _ he => inj (congrArg Subtype.val he))
  exact (by simpa [embed] using cc : Fintype.card I≤K.toFinset.card).trans (List.toFinset_card_le _)

end CliqueShallow

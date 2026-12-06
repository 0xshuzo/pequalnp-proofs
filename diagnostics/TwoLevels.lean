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
namespace CliqueShallow
open PEqualNP.CircuitLowerBounds
variable {X : Type}

theorem map_read {α β : Type} (f : α → β) (w : List α) (d : α) (i : Nat) :
    (w.map f).getD i (f d) = f (w.getD i d) := by
  induction w generalizing i with
  | nil => simp [List.getD_eq_getElem?_getD]
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [List.getD_eq_getElem?_getD] using ih i

def sv (x : X) (w : List (Wire X)) := w.map (fun u => u.val x)
def sd (w : List (Wire X)) := w.map Wire.depth

theorem val_step (x : X) (w : List (Wire X)) (g : Gate) :
    sv x (w++[next w g]) = sv x w ++ [g.op.eval (g.inputs.map fun i => (sv x w).getD i false)] := by
  have h (i : Nat) : (sv x w).getD i false = (w.getD i zeroWire).val x :=
    map_read (fun u : Wire X => u.val x) w zeroWire i
  simp only [sv,List.map_append,List.map_cons,List.map_nil,next,List.map_map,Function.comp_def]
  simp only [sv] at h
  simp only [h]

theorem depth_step (w : List (Wire X)) (g : Gate) :
    sd (w++[next w g]) = sd w ++ [(g.inputs.map fun i => (sd w).getD i 0).foldr max 0 + 1] := by
  have h (i : Nat) : (sd w).getD i 0 = (w.getD i zeroWire).depth :=
    map_read Wire.depth w zeroWire i
  simp only [sd,List.map_append,List.map_cons,List.map_nil,next,List.map_map,Function.comp_def]
  simp only [sd] at h
  simp only [h]

def run (w : List (Wire X)) (gs : List Gate) := gs.foldl (fun v g => v++[next v g]) w

theorem value_run (x : X) (w : List (Wire X)) (gs : List Gate) :
    sv x (run w gs)=gs.foldl (fun a g => a++[g.op.eval (g.inputs.map fun i => a.getD i false)]) (sv x w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change sv x (run (w++[next w g]) gs) = _
    rw [ih,val_step] <;> rfl

theorem depth_run (w : List (Wire X)) (gs : List Gate) :
    sd (run w gs)=gs.foldl (fun a g => a++[(g.inputs.map fun i => a.getD i 0).foldr max 0 + 1]) (sd w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change sd (run (w++[next w g]) gs) = _
    rw [ih,depth_step] <;> rfl

theorem length_run (w : List (Wire X)) (gs : List Gate) : (run w gs).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run (w++[next w g]) gs).length=_
    rw [ih]
    simp <;> omega

def initial (N : Nat) (inp : X → List Bool) : List (Wire X) :=
  List.ofFn fun i : Fin N => ⟨fun x => (inp x).getD i.val false,0⟩

theorem value_init (N : Nat) (inp : X → List Bool) (len : ∀ x,(inp x).length=N) (x : X) :
    sv x (initial N inp)=inp x := by
  apply List.ext_getElem
  · simp [sv,initial,len]
  · intro i h₁ h₂
    simp [sv,initial,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂]

theorem depth_init (N : Nat) (inp : X → List Bool) : sd (initial N inp)=List.replicate N 0 := by
  apply List.ext_getElem
  · simp [sd,initial]
  · intro i h₁ h₂
    simp [sd,initial]

theorem physical {I : Type} [Fintype I] (N : Nat) (inp : X → List Bool) (len : ∀ x,(inp x).length=N)
    (R : X → X → X → Prop) (lits : ∀ i<N, ∀ b,closed R b (fun x => (inp x).getD i false))
    (C : Circuit) (ops : ∀ g∈C.gates,g.op=.and ∨ g.op=.or) (dep : C.depth N ≤ 2)
    (sample : ∀ b : Bool, ∃ p : I → X, (∀ i,C.eval (inp (p i))=b) ∧
        ∀ i j, i≠j → ∃ z, R (p i) (p j) z ∧ C.eval (inp z)≠b) :
    Fintype.card I ≤ N+C.size+1 := by
  let w := initial N inp
  let s := run w C.gates
  have start : ∀ u∈zeroWire::w, invariant R (keys w) u := by
    intro u hu
    apply raw R u (key_of_mem _ _ hu)
    rcases List.mem_cons.mp hu with rfl|z
    · exact fun _ _ _ _ _ hx _ => hx
    · obtain ⟨i,eq⟩ := List.mem_ofFn.mp z
      subst u
      exact lits i.val i.isLt
  let o := s.getD C.output zeroWire
  have od : o.depth=C.depth N := by
    change (s.getD C.output zeroWire).depth=(C.depths N).getD C.output 0
    rw [←map_read Wire.depth s zeroWire C.output]
    change (sd (run (initial N inp) C.gates)).getD C.output 0=_
    rw [depth_run,depth_init] <;> rfl
  have oe (x : X) : o.val x=C.eval (inp x) := by
    change (fun u : Wire X => u.val x) (s.getD C.output zeroWire) = _
    rw [←map_read (fun u : Wire X => u.val x)]
    change (sv x (run (initial N inp) C.gates)).getD C.output false=_
    rw [value_run,value_init N inp len] <;> rfl
  have cert := built R w C.gates ops start o (read_mem_default s C.output zeroWire)
  obtain ⟨b,hb⟩ := cert.2.2 (od.le.trans dep)
  obtain ⟨p,hp,split⟩ := sample b
  have price := pack R hb p (fun i => (oe _).trans (hp i)) (fun i j ne => by
    obtain ⟨z,hz,bad⟩ := split i j ne
    exact ⟨z,hz,fun h => bad ((oe _).symm.trans h)⟩)
  simpa [keys,s,w,length_run,initial,Circuit.size,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using price

end CliqueShallow
namespace ShallowCliques
variable {n k m t : ℕ}
abbrev Rel (n : ℕ) := Fin n → Fin n → Prop
def Has (k : ℕ) (G : Rel n) := ∃ S : Finset (Fin n), S.card=k ∧
    ∀ i∈S,∀ j∈S,i<j → G i j
def Between (A B Z : Rel n) := ∀ i j, (A i j ↔ B i j) → (Z i j ↔ A i j)
def induced (S : Finset (Fin n)) : Rel n := fun i j => i∈S ∧ j∈S

theorem inside {S U : Finset (Fin n)} (two : 2≤U.card)
    (h : ∀ i∈U,∀ j∈U,i<j → induced S i j) : U⊆S := by
  intro i hi
  have ex : ∃ j∈U,j≠i := by
    by_contra! no
    have sub : U⊆{i} := fun j hj => Finset.mem_singleton.mpr (no j hj)
    have hh := Finset.card_le_card sub
    simp only [Finset.card_singleton] at hh
    omega
  obtain ⟨j,hj,nj⟩ := ex
  rcases lt_or_gt_of_ne nj with l|r
  · exact (h j hj i hi l).2
  · exact (h i hi j hj r).1

theorem yesSamples {I : Type} (S : I → Finset (Fin n)) (sz : ∀ i,(S i).card=k)
    (inj : Function.Injective S) (hk : 2≤k) :
    (∀ i, Has k (induced (S i))) ∧ ∀ i j, i≠j →
    ∃ Z, Between (induced (S i)) (induced (S j)) Z ∧ ¬Has k Z := by
  classical
  refine ⟨fun i => ⟨S i,sz i, fun _ a _ b _ => ⟨a,b⟩⟩,?_⟩
  intro i j ne
  refine ⟨induced (S i∩S j),?_,?_⟩
  · intro u v h
    change (u∈S i ∧ v∈S i ↔ u∈S j ∧ v∈S j) at h
    simp only [induced,Finset.mem_inter]
    tauto
  · rintro ⟨U,card,h⟩
    have sub := inside (by omega : 2≤U.card) h
    have l : U=S i := Finset.eq_of_subset_of_card_le (sub.trans Finset.inter_subset_left) (by rw [card,sz])
    have r : U=S j := Finset.eq_of_subset_of_card_le (sub.trans Finset.inter_subset_right) (by rw [card,sz])
    exact ne (inj (l.symm.trans r))

noncomputable def parts (loc : Fin k × Fin m → Fin n) (f : Fin k → Fin m) :=
  Finset.univ.image (fun i => loc (i,f i))

theorem parts_card (loc : Fin k × Fin m → Fin n) (h : Function.Injective loc) (f : Fin k → Fin m) :
    (parts loc f).card=k := by
  classical
  have imp : Function.Injective (fun i => loc (i,f i)) := fun _ _ e => congrArg Prod.fst (h e)
  simpa [parts] using Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) imp

theorem parts_key (loc : Fin k × Fin m → Fin n) (h : Function.Injective loc) (f : Fin k → Fin m)
    (i : Fin k) (a : Fin m) : loc (i,a) ∈ parts loc f ↔ a=f i := by
  classical
  constructor
  · intro p
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp p
    have ij : j=i := congrArg Prod.fst (h eq)
    subst j
    exact (congrArg Prod.snd (h eq)).symm
  · rintro rfl; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem parts_inj (loc : Fin k × Fin m → Fin n) (h : Function.Injective loc) :
    Function.Injective (parts loc) := by
  intro f g same; funext i
  apply (parts_key loc h g i (f i)).mp
  rw [←same]
  exact (parts_key loc h f i (f i)).mpr rfl

def split (a : Fin n → Fin t) : Rel n := fun u v => a u≠a v

theorem noSplit (a : Fin n → Fin t) (small : t<k) : ¬Has k (split a) := by
  classical
  rintro ⟨S,card,h⟩
  have inj : Function.Injective (fun i : ↥S => a i.val) := by
    intro u v eq
    apply Subtype.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|r
    · exact h u u.property v v.property l eq
    · exact h v v.property u u.property r eq.symm
  have cc:=Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe,Fintype.card_fin] at cc
  omega

theorem unionSplit {a b : Fin n → Fin t} (anchors : Fin t → Fin n)
    (fixA : ∀ i,a (anchors i)=i) (fixB : ∀ i,b (anchors i)=i)
    (v : Fin n) (diff : a v≠b v) :
    Has (t+1) (fun i j => split a i j ∨ split b i j) := by
  classical
  let A := Finset.univ.image anchors
  have inj : Function.Injective anchors := fun u w eq => (fixA u).symm.trans ((congrArg a eq).trans (fixA w))
  have card : A.card=t := by simpa [A] using Finset.card_image_of_injective Finset.univ inj
  have outs : v∉A := by
    intro mem
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp mem
    exact diff (eq ▸ (fixA j).trans (fixB j).symm)
  refine ⟨insert v A,by rw [Finset.card_insert_of_notMem outs,card],?_⟩
  have hits (j : Fin t) : a v≠a (anchors j) ∨ b v≠b (anchors j) := by
    rw [fixA,fixB]
    by_cases hh : a v=j
    · exact Or.inr (fun h => diff (hh.trans h.symm))
    · exact Or.inl hh
  intro u hu w hw lt
  rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hw with rfl|hw
  · exact False.elim ((lt_irrefl _) lt)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact hits j
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    exact (hits j).imp Ne.symm Ne.symm
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    left
    change a (anchors i)≠a (anchors j)
    rw [fixA,fixA]
    exact fun eq => (ne_of_lt lt) (congrArg anchors eq)

noncomputable def paint (anchors : Fin t → Fin n) (lo hi : Fin t)
    (S : Finset (Fin n)) (v : Fin n) : Fin t := by
  classical
  exact if h : ∃ i,anchors i=v then h.choose else if v∈S then lo else hi

theorem paint_fixed (anchors : Fin t → Fin n) (inj : Function.Injective anchors)
    (lo hi : Fin t) (S : Finset (Fin n)) (j : Fin t) : paint anchors lo hi S (anchors j)=j := by
  classical
  have ex : ∃ i,anchors i=anchors j := ⟨j,rfl⟩
  simpa [paint,dif_pos ex] using inj ex.choose_spec

theorem noSamples (loc : Fin k × Fin m → Fin n) (h : Function.Injective loc)
    (anchors : Fin t → Fin n) (ha : Function.Injective anchors)
    (dis : ∀ u i,anchors i≠loc u) (lo hi : Fin t) (hne : lo≠hi) (card : k=t+1) :
    ∃ P : (Fin k → Fin m) → Rel n, (∀ f, ¬Has k (P f)) ∧ ∀ f g,f≠g →
    ∃ Z, Between (P f) (P g) Z ∧ Has k Z := by
  classical
  let A := fun f => paint anchors lo hi (parts loc f)
  refine ⟨fun f => split (A f),fun f => noSplit _ (by omega),?_⟩
  intro f g nd
  have ex : ∃ i, f i≠g i := by contrapose! nd; exact funext nd
  obtain ⟨i,ne⟩ := ex
  let v := loc (i,f i)
  have out : ¬∃ j,anchors j=v := fun ⟨j,eq⟩ => dis _ j eq
  have inside : v∈parts loc f := (parts_key loc h f i _).mpr rfl
  have outside : v∉parts loc g := fun p => ne ((parts_key loc h g i _).mp p)
  have diff : A f v ≠ A g v := by simpa [A,paint,dif_neg out,inside,outside] using hne
  refine ⟨fun a b => split (A f) a b ∨ split (A g) a b,?_,?_⟩
  · intro u w q; tauto
  · apply (congrArg (fun s : Nat => Has s (fun a b => split (A f) a b ∨ split (A g) a b)) card).mpr
    exact unionSplit anchors (paint_fixed anchors ha lo hi _) (paint_fixed anchors ha lo hi _) v diff

end ShallowCliques
namespace CliquePacked

open PEqualNP.CircuitLowerBounds

-- The desk orders edges by successive triangular rows.
def edgeIndex {n : Nat} (i j : Fin n) : Nat := j.val*(j.val-1)/2+i.val

theorem edgeIndex_eq {n : Nat} (i j : Fin n) : edgeIndex i j = j.val.choose 2+i.val := by
  simp [edgeIndex,Nat.choose_two_right]

theorem chooseTwo_succ (j : Nat) : (j+1).choose 2 = j.choose 2+j := by
  simp only [Nat.choose_succ_succ' j 1,Nat.choose_one_right,Nat.add_comm]

theorem edgeIndex_lt {n : Nat} (i j : Fin n) (order : i < j) : edgeIndex i j < n.choose 2 := by
  rw [edgeIndex_eq]
  have below : j.val.choose 2+i.val < (j.val+1).choose 2 := by rw [chooseTwo_succ]; omega
  exact below.trans_le (Nat.choose_le_choose 2 (by have := j.isLt; omega))

theorem edgeIndex_injective {n : Nat} {i j u v : Fin n} (left : i < j) (right : u < v)
    (equal : edgeIndex i j = edgeIndex u v) : i = u ∧ j = v := by
  have jEq : j = v := by
    rcases lt_trichotomy j v with small|same|big
    · have near : edgeIndex i j < (j.val+1).choose 2 := by rw [edgeIndex_eq,chooseTwo_succ]; omega
      have next : (j.val+1).choose 2 ≤ v.val.choose 2 := Nat.choose_le_choose 2 (by omega)
      simp only [edgeIndex_eq] at near equal
      omega
    · exact same
    · have near : edgeIndex u v < (v.val+1).choose 2 := by rw [edgeIndex_eq,chooseTwo_succ]; omega
      have next : (v.val+1).choose 2 ≤ j.val.choose 2 := Nat.choose_le_choose 2 (by omega)
      simp only [edgeIndex_eq] at near equal
      omega
  subst v
  rw [edgeIndex_eq,edgeIndex_eq] at equal
  exact ⟨Fin.ext (by omega),rfl⟩

theorem edgeIndex_exists {n q : Nat} (valid : q < n.choose 2) :
    ∃ i j : Fin n, i < j ∧ edgeIndex i j = q := by
  induction n with
  | zero => simp at valid
  | succ n ih =>
    by_cases early : q < n.choose 2
    · obtain ⟨i,j,ordered,right⟩ := ih early
      exact ⟨i.castSucc,j.castSucc,ordered,right⟩
    · have rowLength : q-n.choose 2 < n := by rw [chooseTwo_succ] at valid; omega
      let i : Fin (n+1) := ⟨q-n.choose 2,by omega⟩
      refine ⟨i,Fin.last n,?_,?_⟩
      · exact rowLength
      · rw [edgeIndex_eq]
        change n.choose 2+(q-n.choose 2) = q
        omega

noncomputable def graphBits {n : Nat} (adj : Fin n → Fin n → Prop) : List Bool := by
  classical
  exact List.ofFn (fun k : Fin (n.choose 2) => decide (∃ i j : Fin n, i < j ∧ edgeIndex i j = k.val ∧ adj i j))

@[simp] theorem graphBits_length {n : Nat} (adj : Fin n → Fin n → Prop) :
    (graphBits adj).length = n.choose 2 := by simp [graphBits]

theorem graphBits_read {n : Nat} (adj : Fin n → Fin n → Prop) {i j : Fin n} (order : i < j) :
    (graphBits adj).getD (edgeIndex i j) false = true ↔ adj i j := by
  classical
  have inRange := edgeIndex_lt i j order
  simp only [graphBits,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left inRange,
    Option.getD_some,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,uv,key,good⟩
    obtain ⟨rfl,rfl⟩ := edgeIndex_injective uv order key
    exact good
  · intro good
    exact ⟨i,j,order,rfl,good⟩

def containsClique {n : Nat} (k : Nat) (x : List Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : Nat) < (j : Nat) → x.getD (edgeIndex i j) false = true

theorem graphBits_clique {n k : Nat} (adj : Fin n → Fin n → Prop) :
    containsClique (n := n) k (graphBits adj) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → adj i j := by
  constructor <;> rintro ⟨S,card,edges⟩ <;> refine ⟨S,card,?_⟩ <;> intro i hi j hj order
  · exact (graphBits_read adj order).mp (edges i hi j hj order)
  · exact (graphBits_read adj order).mpr (edges i hi j hj order)


end CliquePacked
namespace ShallowCliques
open CliquePacked PEqualNP.CircuitLowerBounds
noncomputable def signal (G : Rel n) := graphBits G ++ (graphBits G).map (fun b => !b)
theorem signal_len (G : Rel n) : (signal G).length=2*n.choose 2 := by simp [signal,two_mul]
theorem raw_between (i : Nat) (hi : i<2*n.choose 2) (b : Bool) :
    CliqueShallow.closed (@Between n) b (fun G : Rel n => (signal G).getD i false) := by
  classical
  let N := n.choose 2
  have get (j : Nat) (hj : j<N) :
      ∃ u v : Fin n, ∀ G : Rel n, (graphBits G).getD j false = decide (G u v) := by
    obtain ⟨u,v,ord,rfl⟩ := edgeIndex_exists hj
    exact ⟨u,v,fun G => Bool.eq_iff_iff.mpr (by simpa using graphBits_read G ord)⟩
  have repr : ∃ (u v : Fin n) (t : Bool → Bool), Function.Injective t ∧
      ∀ G : Rel n, (signal G).getD i false = t (decide (G u v)) := by
    by_cases small : i<N
    · obtain ⟨u,v,h⟩ := get i small
      refine ⟨u,v,id,Function.injective_id,fun G => ?_⟩
      rw [signal,List.getD_append _ _ _ _ (by simpa using small)]
      exact h G
    · have good : i-N<N := by change i<2*N at hi; omega
      obtain ⟨u,v,h⟩ := get (i-N) good
      refine ⟨u,v,Bool.not,fun a b eq => by cases a <;> cases b <;> simp_all,fun G => ?_⟩
      unfold signal
      rw [List.getD_append_right _ _ _ _ (by simpa [N] using Nat.le_of_not_gt small),graphBits_length]
      have bound : i-N<(graphBits G).length := by simpa [N] using good
      have hh := h G
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound,Option.getD_some] at hh
      change ((graphBits G).map Bool.not).getD (i-N) false = _
      simp [List.getD_eq_getElem?_getD,bound,hh]
  obtain ⟨u,v,t,inj,h⟩ := repr
  intro A B Z bet x y
  have eq : decide (A u v) = decide (B u v) := inj ((h A).symm.trans (x.trans (y.symm.trans (h B))))
  have prop : A u v ↔ B u v := by simpa using Bool.eq_iff_iff.mp eq
  have zp := bet u v prop
  have zq : decide (Z u v)=decide (A u v) := by simp [zp]
  exact (h Z).trans ((congrArg t zq).trans ((h A).symm.trans x))

theorem twoLevel {n k m t : Nat} (C : Circuit)
    (ops : ∀ g∈C.gates,g.op=.and ∨ g.op=.or) (depth : C.depth (2*n.choose 2)≤2)
    (correct : ∀ x : List Bool, x.length=n.choose 2 →
      (C.eval (x++x.map (fun b => !b))=true ↔ containsClique (n:=n) k x))
    (loc : Fin k × Fin m → Fin n) (inj : Function.Injective loc)
    (anchors : Fin t → Fin n) (ainj : Function.Injective anchors)
    (dis : ∀ u i, anchors i≠loc u) (lo hi : Fin t) (diff : lo≠hi) (ck : k=t+1) (hk : 2≤k) :
    m^k ≤ 2*n.choose 2+C.size+1 := by
  classical
  have spec (G : Rel n) : C.eval (signal G)=true ↔ Has k G :=
    (correct _ (graphBits_length G)).trans (graphBits_clique G)
  have need : ∀ b : Bool, ∃ P : (Fin k → Fin m) → Rel n, (∀ i,C.eval (signal (P i))=b) ∧
      ∀ i j,i≠j → ∃ z, Between (P i) (P j) z ∧ C.eval (signal z)≠b := by
    intro b
    cases b with
    | true =>
      obtain ⟨valid,sep⟩ := yesSamples (parts loc) (parts_card loc inj) (parts_inj loc inj) hk
      refine ⟨fun f => induced (parts loc f),fun f => (spec _).mpr (valid f),?_⟩
      intro i j ne
      obtain ⟨z,bet,bad⟩ := sep i j ne
      exact ⟨z,bet,fun eq => bad ((spec z).mp eq)⟩
    | false =>
      obtain ⟨P,invalid,sep⟩ := noSamples loc inj anchors ainj dis lo hi diff ck
      refine ⟨P,fun f => ?_,?_⟩
      · cases h : C.eval (signal (P f))
        · rfl
        · exact False.elim (invalid f ((spec _).mp h))
      · intro i j ne
        obtain ⟨z,bet,good⟩ := sep i j ne
        exact ⟨z,bet,by rw [(spec _).mpr good]; decide⟩
  simpa using CliqueShallow.physical (I:=Fin k → Fin m) (2*n.choose 2) (@signal n) signal_len
    (@Between n) raw_between C ops depth need
end ShallowCliques

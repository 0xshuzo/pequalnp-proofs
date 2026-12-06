import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57323

open Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_length (gs : List Gate) : ∀ w : List Bool, (run gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [run]
  | cons g gs ih =>
    intro w
    rw [show g :: gs = [g] ++ gs from rfl, run_append, ih, run_singleton]
    simp; omega

structure Net (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n+j

def empty (n : Nat) : Net n := ⟨[],by simp [Monotone2],by simp⟩

def Net.has {X : Type} {n : Nat} (p : Net n) (raw : X → List Bool) (f : X → Bool) :=
  ∃ i, i < n+p.gates.length ∧ ∀ x, (run p.gates (raw x)).getD i false = f x

def Grow {X : Type} {n : Nat} (raw : X → List Bool) (p q : Net n) (size : Nat) : Prop :=
  (∀ f, p.has raw f → q.has raw f) ∧ q.gates.length ≤ p.gates.length+size

theorem start {X : Type} {n : Nat} (raw : X → List Bool) (p : Net n) : Grow raw p p 0 := by
  simp [Grow]

theorem chain {X : Type} {n : Nat} {raw : X → List Bool} {p q r : Net n} {a c : Nat}
    (pq : Grow raw p q a) (qr : Grow raw q r c) : Grow raw p r (a+c) :=
  ⟨fun f h => qr.1 f (pq.1 f h),by have := pq.2; have := qr.2; omega⟩

theorem allowance {X : Type} {n : Nat} {raw : X → List Bool} {p q : Net n} {a c : Nat}
    (grow : Grow raw p q a) (le : a≤c) : Grow raw p q c :=
  ⟨grow.1,grow.2.trans (Nat.add_le_add_left le _)⟩

def extendNet {n : Nat} (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) : Net n where
  gates := p.gates++[g]
  mono := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.mono v old
    · exact (List.mem_singleton.mp last) ▸ ops
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j=p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

theorem binary {X : Type} {n : Nat} {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a b : X → Bool) (ha : p.has raw a) (hb : p.has raw b) (isAnd : Bool) :
    ∃ q, Grow raw p q 1 ∧ q.has raw (fun x => if isAnd then a x && b x else a x || b x) := by
  obtain ⟨i,hi,readI⟩ := ha
  obtain ⟨j,hj,readJ⟩ := hb
  let g : Gate := ⟨if isAnd then .and else .or,[i,j]⟩
  let q := extendNet p g (by cases isAnd <;> simp [g]) (by simp [g,hi,hj])
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  refine ⟨q,⟨?_,by simp [q,extendNet]⟩,n+p.gates.length,by simp [q,extendNet],?_⟩
  · rintro f ⟨k,hk,read⟩
    refine ⟨k,by simp [q,extendNet]; omega,?_⟩
    intro x
    change (run (p.gates++[g]) (raw x)).getD k false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hk),read]
  · intro x
    change (run (p.gates++[g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]
    simp only [List.getD_append_right, le_refl, Nat.sub_self, List.getD_cons_zero]
    rw [← readI x, ← readJ x]
    cases isAnd <;> simp [g, GateOp.eval]

theorem anyList {X J : Type} {n : Nat} {raw : X → List Bool} (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (l : List J) (f : J → X → Bool)
    (known : ∀ i ∈ l, p.has raw (f i)) :
    ∃ q, Grow raw p q l.length ∧ q.has raw (fun x => l.any (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,zero⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => known i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) old false
    exact ⟨r,by simpa [Nat.add_comm] using chain gq gr,by simpa [List.any_cons] using ans⟩

theorem batch {X J : Type} {n : Nat} {raw : X → List Bool} (p : Net n) (l : List J) (f : J → X → Bool) (s : Nat)
    (build : ∀ j ∈ l, ∀ q : Net n, (∀ a, p.has raw a → q.has raw a) →
      ∃ r, Grow raw q r s ∧ r.has raw (f j)) :
    ∃ r, Grow raw p r (l.length*s) ∧ ∀ j ∈ l, r.has raw (f j) := by
  induction l with
  | nil => exact ⟨p,by simpa using start raw p,by simp⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => build i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := build j (by simp) q gq.1
    refine ⟨r,by simpa [Nat.succ_mul] using chain gq gr,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ans
    · exact gr.1 _ (old i h)

theorem Net.readsBack {n : Nat} (p : Net n) : NestedCover.ReadsBack n ⟨p.gates,0⟩ := by
  intro j hj i hi
  exact p.back j hj i (by simpa [NestedCover.gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using hi)

def inputRows {X : Type} (inputs : List (X → Bool)) (x : X) := inputs.map (fun f => f x)

theorem initHas {X : Type} {inputs : List (X → Bool)} {f : X → Bool} (h : f ∈ inputs) :
    (empty inputs.length).has (inputRows inputs) f := by
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem h
  refine ⟨i, by simpa [empty] using hi, fun x => ?_⟩
  change (run [] (inputs.map (fun g => g x))).getD i false = _
  simp [run, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hi, eq]

theorem allTerms {X J : Type} {w : Nat} {raw : X → List Bool} (width : ∀ x, (raw x).length=w)
    (p : Net w) (one : p.has raw (fun _ => true)) (l : List J) (f : J → X → Bool)
    (known : ∀ i ∈ l, p.has raw (f i)) :
    ∃ q, Grow raw p q l.length ∧ q.has raw (fun x => l.all (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p, start _ _, one⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => known i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) old true
    exact ⟨r,by simpa [Nat.add_comm] using chain gq gr,by simpa [List.all_cons] using ans⟩

theorem interpolate {X : Type} [Fintype X] (inputs : List (X → Bool)) (goals : Finset (X → Bool))
    (zero : (fun _ => false) ∈ inputs) (one : (fun _ => true) ∈ inputs)
    (mono : ∀ x y, (∀ f ∈ inputs, f x = true → f y = true) → ∀ g ∈ goals, g x = true → g y = true) :
    ∃ p : Net inputs.length, ∀ f ∈ goals, p.has (inputRows inputs) f := by
  let raw := inputRows inputs
  let startNet := empty inputs.length
  have width (x) : (raw x).length = inputs.length := by simp [raw, inputRows]
  let conjunction := fun row y => (inputs.filter (fun f => f row)).all (fun f => f y)
  obtain ⟨net, _, reaches⟩ := batch (raw := raw) startNet goals.toList id
    (Fintype.card X * inputs.length + Fintype.card X) (by
      intro target ht p preserve
      let positives := (Finset.univ.filter (fun row => target row = true)).toList
      obtain ⟨q, growQ, terms⟩ := batch (raw := raw) p positives conjunction inputs.length (by
        intro x hx q lifted
        obtain ⟨r, gr, attained⟩ := allTerms width q (lifted _ (preserve _ (initHas one)))
          (inputs.filter (fun f => f x)) id (fun f hf => lifted _ (preserve _ (initHas (List.mem_filter.mp hf).1)))
        exact ⟨r, allowance gr (List.length_filter_le ..), attained⟩)
      obtain ⟨r, growR, attained⟩ := anyList width q (growQ.1 _ (preserve _ (initHas zero))) positives conjunction terms
      have lengthBound : positives.length ≤ Fintype.card X := by simp [positives, Finset.card_le_univ]
      refine ⟨r, ?_, ?_⟩
      · have step := chain growQ growR
        exact allowance step (Nat.add_le_add (Nat.mul_le_mul_right _ lengthBound) lengthBound)
      · convert attained using 2 with y
        apply Bool.eq_iff_iff.mpr
        simp only [id_eq, List.any_eq_true, conjunction, List.all_eq_true, List.mem_filter,
          positives, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hy
          exact ⟨y, hy, fun _ h => h.2⟩
        · rintro ⟨x,hx,step⟩
          exact mono x y (fun f hf h => step f ⟨hf,h⟩) target (Finset.mem_toList.mp ht) hx)
  exact ⟨net, fun f hf => reaches f (Finset.mem_toList.mpr hf)⟩

def Can {X : Type} (rows : Finset X) (inputs : List (X → Bool)) (goals : Finset (X → Bool)) (budget : Nat) :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack inputs.length C ∧ C.output < inputs.length+C.size ∧
    C.size ≤ budget ∧ ∀ f ∈ goals, ∃ j < inputs.length+C.size, ∀ x ∈ rows, (C.wires (inputs.map (fun g => g x))).getD j false = f x

def restrictF {X : Type} (rows : Finset X) (f : X → Bool) (x : ↥rows) := f x.val

theorem fromNet {X : Type} {rows : Finset X} {inputs : List (X → Bool)} {goals : Finset (X → Bool)}
    {p : Net ((inputs.map (restrictF rows)).length)} (nonempty : inputs ≠ [])
    (achieves : ∀ f ∈ goals, p.has (inputRows (inputs.map (restrictF rows))) (restrictF rows f)) :
    Can rows inputs goals p.gates.length := by
  refine ⟨⟨p.gates,0⟩, p.mono, ?_, ?_, le_rfl, ?_⟩
  · simpa using p.readsBack
  · have := List.length_pos_iff.mpr nonempty
    change 0 < inputs.length + p.gates.length
    omega
  · intro f hf
    obtain ⟨j,hj,he⟩ := achieves f hf
    refine ⟨j,by simpa [Circuit.size] using hj,fun x hx => ?_⟩
    simpa [inputRows, restrictF, List.map_map, Function.comp_def, Circuit.wires, run] using he ⟨x,hx⟩

theorem forbiddenPair {X : Type} (rows : Finset X) (inputs : List (X → Bool)) (goals : Finset (X → Bool))
    (zero : (fun _ => false) ∈ inputs) (one : (fun _ => true) ∈ inputs)
    (impossible : ∀ budget, ¬Can rows inputs goals budget) :
    ∃ x ∈ rows, ∃ y ∈ rows, x ≠ y ∧ ∀ f ∈ inputs, f x = true → f y = true := by
  by_contra! h
  let restricted := inputs.map (restrictF rows)
  have monotone (x y : ↥rows) (ord : ∀ f ∈ restricted, f x = true → f y = true) : x = y := by
    by_contra neq
    obtain ⟨f,hf,hx,hy⟩ := h x x.property y y.property (fun eq => neq (Subtype.ext eq))
    have lift := ord _ (List.mem_map.mpr ⟨f,hf,rfl⟩) hx
    exact hy lift
  obtain ⟨p,has⟩ := interpolate restricted (goals.image (restrictF rows))
    (List.mem_map.mpr ⟨_,zero,rfl⟩) (List.mem_map.mpr ⟨_,one,rfl⟩) (by
      intro x y ord f hf hx
      exact monotone x y ord ▸ hx)
  exact impossible _ (fromNet (fun eq => by simp [eq] at one) (fun f hf => has _ (Finset.mem_image_of_mem _ hf)))

section generic
variable {V K : Type} [Fintype V] [Fintype K]

noncomputable def bit (i : V) (x : Finset V) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  decide (i ∈ x)
noncomputable def neg (i : V) (x : Finset V) := !(bit i x)
noncomputable def same (e : V × V) (x : Finset V) := bit e.1 x == bit e.2 x
noncomputable def low (e : V × V) (x : Finset V) := neg e.1 x && neg e.2 x
noncomputable def forward (e : V × V) (x : Finset V) := bit e.1 x && neg e.2 x
noncomputable def backward (e : V × V) (x : Finset V) := neg e.1 x && bit e.2 x
noncomputable def raw (edges : Finset (V × V)) : Finset (Finset V → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪ edges.image same ∪ edges.image (fun e x => !(same e x))
noncomputable def need (edges : Finset (V × V)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.image neg ∪ edges.image low ∪ edges.image forward ∪ edges.image backward
noncomputable def seeds (edges : Finset (V × V)) (s : Finset V) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (raw edges ∪ s.image neg).toList

def Keeps (edges : Finset (V × V)) (color : V → K) (base : Nat) (rows : Finset (Finset V)) :=
  ∀ s p, Can rows (seeds edges s) (need edges) p ↔ (∀ j, ∃ i ∈ s, color i = j) ∧ base+3*edges.card-s.card ≤ p

theorem seedRaw {E : Finset (V × V)} {s : Finset V} {f} (h : f ∈ raw E) : f ∈ seeds E s := by
  simp [seeds,h]

theorem switchPair {E : Finset (V × V)} {color : V → K} {base : Nat} {A : Finset (Finset V)}
    (components : ∀ Z : Finset V, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (keeps : Keeps E color base A) (j : K) :
    ∃ x ∈ A, ∃ y ∈ A, (∀ i, color i = j → i ∉ x ∧ i ∈ y) ∧ (∀ i, color i ≠ j → (i ∈ x ↔ i ∈ y)) := by
  let s := Finset.univ.filter (fun i => color i ≠ j)
  obtain ⟨x,hx,y,hy,neq,ord⟩ := forbiddenPair A (seeds E s) (need E)
    (seedRaw (by simp [raw])) (seedRaw (by simp [raw])) (by
      intro budget hc
      obtain ⟨i,hi,eq⟩ := ((keeps s budget).mp hc).1 j
      simp [s, eq] at hi)
  have sub (i) (h : i ∈ x) : i ∈ y := by
    have hw := ord (bit i) (seedRaw (by simp [raw, Finset.mem_image_of_mem])) (by simpa [bit] using h)
    simpa [bit] using hw
  have outside (i) (hj : color i ≠ j) : i ∈ x ↔ i ∈ y := by
    refine ⟨sub i, fun hi => ?_⟩
    by_contra hn
    have hw := ord (neg i) (by simp only [seeds,Finset.mem_toList,Finset.mem_union,Finset.mem_image]; exact Or.inr ⟨i,by simp [s,hj],rfl⟩) (by simp [neg, bit, hn])
    simp [neg,bit,hi] at hw
  have equalEdge (e) (he : e ∈ E) : same e x = same e y := by
    have hpos := ord (same e) (seedRaw (by simp only [raw,Finset.mem_union,Finset.mem_image]; exact Or.inl (Or.inr ⟨e,he,rfl⟩)))
    have hneg := ord (fun z => !(same e z)) (seedRaw (by simp only [raw,Finset.mem_union,Finset.mem_image]; exact Or.inr ⟨e,he,rfl⟩))
    cases h1 : same e x <;> cases h2 : same e y <;> simp_all
  have closed : ∀ e ∈ E, e.1 ∈ y \ x ↔ e.2 ∈ y \ x := by
    intro e he
    have eq := equalEdge e he
    simp only [same, bit] at eq
    have h1 := sub e.1
    have h2 := sub e.2
    simp only [Finset.mem_sdiff]
    clear ord outside equalEdge sub
    by_cases a : e.1 ∈ x <;> by_cases b : e.1 ∈ y <;> by_cases d : e.2 ∈ x <;> by_cases k : e.2 ∈ y <;>
      simp [a,b,d,k] at eq h1 h2 ⊢
  obtain ⟨v,hv⟩ : (y \ x).Nonempty := by
    by_contra! empty
    apply neq
    ext i
    specialize sub i
    have := Finset.ext_iff.mp empty i
    simp at this
    exact ⟨sub,this⟩
  have changed := Finset.mem_sdiff.mp hv
  have target : color v = j := by by_contra hn; exact changed.2 ((outside v hn).mpr changed.1)
  refine ⟨x,hx,y,hy,?_,outside⟩
  intro i hi
  exact (Finset.mem_sdiff.mp ((components _ closed v i (target.trans hi.symm)).mp hv)).symm

abbrev Arrows (E : Finset (V × V)) := ↥E × Bool
abbrev Tags (E : Finset (V × V)) := Sum (↥E) (Arrows E)
noncomputable def atom {E : Finset (V × V)} (d : Arrows E) :=
  if d.2 then forward d.1.val else backward d.1.val
noncomputable def signal {E : Finset (V × V)} (t : Tags E) :=
  Sum.elim (fun e : ↥E => low e.val) atom t

theorem exactColumns {E : Finset (V × V)} {color : V → K} {base : Nat} {A : Finset (Finset V)}
    (hbase : Fintype.card V ≤ base)
    (keeps : Keeps E color base A) : Function.Injective (fun d : Arrows E => restrictF A (atom d)) ∧
    ∀ d : Arrows E, restrictF A (atom d) ≠ fun _ => false := by
  let inputs := seeds E Finset.univ
  let L := inputs.map (restrictF A)
  let rawIn := inputRows L
  let col := fun t : Tags E => restrictF A (signal t)
  let full := Finset.univ.image col
  let zero : ↥A → Bool := fun _ => false
  let pool := full.erase zero
  let init := empty L.length
  have rawHas (f : Finset V → Bool) (hf : f ∈ inputs) : init.has rawIn (restrictF A f) :=
    initHas (List.mem_map.mpr ⟨f,hf,rfl⟩)
  have rawBit (i : V) := rawHas (bit i) (seedRaw (by simp [raw,Finset.mem_image_of_mem]))
  have rawNeg (i : V) := rawHas (neg i) (by simp [inputs,seeds])
  have rawZero : init.has rawIn zero := rawHas (fun _ => false) (seedRaw (by simp [raw]))
  have nonempty : inputs ≠ [] := by
    have hz : (fun _ => false) ∈ inputs := seedRaw (by simp [raw])
    intro eq; simp [eq] at hz
  obtain ⟨p,grows,has⟩ := batch (raw := rawIn) init pool.toList id 1 (by
    intro f hf q ext
    have member := Finset.mem_of_mem_erase (Finset.mem_toList.mp hf)
    obtain ⟨tag,_,rfl⟩ := Finset.mem_image.mp member
    have width (x) : (rawIn x).length = L.length := by simp [rawIn,inputRows]
    cases tag with
    | inl e => exact binary width q _ _ (ext _ (rawNeg e.val.1)) (ext _ (rawNeg e.val.2)) true
    | inr d =>
      rcases d with ⟨e,b⟩
      cases b
      · exact binary width q _ _ (ext _ (rawNeg e.val.1)) (ext _ (rawBit e.val.2)) true
      · exact binary width q _ _ (ext _ (rawBit e.val.1)) (ext _ (rawNeg e.val.2)) true)
  have allTags (t : Tags E) : p.has rawIn (col t) := by
    by_cases h : col t = zero
    · exact h ▸ grows.1 _ rawZero
    · exact has _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h,Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩))
  have built : Can A inputs (need E) p.gates.length := by
    refine fromNet nonempty ?_
    intro f hf
    simp only [need,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hf
    rcases hf with (((⟨i,rfl⟩ | ⟨e,he,rfl⟩) | ⟨e,he,rfl⟩) | ⟨e,he,rfl⟩)
    · exact grows.1 _ (rawNeg i)
    · exact allTags (.inl ⟨e,he⟩)
    · exact allTags (.inr (⟨e,he⟩, true))
    · exact allTags (.inr (⟨e,he⟩, false))
  have minSize := ((keeps Finset.univ _).mp built).2
  have upper := grows.2
  simp [init,empty] at upper
  have cu : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  have minSize' : 3 * E.card ≤ p.gates.length := by
    have := hbase
    rw [cu] at minSize
    omega
  have ht : Fintype.card (Tags E) = 3 * E.card := by simp [Tags,Arrows]; omega
  have imageBound : full.card ≤ Fintype.card (Tags E) := Finset.card_image_le.trans_eq Finset.card_univ
  have eraseBound : pool.card ≤ full.card := Finset.card_le_card (Finset.erase_subset ..)
  have fullSize : full.card = (Finset.univ : Finset (Tags E)).card := by rw [Finset.card_univ]; omega
  have inject := Finset.card_image_iff.mp fullSize
  refine ⟨fun d e h => Sum.inr.inj (inject (x₁ := Sum.inr d) (x₂ := Sum.inr e) (Finset.mem_univ _) (Finset.mem_univ _) h), ?_⟩
  intro d hz
  have hz' : zero ∈ full := Finset.mem_image.mpr ⟨Sum.inr d,Finset.mem_univ _,hz⟩
  have drop : pool.card < full.card := Finset.card_erase_lt_of_mem hz'
  omega

theorem shrinkRows {Row Key : Type} (rows : Finset Row)
    (key : Row → Key) (mark : Row → Finset K)
    (switch : ∀ color, ∃ x ∈ rows, ∃ y ∈ rows, key x = key y ∧ color ∉ mark x ∧
      mark y = insert color (mark x)) : (rows.image key).card + Fintype.card K ≤ rows.card := by
  let view := fun (seen : Finset K) (x : Row) => (key x, mark x ∩ seen)
  have bound (seen : Finset K) : (rows.image key).card + seen.card ≤ (rows.image (view seen)).card := by
    induction seen using Finset.induction_on with
    | empty =>
      have h := Finset.card_image_le (s := rows.image (view ∅)) (f := Prod.fst)
      simpa [Finset.image_image, Function.comp_def, view] using h
    | @insert color seen fresh ih =>
      obtain ⟨x, hx, y, hy, same, absent, add⟩ := switch color
      let cut := fun p : Key × Finset K => (p.1, p.2 ∩ seen)
      let next := rows.image (view (insert color seen))
      have image : next.image cut = rows.image (view seen) := by
        rw [Finset.image_image]
        congr 1
        funext z
        refine Prod.ext (by rfl) ?_
        ext j
        simp [cut, view]
      have drop : (next.image cut).card < next.card := by
        apply lt_of_le_of_ne Finset.card_image_le
        intro heq
        have inj := Finset.card_image_iff.mp heq
        have ceq : cut (view (insert color seen) x) = cut (view (insert color seen) y) := by
          apply Prod.ext same
          ext j
          by_cases h : j = color <;> simp_all [cut, view]
        have eq := inj (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) ceq
        have diff := congrArg (fun p : Key × Finset K => color ∈ p.2) eq
        simp [view, absent, add] at diff
      rw [image] at drop
      dsimp only [next] at drop
      rw [Finset.card_insert_of_notMem fresh]
      omega
  have h := bound Finset.univ
  simpa using h.trans Finset.card_image_le

theorem sectionOf {α β : Type} (A : Finset α) (f : α → β) :
    ∃ R ⊆ A, R.card ≤ (A.image f).card ∧ ∀ x ∈ A, ∃ r ∈ R, f r = f x := by
  refine ⟨(A.image f).attach.image (fun k => (Finset.mem_image.mp k.2).choose), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_image.mp k.2).choose_spec.1
  · exact Finset.card_image_le.trans (by simp)
  · intro x hx
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨f x, Finset.mem_image_of_mem f hx⟩),
      (Finset.mem_image.mp (Finset.mem_image_of_mem f hx)).choose_spec.2⟩

theorem reps {E : Finset (V × V)} {color : V → K} {base : Nat} {A : Finset (Finset V)}
    (hbase : Fintype.card V ≤ base) (onto : Function.Surjective color)
    (components : ∀ Z : Finset V, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (edgeColor : ∀ e ∈ E, color e.1 = color e.2)
    (keeps : Keeps E color base A) :
    ∃ R ⊆ A, R.card + Fintype.card K ≤ A.card ∧
      (∀ d d' : Arrows E, (∀ r ∈ R, atom d r = atom d' r) → d = d') ∧
      ∀ d : Arrows E, ∃ r ∈ R, atom d r = true := by
  let key := fun (x : Finset V) (d : Arrows E) => atom d x
  let mark := fun (x : Finset V) => Finset.univ.filter (fun j => (onto j).choose ∈ x)
  have collapse := shrinkRows A key mark (by
    intro j
    obtain ⟨x,hx,y,hy,flip,stable⟩ := switchPair components keeps j
    refine ⟨x,hx,y,hy,?_,?_,?_⟩
    · funext d
      rcases d with ⟨e,b⟩
      have sameColor := edgeColor _ e.property
      by_cases h : color e.val.1 = j
      · obtain ⟨a,aa⟩ := flip _ h
        obtain ⟨b',bb⟩ := flip _ (sameColor.symm.trans h)
        cases b <;> simp [key,atom,forward,backward,bit,neg,a,aa,b',bb]
      · have a := stable _ h
        have b' := stable _ (fun eq => h (sameColor.trans eq))
        cases b <;> simp [key,atom,forward,backward,bit,neg,a,b'] <;> congr! 1 <;> simp [a,b']
    · simp [mark,(flip _ (onto j).choose_spec).1]
    · ext k
      by_cases eq : k = j
      · subst k; simp [mark,(flip _ (onto j).choose_spec).2]
      · have stableRep := stable _ (fun h => eq ((onto k).choose_spec.symm.trans h))
        simp [mark,eq,stableRep])
  obtain ⟨R, sub, card, cover⟩ := sectionOf A key
  obtain ⟨different, used⟩ := exactColumns hbase keeps
  refine ⟨R, sub, by omega, ?_, ?_⟩
  · intro d d' h
    apply different
    funext x
    obtain ⟨r, hr, hk⟩ := cover x.val x.property
    have h1 := congrFun hk d
    have h2 := congrFun hk d'
    simp only [key] at h1 h2
    simp only [restrictF]
    rw [← h1, ← h2]
    exact h r hr
  · intro d
    by_contra! none
    apply used d
    funext x
    obtain ⟨r, hr, hk⟩ := cover x.val x.property
    have h1 := congrFun hk d
    simp only [key] at h1
    simp only [restrictF]
    rw [← h1]
    simpa using none r hr

end generic

theorem fewSmall {D : Type} {q : Nat} (T : Finset D) (supp : D → Finset (Fin q))
    (inj : Set.InjOn supp T) (ne : ∀ d ∈ T, (supp d).Nonempty) (k : Nat) :
    (T.filter (fun d => (supp d).card ≤ k)).card ≤ ∑ i ∈ Finset.range k, Nat.choose q (i+1) := by
  rw [← Finset.card_image_of_injOn (f := supp) (inj.mono (by intro d hd; exact (Finset.mem_filter.mp hd).1))]
  have sub : (T.filter (fun d => (supp d).card ≤ k)).image supp ⊆
      (Finset.range k).biUnion (fun i => (Finset.univ : Finset (Fin q)).powersetCard (i+1)) := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hT, hk⟩ := Finset.mem_filter.mp hd
    have pos := (ne d hT).card_pos
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨(supp d).card - 1, by omega, Finset.subset_univ _, by omega⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  simp [Finset.card_powersetCard]

theorem cheapBound {D : Type} {q : Nat} (T : Finset D) (supp : D → Finset (Fin q))
    (inj : Set.InjOn supp T) (ne : ∀ d ∈ T, (supp d).Nonempty) :
    ∑ k ∈ Finset.range q, (T.card - ∑ i ∈ Finset.range k, Nat.choose q (i+1)) ≤ ∑ d ∈ T, (supp d).card := by
  have each (d : D) : (supp d).card = ∑ k ∈ Finset.range q, if k < (supp d).card then 1 else 0 := by
    have hle : (supp d).card ≤ q := by simpa using Finset.card_le_univ (supp d)
    have : (Finset.range q).filter (fun k => k < (supp d).card) = Finset.range (supp d).card := by
      ext k; simp; omega
    rw [Finset.sum_boole, Nat.cast_id, this, Finset.card_range]
  rw [Finset.sum_congr rfl (fun d _ => each d), Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  have split := Finset.card_filter_add_card_filter_not (s := T) (fun d => (supp d).card ≤ k)
  have few := fewSmall T supp inj ne k
  rw [Finset.sum_boole]
  have : (T.filter (fun d => ¬ (supp d).card ≤ k)) = T.filter (fun d => k < (supp d).card) := by
    ext d; simp
  rw [this] at split
  simp only [Nat.cast_id]
  omega

theorem growG (q h : Nat) (two : 2*(h+1) ≤ q) (g c0 c1 : Nat)
    (ih : g*((q+1-2*h)) ≤ (q+1-h)*c0) (pascal : c1*(h+1) = c0*(q-h)) :
    (g + c1) * (q+1-2*(h+1)) ≤ (q+1-(h+1)) * c1 := by
  obtain ⟨b, hb⟩ : ∃ b, q+1-2*(h+1) = b := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, q+1-(h+1) = a := ⟨_, rfl⟩
  have e1 : q+1-2*h = b+2 := by omega
  have e2 : q+1-h = a+1 := by omega
  have e3 : q-h = a := by omega
  have e4 : a = b + h + 1 := by omega
  rw [hb, ha]
  rw [e1, e2] at ih
  rw [e3] at pascal
  have rel : b*(a+1) ≤ (b+2)*a := by nlinarith
  have k1 : g*b*(a+1) ≤ (a+1)*(c0*a) := by
    calc g*b*(a+1) = g*(b*(a+1)) := by ring
      _ ≤ g*((b+2)*a) := Nat.mul_le_mul_left _ rel
      _ = (g*(b+2))*a := by ring
      _ ≤ ((a+1)*c0)*a := Nat.mul_le_mul_right _ ih
      _ = (a+1)*(c0*a) := by ring
  have k2 : g*b ≤ c0*a := by
    have k1' : (a+1)*(g*b) ≤ (a+1)*(c0*a) := by rw [Nat.mul_comm]; exact k1
    exact Nat.le_of_mul_le_mul_left k1' (Nat.succ_pos a)
  calc (g+c1)*b = g*b + c1*b := by ring
    _ ≤ c0*a + c1*b := Nat.add_le_add_right k2 _
    _ = c1*(h+1) + c1*b := by rw [pascal]
    _ = a*c1 := by rw [e4]; ring

theorem growF (q h : Nat) (two : 2*(h+1) ≤ q) (f g1 c0 c1 : Nat)
    (ih : f*(q+1-2*h)^2 ≤ (q+1-h)^2*c0) (gstep : g1 * (q+1-2*(h+1)) ≤ (q+1-(h+1)) * c1)
    (pascal : c1*(h+1) = c0*(q-h)) :
    (f + g1) * (q+1-2*(h+1))^2 ≤ (q+1-(h+1))^2 * c1 := by
  obtain ⟨b, hb⟩ : ∃ b, q+1-2*(h+1) = b := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, q+1-(h+1) = a := ⟨_, rfl⟩
  have e1 : q+1-2*h = b+2 := by omega
  have e2 : q+1-h = a+1 := by omega
  have e3 : q-h = a := by omega
  have e4 : a = b + h + 1 := by omega
  rw [hb, ha] at gstep ⊢
  rw [e1, e2] at ih
  rw [e3] at pascal
  have rel : b*(a+1) ≤ (b+2)*a := by nlinarith
  have rel2 : (b*(a+1))^2 ≤ ((b+2)*a)^2 := Nat.pow_le_pow_left rel 2
  have k1 : (a+1)^2*(f*b^2) ≤ (a+1)^2*(c0*a^2) := by
    calc (a+1)^2*(f*b^2) = f*(b*(a+1))^2 := by ring
      _ ≤ f*((b+2)*a)^2 := Nat.mul_le_mul_left _ rel2
      _ = (f*(b+2)^2)*a^2 := by ring
      _ ≤ ((a+1)^2*c0)*a^2 := Nat.mul_le_mul_right _ ih
      _ = (a+1)^2*(c0*a^2) := by ring
  have k2 : f*b^2 ≤ c0*a^2 := Nat.le_of_mul_le_mul_left k1 (by positivity)
  have k3 : g1*b^2 ≤ a*c1*b := by
    calc g1*b^2 = (g1*b)*b := by ring
      _ ≤ (a*c1)*b := Nat.mul_le_mul_right _ gstep
  calc (f+g1)*b^2 = f*b^2 + g1*b^2 := by ring
    _ ≤ c0*a^2 + a*c1*b := Nat.add_le_add k2 k3
    _ = a*(c0*a) + a*c1*b := by ring
    _ = a*(c1*(h+1)) + a*c1*b := by rw [pascal]
    _ = a^2*c1 := by rw [e4]; ring

noncomputable def Gp (q t : Nat) := ∑ k ∈ Finset.range (t+1), Nat.choose q k
noncomputable def Fp (q h : Nat) := ∑ t ∈ Finset.range (h+1), Gp q t

theorem gBound (q : Nat) : ∀ h, 2*h ≤ q → Gp q h * (q+1-2*h) ≤ (q+1-h) * Nat.choose q h
  | 0, _ => by simp [Gp]
  | h+1, two => by
    have e : Gp q (h+1) = Gp q h + Nat.choose q (h+1) := by
      simp only [Gp]; rw [Finset.sum_range_succ _ (h+1)]
    rw [e]
    exact growG q h two _ _ _ (gBound q h (by omega)) (Nat.choose_succ_right_eq q h)

theorem fBound (q : Nat) : ∀ h, 2*h ≤ q → Fp q h * (q+1-2*h)^2 ≤ (q+1-h)^2 * Nat.choose q h
  | 0, _ => by simp [Fp, Gp]
  | h+1, two => by
    have e : Fp q (h+1) = Fp q h + Gp q (h+1) := by
      simp only [Fp]; rw [Finset.sum_range_succ _ (h+1)]
    rw [e]
    exact growF q h two _ _ _ _ (fBound q h (by omega)) (gBound q (h+1) two) (Nat.choose_succ_right_eq q h)

theorem mainComb {D : Type} [Fintype D] (q M Q : Nat) (supp : D → Finset (Fin q))
    (inj : Function.Injective supp) (ne : ∀ d, (supp d).Nonempty) (w : D → Nat)
    (wM : ∀ d, w d ≤ M) (hQ : ∑ d, w d * (supp d).card ≤ Q) :
    (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range q,
      ((Finset.univ.filter (fun d => j < w d)).card - ∑ i ∈ Finset.range k, Nat.choose q (i+1))) ≤ Q ∧
    ∀ h, 2*h ≤ q → Q ≤ h * ∑ d, w d →
      (∑ d, w d) * (q+1-2*h)^2 ≤ M * ((q+1-h)^2 * Nat.choose q h) := by
  constructor
  · have expand : ∑ d, w d * (supp d).card =
        ∑ j ∈ Finset.range M, ∑ d ∈ Finset.univ.filter (fun d => j < w d), (supp d).card := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      congr 1
      have : (Finset.range M).filter (fun j => j < w d) = Finset.range (w d) := by
        ext j; simp; have := wM d; omega
      rw [this, Finset.card_range]
    refine le_trans ?_ (expand ▸ hQ)
    apply Finset.sum_le_sum
    intro j _
    exact cheapBound _ supp (inj.injOn) (fun d _ => ne d)
  · intro h two hle
    have perD (d : D) : w d * (h+1) ≤ w d * (supp d).card + w d * (h+1-(supp d).card) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have total : (∑ d, w d) * (h+1) ≤ h * (∑ d, w d) + ∑ d, w d * (h+1-(supp d).card) := by
      rw [Finset.sum_mul]
      calc ∑ d, w d * (h+1) ≤ ∑ d, (w d * (supp d).card + w d * (h+1-(supp d).card)) :=
            Finset.sum_le_sum (fun d _ => perD d)
        _ = ∑ d, w d * (supp d).card + ∑ d, w d * (h+1-(supp d).card) := Finset.sum_add_distrib
        _ ≤ h * (∑ d, w d) + ∑ d, w d * (h+1-(supp d).card) := Nat.add_le_add_right (hQ.trans hle) _
    have tw : ∑ d, w d ≤ ∑ d, w d * (h+1-(supp d).card) := by
      have : (∑ d, w d) * (h+1) = h * (∑ d, w d) + ∑ d, w d := by ring
      omega
    have tm : ∑ d, w d * (h+1-(supp d).card) ≤ M * ∑ d, (h+1-(supp d).card) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ => by rw [Nat.mul_comm M, Nat.mul_comm (w d)]; exact Nat.mul_le_mul_left _ (wM d))
    have count : ∑ d, (h+1-(supp d).card) ≤ Fp q h := by
      have each (d : D) : h+1-(supp d).card =
          ∑ t ∈ Finset.range (h+1), if (supp d).card ≤ t then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
        by_cases hc : (supp d).card ≤ h
        · have : (Finset.range (h+1)).filter (fun t => (supp d).card ≤ t) =
              Finset.Ico (supp d).card (h+1) := by
            ext t; simp; omega
          rw [this, Nat.card_Ico]
        · have : (Finset.range (h+1)).filter (fun t => (supp d).card ≤ t) = ∅ := by
            ext t; simp; omega
          rw [this]; simp; omega
      rw [Finset.sum_congr rfl (fun d _ => each d), Finset.sum_comm]
      unfold Fp
      apply Finset.sum_le_sum
      intro t _
      rw [Finset.sum_boole, Nat.cast_id]
      have few := fewSmall (Finset.univ : Finset D) supp inj.injOn (fun d _ => ne d) t
      have g : ∑ i ∈ Finset.range t, Nat.choose q (i+1) ≤ Gp q t := by
        unfold Gp; rw [Finset.sum_range_succ']; omega
      exact few.trans g
    have fb := fBound q h two
    calc (∑ d, w d) * (q+1-2*h)^2 ≤ (M * Fp q h) * (q+1-2*h)^2 :=
          Nat.mul_le_mul_right _ (tw.trans (tm.trans (Nat.mul_le_mul_left _ count)))
      _ = M * (Fp q h * (q+1-2*h)^2) := by ring
      _ ≤ M * ((q+1-h)^2 * Nat.choose q h) := Nat.mul_le_mul_left _ fb

noncomputable def edgesOf (m : Nat) {n : Nat} (E : Finset (Fin n × Fin n)) :
    Finset ((Fin m × Fin n) × (Fin m × Fin n)) :=
  (Finset.univ ×ˢ E).image (fun p : Fin m × (Fin n × Fin n) => ((p.1,p.2.1),(p.1,p.2.2)))

theorem edgesOf_mem {m n : Nat} {E : Finset (Fin n × Fin n)} (i : Fin m) {e : Fin n × Fin n} (he : e ∈ E) :
    ((i,e.1),(i,e.2)) ∈ edgesOf m E :=
  Finset.mem_image.mpr ⟨(i,e), by simp [he], rfl⟩

noncomputable def arrowOf {m n : Nat} {E : Finset (Fin n × Fin n)} (d : Fin m × ↥E × Bool) :
    Arrows (edgesOf m E) :=
  (⟨((d.1,d.2.1.val.1),(d.1,d.2.1.val.2)), edgesOf_mem d.1 d.2.1.property⟩, d.2.2)

theorem arrowOf_inj {m n : Nat} {E : Finset (Fin n × Fin n)} :
    Function.Injective (arrowOf (m := m) (E := E)) := by
  rintro ⟨i,e,b⟩ ⟨i',e',b'⟩ h
  simp only [arrowOf, Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨⟨⟨h1,h2⟩,⟨_,h3⟩⟩,h4⟩ := h
  subst h1; subst h4
  have : e = e' := Subtype.ext (Prod.ext h2 h3)
  subst this; rfl

theorem rowCut {m n : Nat} (E : Finset (Fin n × Fin n)) (weight : (Fin n × Fin n) → Nat) (C : Nat)
    (hcut : ∀ Z : Finset (Fin n), (E.filter (fun e => ¬ (e.1 ∈ Z ↔ e.2 ∈ Z))).sum weight ≤ C)
    (x : Finset (Fin m × Fin n)) :
    ∑ d : Fin m × ↥E × Bool, weight d.2.1.val * (if atom (arrowOf d) x = true then 1 else 0) ≤ m * C := by
  rw [Fintype.sum_prod_type]
  calc ∑ i : Fin m, ∑ y : ↥E × Bool, weight (i,y).2.1.val * (if atom (arrowOf (i,y)) x = true then 1 else 0)
      ≤ ∑ _i : Fin m, C := by
        apply Finset.sum_le_sum
        intro i _
        let Z := Finset.univ.filter (fun v : Fin n => (i,v) ∈ x)
        refine le_trans (le_of_eq ?_) (hcut Z)
        rw [Fintype.sum_prod_type, Finset.sum_filter]
        rw [← Finset.sum_coe_sort E]
        apply Finset.sum_congr rfl
        intro e _
        simp only [Fintype.sum_bool]
        by_cases a : (i, e.val.1) ∈ x <;> by_cases b : (i, e.val.2) ∈ x <;>
          simp [arrowOf, atom, forward, backward, neg, bit, Z, a, b]
    _ = m * C := by simp

theorem concrete {n : Nat} (E : Finset (Fin n × Fin n)) (hne : E.Nonempty)
    (hconn : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ)
    (m q C : Nat) (weight : (Fin n × Fin n) → Nat) (A : Finset (Finset (Fin m × Fin n)))
    (hA : A.card ≤ m+q) (keeps : Keeps (edgesOf m E) (Prod.fst : Fin m × Fin n → Fin m) (n*m) A)
    (hcut : ∀ Z : Finset (Fin n), (E.filter (fun e => ¬ (e.1 ∈ Z ↔ e.2 ∈ Z))).sum weight ≤ C) :
    (∑ j ∈ Finset.range (E.sup weight), ∑ k ∈ Finset.range q,
      (2*m*(E.filter (fun e => j < weight e)).card - ∑ i ∈ Finset.range k, Nat.choose q (i+1))) ≤ m*q*C ∧
    ∀ h : Nat, 2*h ≤ q → q*C ≤ 2*(E.sum weight)*h →
      2*m*(E.sum weight)*(q+1-2*h)^2 ≤ (E.sup weight)*(q+1-h)^2*Nat.choose q h := by
  obtain ⟨e0, he0⟩ := hne
  have onto : Function.Surjective (Prod.fst : Fin m × Fin n → Fin m) := fun i => ⟨(i, e0.1), rfl⟩
  have components : ∀ Z : Finset (Fin m × Fin n), (∀ e ∈ edgesOf m E, e.1 ∈ Z ↔ e.2 ∈ Z) →
      ∀ u v : Fin m × Fin n, u.1 = v.1 → (u ∈ Z ↔ v ∈ Z) := by
    intro Z closed u v huv
    let Zc := Finset.univ.filter (fun w : Fin n => (u.1, w) ∈ Z)
    have hc := hconn Zc (by
      intro e he
      have := closed _ (edgesOf_mem u.1 he)
      simpa [Zc] using this)
    have hu : u ∈ Z ↔ u.2 ∈ Zc := by simp [Zc]
    have hv : v ∈ Z ↔ v.2 ∈ Zc := by
      simp only [Zc, Finset.mem_filter, Finset.mem_univ, true_and]; rw [huv]
    rw [hu, hv]
    rcases hc with h | h <;> simp [h]
  have edgeColor : ∀ e ∈ edgesOf m E, e.1.1 = e.2.1 := by
    intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    rfl
  have hbase : Fintype.card (Fin m × Fin n) ≤ n*m := by simp [Nat.mul_comm]
  obtain ⟨R, _, hR, sep, used⟩ := reps hbase onto components edgeColor keeps
  have hRq : R.card ≤ q := by simp at hR; omega
  let place : ↥R ↪ Fin q := R.equivFin.toEmbedding.trans (Fin.castLEEmb hRq)
  let D := Fin m × ↥E × Bool
  let supp : D → Finset (Fin q) := fun d => (R.attach.filter (fun r => atom (arrowOf d) r.1 = true)).map place
  have memSupp (d : D) (r : ↥R) : place r ∈ supp d ↔ atom (arrowOf d) r.1 = true := by
    simp [supp]
  have inj : Function.Injective supp := by
    intro d d' h
    apply arrowOf_inj
    apply sep
    intro r hr
    have := memSupp d ⟨r,hr⟩
    rw [h, memSupp] at this
    exact Bool.eq_iff_iff.mpr this.symm
  have ne : ∀ d, (supp d).Nonempty := by
    intro d
    obtain ⟨r, hr, ht⟩ := used (arrowOf d)
    exact ⟨place ⟨r,hr⟩, (memSupp d ⟨r,hr⟩).mpr ht⟩
  let w : D → Nat := fun d => weight d.2.1.val
  have wM : ∀ d, w d ≤ E.sup weight := fun d => Finset.le_sup (f := weight) d.2.1.property
  have cardSupp (d : D) : (supp d).card = ∑ r ∈ R.attach, if atom (arrowOf d) r.1 = true then 1 else 0 := by
    simp only [supp, Finset.card_map, Finset.card_filter]
  have hQ : ∑ d, w d * (supp d).card ≤ m*q*C := by
    calc ∑ d, w d * (supp d).card
        = ∑ r ∈ R.attach, ∑ d : D, w d * (if atom (arrowOf d) r.1 = true then 1 else 0) := by
          simp only [cardSupp, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _r ∈ R.attach, m * C := Finset.sum_le_sum (fun r _ => rowCut E weight C hcut r.1)
      _ = R.card * (m * C) := by simp
      _ ≤ q * (m * C) := Nat.mul_le_mul_right _ hRq
      _ = m*q*C := by ring
  have hcount (j : Nat) : (Finset.univ.filter (fun d : D => j < w d)).card =
      2*m*(E.filter (fun e => j < weight e)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    simp only [D, w, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← Finset.sum_coe_sort E (fun e => if j < weight e then 1 else 0)]
    simp only [Finset.sum_add_distrib, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    show (∑ _x : Fin m, ∑ e : ↥E, if j < weight e.1 then 1 else 0) +
      (∑ _x : Fin m, ∑ e : ↥E, if j < weight e.1 then 1 else 0) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsum : ∑ d, w d = 2*m*(E.sum weight) := by
    simp only [D, w, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← Finset.sum_coe_sort E weight]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  obtain ⟨p1, p2⟩ := mainComb q (E.sup weight) (m*q*C) supp inj ne w wM hQ
  refine ⟨?_, ?_⟩
  · simpa only [hcount] using p1
  · intro h two hh
    have hle : m*q*C ≤ h * ∑ d, w d := by
      rw [hsum]
      calc m*q*C = m*(q*C) := by ring
        _ ≤ m*(2*(E.sum weight)*h) := Nat.mul_le_mul_left _ hh
        _ = h*(2*m*(E.sum weight)) := by ring
    have := p2 h two hle
    rw [hsum] at this
    calc 2*m*(E.sum weight)*(q+1-2*h)^2 ≤ (E.sup weight)*((q+1-h)^2*Nat.choose q h) := this
      _ = (E.sup weight)*(q+1-h)^2*Nat.choose q h := by ring

end PEqualNP.Outside.L_meta_57323

theorem PEqualNP.Outside.L_meta_57323 :
∀ (n : Nat) (E : Finset (Fin n × Fin n)), E.Nonempty →
  (∀ e ∈ E, e.1 < e.2) →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) → Z = ∅ ∨ Z = Finset.univ) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let fits := fun (m q : Nat) =>
    let X := Fin m × Fin n
    let W := Finset X
    let edges : Finset (X × X) := (Finset.univ ×ˢ E).image
      (fun p : Fin m × (Fin n × Fin n) => ((p.1,p.2.1),(p.1,p.2.2)))
    let bit := fun (i : X) (x : W) => decide (i ∈ x)
    let neg := fun (i : X) (x : W) => !(bit i x)
    let same := fun (e : X × X) (x : W) => bit e.1 x == bit e.2 x
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
      edges.image same ∪ edges.image (fun e x => !(same e x))
    let need := Finset.univ.image neg ∪ edges.image (fun e x => neg e.1 x && neg e.2 x) ∪
      edges.image (fun e x => bit e.1 x && neg e.2 x) ∪
      edges.image (fun e x => neg e.1 x && bit e.2 x)
    ∃ A : Finset W, A.card ≤ m+q ∧
      ∀ (S : W) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ i, ∃ v ∈ S, v.1 = i) ∧ n*m+3*edges.card-S.card ≤ p
  ∀ (m q C : Nat) (weight : (Fin n × Fin n) → Nat), 0 < m → fits m q →
    (∀ Z : Finset (Fin n),
      (E.filter (fun e => ¬ (e.1 ∈ Z ↔ e.2 ∈ Z))).sum weight ≤ C) →
    let cheapest := fun (N : Nat) =>
      ∑ k ∈ Finset.range q, (N - ∑ i ∈ Finset.range k, Nat.choose q (i+1))
    ((∑ j ∈ Finset.range (E.sup weight),
      cheapest (2*m*(E.filter (fun e => j < weight e)).card)) ≤ m*q*C) ∧
    ∀ h : Nat, 2*h ≤ q → q*C ≤ 2*(E.sum weight)*h →
      2*m*(E.sum weight)*(q+1-2*h)^2 ≤
        (E.sup weight)*(q+1-h)^2*Nat.choose q h := by
  intro n E hne hord hconn fits m q C weight hm hf hcut cheapest
  obtain ⟨A, hA, hk⟩ := hf
  have keeps : PEqualNP.Outside.L_meta_57323.Keeps (PEqualNP.Outside.L_meta_57323.edgesOf m E)
      (Prod.fst : Fin m × Fin n → Fin m) (n*m) A := by
    intro s p
    have hsp := hk s p
    unfold PEqualNP.Outside.L_meta_57323.Can PEqualNP.Outside.L_meta_57323.seeds PEqualNP.Outside.L_meta_57323.need PEqualNP.Outside.L_meta_57323.raw PEqualNP.Outside.L_meta_57323.backward PEqualNP.Outside.L_meta_57323.forward PEqualNP.Outside.L_meta_57323.low PEqualNP.Outside.L_meta_57323.same PEqualNP.Outside.L_meta_57323.neg PEqualNP.Outside.L_meta_57323.bit PEqualNP.Outside.L_meta_57323.edgesOf
    convert hsp using 0 <;> congr!
  have hcut' : ∀ Z : Finset (Fin n),
      (E.filter (fun e => ¬ (e.1 ∈ Z ↔ e.2 ∈ Z))).sum weight ≤ C := by
    intro Z
    convert hcut Z using 3
  have res := PEqualNP.Outside.L_meta_57323.concrete E hne hconn m q C weight A hA keeps hcut'
  convert res

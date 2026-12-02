import PEqualNP.Outside.L_meta_9732

namespace PEqualNP.Outside.L_meta_9750_aux.BankSubstitution
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def good (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
def readGate (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
def stage (w : List Bool) (g : Gate) := w ++ [readGate g w]
def run (gs : List Gate) (w : List Bool) := gs.foldl stage w
def below (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, a.getD i false = true → b.getD i false = true
theorem extend {a b : List Bool} {v w : Bool} (h : below a b) (hv : v=true → w=true) :
    below (a++[v]) (b++[w]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases lt : i<a.length
  · have lt' : i<b.length := h.1 ▸ lt
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left lt,
      List.getElem?_append_left lt'] using h.2 i
  · by_cases eq : i=a.length
    · subst i
      have last (l : List Bool) (x : Bool) : (l++[x]).getD l.length false=x := by
        simp [List.getD_eq_getElem?_getD]
      rw [last,h.1,last]
      exact hv
    · have lo : (a++[v]).length ≤ i := by simp; omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none lo]
theorem gate_mono {a b : List Bool} {g : Gate} (h : below a b) (hg : good g) :
    readGate g a=true → readGate g b=true := by
  have op : g.op=GateOp.and ∨ g.op=GateOp.or := by simpa using hg.1
  rcases op with ha | ho
  · simp only [readGate,ha,GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
    intro ht i hi
    exact h.2 i (ht i hi)
  · simp only [readGate,ho,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
    rintro ⟨i,hi,hh⟩
    exact ⟨i,hi,h.2 i hh⟩
theorem run_mono {a b : List Bool} (gs : List Gate) (ok : ∀ g ∈ gs, good g)
    (h : below a b) : below (run gs a) (run gs b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun t ht => ok _ (by simp [ht])) (extend h (gate_mono h (ok _ (by simp))))


theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (stage w g)).length=_
    rw [ih]
    simp [stage,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

abbrev Inp := Fin 12 → Bool

def select (ports : List Nat) (w : List Bool) := ports.map fun i => w.getD i false

def slot (ports : List Nat) (base i : Nat) :=
  if i < ports.length then ports.getD i 0 else base + (i-ports.length)

def retag (ports : List Nat) (base : Nat) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (slot ports base)⟩

theorem append_shift {α : Type} (x y : List α) (j : Nat) (d : α) :
    (x++y).getD (x.length+j) d = y.getD j d := by
  induction x with
  | nil => simp
  | cons a xs ih => simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.getD_cons_succ] using ih

theorem slot_read (ports : List Nat) (w tail : List Bool)
    (valid : ∀ a ∈ ports,a < w.length) (i : Nat) :
    (w++tail).getD (slot ports w.length i) false = (select ports w++tail).getD i false := by
  by_cases small : i<ports.length
  · have j := valid ports[i] (List.getElem_mem small)
    have sm : i < (select ports w).length := by simpa [select] using small
    rw [slot,if_pos small,List.getD_eq_getElem _ _ small,List.getD_eq_getElem _ _ (by simpa using Nat.lt_of_lt_of_le j (Nat.le_add_right _ _)),
      List.getD_eq_getElem _ _ (by simpa using Nat.lt_of_lt_of_le sm (Nat.le_add_right _ _))]
    rw [List.getElem_append_left j,List.getElem_append_left sm]
    simp only [select,List.getElem_map,List.getD_eq_getElem _ _ j]
  · have h : (select ports w).length+(i-ports.length)=i := by simp [select]; omega
    calc (w++tail).getD (slot ports w.length i) false = tail.getD (i-ports.length) false := by
           rw [slot,if_neg small,append_shift]
         _ = (select ports w++tail).getD ((select ports w).length+(i-ports.length)) false := (append_shift _ _ _ _).symm
         _ = _ := by rw [h]

theorem retag_read (ports : List Nat) (w tail : List Bool) (g : Gate)
    (valid : ∀ a ∈ ports,a<w.length) :
    readGate (retag ports w.length g) (w++tail) = readGate g (select ports w++tail) := by
  simp only [readGate,retag,List.map_map,Function.comp_def,slot_read ports w tail valid]

theorem splice_suffix (ports : List Nat) (w tail : List Bool) (post : List Gate)
    (valid : ∀ a ∈ ports,a<w.length) (i : Nat) :
    (run (post.map (retag ports w.length)) (w++tail)).getD (slot ports w.length i) false =
      (run post (select ports w++tail)).getD i false := by
  induction post generalizing tail with
  | nil => exact slot_read ports w tail valid i
  | cons g gs ih =>
    change (run (gs.map (retag ports w.length)) ((w++tail)++[readGate (retag ports w.length g) (w++tail)])).getD _ _ =
      (run gs ((select ports w++tail)++[readGate g (select ports w++tail)])).getD _ _
    rw [retag_read ports w tail g valid,List.append_assoc,List.append_assoc]
    apply ih

def splice (pre post : List Gate) (ports : List Nat) (out : Nat) : Circuit :=
  ⟨pre++post.map (retag ports (12+pre.length)),slot ports (12+pre.length) out⟩

theorem splice_eval (pre post : List Gate) (ports : List Nat) (out : Nat) (x : Inp)
    (valid : ∀ a ∈ ports,a<12+pre.length) :
    (splice pre post ports out).eval (List.ofFn x) =
      (run post (select ports (run pre (List.ofFn x)))).getD out false := by
  let w := run pre (List.ofFn x)
  have len : w.length=12+pre.length := by simp [w,runLength]
  change ((pre++post.map (retag ports (12+pre.length))).foldl stage (List.ofFn x)).getD _ _ = _
  rw [List.foldl_append]
  change (run (post.map (retag ports (12+pre.length))) w).getD (slot ports (12+pre.length) out) false = _
  have v : ∀ a ∈ ports,a<w.length := by simpa [len] using valid
  simpa only [List.append_nil,len] using splice_suffix ports w [] post v out

theorem splice_good (pre post : List Gate) (ports : List Nat) (out : Nat)
    (hp : ∀ g∈pre,good g) (hs : ∀ g∈post,good g) : Monotone2 (splice pre post ports out) := by
  intro g hg
  change g∈pre++post.map (retag ports (12+pre.length)) at hg
  rcases List.mem_append.mp hg with h | h
  · exact hp _ h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    simpa [good,retag] using hs a ha

theorem splice_size (pre post : List Gate) (ports : List Nat) (out : Nat) :
    (splice pre post ports out).size = pre.length + post.length := by simp [splice,Circuit.size]
open PEqualNP.Outside.L_meta_9732_aux

def leInput (x y : Inp) := ∀ i,x i=true → y i=true

theorem select_below (ports : List Nat) {a b : List Bool} (h : below a b) : below (select ports a) (select ports b) := by
  refine ⟨by simp [select],?_⟩
  intro j hj
  by_cases lt : j < ports.length
  · have eq (w : List Bool) : (select ports w).getD j false = w.getD ports[j] false := by
      simp [select,List.getD_eq_getElem?_getD, lt]
    rw [eq] at hj ⊢
    exact h.2 _ hj
  · have stop : (select ports a).length ≤ j := by simpa [select] using Nat.le_of_not_gt lt
    rw [List.getD_eq_default _ _ stop] at hj
    exact Bool.noConfusion hj

theorem raw_below {x y : Inp} (h : leInput x y) : below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp,?_⟩
  intro j hj
  by_cases lt : j < 12
  · have eq (w : Inp) : (List.ofFn w).getD j false = w ⟨j,lt⟩ := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos lt,Option.getD_some]
    rw [eq] at hj ⊢
    exact h _ hj
  · have stop : (List.ofFn x).length ≤ j := by simpa using Nat.le_of_not_gt lt
    rw [List.getD_eq_default _ _ stop] at hj
    exact Bool.noConfusion hj

def bank (pre : List Gate) (ports : List Nat) (x : Inp) := select ports (run pre (List.ofFn x))

theorem physical_menu_price (pre post : List Gate) (ports : List Nat) (out : Nat)
    (hp : ∀ g∈pre, good g) (hs : ∀ g∈post,good g) (valid : ∀ i∈ports,i<12+pre.length)
    (old : Inp → List Bool) (fit : ∀ x, (run post (old x)).getD out false=true ↔ G12Edge x)
    (pos neg : Inp → Prop)
    (pcover : ∀ x, G12Edge x → ∃ p, pos p ∧ G12Edge p ∧ leInput p x)
    (ncover : ∀ x, ¬G12Edge x → ∃ n, neg n ∧ ¬G12Edge n ∧ leInput x n)
    (up : ∀ p,pos p → below (old p) (bank pre ports p))
    (down : ∀ n,neg n → below (bank pre ports n) (old n)) : 21 ≤ pre.length+post.length := by
  by_contra! low
  apply g12_lb_21 (splice pre post ports out) (splice_good pre post ports out hp hs)
    (by rw [splice_size]; omega)
  intro x
  rw [splice_eval pre post ports out x valid]
  change (run post (bank pre ports x)).getD out false=true ↔ G12Edge x
  have inc {x y : Inp} (xy : leInput x y) : below (bank pre ports x) (bank pre ports y) :=
    select_below ports (run_mono pre hp (raw_below xy))
  constructor
  · intro hx
    by_contra no
    obtain ⟨n,hn,absent,hxn⟩ := ncover x no
    have reached := (run_mono post hs (inc hxn)).2 out hx
    exact absent ((fit n).mp ((run_mono post hs (down n hn)).2 out reached))
  · intro hx
    obtain ⟨p,hp',yes,hpx⟩ := pcover x hx
    have reached := (run_mono post hs (up p hp')).2 out ((fit p).mpr yes)
    exact (run_mono post hs (inc hpx)).2 out reached
end PEqualNP.Outside.L_meta_9750_aux.BankSubstitution

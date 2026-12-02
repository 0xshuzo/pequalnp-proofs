import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_48506_aux.Bank
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
deriving instance DecidableEq for GateOp
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
def signal (s : List Bool) (k : Nat) := s.getD k false
def atGate (g : Gate) (s : List Bool) := g.op.eval (g.inputs.map (signal s))
def Rel (s t : List Bool) := ∀ i,signal s i=true → signal t i=true
def Mono (g : Gate) := (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2
theorem snoc_signal (s : List Bool) (v : Bool) (i : Nat) :
    signal (s++[v]) i = if i=s.length then v else signal s i := by
  unfold signal
  rcases lt_trichotomy i s.length with h|h|h
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · subst i
    simp [List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (by omega)]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]

lemma wAppend (a b : List Gate) (w : List Bool) : W (a++b) w=W b (W a w) := by simp [W,List.foldl_append]
lemma wLength (a : List Gate) (w : List Bool) : (W a w).length=w.length+a.length := by
  induction a generalizing w with
  | nil => simp [W]
  | cons g a ih => change (W a (w++[atGate g w])).length=_; rw [ih]; simp; omega

def tapGate (ρ : Nat → Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map ρ⟩
def compareBits (dir a b : Bool) : Prop :=
  if dir then a = true → b = true else b = true → a = true
def cutOrder (dir : Bool) (K : Nat → Prop) (ρ : Nat → Nat) (s t : List Bool) :=
  ∀ i, K i → compareBits dir (signal s i) (signal t (ρ i))
def aligned (K : Nat → Prop) (ρ : Nat → Nat) (a b : Nat) :=
  ∀ i, K i → ∀ j, (ρ i = b+j ↔ i = a+j)
lemma evalMono {g : Gate} (mono : Mono g) (f h : Nat → Bool)
    (ord : ∀ i∈g.inputs, f i = true → h i = true) :
    g.op.eval (g.inputs.map f)=true → g.op.eval (g.inputs.map h)=true := by
  rcases mono.1 with eq|eq
  · simp only [eq,GateOp.eval,List.all_eq_true,List.mem_map,id_eq]
    intro all v hv
    obtain ⟨k,hk,rfl⟩ := hv
    exact ord k hk (all _ ⟨k,hk,rfl⟩)
  · simp only [eq,GateOp.eval,List.any_eq_true,List.mem_map,id_eq]
    rintro ⟨v,⟨k,hk,rfl⟩,on⟩
    exact ⟨_,⟨k,hk,rfl⟩,ord k hk on⟩

lemma tap_eval (ρ : Nat → Nat) (g : Gate) (t : List Bool) :
    atGate (tapGate ρ g) t = g.op.eval (g.inputs.map (fun i => signal t (ρ i))) := by
  simp [atGate,tapGate,List.map_map,Function.comp_def]
lemma advance {dir : Bool} {K : Nat → Prop} {ρ : Nat → Nat} {s t : List Bool}
    (align : aligned K ρ s.length t.length) (ord : cutOrder dir K ρ s t)
    {a b : Bool} (bit : compareBits dir a b) :
    cutOrder dir K ρ (s++[a]) (t++[b]) := by
  intro i hi
  have E : ρ i = t.length ↔ i = s.length := by simpa using align i hi 0
  rw [snoc_signal,snoc_signal]
  by_cases q : i=s.length
  · simpa only [if_pos q,if_pos (E.mpr q)] using bit
  · simpa only [if_neg q,if_neg (fun h => q (E.mp h))] using ord i hi
lemma advanceAligned {K : Nat → Prop} {ρ : Nat → Nat} {s t : List Bool}
    (align : aligned K ρ s.length t.length) (a b : Bool) :
    aligned K ρ (s++[a]).length (t++[b]).length := by
  intro i hi j
  simpa [Nat.add_assoc,Nat.add_comm 1 j] using align i hi (1+j)

theorem flowCut (dir : Bool) (K : Nat → Prop) (ρ : Nat → Nat)
    (gs : List Gate) (s t : List Bool) (good : ∀ g∈gs,Mono g)
    (read : ∀ g∈gs,∀ i∈g.inputs,K i)
    (align : aligned K ρ s.length t.length) (ord : cutOrder dir K ρ s t) :
    cutOrder dir K ρ (W gs s) (W (gs.map (tapGate ρ)) t) := by
  induction gs generalizing s t with
  | nil => exact ord
  | cons g gs ih =>
    change cutOrder dir K ρ (W gs (s++[atGate g s]))
      (W (gs.map (tapGate ρ)) (t++[atGate (tapGate ρ g) t]))
    apply ih _ _ (fun g hg => good g (by simp [hg]))
      (fun q hq => read q (by simp [hq])) (advanceAligned align _ _)
    apply advance align ord
    rw [tap_eval]
    have m := good g (by simp)
    have h := read g (by simp)
    cases dir
    · exact evalMono m _ _ (fun i hi => ord i (h i hi))
    · exact evalMono m _ _ (fun i hi => ord i (h i hi))

theorem replacePrefix {n : Nat} (f : (Fin n→Bool)→Bool) (pre repair post : List Gate)
    (K : Nat → Prop) (ρ : Nat → Nat) (out : Nat)
    (cost : repair.length ≤ pre.length) (align : aligned K ρ (n+pre.length) (n+repair.length))
    (mon : ∀ g∈repair,Mono g) (good : ∀ g∈post,Mono g) (obs : K out)
    (read : ∀ g∈post,∀ i∈g.inputs,K i)
    (cert : ∀ x : Fin n→Bool, cutOrder (f x) K ρ (W pre (List.ofFn x)) (W repair (List.ofFn x)))
    (src : ∀ x : Fin n→Bool,(Circuit.mk (pre++post) out).eval (List.ofFn x)=f x) :
    let D := Circuit.mk (repair++post.map (tapGate ρ)) (ρ out)
    Monotone2 D ∧ D.size ≤ (Circuit.mk (pre++post) out).size ∧
       ∀ x : Fin n→Bool,D.eval (List.ofFn x)=f x := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have mem : g∈repair++post.map (tapGate ρ) := hg
    have mm : Mono g := by
      rcases List.mem_append.mp mem with a|b
      · exact mon g a
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp b
      simpa [Mono,tapGate] using good z hz
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
      (show (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 from mm)
  · simpa [Circuit.size] using Nat.add_le_add_right cost post.length
  · intro x
    have eq := src x
    change signal (W (pre++post) (List.ofFn x)) out = f x at eq
    change signal (W (repair++post.map (tapGate ρ)) (List.ofFn x)) (ρ out) = f x
    rw [wAppend] at eq ⊢
    have al : aligned K ρ (W pre (List.ofFn x)).length (W repair (List.ofFn x)).length := by
      simpa only [wLength,List.length_ofFn] using align
    have h := flowCut (f x) K ρ post _ _ good read al (cert x) out obs
    cases truth : f x with
    | true => rw [truth] at h; exact h (eq.trans truth)
    | false =>
      rw [truth] at h
      apply Bool.eq_false_iff.mpr
      intro yes
      have actual := h yes
      rw [eq,truth] at actual
      contradiction
theorem replaceFrom {n : Nat} (f : (Fin n→Bool)→Bool) (pre repair post : List Gate)
    (K : Nat → Prop) (ρ : Nat → Nat) (out : Nat)
    (cost : repair.length ≤ pre.length) (align : aligned K ρ (n+pre.length) (n+repair.length))
    (mon : ∀ g∈repair,Mono g) (good : ∀ g∈post,Mono g) (obs : K out)
    (read : ∀ g∈post,∀ i∈g.inputs,K i)
    (cert : ∀ x : Fin n→Bool, ∃ q : Fin n→Bool, f q=f x ∧
       cutOrder (f x) K ρ (W pre (List.ofFn q)) (W repair (List.ofFn x)))
    (src : ∀ x : Fin n→Bool,(Circuit.mk (pre++post) out).eval (List.ofFn x)=f x) :
    let D := Circuit.mk (repair++post.map (tapGate ρ)) (ρ out)
    Monotone2 D ∧ D.size ≤ (Circuit.mk (pre++post) out).size ∧
       ∀ x : Fin n→Bool,D.eval (List.ofFn x)=f x := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have mem : g∈repair++post.map (tapGate ρ) := hg
    have mm : Mono g := by
      rcases List.mem_append.mp mem with a|b
      · exact mon g a
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp b
      simpa [Mono,tapGate] using good z hz
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
      (show (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 from mm)
  · simpa [Circuit.size] using Nat.add_le_add_right cost post.length
  · intro x
    obtain ⟨q,hq,ord⟩:=cert x
    have eq := (src q).trans hq
    change signal (W (pre++post) (List.ofFn q)) out = f x at eq
    change signal (W (repair++post.map (tapGate ρ)) (List.ofFn x)) (ρ out) = f x
    rw [wAppend] at eq ⊢
    have al : aligned K ρ (W pre (List.ofFn q)).length (W repair (List.ofFn x)).length := by
      simpa only [wLength,List.length_ofFn] using align
    have h := flowCut (f x) K ρ post _ _ good read al ord out obs
    cases truth : f x with
    | true => rw [truth] at h; exact h (eq.trans truth)
    | false =>
      rw [truth] at h
      apply Bool.eq_false_iff.mpr
      intro yes
      have actual := h yes
      rw [eq,truth] at actual
      contradiction
end PEqualNP.Outside.L_meta_48506_aux.Bank

import PEqualNP.Defs
namespace SignedCorner9822

inductive Shape where
  | blank | x (p : Bool) | y (p : Bool) | box (p q : Bool)
  deriving DecidableEq
instance : Fintype Shape where
  elems := {.blank,.x false,.x true,.y false,.y true,
    .box false false,.box false true,.box true false,.box true true}
  complete s := by cases s with
    | blank => decide
    | x p => cases p <;> decide
    | y p => cases p <;> decide
    | box p q => cases p <;> cases q <;> decide
abbrev T := Fin 16
def ix (p q : Bool) : Nat := (if p then 1 else 0) + (if q then 2 else 0)
def eval (t : T) (p q : Bool) := t.val.testBit (ix p q)
def join (o p q : Bool) := if o then p || q else p && q
def op (o : Bool) (u v : T) : T := Fin.ofNat 16 (if o then u.val ||| v.val else u.val &&& v.val)
def neg (u : T) : T := Fin.ofNat 16 (15-u.val)
def fits (s : Shape) (u : T) : Bool :=
  u==0 || u==15 || match s with
    | .blank => false
    | .x p => u == (if p then 10 else 5)
    | .y q => u == (if q then 12 else 3)
    | .box p q =>
      u==10 || u==5 || u==12 || u==3 ||
      u.val == 2^ix p q || u.val == 15-2^ix p q
def left : Shape → Nat | .x _ | .box _ _ => 1 | _ => 0
def right : Shape → Nat | .y _ | .box _ _ => 1 | _ => 0
def invert : Shape → Shape
  | .x p => .x (!p)
  | .y q => .y (!q)
  | s => s
def merge (o : Bool) : Shape → Shape → Shape
  | .blank,s | s,.blank => s
  | .x p,.y q | .y q,.x p => .box (xor o p) (xor o q)
  | _,_ => .blank

theorem negPrice : ∀ a, left (invert a) = left a ∧ right (invert a) = right a := by decide
theorem negFits : ∀ s u, fits s u=true → fits (invert s) (neg u)=true := by decide +kernel
theorem negEval : ∀ u p q, eval (neg u) p q = !eval u p q := by decide +kernel
theorem opEval : ∀ o u v p q, eval (op o u v) p q = join o (eval u p q) (eval v p q) := by decide +kernel
theorem opPrice : ∀ o s t, left s+left t ≤ 1 → right s+right t ≤ 1 →
    left (merge o s t)=left s+left t ∧ right (merge o s t)=right s+right t := by decide +kernel
set_option maxHeartbeats 2500000 in
theorem opFits : ∀ o s t, left s+left t ≤ 1 → right s+right t ≤ 1 →
    ∀ u v, fits s u=true → fits t v=true → fits (merge o s t) (op o u v)=true := by decide +kernel
theorem ex : ∀ p q, eval 10 p q = p := by decide
theorem ey : ∀ p q, eval 12 p q = q := by decide
theorem ez : ∀ p q, eval 0 p q = false := by decide
theorem eo : ∀ p q, eval 15 p q = true := by decide

inductive Branch (W : Type) where
  | fst | snd | raw (w : W) | inv (f : Branch W) | gate (o : Bool) (f g : Branch W)
def counts {W} (j : Bool) : Branch W → Nat
  | .fst => if j then 0 else 1
  | .snd => if j then 1 else 0
  | .raw _ => 0
  | .inv f => counts j f
  | .gate _ f g => counts j f + counts j g
def value {W} (x : W → Bool) (p q : Bool) : Branch W → Bool
  | .fst => p
  | .snd => q
  | .raw w => x w
  | .inv f => !value x p q f
  | .gate o f g => join o (value x p q f) (value x p q g)
theorem shape {W} (f : Branch W) (one : counts false f ≤ 1) (two : counts true f ≤ 1) :
    ∃ s, left s=counts false f ∧ right s=counts true f ∧
      ∀ x : W → Bool, ∃ u, fits s u=true ∧ ∀ p q, value x p q f=eval u p q := by
  induction f with
  | fst => exact ⟨.x true,rfl,rfl,fun _ => ⟨10,rfl,fun p q => (ex p q).symm⟩⟩
  | snd => exact ⟨.y true,rfl,rfl,fun _ => ⟨12,rfl,fun p q => (ey p q).symm⟩⟩
  | raw w =>
    refine ⟨.blank,rfl,rfl,?_⟩
    intro x
    cases h : x w
    · exact ⟨0,rfl,fun p q => h.trans (ez p q).symm⟩
    · exact ⟨15,rfl,fun p q => h.trans (eo p q).symm⟩
  | inv f ih =>
    obtain ⟨s,hl,hr,hs⟩ := ih one two
    refine ⟨invert s,(negPrice s).1.trans hl,(negPrice s).2.trans hr,?_⟩
    intro x
    obtain ⟨u,hu,he⟩ := hs x
    exact ⟨neg u,negFits s u hu,fun p q => by simp only [value,he,negEval]⟩
  | gate o f g ih jh =>
    simp only [counts] at one two ⊢
    obtain ⟨s,hl,hr,hs⟩ := ih (by omega) (by omega)
    obtain ⟨t,ml,mr,ht⟩ := jh (by omega) (by omega)
    have l : left s+left t ≤ 1 := by omega
    have r : right s+right t ≤ 1 := by omega
    obtain ⟨a,b⟩ := opPrice o s t l r
    refine ⟨merge o s t, by omega, by omega, ?_⟩
    intro x
    obtain ⟨u,hu,eu⟩ := hs x
    obtain ⟨v,hv,ev⟩ := ht x
    exact ⟨op o u v,opFits o s t l r u v hu hv,fun p q => by simp only [value,eu,ev,opEval]⟩

def after (a b : Bool) (u : T) : T :=
  if a then (if b then 15 else neg u) else (if b then u else 0)
def allowedPair (u v : T) : Bool :=
  ([0,1,2,3] : List Nat).any fun i =>
    let ok := fun (z : T) => [0,15,10,5,12,3].contains z || z.val == 2^i || z.val == 15-2^i
    ok u && ok v
theorem outerTables : ∀ s u v a b c d, fits s u=true → fits s v=true →
    allowedPair (after a b u) (after c d v)=true := by decide +kernel
theorem afterEval : ∀ a b u p q, eval (after a b u) p q = (if eval u p q then b else a) := by decide +kernel
theorem conflict {W} (f : Branch W) (one : counts false f ≤ 1) (two : counts true f ≤ 1)
    (x y : W → Bool) (h g : Bool → Bool) :
    ∃ u v, allowedPair u v=true ∧
        (∀ p q, h (value x p q f)=eval u p q) ∧ (∀ p q, g (value y p q f)=eval v p q) := by
  obtain ⟨s,_,_,hs⟩ := shape f one two
  obtain ⟨u,hu,eu⟩ := hs x
  obtain ⟨v,hv,ev⟩ := hs y
  refine ⟨after (h false) (h true) u,after (g false) (g true) v,outerTables s u v _ _ _ _ hu hv,?_,?_⟩
  · intro p q
    rw [eu,afterEval]
    cases eval u p q <;> rfl
  · intro p q
    rw [ev,afterEval]
    cases eval v p q <;> rfl
end SignedCorner9822

namespace SignedSlices9822
open SignedCorner9822
variable {V : Type} [DecidableEq V]
inductive Slice (V : Type) where
  | raw (v : V) | port (n : Nat) | inv (s : Slice V) | gate (o : Bool) (s t : Slice V)
def read (x : V → Bool) (past : List Bool) : Slice V → Bool
  | .raw v => x v
  | .port n => past.getD n false
  | .inv s => !read x past s
  | .gate o s t => join o (read x past s) (read x past t)
def uses (v : V) : Slice V → Nat
  | .raw w => if w=v then 1 else 0
  | .port _ => 0
  | .inv s => uses v s
  | .gate _ s t => uses v s + uses v t
def bind (x : V → Bool) (i j : V) (p q : Bool) (v : V) : Bool :=
  if v=i then p else if v=j then q else x v
def env (x : V → Bool) (past : List Bool) : Sum V Nat → Bool
  | .inl v => x v
  | .inr n => past.getD n false
def branch (i j : V) : Slice V → Branch (Sum V Nat)
  | .raw v => if v=i then .fst else if v=j then .snd else .raw (.inl v)
  | .port n => .raw (.inr n)
  | .inv s => .inv (branch i j s)
  | .gate o s t => .gate o (branch i j s) (branch i j t)
theorem countBranch (i j : V) (ne : i≠j) (s : Slice V) :
    counts false (branch i j s)=uses i s ∧ counts true (branch i j s)=uses j s := by
  induction s with
  | raw v =>
    by_cases h : v=i
    · subst v; simp [branch,uses,counts,ne]
    · by_cases u : v=j
      · subst v; simp [branch,uses,counts,h]
      · simp [branch,uses,counts,h,u]
  | port => simp [branch,uses,counts]
  | inv s ih => exact ih
  | gate o s t a b => simp only [branch,counts,uses,a.1,a.2,b.1,b.2,and_self]
theorem readBranch (x : V → Bool) (past : List Bool) (i j : V) (p q : Bool) (s : Slice V) :
    read (bind x i j p q) past s = value (env x past) p q (branch i j s) := by
  induction s with
  | raw v =>
    by_cases h : v=i
    · simp [bind,branch,value,read,h]
    · by_cases u : v=j
      · subst v; simp [bind,branch,value,read,env,h]
      · simp [bind,branch,value,read,env,h,u]
  | port => rfl
  | inv s hs => simp only [branch,value,read,hs]
  | gate o s t a b => simp only [branch,value,read,a,b]
theorem quiet (s : Slice V) (x : V → Bool) (past : List Bool) (i j : V) (p q : Bool)
    (hi : uses i s=0) (hj : uses j s=0) :
    read (bind x i j p q) past s = read x past s := by
  induction s with
  | raw v =>
    have a : v≠i := by intro e; simp [uses,e] at hi
    have b : v≠j := by intro e; simp [uses,e] at hj
    simp [bind,read,a,b]
  | port => rfl
  | inv s hs => simp only [read, hs hi hj]
  | gate o s t a b =>
    simp only [uses] at hi hj
    have e := a (by omega) (by omega)
    have f := b (by omega) (by omega)
    simp only [read,e,f]

def run (x : V → Bool) : List (Slice V) → List Bool → List Bool
  | [],w => w
  | s::ss,w => run x ss (w++[read x w s])
theorem quietRun (ss : List (Slice V)) (x : V → Bool) (i j : V) (p q : Bool)
    (calm : ∀ s∈ss, uses i s=0 ∧ uses j s=0) (past : List Bool) :
    run (bind x i j p q) ss past = run x ss past := by
  induction ss generalizing past with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨a,b⟩ := calm s (by simp)
    simp only [run,quiet s x past i j p q a b]
    exact ih (fun t ht => calm t (List.mem_cons_of_mem _ ht)) _

def result (x : V → Bool) (pre : List (Slice V)) (f : Slice V) (post : List (Slice V)) (out : Nat) :=
  let w := run x pre []
  (run x post (w++[read x w f])).getD out false
theorem oneStage (x : V → Bool) (i j : V) (pre : List (Slice V)) (f : Slice V)
    (post : List (Slice V)) (out : Nat)
    (before : ∀ s∈pre, uses i s=0 ∧ uses j s=0) (later : ∀ s∈post, uses i s=0 ∧ uses j s=0) :
    ∃ h : Bool → Bool, ∀ p q,
      result (bind x i j p q) pre f post out =
      h (value (env x (run x pre [])) p q (branch i j f)) := by
  refine ⟨fun b => (run x post (run x pre [] ++ [b])).getD out false,?_⟩
  intro p q
  unfold result
  simp only [quietRun pre x i j p q before, quietRun post x i j p q later,readBranch]

theorem differentCorners (i j : V) (ne : i≠j) (pre post : List (Slice V))
    (f : Slice V) (out : Nat) (one : uses i f ≤ 1) (two : uses j f ≤ 1)
    (before : ∀ s∈pre, uses i s=0 ∧ uses j s=0) (later : ∀ s∈post, uses i s=0 ∧ uses j s=0)
    (x y : V → Bool) :
    ∃ u v, allowedPair u v=true ∧
       (∀ p q, result (bind x i j p q) pre f post out=eval u p q) ∧
       (∀ p q, result (bind y i j p q) pre f post out=eval v p q) := by
  obtain ⟨h,eh⟩ := oneStage x i j pre f post out before later
  obtain ⟨g,eg⟩ := oneStage y i j pre f post out before later
  have counts := countBranch i j ne f
  obtain ⟨u,v,ok,hu,hv⟩ := conflict (branch i j f) (by omega) (by omega)
    (env x (run x pre [])) (env y (run y pre [])) h g
  exact ⟨u,v,ok,fun p q => (eh p q).trans (hu p q),fun p q => (eg p q).trans (hv p q)⟩
end SignedSlices9822

namespace Tokens9822
open SignedCorner9822 SignedSlices9822
variable {V : Type} [DecidableEq V]
def mass (v : V) : List (Slice V) → Nat
  | [] => 0
  | s::ss => uses v s + mass v ss
theorem massAppend (v : V) (a b : List (Slice V)) :
    mass v (a++b) = mass v a + mass v b := by
  induction a with
  | nil => simp [mass]
  | cons s l ih => simp [mass,ih,Nat.add_assoc]
theorem zeroMass (v : V) (ss : List (Slice V)) (z : mass v ss=0) : ∀ t∈ss, uses v t=0 := by
  induction ss with
  | nil => simp
  | cons s r ih =>
    simp only [mass] at z
    intro t ht
    rcases List.mem_cons.mp ht with e|h
    · subst t; omega
    · exact ih (by omega) t h

/-- A shared value is stored once and issued as two references. Binary gates
consume two available values and return one; inversions preserve the balance. -/
inductive Build (initial : List (Slice V)) : List (Slice V) → List (Slice V) → Nat → Prop
  | start : Build initial [] initial 0
  | perm {ss a b k} : Build initial ss a k → a.Perm b → Build initial ss b k
  | neg {ss a w k} : Build initial ss (a::w) k → Build initial ss (.inv a::w) k
  | gate {ss a b w k} (o : Bool) : Build initial ss (a::b::w) k → Build initial ss (.gate o a b::w) (k+1)
  | copy {ss a w k} : Build initial ss (a::w) k →
      Build initial (ss++[a]) (.port ss.length :: .port ss.length :: w) k

theorem massPerm (v : V) {a b : List (Slice V)} (p : a.Perm b) : mass v a = mass v b := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [mass,ih]
  | swap x y r => simp [mass,Nat.add_comm,Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem conservation {init ss w : List (Slice V)} {k : Nat} (h : Build init ss w k) :
    init.length+ss.length = w.length+k ∧ ∀ v, mass v ss + mass v w = mass v init := by
  induction h with
  | start => exact ⟨by simp,fun _ => by simp [mass]⟩
  | perm _ p ih =>
    exact ⟨by rw [←p.length_eq]; exact ih.1, fun v => by rw [←massPerm v p]; exact ih.2 v⟩
  | neg _ ih =>
    refine ⟨ih.1,?_⟩
    intro v; exact ih.2 v
  | gate o _ ih =>
    refine ⟨?_,?_⟩
    · have h := ih.1
      simp only [List.length_cons] at h ⊢
      omega
    · intro v; have h := ih.2 v
      simp only [mass,uses] at h ⊢
      omega
  | copy _ ih =>
    constructor
    · have h := ih.1
      simp only [List.length_append,List.length_cons,List.length_nil] at h ⊢
      omega
    · intro v
      have h := ih.2 v
      simp only [massAppend,mass,uses] at h ⊢
      omega

def owner (v : V) : List (Slice V) → Nat
  | [] => 0
  | s::ss => if uses v s=0 then owner v ss+1 else 0
theorem ownerBound (v : V) (ss : List (Slice V)) (u : mass v ss=1) :
    owner v ss < ss.length := by
  induction ss with
  | nil => simp [mass] at u
  | cons s r ih =>
    simp only [mass] at u
    by_cases z : uses v s=0
    · have h := ih (by omega)
      simp [owner,z,h]
    · simp [owner,z]

theorem ownersMeet (i j : V) (ss : List (Slice V)) (ui : mass i ss=1) (uj : mass j ss=1)
    (eq : owner i ss=owner j ss) :
    ∃ pre f post, ss=pre++f::post ∧ uses i f=1 ∧ uses j f=1 ∧
      (∀ s∈pre, uses i s=0 ∧ uses j s=0) ∧ (∀ s∈post, uses i s=0 ∧ uses j s=0) := by
  induction ss with
  | nil => simp [mass] at ui
  | cons s r ih =>
    simp only [mass] at ui uj
    by_cases a : uses i s=0 <;> by_cases b : uses j s=0
    · have e : owner i r=owner j r := by simpa [owner,a,b] using eq
      obtain ⟨pre,f,post,m,fi,fj,first,last⟩ := ih (by omega) (by omega) e
      refine ⟨s::pre,f,post,by simp [m],fi,fj,?_,last⟩
      intro t ht
      rcases List.mem_cons.mp ht with h|h
      · subst t; exact ⟨a,b⟩
      · exact first _ h
    · simp [owner,a,b] at eq
    · simp [owner,a,b] at eq
    · refine ⟨[],s,r,rfl,by omega,by omega,by simp,?_⟩
      intro t ht
      exact ⟨zeroMass i r (by omega) t ht,zeroMass j r (by omega) t ht⟩

theorem runAppend (x : V → Bool) (a b : List (Slice V)) (past : List Bool) :
    run x (a++b) past = run x b (run x a past) := by
  induction a generalizing past with
  | nil => rfl
  | cons s r ih => exact ih _
def output (ss : List (Slice V)) (out : Nat) (x : V → Bool) :=
  (run x ss []).getD out false
def compatible (F : (V → Bool) → Bool) (i j : V) :=
  ∀ x y, ∃ u v, allowedPair u v=true ∧
      (∀ p q, F (bind x i j p q)=eval u p q) ∧
      (∀ p q, F (bind y i j p q)=eval v p q)
theorem color {init ss : List (Slice V)} {k out : Nat} {f : Slice V}
    (build : Build init ss [f] k) (once : ∀ v, mass v init=1) :
    ∃ c : V → Fin (ss++[f]).length,
      init.length+(ss++[f]).length=k+2 ∧
      ∀ i j, i≠j → c i=c j → compatible (output (ss++[f]) out) i j := by
  obtain ⟨len,m⟩ := conservation build
  have per (v : V) : mass v (ss++[f])=1 := by rw [massAppend, m v, once v]
  refine ⟨fun v => ⟨owner v (ss++[f]),ownerBound _ _ (per v)⟩,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢
    omega
  · intro i j ne eq
    have same : owner i (ss++[f])=owner j (ss++[f]) := congrArg Fin.val eq
    obtain ⟨pre,s,post,e,hi,hj,hp,ht⟩ := ownersMeet i j _ (per i) (per j) same
    intro x y
    have kx := differentCorners i j ne pre post s out (by omega) (by omega) hp ht x y
    simpa only [e,output,runAppend,run,result] using kx
end Tokens9822


namespace CornerTicket9822
open SignedCorner9822
abbrev V := Fin 12
def vec (n : Nat) (i : V) := n.testBit i.val
def bind (x : V → Bool) (i j : V) (p q : Bool) (v : V) : Bool :=
  if v=i then p else if v=j then q else x v
def compatible (D : (V → Bool) → Bool) (i j : V) :=
  ∀ x y, ∃ u v, allowedPair u v=true ∧
    (∀ p q, D (bind x i j p q)=eval u p q) ∧ (∀ p q, D (bind y i j p q)=eval v p q)
def actual (r : Nat) : Bool :=
  (r.testBit 1 && r.testBit 2) || (r.testBit 3 && r.testBit 4) || (r.testBit 0 && r.testBit 4) || (r.testBit 0 && r.testBit 5) || (r.testBit 1 && r.testBit 6) || (r.testBit 2 && r.testBit 7) || (r.testBit 3 && r.testBit 8) || (r.testBit 4 && r.testBit 9) || (r.testBit 5 && r.testBit 7) || (r.testBit 7 && r.testBit 9) || (r.testBit 6 && r.testBit 9) || (r.testBit 6 && r.testBit 8) || (r.testBit 5 && r.testBit 8)
def features (r : Nat) : Nat :=
  let w0 := r.testBit 0
  let w1 := r.testBit 1
  let w2 := r.testBit 2
  let w3 := r.testBit 3
  let w4 := r.testBit 4
  let w5 := r.testBit 5
  let w6 := r.testBit 6
  let w7 := r.testBit 7
  let w8 := r.testBit 8
  let w9 := r.testBit 9
  let w10 := !w1 && !w6
  let w11 := !w4 && !w5
  let w12 := !w5 && !w9
  let w13 := !w7 && !w9
  let w14 := w4 && !w12
  (if w0 then 1 else 0) + (if w1 then 2 else 0) + (if w2 then 4 else 0) + (if w3 then 8 else 0) + (if w6 then 16 else 0) + (if w7 then 32 else 0) + (if w8 then 64 else 0) + (if w10 then 128 else 0) + (if w11 then 256 else 0) + (if w12 then 512 else 0) + (if w13 then 1024 else 0) + (if w14 then 2048 else 0)
def correct (D : (V → Bool) → Bool) := ∀ r : Fin 1024, D (vec (features r.val))=actual r.val
def required (D : (V → Bool) → Bool) (i : V) :=
  ∃ x y : V → Bool, (∀ k, k≠i → x k=y k) ∧ D x≠D y
theorem need0 (D) (ok : correct D) : required D 0 := by
  refine ⟨vec (features 16),vec (features 17),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠0 → vec (features 16) k=vec (features 17) k)
  · rw [ok ⟨16,by decide⟩,ok ⟨17,by decide⟩] <;> decide +kernel
theorem need1 (D) (ok : correct D) : required D 1 := by
  refine ⟨vec (features 64),vec (features 66),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠1 → vec (features 64) k=vec (features 66) k)
  · rw [ok ⟨64,by decide⟩,ok ⟨66,by decide⟩] <;> decide +kernel
theorem need2 (D) (ok : correct D) : required D 2 := by
  refine ⟨vec (features 2),vec (features 6),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠2 → vec (features 2) k=vec (features 6) k)
  · rw [ok ⟨2,by decide⟩,ok ⟨6,by decide⟩] <;> decide +kernel
theorem need3 (D) (ok : correct D) : required D 3 := by
  refine ⟨vec (features 16),vec (features 24),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠3 → vec (features 16) k=vec (features 24) k)
  · rw [ok ⟨16,by decide⟩,ok ⟨24,by decide⟩] <;> decide +kernel
theorem need4 (D) (ok : correct D) : required D 4 := by
  refine ⟨vec (features 2),vec (features 66),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠4 → vec (features 2) k=vec (features 66) k)
  · rw [ok ⟨2,by decide⟩,ok ⟨66,by decide⟩] <;> decide +kernel
theorem need5 (D) (ok : correct D) : required D 5 := by
  refine ⟨vec (features 672),vec (features 544),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠5 → vec (features 672) k=vec (features 544) k)
  · rw [ok ⟨672,by decide⟩,ok ⟨544,by decide⟩] <;> decide +kernel
theorem need6 (D) (ok : correct D) : required D 6 := by
  refine ⟨vec (features 8),vec (features 264),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠6 → vec (features 8) k=vec (features 264) k)
  · rw [ok ⟨8,by decide⟩,ok ⟨264,by decide⟩] <;> decide +kernel
theorem need8 (D) (ok : correct D) : required D 8 := by
  refine ⟨vec (features 1),vec (features 17),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠8 → vec (features 1) k=vec (features 17) k)
  · rw [ok ⟨1,by decide⟩,ok ⟨17,by decide⟩] <;> decide +kernel
theorem need9 (D) (ok : correct D) : required D 9 := by
  refine ⟨vec (features 24),vec (features 40),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠9 → vec (features 24) k=vec (features 40) k)
  · rw [ok ⟨24,by decide⟩,ok ⟨40,by decide⟩] <;> decide +kernel
theorem need10 (D) (ok : correct D) : required D 10 := by
  refine ⟨vec (features 48),vec (features 560),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠10 → vec (features 48) k=vec (features 560) k)
  · rw [ok ⟨48,by decide⟩,ok ⟨560,by decide⟩] <;> decide +kernel
theorem need11 (D) (ok : correct D) : required D 11 := by
  refine ⟨vec (features 40),vec (features 56),?_,?_⟩
  · exact (by decide +kernel : ∀ k : V, k≠11 → vec (features 40) k=vec (features 56) k)
  · rw [ok ⟨40,by decide⟩,ok ⟨56,by decide⟩] <;> decide +kernel
theorem cut3_6 (D) (ok : correct D) : ¬compatible D 3 6 := by
  intro hc
  obtain ⟨u,v,both,hu,hv⟩ := hc (vec 389) (vec 560)
  have hu0 : eval u false false = false := by
    rw [←hu]
    have e : bind (vec 389) 3 6 false false = vec (features 517) := funext
      (by decide +kernel : ∀ k : V, bind (vec 389) 3 6 false false k = vec (features 517) k)
    rw [e,ok ⟨517,by decide⟩] <;> decide +kernel
  have hu1 : eval u true false = false := by
    rw [←hu]
    have e : bind (vec 389) 3 6 true false = vec (features 525) := funext
      (by decide +kernel : ∀ k : V, bind (vec 389) 3 6 true false k = vec (features 525) k)
    rw [e,ok ⟨525,by decide⟩] <;> decide +kernel
  have hu2 : eval u false true = false := by
    rw [←hu]
    have e : bind (vec 389) 3 6 false true = vec (features 773) := funext
      (by decide +kernel : ∀ k : V, bind (vec 389) 3 6 false true k = vec (features 773) k)
    rw [e,ok ⟨773,by decide⟩] <;> decide +kernel
  have hu3 : eval u true true = true := by
    rw [←hu]
    have e : bind (vec 389) 3 6 true true = vec (features 781) := funext
      (by decide +kernel : ∀ k : V, bind (vec 389) 3 6 true true k = vec (features 781) k)
    rw [e,ok ⟨781,by decide⟩] <;> decide +kernel
  have hv0 : eval v false false = false := by
    rw [←hv]
    have e : bind (vec 560) 3 6 false false = vec (features 208) := funext
      (by decide +kernel : ∀ k : V, bind (vec 560) 3 6 false false k = vec (features 208) k)
    rw [e,ok ⟨208,by decide⟩] <;> decide +kernel
  have hv1 : eval v true false = true := by
    rw [←hv]
    have e : bind (vec 560) 3 6 true false = vec (features 216) := funext
      (by decide +kernel : ∀ k : V, bind (vec 560) 3 6 true false k = vec (features 216) k)
    rw [e,ok ⟨216,by decide⟩] <;> decide +kernel
  have hv2 : eval v false true = true := by
    rw [←hv]
    have e : bind (vec 560) 3 6 false true = vec (features 464) := funext
      (by decide +kernel : ∀ k : V, bind (vec 560) 3 6 false true k = vec (features 464) k)
    rw [e,ok ⟨464,by decide⟩] <;> decide +kernel
  have hv3 : eval v true true = true := by
    rw [←hv]
    have e : bind (vec 560) 3 6 true true = vec (features 472) := funext
      (by decide +kernel : ∀ k : V, bind (vec 560) 3 6 true true k = vec (features 472) k)
    rw [e,ok ⟨472,by decide⟩] <;> decide +kernel
  exact (by decide +kernel : ∀ u v : T, allowedPair u v=true → eval u false false = false → eval u true false = false → eval u false true = false → eval u true true = true → eval v false false = false → eval v true false = true → eval v false true = true → eval v true true = true → False) u v both hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
theorem cut3_8 (D) (ok : correct D) : ¬compatible D 3 8 := by
  intro hc
  obtain ⟨u,v,both,hu,hv⟩ := hc (vec 560) (vec 197)
  have hu2 : eval u false true = false := by
    rw [←hu]
    have e : bind (vec 560) 3 8 false true = vec (features 192) := funext
      (by decide +kernel : ∀ k : V, bind (vec 560) 3 8 false true k = vec (features 192) k)
    rw [e,ok ⟨192,by decide⟩] <;> decide +kernel
  have hu3 : eval u true true = false := by
    rw [←hu]
    have e : bind (vec 560) 3 8 true true = vec (features 200) := funext
      (by decide +kernel : ∀ k : V, bind (vec 560) 3 8 true true k = vec (features 200) k)
    rw [e,ok ⟨200,by decide⟩] <;> decide +kernel
  have hu0 : eval u false false = false := by
    rw [←hu]
    have e : bind (vec 560) 3 8 false false = vec (features 208) := funext
      (by decide +kernel : ∀ k : V, bind (vec 560) 3 8 false false k = vec (features 208) k)
    rw [e,ok ⟨208,by decide⟩] <;> decide +kernel
  have hu1 : eval u true false = true := by
    rw [←hu]
    have e : bind (vec 560) 3 8 true false = vec (features 216) := funext
      (by decide +kernel : ∀ k : V, bind (vec 560) 3 8 true false k = vec (features 216) k)
    rw [e,ok ⟨216,by decide⟩] <;> decide +kernel
  have hv2 : eval v false true = false := by
    rw [←hv]
    have e : bind (vec 197) 3 8 false true = vec (features 773) := funext
      (by decide +kernel : ∀ k : V, bind (vec 197) 3 8 false true k = vec (features 773) k)
    rw [e,ok ⟨773,by decide⟩] <;> decide +kernel
  have hv3 : eval v true true = true := by
    rw [←hv]
    have e : bind (vec 197) 3 8 true true = vec (features 781) := funext
      (by decide +kernel : ∀ k : V, bind (vec 197) 3 8 true true k = vec (features 781) k)
    rw [e,ok ⟨781,by decide⟩] <;> decide +kernel
  have hv0 : eval v false false = true := by
    rw [←hv]
    have e : bind (vec 197) 3 8 false false = vec (features 805) := funext
      (by decide +kernel : ∀ k : V, bind (vec 197) 3 8 false false k = vec (features 805) k)
    rw [e,ok ⟨805,by decide⟩] <;> decide +kernel
  have hv1 : eval v true false = true := by
    rw [←hv]
    have e : bind (vec 197) 3 8 true false = vec (features 813) := funext
      (by decide +kernel : ∀ k : V, bind (vec 197) 3 8 true false k = vec (features 813) k)
    rw [e,ok ⟨813,by decide⟩] <;> decide +kernel
  exact (by decide +kernel : ∀ u v : T, allowedPair u v=true → eval u false true = false → eval u true true = false → eval u false false = false → eval u true false = true → eval v false true = false → eval v true true = true → eval v false false = true → eval v true false = true → False) u v both hu2 hu3 hu0 hu1 hv2 hv3 hv0 hv1
theorem cut3_9 (D) (ok : correct D) : ¬compatible D 3 9 := by
  intro hc
  obtain ⟨u,v,both,hu,hv⟩ := hc (vec 1044) (vec 98)
  have hu2 : eval u false true = false := by
    rw [←hu]
    have e : bind (vec 1044) 3 9 false true = vec (features 84) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1044) 3 9 false true k = vec (features 84) k)
    rw [e,ok ⟨84,by decide⟩] <;> decide +kernel
  have hu3 : eval u true true = true := by
    rw [←hu]
    have e : bind (vec 1044) 3 9 true true = vec (features 92) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1044) 3 9 true true k = vec (features 92) k)
    rw [e,ok ⟨92,by decide⟩] <;> decide +kernel
  have hu0 : eval u false false = false := by
    rw [←hu]
    have e : bind (vec 1044) 3 9 false false = vec (features 100) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1044) 3 9 false false k = vec (features 100) k)
    rw [e,ok ⟨100,by decide⟩] <;> decide +kernel
  have hu1 : eval u true false = false := by
    rw [←hu]
    have e : bind (vec 1044) 3 9 true false = vec (features 108) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1044) 3 9 true false k = vec (features 108) k)
    rw [e,ok ⟨108,by decide⟩] <;> decide +kernel
  have hv2 : eval v false true = false := by
    rw [←hv]
    have e : bind (vec 98) 3 9 false true = vec (features 402) := funext
      (by decide +kernel : ∀ k : V, bind (vec 98) 3 9 false true k = vec (features 402) k)
    rw [e,ok ⟨402,by decide⟩] <;> decide +kernel
  have hv3 : eval v true true = true := by
    rw [←hv]
    have e : bind (vec 98) 3 9 true true = vec (features 410) := funext
      (by decide +kernel : ∀ k : V, bind (vec 98) 3 9 true true k = vec (features 410) k)
    rw [e,ok ⟨410,by decide⟩] <;> decide +kernel
  have hv0 : eval v false false = true := by
    rw [←hv]
    have e : bind (vec 98) 3 9 false false = vec (features 930) := funext
      (by decide +kernel : ∀ k : V, bind (vec 98) 3 9 false false k = vec (features 930) k)
    rw [e,ok ⟨930,by decide⟩] <;> decide +kernel
  have hv1 : eval v true false = true := by
    rw [←hv]
    have e : bind (vec 98) 3 9 true false = vec (features 938) := funext
      (by decide +kernel : ∀ k : V, bind (vec 98) 3 9 true false k = vec (features 938) k)
    rw [e,ok ⟨938,by decide⟩] <;> decide +kernel
  exact (by decide +kernel : ∀ u v : T, allowedPair u v=true → eval u false true = false → eval u true true = true → eval u false false = false → eval u true false = false → eval v false true = false → eval v true true = true → eval v false false = true → eval v true false = true → False) u v both hu2 hu3 hu0 hu1 hv2 hv3 hv0 hv1
theorem cut6_8 (D) (ok : correct D) : ¬compatible D 6 8 := by
  intro hc
  obtain ⟨u,v,both,hu,hv⟩ := hc (vec 141) (vec 132)
  have hu2 : eval u false true = false := by
    rw [←hu]
    have e : bind (vec 141) 6 8 false true = vec (features 525) := funext
      (by decide +kernel : ∀ k : V, bind (vec 141) 6 8 false true k = vec (features 525) k)
    rw [e,ok ⟨525,by decide⟩] <;> decide +kernel
  have hu0 : eval u false false = true := by
    rw [←hu]
    have e : bind (vec 141) 6 8 false false = vec (features 557) := funext
      (by decide +kernel : ∀ k : V, bind (vec 141) 6 8 false false k = vec (features 557) k)
    rw [e,ok ⟨557,by decide⟩] <;> decide +kernel
  have hu3 : eval u true true = true := by
    rw [←hu]
    have e : bind (vec 141) 6 8 true true = vec (features 781) := funext
      (by decide +kernel : ∀ k : V, bind (vec 141) 6 8 true true k = vec (features 781) k)
    rw [e,ok ⟨781,by decide⟩] <;> decide +kernel
  have hu1 : eval u true false = true := by
    rw [←hu]
    have e : bind (vec 141) 6 8 true false = vec (features 813) := funext
      (by decide +kernel : ∀ k : V, bind (vec 141) 6 8 true false k = vec (features 813) k)
    rw [e,ok ⟨813,by decide⟩] <;> decide +kernel
  have hv2 : eval v false true = false := by
    rw [←hv]
    have e : bind (vec 132) 6 8 false true = vec (features 516) := funext
      (by decide +kernel : ∀ k : V, bind (vec 132) 6 8 false true k = vec (features 516) k)
    rw [e,ok ⟨516,by decide⟩] <;> decide +kernel
  have hv0 : eval v false false = false := by
    rw [←hv]
    have e : bind (vec 132) 6 8 false false = vec (features 548) := funext
      (by decide +kernel : ∀ k : V, bind (vec 132) 6 8 false false k = vec (features 548) k)
    rw [e,ok ⟨548,by decide⟩] <;> decide +kernel
  have hv3 : eval v true true = false := by
    rw [←hv]
    have e : bind (vec 132) 6 8 true true = vec (features 772) := funext
      (by decide +kernel : ∀ k : V, bind (vec 132) 6 8 true true k = vec (features 772) k)
    rw [e,ok ⟨772,by decide⟩] <;> decide +kernel
  have hv1 : eval v true false = true := by
    rw [←hv]
    have e : bind (vec 132) 6 8 true false = vec (features 804) := funext
      (by decide +kernel : ∀ k : V, bind (vec 132) 6 8 true false k = vec (features 804) k)
    rw [e,ok ⟨804,by decide⟩] <;> decide +kernel
  exact (by decide +kernel : ∀ u v : T, allowedPair u v=true → eval u false true = false → eval u false false = true → eval u true true = true → eval u true false = true → eval v false true = false → eval v false false = false → eval v true true = false → eval v true false = true → False) u v both hu2 hu0 hu3 hu1 hv2 hv0 hv3 hv1
theorem cut6_9 (D) (ok : correct D) : ¬compatible D 6 9 := by
  intro hc
  obtain ⟨u,v,both,hu,hv⟩ := hc (vec 1156) (vec 1052)
  have hu2 : eval u false true = false := by
    rw [←hu]
    have e : bind (vec 1156) 6 9 false true = vec (features 20) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1156) 6 9 false true k = vec (features 20) k)
    rw [e,ok ⟨20,by decide⟩] <;> decide +kernel
  have hu0 : eval u false false = false := by
    rw [←hu]
    have e : bind (vec 1156) 6 9 false false = vec (features 36) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1156) 6 9 false false k = vec (features 36) k)
    rw [e,ok ⟨36,by decide⟩] <;> decide +kernel
  have hu3 : eval u true true = false := by
    rw [←hu]
    have e : bind (vec 1156) 6 9 true true = vec (features 276) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1156) 6 9 true true k = vec (features 276) k)
    rw [e,ok ⟨276,by decide⟩] <;> decide +kernel
  have hu1 : eval u true false = true := by
    rw [←hu]
    have e : bind (vec 1156) 6 9 true false = vec (features 292) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1156) 6 9 true false k = vec (features 292) k)
    rw [e,ok ⟨292,by decide⟩] <;> decide +kernel
  have hv2 : eval v false true = true := by
    rw [←hv]
    have e : bind (vec 1052) 6 9 false true = vec (features 92) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1052) 6 9 false true k = vec (features 92) k)
    rw [e,ok ⟨92,by decide⟩] <;> decide +kernel
  have hv0 : eval v false false = false := by
    rw [←hv]
    have e : bind (vec 1052) 6 9 false false = vec (features 108) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1052) 6 9 false false k = vec (features 108) k)
    rw [e,ok ⟨108,by decide⟩] <;> decide +kernel
  have hv3 : eval v true true = true := by
    rw [←hv]
    have e : bind (vec 1052) 6 9 true true = vec (features 348) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1052) 6 9 true true k = vec (features 348) k)
    rw [e,ok ⟨348,by decide⟩] <;> decide +kernel
  have hv1 : eval v true false = true := by
    rw [←hv]
    have e : bind (vec 1052) 6 9 true false = vec (features 364) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1052) 6 9 true false k = vec (features 364) k)
    rw [e,ok ⟨364,by decide⟩] <;> decide +kernel
  exact (by decide +kernel : ∀ u v : T, allowedPair u v=true → eval u false true = false → eval u false false = false → eval u true true = false → eval u true false = true → eval v false true = true → eval v false false = false → eval v true true = true → eval v true false = true → False) u v both hu2 hu0 hu3 hu1 hv2 hv0 hv3 hv1
theorem cut8_9 (D) (ok : correct D) : ¬compatible D 8 9 := by
  intro hc
  obtain ⟨u,v,both,hu,hv⟩ := hc (vec 1052) (vec 99)
  have hu3 : eval u true true = false := by
    rw [←hu]
    have e : bind (vec 1052) 8 9 true true = vec (features 76) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1052) 8 9 true true k = vec (features 76) k)
    rw [e,ok ⟨76,by decide⟩] <;> decide +kernel
  have hu2 : eval u false true = true := by
    rw [←hu]
    have e : bind (vec 1052) 8 9 false true = vec (features 92) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1052) 8 9 false true k = vec (features 92) k)
    rw [e,ok ⟨92,by decide⟩] <;> decide +kernel
  have hu0 : eval u false false = false := by
    rw [←hu]
    have e : bind (vec 1052) 8 9 false false = vec (features 108) := funext
      (by decide +kernel : ∀ k : V, bind (vec 1052) 8 9 false false k = vec (features 108) k)
    rw [e,ok ⟨108,by decide⟩] <;> decide +kernel
  have hv3 : eval v true true = false := by
    rw [←hv]
    have e : bind (vec 99) 8 9 true true = vec (features 387) := funext
      (by decide +kernel : ∀ k : V, bind (vec 99) 8 9 true true k = vec (features 387) k)
    rw [e,ok ⟨387,by decide⟩] <;> decide +kernel
  have hv2 : eval v false true = true := by
    rw [←hv]
    have e : bind (vec 99) 8 9 false true = vec (features 403) := funext
      (by decide +kernel : ∀ k : V, bind (vec 99) 8 9 false true k = vec (features 403) k)
    rw [e,ok ⟨403,by decide⟩] <;> decide +kernel
  have hv0 : eval v false false = true := by
    rw [←hv]
    have e : bind (vec 99) 8 9 false false = vec (features 931) := funext
      (by decide +kernel : ∀ k : V, bind (vec 99) 8 9 false false k = vec (features 931) k)
    rw [e,ok ⟨931,by decide⟩] <;> decide +kernel
  have hv1 : eval v true false = true := by
    rw [←hv]
    have e : bind (vec 99) 8 9 true false = vec (features 899) := funext
      (by decide +kernel : ∀ k : V, bind (vec 99) 8 9 true false k = vec (features 899) k)
    rw [e,ok ⟨899,by decide⟩] <;> decide +kernel
  exact (by decide +kernel : ∀ u v : T, allowedPair u v=true → eval u true true = false → eval u false true = true → eval u false false = false → eval v true true = false → eval v false true = true → eval v false false = true → eval v true false = true → False) u v both hu3 hu2 hu0 hv3 hv2 hv0 hv1
end CornerTicket9822

namespace TicketBill9822
open SignedSlices9822 Tokens9822
open CornerTicket9822 (V required)
theorem unused (s : Slice V) (i : V) (x y : V → Bool) (h : ∀ k, k≠i → x k=y k)
    (empty : uses i s=0) (w : List Bool) : SignedSlices9822.read x w s=SignedSlices9822.read y w s := by
  induction s with
  | raw v =>
    have ne : v≠i := by intro e; simp [uses,e] at empty
    exact h v ne
  | port => rfl
  | inv s ih => simp only [SignedSlices9822.read,ih empty]
  | gate o s t a b =>
    simp only [uses] at empty
    simpa only [SignedSlices9822.read] using congrArg₂ (SignedCorner9822.join o) (a (by omega)) (b (by omega))
theorem unusedRun (l : List (Slice V)) (v : V) (x y : V → Bool) (h : ∀ k,k≠v → x k=y k)
    (empty : mass v l=0) (w : List Bool) : run x l w=run y l w := by
  induction l generalizing w with
  | nil => rfl
  | cons s l ih =>
    simp only [mass] at empty
    simp only [run,unused s v x y h (by omega)]
    exact ih (by omega) _
theorem absent {l : List (Slice V)} {o : Nat} {i : V} (needs : required (output l o) i) : mass i l≠0 := by
  obtain ⟨x,y,h,n⟩ := needs
  intro z
  exact n (congrArg (fun w : List Bool => w.getD o false) (unusedRun l i x y h z []))
theorem rawMass (xs : List V) (i : V) (nd : xs.Nodup) :
    mass i (xs.map Slice.raw) = if i∈xs then 1 else 0 := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    obtain ⟨hn,hx⟩ := List.nodup_cons.mp nd
    by_cases e : x=i
    · subst x; simp [mass,uses,ih hx,hn]
    · simp [mass,uses,ih hx,e,Ne.symm e]
def marks : Finset V := {0,1,2,3,4,5,6,8,9,10,11}
theorem fixed (xs : List V) (nd : xs.Nodup) (ss : List (Slice V)) (f : Slice V) (k o : Nat)
    (prog : Build (xs.map Slice.raw) ss [f] k)
    (h : CornerTicket9822.correct (output (ss++[f]) o)) : 13 ≤ k := by
  let l := ss++[f]
  let D := output l o
  obtain ⟨bill,conserved⟩ := conservation prog
  have per (i : V) : mass i l = if i∈xs then 1 else 0 := by
    rw [show l=ss++[f] by rfl,massAppend,conserved i,rawMass xs i nd]
  have requiredAll : ∀ i∈marks, required D i := by
    intro i hi
    simp only [marks,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl 
    · exact CornerTicket9822.need0 D h
    · exact CornerTicket9822.need1 D h
    · exact CornerTicket9822.need2 D h
    · exact CornerTicket9822.need3 D h
    · exact CornerTicket9822.need4 D h
    · exact CornerTicket9822.need5 D h
    · exact CornerTicket9822.need6 D h
    · exact CornerTicket9822.need8 D h
    · exact CornerTicket9822.need9 D h
    · exact CornerTicket9822.need10 D h
    · exact CornerTicket9822.need11 D h

  have present : marks ⊆ xs.toFinset := by
    intro i im
    apply List.mem_toFinset.mpr
    by_contra miss
    have nz := absent (requiredAll i im)
    exact nz (by rw [per i,if_neg miss])
  have mnum : marks.card=11 := by decide +kernel
  have size := Finset.card_le_card present
  rw [mnum,List.toFinset_card_of_nodup nd] at size
  let c := fun i : V => owner i l
  have paid (i : V) (im : i∈marks) : mass i l=1 := by
    simpa [List.mem_toFinset.mp (present im)] using per i
  have high (i : V) (im : i∈marks) : c i < l.length := ownerBound i l (paid i im)
  have different (i j : V) (hi : i∈marks) (hj : j∈marks) (ne : i≠j)
      (cut : ¬CornerTicket9822.compatible D i j) : c i≠c j := by
    intro same
    obtain ⟨a,b,z,eq,bi,bj,front,back⟩ := ownersMeet i j l (paid i hi) (paid j hj) same
    apply cut
    intro x y
    have u := differentCorners i j ne a z b o (by omega) (by omega) front back x y
    change ∃ s t, SignedCorner9822.allowedPair s t=true ∧
      (∀ p q, output l o (SignedSlices9822.bind x i j p q)=SignedCorner9822.eval s p q) ∧
      (∀ p q, output l o (SignedSlices9822.bind y i j p q)=SignedCorner9822.eval t p q)
    simpa only [eq,output,runAppend,run,result] using u
  have n3_6 := different 3 6 (by decide +kernel) (by decide +kernel) (by decide) (CornerTicket9822.cut3_6 D h)
  have n3_8 := different 3 8 (by decide +kernel) (by decide +kernel) (by decide) (CornerTicket9822.cut3_8 D h)
  have n3_9 := different 3 9 (by decide +kernel) (by decide +kernel) (by decide) (CornerTicket9822.cut3_9 D h)
  have n6_8 := different 6 8 (by decide +kernel) (by decide +kernel) (by decide) (CornerTicket9822.cut6_8 D h)
  have n6_9 := different 6 9 (by decide +kernel) (by decide +kernel) (by decide) (CornerTicket9822.cut6_9 D h)
  have n8_9 := different 8 9 (by decide +kernel) (by decide +kernel) (by decide) (CornerTicket9822.cut8_9 D h)
  let distinct : Finset Nat := {c 3,c 6,c 8,c 9}
  have four : distinct.card=4 := by simp [distinct,n3_6,n3_8,n3_9,n6_8,n6_9,n8_9]
  have below : distinct ⊆ Finset.range l.length := by
    intro v hv
    simp only [distinct,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact Finset.mem_range.mpr (high 3 (by decide +kernel))
    · exact Finset.mem_range.mpr (high 6 (by decide +kernel))
    · exact Finset.mem_range.mpr (high 8 (by decide +kernel))
    · exact Finset.mem_range.mpr (high 9 (by decide +kernel))

  have st := Finset.card_le_card below
  rw [four,Finset.card_range] at st
  simp only [l,List.length_append,List.length_map,List.length_cons,List.length_nil] at bill st
  omega
end TicketBill9822

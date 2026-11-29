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

namespace Machine9822
open SignedCorner9822 SignedSlices9822 Tokens9822
variable {V A : Type} [DecidableEq V]
/-- A live signed binary computation, with actual function values and exchanges.
Copy and inversion are free in the binary count. -/
inductive Machine (init : List (A → Bool)) : List (A → Bool) → Nat → Prop
  | start : Machine init init 0
  | perm {w v k} : Machine init w k → w.Perm v → Machine init v k
  | copy {a w k} : Machine init (a::w) k → Machine init (a::a::w) k
  | inv {a w k} : Machine init (a::w) k → Machine init ((fun r => !a r)::w) k
  | gate {a b w k} (o : Bool) : Machine init (a::b::w) k →
      Machine init ((fun r => join o (a r) (b r))::w) (k+1)

theorem liftPerm {B C : Type} (f : B → C) {a b : List C} (p : a.Perm b) :
    ∀ w : List B, w.map f=a → ∃ z, w.Perm z ∧ z.map f=b := by
  induction p with
  | nil =>
    intro w h
    exact ⟨w,.refl _,h⟩
  | cons x _ ih =>
    intro w h
    cases w with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨xy,eq⟩ := List.cons.inj h
      obtain ⟨z,hz,m⟩ := ih ys eq
      exact ⟨y::z,.cons _ hz,by simp [xy,m]⟩
  | swap x y r =>
    intro w h
    cases w with
    | nil => simp at h
    | cons b bs =>
      cases bs with
      | nil => simp at h
      | cons c cs =>
        obtain ⟨v,e⟩ := List.cons.inj h
        obtain ⟨u,m⟩ := List.cons.inj e
        exact ⟨c::b::cs,.swap _ _ _,by simp [v,u,m]⟩
  | trans _ _ f g =>
    intro w h
    obtain ⟨a,p,e⟩ := f w h
    obtain ⟨b,q,m⟩ := g a e
    exact ⟨b,p.trans q,m⟩

def Fits (m : Nat) : Slice V → Prop
  | .raw _ => True
  | .port k => k<m
  | .inv s => Fits m s
  | .gate _ s t => Fits m s ∧ Fits m t
theorem grow {m} (s : Slice V) (h : Fits m s) : Fits (m+1) s := by
  induction s with
  | raw => trivial
  | port => exact Nat.lt_succ_of_lt h
  | inv _ ih => exact ih h
  | gate _ _ _ a b => exact ⟨a h.1,b h.2⟩
theorem prefixRead (x : V → Bool) (w : List Bool) (b : Bool) (s : Slice V) (h : Fits w.length s) :
    SignedSlices9822.read x (w++[b]) s = SignedSlices9822.read x w s := by
  induction s with
  | raw => rfl
  | port k =>
    change k < w.length at h
    simp [SignedSlices9822.read,List.getD_eq_getElem?_getD,List.getElem?_append,h]
  | inv _ ih => simp only [SignedSlices9822.read,ih h]
  | gate _ _ _ a c => simp only [SignedSlices9822.read,a h.1,c h.2]
theorem runSize (x : V → Bool) (ss : List (Slice V)) (w : List Bool) :
    (run x ss w).length=w.length+ss.length := by
  induction ss generalizing w with
  | nil => simp [run]
  | cons a l ih =>
    simp only [run,ih,List.length_append,List.length_cons,List.length_nil]
    omega

def signal (r : V → A → Bool) (ss : List (Slice V)) (s : Slice V) (i : A) :=
  let x := fun v => r v i
  SignedSlices9822.read x (run x ss []) s
theorem signalAppend (r : V → A → Bool) (ss : List (Slice V)) (a s : Slice V) (fit : Fits ss.length s) :
    signal r (ss++[a]) s=signal r ss s := by
  funext i
  unfold signal
  dsimp only
  rw [runAppend]
  simp only [run]
  apply prefixRead
  simpa only [runSize,List.length_nil,Nat.zero_add] using fit
theorem newPort (r : V → A → Bool) (ss : List (Slice V)) (a : Slice V) :
    signal r (ss++[a]) (.port ss.length)=signal r ss a := by
  funext i
  let x := fun v => r v i
  let w := run x ss []
  have len : w.length=ss.length := by simp [w,runSize]
  change (run x (ss++[a]) []).getD ss.length false=SignedSlices9822.read x w a
  rw [runAppend]
  change (w++[SignedSlices9822.read x w a]).getD ss.length false=SignedSlices9822.read x w a
  rw [←len]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append]
theorem compile (r : V → A → Bool) (xs : List V) {bank k} (m : Machine (xs.map r) bank k) :
    ∃ ss w, Build (xs.map Slice.raw) ss w k ∧
      (∀ s∈w, Fits ss.length s) ∧ w.map (signal r ss)=bank := by
  induction m with
  | start =>
    refine ⟨[],xs.map Slice.raw,.start,?_,?_⟩
    · intro s h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      trivial
    · simp [List.map_map,Function.comp_def,signal,SignedSlices9822.read]
      intro a ha
      rfl
  | perm _ p ih =>
    obtain ⟨ss,w,build,good,eq⟩ := ih
    obtain ⟨v,shuffle,hv⟩ := liftPerm _ p w eq
    exact ⟨ss,v,build.perm shuffle,fun s h => good s (shuffle.mem_iff.mpr h),hv⟩
  | inv _ ih =>
    obtain ⟨ss,w,build,good,eq⟩ := ih
    cases w with
    | nil => simp at eq
    | cons a w =>
      obtain ⟨h1,h2⟩ := List.cons.inj eq
      refine ⟨ss,.inv a::w,build.neg,?_,?_⟩
      · intro s h
        rcases List.mem_cons.mp h with e|t
        · subst s; exact good a (by simp)
        · exact good s (List.mem_cons_of_mem _ t)
      · simp only [List.map_cons,h2,List.cons.injEq,and_true]
        funext i
        exact congrArg Bool.not (congrFun h1 i)
  | gate o _ ih =>
    obtain ⟨ss,w,build,good,eq⟩ := ih
    cases w with
    | nil => simp at eq
    | cons a w =>
      cases w with
      | nil => simp at eq
      | cons b w =>
        obtain ⟨ea,e⟩ := List.cons.inj eq
        obtain ⟨eb,er⟩ := List.cons.inj e
        refine ⟨ss,.gate o a b::w,build.gate o,?_,?_⟩
        · intro s h
          rcases List.mem_cons.mp h with v|v
          · subst s; exact ⟨good a (by simp),good b (by simp)⟩
          · exact good s (by simp [v])
        · simp only [List.map_cons,er,List.cons.injEq,and_true]
          funext i
          change join o (signal r ss a i) (signal r ss b i)=_
          rw [ea,eb]
  | copy _ ih =>
    obtain ⟨ss,w,build,good,eq⟩ := ih
    cases w with
    | nil => simp at eq
    | cons a w =>
      obtain ⟨ea,er⟩ := List.cons.inj eq
      refine ⟨ss++[a],.port ss.length :: .port ss.length :: w,build.copy,?_,?_⟩
      · intro s h
        rcases List.mem_cons.mp h with e|t
        · subst s; change ss.length < (ss++[a]).length; simp
        rcases List.mem_cons.mp t with e|u
        · subst s; change ss.length < (ss++[a]).length; simp
        · simpa using grow s (good s (List.mem_cons_of_mem _ u))
      · have unchanged : w.map (signal r (ss++[a]))=w.map (signal r ss) := by
          apply List.map_congr_left
          intro s h; exact signalAppend _ _ _ _ (good s (List.mem_cons_of_mem _ h))
        simp only [List.map_cons,newPort,unchanged,ea,er]
end Machine9822

import Mathlib
import PEqualNP.Defs

-- Adapted from the checked local proof of L-lib-25740 (same statement).

namespace PEqualNP.Outside.L_lib_25790_aux

abbrev C3 := Fin 3
abbrev Grid (α : Type) := ℕ→ℕ→α
abbrev Table := ℕ→ℕ→ℕ→Bool
abbrev Cell := Bool×Bool
abbrev Col := Cell×Cell
abbrev Triple := C3×C3×C3

def force (T : Table) (i j t : ℕ) : Table :=
  fun x y r => if x=i ∧ y=j then decide (r=t) else T x y r

def allowed (d : C3) (t : ℕ→Bool) (m a : Bool) :=
  (d=1 → m=true ∧ a=false) ∧ (d=2 → m=false ∧ a=true) ∧
  (d=0 → (t 0=true ∧ m=true ∧ a=false) ∨
    (t 1=true ∧ m=false ∧ a=true) ∨ (t 2=true ∧ m=true ∧ a=true) ∨
    (t 0=true ∧ t 1=true ∧ t 2=true ∧ m=false ∧ a=false))

def strict (d : C3) (s : Cell) :=
  (s.1=true ∨ s.2=true) ∧ (d=1 → s.2=false) ∧ (d=2 → s.1=false)

def Sol (C : ℕ) (d : Grid C3) (T : Table) : Prop :=
  ∃ m a : Grid Bool, (∀ i j, i+1<3 → j+1<C → allowed (d i j) (T i j) (m i j) (a i j)) ∧
    (∀ i j, i+2<3 → j+2<C → (m i j != m (i+1) (j+1)) = (a i (j+1) != a (i+1) j))

def Colors (C : ℕ) (d f : Grid C3) : Prop :=
  (∀ i j, i<3 → j+1<C → f i j≠f i (j+1)) ∧
  (∀ i j, i+1<3 → j<C → f i j≠f (i+1) j) ∧
  (∀ i j, i+1<3 → j+1<C → (d i j=1 → f i j≠f (i+1) (j+1)) ∧
    (d i j=2 → f i (j+1)≠f (i+1) j))

def input (z : Col) := z.1.2 != z.2.1
def output (z : Col) := z.1.1 != z.2.2
def mkCol (m a : Grid Bool) (j : ℕ) : Col := ((m 0 j,a 0 j),(m 1 j,a 1 j))

theorem reorient : ∀ m n a b : Bool, ((m != n) = (a != b)) ↔ ((m != b) = (a != n)) := by decide +kernel

theorem sol_join {C : ℕ} {m a : Grid Bool}
    (H : ∀ i j, i+2<3 → j+2<C → (m i j != m (i+1) (j+1)) = (a i (j+1) != a (i+1) j))
    (j : ℕ) (hj : j+2<C) : output (mkCol m a j)=input (mkCol m a (j+1)) :=
  (reorient _ _ _ _).mp (H 0 j (by decide) hj)

theorem color_cases (d : C3) : d=0 ∨ d=1 ∨ d=2 := by fin_cases d <;> decide

theorem strict_of_allowed {d : C3} {t : ℕ→Bool} {m a : Bool}
    (ha : allowed d t m a) (h : m=true ∨ a=true) : strict d (m,a) :=
  ⟨h,fun e => (ha.1 e).2,fun e => (ha.2.1 e).1⟩

theorem fixed_strict {d : C3} {t : ℕ→Bool} {m a : Bool}
    (hd : d≠0) (ha : allowed d t m a) : strict d (m,a) := by
  rcases color_cases d with h|h|h
  · exact (hd h).elim
  · exact strict_of_allowed ha (Or.inl (ha.1 h).1)
  · exact strict_of_allowed ha (Or.inr (ha.2.1 h).2)

theorem fixed_eq {d : C3} {t u : ℕ→Bool} {m a M A : Bool}
    (hd : d≠0) (ha : allowed d t m a) (hb : allowed d u M A) : (m,a)=(M,A) := by
  rcases color_cases d with h|h|h
  · exact (hd h).elim
  · exact Prod.ext ((ha.1 h).1.trans (hb.1 h).1.symm) ((ha.1 h).2.trans (hb.1 h).2.symm)
  · exact Prod.ext ((ha.2.1 h).1.trans (hb.2.1 h).1.symm) ((ha.2.1 h).2.trans (hb.2.1 h).2.symm)

theorem all_at_zero {t : ℕ→Bool} (h : allowed 0 t false false) :
    t 0=true ∧ t 1=true ∧ t 2=true := by
  simpa [allowed] using h

theorem pin_top {T : Table} {j : ℕ} {m a : Bool}
    (h : allowed 0 (force T 0 j 1 0 j) m a) : (m,a)=(false,true) := by
  simpa [allowed,force] using h

theorem pin_bottom {T : Table} {j : ℕ} {m a : Bool}
    (h : allowed 0 (force T 1 j 0 1 j) m a) : (m,a)=(true,false) := by
  simpa [allowed,force] using h

def Good (d : Grid C3) (j : ℕ) (z : Col) :=
  strict (d 0 j) z.1 ∧ strict (d 1 j) z.2

def realize (i o : Bool) : Col :=
  if i && o then ((true,false),(true,false))
  else ((true,true),(Bool.not i,Bool.not o))

theorem both_free : ∀ i o : Bool,
    strict 0 (realize i o).1 ∧ strict 0 (realize i o).2 ∧
      input (realize i o)=i ∧ output (realize i o)=o := by
  unfold strict realize input output
  decide +kernel

def Prefix (d : Grid C3) (l : ℕ) (o : Bool) :=
  ∃ z : ℕ → Col, (∀ j < l, Good d j (z j)) ∧
    (∀ j, j+1 < l → output (z j)=input (z (j+1))) ∧ (0 < l → output (z (l-1))=o)

theorem empty_prefix (d : Grid C3) (o : Bool) : Prefix d 0 o := by
  exact ⟨fun _ => ((false,false),(false,false)),by simp,by simp,by simp⟩

theorem extend {d : Grid C3} {j : ℕ} {z : Col}
    (hp : Prefix d j (input z)) (hz : Good d j z) : Prefix d (j+1) (output z) := by
  obtain ⟨f,hf,he,ho⟩ := hp
  refine ⟨fun k => if k=j then z else f k,?_,?_,?_⟩
  · intro k hk
    by_cases e : k=j
    · simpa [e] using hz
    · simpa [e] using hf k (by omega)
  · intro k hk
    have hn : k≠j := by omega
    by_cases e : k+1=j
    · have ex : k=j-1 := by omega
      simp only [if_neg hn,if_pos e]
      rw [ex]
      exact ho (by omega)
    · simpa only [if_neg hn,if_neg e] using he k (by omega)
  · intro _
    simp

theorem forget {T : Table} {i j t : ℕ}
    (ht : T i j t=true) : (∀ x y r, force T i j t x y r=true → T x y r=true) := by
  intro x y r hr
  by_cases e : x=i ∧ y=j
  · rcases e with ⟨rfl,rfl⟩
    have e : r=t := by simpa [force] using hr
    simpa [e] using ht
  · simpa [force,e] using hr

theorem allow_mono {d : C3} {t u : ℕ→Bool} {m a : Bool}
    (h : ∀ r, t r=true → u r=true) (ha : allowed d t m a) : allowed d u m a := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro e
  rcases ha.2.2 e with h0|h1|h2|h3
  · exact Or.inl ⟨h _ h0.1,h0.2⟩
  · exact Or.inr (Or.inl ⟨h _ h1.1,h1.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h _ h2.1,h2.2⟩))
  · obtain ⟨c0,c1,c2,e0,e1⟩ := h3
    exact Or.inr (Or.inr (Or.inr ⟨h _ c0,h _ c1,h _ c2,e0,e1⟩))

theorem sol_mono {C : ℕ} {d : Grid C3} {T U : Table}
    (h : ∀ i j t, T i j t=true → U i j t=true) (H : Sol C d T) : Sol C d U := by
  obtain ⟨m,a,ha,hp⟩ := H
  exact ⟨m,a,fun i j hi hj => allow_mono (h i j) (ha i j hi hj),hp⟩

structure Relaxed (C : ℕ) (d : Grid C3) (T : Table) where
  m : Grid Bool
  a : Grid Bool
  local_ok : ∀ i j, i+1<3 → j+1<C → allowed (d i j) (T i j) (m i j) (a i j)
  links : ∀ i j, i+2<3 → j+2<C → (m i j != m (i+1) (j+1)) = (a i (j+1) != a (i+1) j)

def Relaxed.col {C : ℕ} {d : Grid C3} {T : Table} (p : Relaxed C d T) := mkCol p.m p.a

theorem zero_pair : ∀ m a : Bool, ¬(m=true ∨ a=true) → m=false ∧ a=false := by decide +kernel
theorem top_type : strict 0 (false,true) := by simp [strict]
theorem bottom_type : strict 0 (true,false) := by simp [strict]

theorem choose_col {C : ℕ} {d : Grid C3} {T : Table}
    (pin : ∀ i j t, i+1<3 → j+1<C → t<3 → d i j=0 → T i j t=true → Sol C d (force T i j t))
    (j : ℕ) (hj : j+1<C) (p : Relaxed C d T) :
    ∃ (q : Relaxed C d T) (s : Col), Good d j s ∧ input s=input (q.col j) ∧
      output s=output (p.col j) := by
  have P₀ := p.local_ok 0 j (by decide) hj
  have P₁ := p.local_ok 1 j (by decide) hj
  by_cases t : d 0 j=0 <;> by_cases b : d 1 j=0
  · let s := realize (input (p.col j)) (output (p.col j))
    have hh := both_free (input (p.col j)) (output (p.col j))
    exact ⟨p,s,⟨by simpa only [t] using hh.1,by simpa only [b] using hh.2.1⟩,hh.2.2⟩
  · by_cases hz : p.m 0 j=true ∨ p.a 0 j=true
    · exact ⟨p,p.col j,⟨strict_of_allowed P₀ hz,fixed_strict b P₁⟩,rfl,rfl⟩
    · obtain ⟨hm,ha⟩ := zero_pair _ _ hz
      have eA : allowed 0 (T 0 j) false false := by simpa only [t,hm,ha] using P₀
      have ht := (all_at_zero eA).2.1
      obtain ⟨M,A,hL,hp⟩ := pin 0 j 1 (by decide) hj (by decide) t ht
      have Q₀ : allowed 0 (force T 0 j 1 0 j) (M 0 j) (A 0 j) := by
        simpa only [t] using hL 0 j (by decide) hj
      have hTop := pin_top Q₀
      have hBot := fixed_eq b (hL 1 j (by decide) hj) P₁
      let q : Relaxed C d T :=
        ⟨M,A, fun i l hi hl => allow_mono (forget ht i l) (hL i l hi hl),hp⟩
      refine ⟨q,q.col j,⟨?_,fixed_strict b (hL 1 j (by decide) hj)⟩,rfl,?_⟩
      · change strict (d 0 j) (M 0 j,A 0 j)
        rw [t,hTop]
        exact top_type
      · change output ((M 0 j,A 0 j),(M 1 j,A 1 j))=output ((p.m 0 j,p.a 0 j),(p.m 1 j,p.a 1 j))
        rw [hTop,hBot]
        simp only [output,hm]
  · by_cases hz : p.m 1 j=true ∨ p.a 1 j=true
    · exact ⟨p,p.col j,⟨fixed_strict t P₀,strict_of_allowed P₁ hz⟩,rfl,rfl⟩
    · obtain ⟨hm,ha⟩ := zero_pair _ _ hz
      have eA : allowed 0 (T 1 j) false false := by simpa only [b,hm,ha] using P₁
      have ht := (all_at_zero eA).1
      obtain ⟨M,A,hL,hp⟩ := pin 1 j 0 (by decide) hj (by decide) b ht
      have Q₁ : allowed 0 (force T 1 j 0 1 j) (M 1 j) (A 1 j) := by
        simpa only [b] using hL 1 j (by decide) hj
      have hBot := pin_bottom Q₁
      have hTop := fixed_eq t (hL 0 j (by decide) hj) P₀
      let q : Relaxed C d T :=
        ⟨M,A,fun i l hi hl => allow_mono (forget ht i l) (hL i l hi hl),hp⟩
      refine ⟨q,q.col j,⟨fixed_strict t (hL 0 j (by decide) hj),?_⟩,rfl,?_⟩
      · change strict (d 1 j) (M 1 j,A 1 j)
        rw [b,hBot]
        exact bottom_type
      · change output ((M 0 j,A 0 j),(M 1 j,A 1 j))=output ((p.m 0 j,p.a 0 j),(p.m 1 j,p.a 1 j))
        rw [hTop,hBot]
        simp only [output,ha]
  · exact ⟨p,p.col j,⟨fixed_strict t P₀,fixed_strict b P₁⟩,rfl,rfl⟩

theorem realize_prefix {C : ℕ} {d : Grid C3} {T : Table}
    (pin : ∀ i j t, i+1<3 → j+1<C → t<3 → d i j=0 → T i j t=true → Sol C d (force T i j t))
    (j : ℕ) (hj : j+1<C) (p : Relaxed C d T) : Prefix d (j+1) (output (p.col j)) := by
  induction j generalizing p with
  | zero =>
    obtain ⟨_,s,hg,_,he⟩ := choose_col pin 0 hj p
    rw [← he]
    exact extend (empty_prefix d _) hg
  | succ k ih =>
    obtain ⟨q,s,hg,hi,ho⟩ := choose_col pin (k+1) hj p
    rw [← ho]
    apply extend ?_ hg
    have hq : output (q.col k)=input (q.col (k+1)) := sol_join q.links k hj
    rw [hi,← hq]
    exact ih (by omega) q

def Square (d x y z w : C3) :=
  x≠y ∧ x≠z ∧ y≠w ∧ z≠w ∧ (d=1 → x≠w) ∧ (d=2 → y≠z)

def rise (a b : C3) : Bool := decide (a+1=b)
def vpar (z : Triple) := rise z.1 z.2.1 != rise z.2.1 z.2.2
def vertical (l : Triple) := l.1≠l.2.1 ∧ l.2.1≠l.2.2
def pairOf (x y z w : C3) : Cell := (decide (y=z),decide (x=w))

def Step (d e : C3) (l r : Triple) :=
  Square d l.1 r.1 l.2.1 r.2.1 ∧ Square e l.2.1 r.2.1 l.2.2 r.2.2

theorem read_cell : ∀ (d x y z w : C3), Square d x y z w →
    strict d (pairOf x y z w) ∧
    (rise z w != rise x z)= (pairOf x y z w).2 ∧
    (rise x y != rise x z)= Bool.not (pairOf x y z w).1 ∧
    (rise z w != rise y w)= Bool.not (pairOf x y z w).1 ∧
    (rise x y != rise y w)= (pairOf x y z w).2 := by
  unfold Square strict pairOf rise
  decide +kernel

theorem compose_xor : ∀ (h v w a m : Bool),
    ((h != v)=a) → ((h != w)=Bool.not m) → (v != w)=Bool.not (a != m) := by decide +kernel

theorem compose_xor_swap : ∀ (h v w a m : Bool),
    ((h != v)=Bool.not m) → ((h != w)=a) → (v != w)=Bool.not (m != a) := by decide +kernel

def measured (l r : Triple) : Col :=
  (pairOf l.1 r.1 l.2.1 r.2.1,pairOf l.2.1 r.2.1 l.2.2 r.2.2)

theorem read_col {d e : C3} {l r : Triple} (h : Step d e l r) :
    strict d (measured l r).1 ∧ strict e (measured l r).2 ∧
    vpar l=Bool.not (input (measured l r)) ∧ vpar r=Bool.not (output (measured l r)) := by
  have top := read_cell _ _ _ _ _ h.1
  have bot := read_cell _ _ _ _ _ h.2
  exact ⟨top.1,bot.1,compose_xor _ _ _ _ _ top.2.1 bot.2.2.1,
    compose_xor_swap _ _ _ _ _ top.2.2.2.1 bot.2.2.2.2⟩

def third (x y : C3) : C3 := -x-y

def layers (l : Triple) (z : Col) : Triple :=
  (if z.1.1 then l.2.1 else third l.1 l.2.1,
    if z.1.2 then l.1 else third l.1 l.2.1,
    if z.2.2 then l.2.1 else third l.2.1 l.2.2)

def writes (d e x y z : C3) (m a M A : Bool) : Prop :=
    strict d (m,a) → strict e (M,A) → vertical (x,y,z) →
    vpar (x,y,z)=Bool.not (input ((m,a),(M,A))) →
    Step d e (x,y,z) (layers (x,y,z) ((m,a),(M,A))) ∧
      vpar (layers (x,y,z) ((m,a),(M,A)))=Bool.not (output ((m,a),(M,A)))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance (d e x y z : C3) (m a M A : Bool) : Decidable (writes d e x y z m a M A) := by
  unfold writes strict vertical vpar input output layers Step Square rise third
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem write_col : ∀ (d e x y z : C3) (m a M A : Bool), writes d e x y z m a M A := by
  intro d e x
  fin_cases d <;> fin_cases e <;> fin_cases x <;> decide +kernel

def seed (b : Bool) : Triple := (0,1,if b then 0 else 2)

theorem seed_check : ∀ b, vertical (seed b) ∧ vpar (seed b)=b := by
  unfold vertical vpar seed rise
  decide +kernel

def stripColors (z : ℕ → Col) (j : ℕ) : Triple :=
  Nat.rec (seed (Bool.not (input (z 0)))) (fun k prev => layers prev (z k)) j

def atRow (t : Triple) (i : ℕ) : C3 := if i=0 then t.1 else if i=1 then t.2.1 else t.2.2

theorem build_colors {C : ℕ} {d : Grid C3} {o : Bool} (hC : 2≤C) (h : Prefix d (C-1) o) :
    ∃ f, Colors C d f := by
  obtain ⟨s,hs,hj,_⟩ := h
  have one (j : ℕ) (h₁ : vertical (stripColors s j)) (h₂ : vpar (stripColors s j)=Bool.not (input (s j)))
      (h₃ : j+1<C) : Step (d 0 j) (d 1 j) (stripColors s j) (stripColors s (j+1)) ∧
        vpar (stripColors s (j+1))=Bool.not (output (s j)) := by
    have hs' := hs j (by omega)
    change Step (d 0 j) (d 1 j) (stripColors s j) (layers (stripColors s j) (s j)) ∧
      vpar (layers (stripColors s j) (s j))=Bool.not (output (s j))
    generalize s j = Z at hs' h₂ ⊢
    generalize stripColors s j = V at h₁ h₂ ⊢
    rcases Z with ⟨⟨m,a⟩,⟨M,A⟩⟩
    rcases V with ⟨x,y,z⟩
    exact (write_col _ _ _ _ _ _ _ _ _) hs'.1 hs'.2 h₁ h₂
  have good (j : ℕ) (h₁ : j<C) : vertical (stripColors s j) ∧
      (j+1<C → vpar (stripColors s j)=Bool.not (input (s j))) := by
    induction j with
    | zero =>
      exact ⟨(seed_check _).1,fun _ => (seed_check _).2⟩
    | succ j ih =>
      have he := ih (by omega)
      obtain ⟨loc,fin⟩ := one j he.1 (he.2 h₁) h₁
      refine ⟨⟨loc.1.2.2.1,loc.2.2.2.1⟩,?_⟩
      intro h₂
      exact fin.trans (congrArg Bool.not (hj j (by omega)))
  have valid (j : ℕ) (hj : j+1<C) : Step (d 0 j) (d 1 j) (stripColors s j) (stripColors s (j+1)) :=
    (one j (good j (by omega)).1 ((good j (by omega)).2 hj) hj).1
  refine ⟨fun i j => atRow (stripColors s j) i,?_,?_,?_⟩
  · intro i j hi hJ
    have h := valid j hJ
    have e : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases e with rfl|rfl|rfl
    · exact h.1.1
    · exact h.2.1
    · exact h.2.2.2.2.1
  · intro i j hi hJ
    have h := (good j hJ).1
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl
    · exact h.1
    · exact h.2
  · intro i j hi hJ
    have h := valid j hJ
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl
    · exact h.1.2.2.2.2
    · exact h.2.2.2.2.2

def typeID (m a : Bool) : ℕ := if m then if a then 2 else 0 else 1

theorem allowed_type : ∀ (d : C3) (m a : Bool), strict d (m,a) →
    typeID m a<3 ∧ allowed d (fun t => decide (t=typeID m a)) m a := by
  intro d m a h
  fin_cases d <;> cases m <;> cases a <;> simp_all [strict,allowed,typeID]

theorem colored_pin {C : ℕ} {d f : Grid C3} (h : Colors C d f) :
    ∃ T : Table,
      (∀ i j, i+1<3 → j+1<C → d i j=0 → (T i j 0=true ∨ T i j 1=true ∨ T i j 2=true)) ∧
      Sol C d T ∧
      (∀ i j t, i+1<3 → j+1<C → t<3 → d i j=0 → T i j t=true → Sol C d (force T i j t)) := by
  let m i j := decide (f i (j+1)=f (i+1) j)
  let a i j := decide (f i j=f (i+1) (j+1))
  let T i j t := decide (t=typeID (m i j) (a i j))
  have sq (i j : ℕ) (hi : i+1<3) (hj : j+1<C) :
      Square (d i j) (f i j) (f i (j+1)) (f (i+1) j) (f (i+1) (j+1)) :=
    ⟨h.1 _ _ (by omega) hj,h.2.1 _ _ hi (by omega),h.2.1 _ _ hi hj,h.1 _ _ hi hj,
      (h.2.2 i j hi hj).1,(h.2.2 i j hi hj).2⟩
  have typ (i j : ℕ) (hi : i+1<3) (hj : j+1<C) :
      typeID (m i j) (a i j)<3 ∧ allowed (d i j) (T i j) (m i j) (a i j) :=
    allowed_type _ _ _ (read_cell _ _ _ _ _ (sq i j hi hj)).1
  have hs : Sol C d T := by
    refine ⟨m,a,fun i j hi hj => (typ i j hi hj).2,?_⟩
    intro i j hi hj
    have e : i=0 := by omega
    subst i
    let v (t : ℕ) : Triple := (f 0 t,f 1 t,f 2 t)
    have col (t : ℕ) (ht : t+1<C) : Step (d 0 t) (d 1 t) (v t) (v (t+1)) :=
      ⟨sq 0 t (by decide) ht,sq 1 t (by decide) ht⟩
    have h₀ := (read_col (col j (by omega))).2.2.2
    have h₁ := (read_col (col (j+1) hj)).2.2.1
    apply (reorient _ _ _ _).mpr
    exact Bool.not_injective (h₀.symm.trans h₁)
  refine ⟨T,?_,hs,?_⟩
  · intro i j hi hj _
    have ht := (typ i j hi hj).1
    have he : typeID (m i j) (a i j)=0 ∨ typeID (m i j) (a i j)=1 ∨ typeID (m i j) (a i j)=2 := by omega
    rcases he with he|he|he <;> simp [T,he]
  · intro i j t _ _ _ _ ht
    have he : t=typeID (m i j) (a i j) := of_decide_eq_true ht
    have eq : force T i j t=T := by
      funext x y r
      by_cases h : x=i ∧ y=j
      · obtain ⟨rfl,rfl⟩ := h
        simp [force,T,he]
      · simp [force,h]
    rw [eq]
    exact hs

end PEqualNP.Outside.L_lib_25790_aux

theorem PEqualNP.Outside.L_lib_25790 :
    ∀ (C : ℕ) (d : ℕ → ℕ → Fin 3), 2 ≤ C →
  let sol : (ℕ → ℕ → ℕ → Bool) → Prop := fun T =>
    ∃ m a : ℕ → ℕ → Bool,
      (∀ i j : ℕ, i + 1 < 3 → j + 1 < C →
         (d i j = 1 → m i j = true ∧ a i j = false) ∧
         (d i j = 2 → m i j = false ∧ a i j = true) ∧
         (d i j = 0 →
            (T i j 0 = true ∧ m i j = true ∧ a i j = false) ∨
            (T i j 1 = true ∧ m i j = false ∧ a i j = true) ∨
            (T i j 2 = true ∧ m i j = true ∧ a i j = true) ∨
            (T i j 0 = true ∧ T i j 1 = true ∧ T i j 2 = true ∧ m i j = false ∧ a i j = false))) ∧
      (∀ i j : ℕ, i + 2 < 3 → j + 2 < C → (m i j != m (i + 1) (j + 1)) = (a i (j + 1) != a (i + 1) j))
  ∀ L : ℕ → (ℕ → ℕ → ℕ → Bool) → Prop,
    (∀ T : ℕ → ℕ → ℕ → Bool, ((L 0 T) ↔ (sol T))) →
    (∀ (k : ℕ) (T : ℕ → ℕ → ℕ → Bool), ((L (k + 1) T) ↔
       (∃ T' : ℕ → ℕ → ℕ → Bool,
          (∀ i j t : ℕ, T' i j t = true → T i j t = true) ∧
          (∀ i j : ℕ, i + 1 < 3 → j + 1 < C → d i j = 0 → (T' i j 0 = true ∨ T' i j 1 = true ∨ T' i j 2 = true)) ∧
          sol T' ∧
          (∀ i j t : ℕ, i + 1 < 3 → j + 1 < C → t < 3 → d i j = 0 → T' i j t = true →
             L k (fun i' j' t' => if i' = i ∧ j' = j then decide (t' = t) else T' i' j' t'))))) →
    ((∃ col : ℕ → ℕ → Fin 3,
        ((∀ i j : ℕ, i < 3 → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < 3 → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < 3 → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)))) ↔
     (L 1 (fun _ _ _ => true))) := by
  intro C d hC sol L zero succ
  rw [show 1=0+1 by decide,succ 0]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨T,hT,hS,hP⟩ :=
      PEqualNP.Outside.L_lib_25790_aux.colored_pin (C := C) (d := d) (f := f) hf
    exact ⟨T,fun _ _ _ _ => rfl,hT,hS,fun i j t hi hj ht hd hc =>
      (zero _).mpr (hP i j t hi hj ht hd hc)⟩
  · rintro ⟨T,_,_,⟨m,a,ha,hp⟩,hP⟩
    have he := PEqualNP.Outside.L_lib_25790_aux.realize_prefix
      (C := C) (d := d) (T := T)
      (fun i j t hi hj ht hd hc => (zero _).mp (hP i j t hi hj ht hd hc))
      (C-2) (by omega) ⟨m,a,ha,hp⟩
    have eq : C-2+1=C-1 := by omega
    rw [eq] at he
    exact PEqualNP.Outside.L_lib_25790_aux.build_colors hC he

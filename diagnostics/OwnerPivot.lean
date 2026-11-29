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
namespace OwnerPivot9822
open SignedCorner9822
theorem isSingle (s : Shape) (h : left s=1) (k : right s=0) : ∃ p, s=.x p := by
  cases s <;> simp_all [left,right]
theorem unary (p : Bool) : ∀ t, fits (.x p) t=true →
    eval t false false ≠ eval t true false →
    ∀ b, eval t b false=(if p then b else !b) := by
  cases p <;> decide +kernel
theorem fixedSign {W X B : Type} (f : Branch W) (one : counts false f=1) (none : counts true f=0)
    (port : X → W → Bool) (F : X → Bool → B → Bool) (dec : X → Bool → B → Bool)
    (agreement : ∀ x b z, F x b z=dec x (value (port x) b false f) z)
    (pivotal : ∀ x, ∃ z, F x false z≠F x true z) :
    ∃ p : Bool, ∀ x b, value (port x) b false f = (if p then b else !b) := by
  obtain ⟨s,hs,kt,law⟩ := shape f (by omega) (by omega)
  obtain ⟨p,rfl⟩ := isSingle s (hs.trans one) (kt.trans none)
  refine ⟨p,?_⟩
  intro x
  obtain ⟨z,ne⟩ := pivotal x
  obtain ⟨t,ft,et⟩ := law (port x)
  have diff : eval t false false≠eval t true false := by
    intro same
    apply ne
    rw [agreement x false z,agreement x true z,et,et,same]
  intro b
  exact (et b false).trans (unary p t ft diff b)
end OwnerPivot9822

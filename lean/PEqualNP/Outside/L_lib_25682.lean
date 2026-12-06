import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25682_aux

abbrev Word := ℕ → Bool
abbrev Pattern := ℕ → ℕ

def Legal (p : ℕ) (m a : Bool) : Prop :=
  (p=1 → m=true ∧ a=false) ∧ (p=2 → m=false ∧ a=true) ∧ (m=true ∨ a=true)

def Tile (p : ℕ) (s c t d : Bool) : Prop :=
  if p=1 then s≠c ∧ t=s ∧ d=c
  else if p=2 then s=c ∧ t=s ∧ d=c
  else (t=s ∧ d=c) ∨ (t=c ∧ d=s)

def Relation (l : ℕ) (p : Pattern) (x y : Word) : Prop :=
  ∃ u : Word, ∀ j<l, Tile (p j) (x j) (u j) (y j) (u (j+1))

theorem boolTile {p : ℕ} (s c t d : Bool) :
    Tile p s c t d ↔
      Legal p (s != c) (t == c) ∧ d = (s != !(t == c)) := by
  by_cases h₁ : p=1
  · subst p
    cases s <;> cases c <;> cases t <;> cases d <;> simp [Tile,Legal]
  · by_cases h₂ : p=2
    · subst p
      cases s <;> cases c <;> cases t <;> cases d <;> simp [Tile,Legal]
    · cases s <;> cases c <;> cases t <;> cases d <;> simp [Tile,Legal,h₁,h₂]

theorem construct_tile {p : ℕ} {m a : Bool} (u : Bool) (h : Legal p m a) :
    Tile p (u != m) u (u != !a) ((u != m) != !a) := by
  apply (boolTile _ _ _ _).mpr
  have h₁ : ((u != m) != u) = m := by cases u <;> cases m <;> rfl
  have h₂ : ((u != !a) == u) = a := by cases u <;> cases a <;> rfl
  rw [h₁,h₂]
  exact ⟨h,rfl⟩

theorem tile_flip (p : ℕ) (s c t d : Bool) :
    Tile p (!s) (!c) (!t) (!d) ↔ Tile p s c t d := by
  by_cases h₁ : p=1 <;> by_cases h₂ : p=2 <;>
    cases s <;> cases c <;> cases t <;> cases d <;> simp [Tile,h₁,h₂]

def agree (l : ℕ) (s t : Word) : Prop := ∀ j<l, s j=t j
def flip (s : Word) : Word := fun j => !(s j)

theorem rel_congr {l : ℕ} {p : Pattern} {x x' y y' : Word}
    (hx : agree l x x') (hy : agree l y y') : Relation l p x y ↔ Relation l p x' y' := by
  constructor <;> rintro ⟨u,hu⟩
  · exact ⟨u,fun j hj => hx j hj ▸ hy j hj ▸ hu j hj⟩
  · exact ⟨u,fun j hj => (hx j hj).symm ▸ (hy j hj).symm ▸ hu j hj⟩

theorem rel_flip {l : ℕ} {p : Pattern} {x y : Word} :
    Relation l p (flip x) (flip y) ↔ Relation l p x y := by
  constructor <;> rintro ⟨u,hu⟩ <;> refine ⟨flip u,fun j hj => ?_⟩
  · have h := (tile_flip (p j) (x j) (!(u j)) (y j) (!(u (j+1)))).mp
    exact h (by simpa only [flip,Bool.not_not] using hu j hj)
  · exact (tile_flip ..).mpr (hu j hj)

-- A frontier keeps equality of consecutive slopes and forgets their common orientation.
def encode (l : ℕ) (s : Word) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin (l-1) => s i.val == s (i.val+1))).toNat

theorem encode_bound (l : ℕ) (s : Word) : encode l s < 2^(l-1) := by
  unfold encode
  simpa only [List.length_ofFn] using
    (BitVec.ofBoolListLE (List.ofFn fun i : Fin (l-1) => s i.val == s (i.val+1))).isLt

theorem encode_bit (l : ℕ) (s : Word) (j : ℕ) (hj : j+1<l) :
    (encode l s).testBit j = (s j == s (j+1)) := by
  let v := fun i : Fin (l-1) => s i.val == s (i.val+1)
  change (BitVec.ofBoolListLE (List.ofFn v)).getLsbD j = _
  rw [BitVec.getLsbD_ofBoolListLE]
  have h : j<(List.ofFn v).length := by rw [List.length_ofFn]; omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  change (List.ofFn v)[j] = _
  rw [List.getElem_ofFn]

theorem encode_eq {l : ℕ} {s : Word} {f : ℕ} (hf : f<2^(l-1))
    (h : ∀ j, j+1<l → f.testBit j=(s j == s (j+1))) : encode l s = f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j+1<l
  · rw [encode_bit _ _ _ hj,h j hj]
  · have hp : 2^(l-1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((encode_bound _ _).trans_le hp),
      Nat.testBit_lt_two_pow (hf.trans_le hp)]

theorem encode_congr {l : ℕ} {s t : Word} (h : agree l s t) : encode l s = encode l t := by
  apply encode_eq (encode_bound l t)
  intro j hj
  rw [encode_bit _ _ _ hj,h j (by omega),h (j+1) hj]

theorem encode_flip (l : ℕ) (s : Word) : encode l (flip s) = encode l s := by
  apply encode_eq (encode_bound l s)
  intro j hj
  rw [encode_bit _ _ _ hj]
  unfold flip
  cases s j <;> cases s (j+1) <;> rfl

theorem encode_agree {l : ℕ} {x y : Word} (he : encode l x=encode l y) (h0 : x 0=y 0) :
    agree l x y := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have hz := congrArg (fun a : ℕ => a.testBit j) he
    rw [encode_bit _ _ _ hj,encode_bit _ _ _ hj,ih (by omega)] at hz
    have hbool (a b c : Bool) : (a == b) = (a == c) → b=c := by
      cases a <;> cases b <;> cases c <;> decide
    exact hbool _ _ _ hz

theorem encode_cases {l : ℕ} {x y : Word} (he : encode l x=encode l y) :
    agree l x y ∨ agree l x (flip y) := by
  by_cases h : x 0=y 0
  · exact Or.inl (encode_agree he h)
  · right
    apply encode_agree (he.trans (encode_flip l y).symm)
    have hbool (a b : Bool) : a≠b → a = !b := by cases a <;> cases b <;> decide
    exact hbool _ _ h

def Step (l : ℕ) (p : Pattern) (S : ℕ → Prop) (g : ℕ) : Prop :=
  g<2^(l-1) ∧ ∃ (m a : Word) (f : ℕ),
    (∀ j<l, Legal (p j) (m j) (a j)) ∧ f<2^(l-1) ∧ S f ∧
    ∀ k, k+1<l → f.testBit k = (a k != m (k+1)) ∧ g.testBit k = (m k != a (k+1))

def carry (m a : Word) : Word
  | 0 => false
  | j+1 => ((carry m a j != m j) != !(a j))

theorem incoming_eq (s c t a m' : Bool)
    (hc : c = (s != !a)) (ht : t = (c != m')) :
    (a != m') = (s == t) := by
  subst c t
  cases s <;> cases a <;> cases m' <;> rfl

theorem outgoing_eq (u s t c v a a' : Bool)
    (hs : s = (u != m)) (ht : t = (u != !a))
    (hc : c = (s != !a)) (hv : v = (c != !a')) :
    (m != a') = (t == v) := by
  subst s t c v
  cases u <;> cases m <;> cases a <;> cases a' <;> rfl

theorem step_rel (l : ℕ) (p : Pattern) (S : ℕ → Prop) (g : ℕ) :
    Step l p S g ↔ ∃ x y : Word, S (encode l x) ∧ encode l y=g ∧ Relation l p x y := by
  constructor
  · rintro ⟨hg,m,a,f,h,hf,hS,he⟩
    let u := carry m a
    let s : Word := fun j => u j != m j
    let t : Word := fun j => u j != !(a j)
    have hs : encode l s=f := by
      apply encode_eq hf
      intro j hj
      rw [(he j hj).1]
      exact incoming_eq (s j) (u (j+1)) (s (j+1)) (a j) (m (j+1)) rfl rfl
    have ht : encode l t=g := by
      apply encode_eq hg
      intro j hj
      rw [(he j hj).2]
      exact outgoing_eq (u j) (s j) (t j) (u (j+1)) (t (j+1)) (a j) (a (j+1)) rfl rfl rfl rfl
    exact ⟨s,t,hs.symm ▸ hS,ht,u,fun j hj => construct_tile (u j) (h j hj)⟩
  · rintro ⟨x,y,hx,rfl,⟨u,h⟩⟩
    let m : Word := fun j => x j != u j
    let a : Word := fun j => y j == u j
    refine ⟨encode_bound l y,m,a,encode l x,fun j hj => (boolTile .. |>.mp (h j hj)).1,
      encode_bound l x,hx,?_⟩
    have th1 (j : ℕ) : x j = (u j != m j) := by
      unfold m
      cases x j <;> cases u j <;> rfl
    have th2 (j : ℕ) : y j = (u j != !a j) := by
      unfold a
      cases y j <;> cases u j <;> rfl
    have th3 (j : ℕ) (hj : j<l) : u (j+1) = (x j != !a j) :=
      (boolTile .. |>.mp (h j hj)).2
    intro j hj
    rw [encode_bit _ _ _ hj,encode_bit _ _ _ hj]
    exact ⟨(incoming_eq _ _ _ _ _ (th3 j (by omega)) (th1 (j+1))).symm,
      (outgoing_eq _ _ _ _ _ _ _ (th1 j) (th2 j) (th3 j (by omega)) (th2 (j+1))).symm⟩

def trace (l : ℕ) (S : ℕ → Prop) (ps : List Pattern) : ℕ → Prop :=
  ps.foldl (fun T p => Step l p T) S

def Runs (l : ℕ) : List Pattern → Word → Word → Prop
  | [], x, y => agree l x y
  | p :: ps, x, y => ∃ z, Relation l p x z ∧ Runs l ps z y

theorem runs_congr {l : ℕ} {ps : List Pattern} {x x' y y' : Word}
    (hx : agree l x x') (hy : agree l y y') :
    Runs l ps x y ↔ Runs l ps x' y' := by
  induction ps generalizing x x' with
  | nil =>
    constructor <;> intro h j hj
    · exact (hx j hj).symm.trans ((h j hj).trans (hy j hj))
    · exact (hx j hj).trans ((h j hj).trans (hy j hj).symm)
  | cons _ _ ih =>
    simp only [Runs]
    exact exists_congr (fun z => and_congr (rel_congr hx (fun _ _ => rfl)) (ih (fun _ _ => rfl)))

theorem runs_flip {l : ℕ} (ps : List Pattern) (x y : Word) :
    Runs l ps (flip x) (flip y) ↔ Runs l ps x y := by
  induction ps generalizing x with
  | nil =>
    change agree l (flip x) (flip y) ↔ agree l x y
    constructor <;> intro h j hj
    · have hh := congrArg Bool.not (h j hj)
      simpa only [flip,Bool.not_not] using hh
    · exact congrArg Bool.not (h j hj)
  | cons p ps ih =>
    constructor
    · rintro ⟨z,h₁,h₂⟩
      have hz : flip (flip z) = z := by funext j; simp [flip]
      exact ⟨flip z,rel_flip.mp (hz.symm ▸ h₁), (ih (flip z)).mp (hz.symm ▸ h₂)⟩
    · rintro ⟨z,h₁,h₂⟩
      exact ⟨flip z,rel_flip.mpr h₁,(ih z).mpr h₂⟩

theorem runs_mask {l : ℕ} {ps : List Pattern} {x x' y : Word}
    (he : encode l x=encode l x') (h : Runs l ps x' y) :
    ∃ y', encode l y'=encode l y ∧ Runs l ps x y' := by
  rcases encode_cases he with hx | hx
  · exact ⟨y,rfl,(runs_congr hx (fun _ _ => rfl)).mpr h⟩
  · exact ⟨flip y,encode_flip l y,(runs_congr hx (fun _ _ => rfl)).mpr ((runs_flip ps x' y).mpr h)⟩

theorem trace_rel (l : ℕ) (ps : List Pattern) (S : ℕ → Prop) {g : ℕ}
    (decode : ℕ → Word) (hdec : ∀ f<2^(l-1), encode l (decode f)=f) (hg : g<2^(l-1)) :
    trace l S ps g ↔ ∃ x y : Word, S (encode l x) ∧ encode l y=g ∧ Runs l ps x y := by
  induction ps generalizing S with
  | nil =>
    constructor
    · intro h
      exact ⟨decode g,decode g,(hdec g hg).symm ▸ h,hdec g hg,fun _ _ => rfl⟩
    · rintro ⟨x,y,hx,hy,he⟩
      rwa [encode_congr he,hy] at hx
  | cons p ps ih =>
    rw [show trace l S (p::ps) g=trace l (Step l p S) ps g from rfl,ih]
    constructor
    · rintro ⟨x,y,hx,hy,hw⟩
      obtain ⟨a,b,ha,hb,hab⟩ := (step_rel ..).mp hx
      obtain ⟨c,hc,hw'⟩ := runs_mask hb hw
      exact ⟨a,c,ha,hc.trans hy,b,hab,hw'⟩
    · rintro ⟨a,c,ha,hc,b,hab,h⟩
      exact ⟨b,c,(step_rel ..).mpr ⟨a,b,ha,rfl,hab⟩,hc,h⟩

def decode (f : ℕ) : Word
  | 0 => false
  | j+1 => decode f j != !(f.testBit j)

theorem decode_spec (f l : ℕ) (hf : f<2^(l-1)) : encode l (decode f)=f := by
  apply encode_eq hf
  intro j _
  change f.testBit j = (decode f j == (decode f j != !(f.testBit j)))
  cases decode f j <;> cases f.testBit j <;> rfl

end PEqualNP.Outside.L_lib_25682_aux

namespace PEqualNP.Outside.L_lib_25682_aux

def pinKind (b : Bool) : ℕ := if b then 1 else 2

theorem pinned (b s u t v : Bool) :
    Tile (pinKind b) s u t v ↔ t=s ∧ v=u ∧ u=(s != b) := by
  cases b <;> cases s <;> cases u <;> cases t <;> cases v <;> simp [Tile,pinKind]

theorem freeKeep (s u : Bool) : Tile 0 s u s u := by simp [Tile]
theorem freeSwap (s u : Bool) : Tile 0 s u u s := by simp [Tile]

def unit (u : Bool) : ℤ := if u then 1 else 0

theorem unit_bounds (u : Bool) : 0≤unit u ∧ unit u≤1 := by cases u <;> decide +revert
theorem unit_inj : Function.Injective unit := by
  intro u v h
  cases u <;> cases v <;> simp_all [unit]

theorem tile_balance {p : ℕ} {s u t v : Bool} (h : Tile p s u t v) :
    unit s + unit u = unit t + unit v := by
  unfold Tile at h
  split at h
  · rw [h.2.1,h.2.2]
  · split at h
    · rw [h.2.1,h.2.2]
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · omega

def mass (x : Word) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, unit (x j)

def segment (x : Word) (j n : ℕ) : ℤ := mass x (j+n) - mass x j

theorem mass_succ (x : Word) (n : ℕ) :
    mass x (n+1) = mass x n + unit (x n) := Finset.sum_range_succ _ _

theorem mass_bounds (x : Word) (n : ℕ) : 0 ≤ mass x n ∧ mass x n ≤ n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_succ]
    have h := unit_bounds (x n)
    omega

theorem mass_congr {l k : ℕ} {x y : Word} (he : agree l x y) (hk : k≤l) :
    mass x k = mass y k := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j ((Finset.mem_range.mp hj).trans_le hk)]

theorem segment_sum (x : Word) (j n : ℕ) :
    segment x j n = ∑ k ∈ Finset.range n, unit (x (j+k)) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    unfold segment at *
    rw [Nat.add_succ,mass_succ,Finset.sum_range_succ,←ih]
    omega

theorem segment_constant (x : Word) (j n : ℕ) (b : Bool) (h : ∀ k<n, x (j+k)=b) :
    segment x j n = (n:ℤ)*unit b := by
  rw [segment_sum]
  have he : (∑ k ∈ Finset.range n, unit (x (j+k))) = ∑ _k ∈ Finset.range n, unit b := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [h _ (Finset.mem_range.mp hk)]
  rw [he]
  simp

theorem segment_extreme (x : Word) (j n : ℕ) (b : Bool)
    (h : segment x j n = (n:ℤ)*unit b) : ∀ k<n, x (j+k)=b := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h₀ : 0 ≤ segment x j n ∧ segment x j n ≤ n := by
      rw [segment_sum]
      exact mass_bounds (fun k => x (j+k)) n
    have he : segment x j (n+1) = segment x j n + unit (x (j+n)) := by
      unfold segment
      rw [Nat.add_succ,mass_succ]
      omega
    rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
    have h₁ : unit (x (j+n)) = unit b := by
      cases hb : b <;> cases hx : x (j+n) <;> simp [hb,hx,unit] at h ⊢ <;> omega
    have hh : segment x j n = (n:ℤ)*unit b := by omega
    intro k hk
    by_cases hkn : k<n
    · exact ih hh k hkn
    · have : k=n := by omega
      subst k
      exact unit_inj h₁

theorem prefix_balance {l : ℕ} {p : Pattern} {x y u : Word}
    (hr : ∀ j<l, Tile (p j) (x j) (u j) (y j) (u (j+1))) (k : ℕ) (hk : k≤l) :
    mass y k - mass x k = unit (u 0) - unit (u k) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass_succ,mass_succ]
    have h := ih (by omega)
    have ht := tile_balance (hr k (by omega))
    omega

theorem segment_balance {l : ℕ} {p : Pattern} {x y u : Word}
    (hr : ∀ j<l, Tile (p j) (x j) (u j) (y j) (u (j+1))) (j k : ℕ) (hk : j+k≤l) :
    segment y j k - segment x j k = unit (u j) - unit (u (j+k)) := by
  have h₁ := prefix_balance hr (j+k) hk
  have h₂ := prefix_balance hr j (by omega)
  unfold segment
  omega

theorem runs_append {l : ℕ} (ps qs : List Pattern) (x y : Word) :
    Runs l (ps++qs) x y ↔ ∃ z, Runs l ps x z ∧ Runs l qs z y := by
  induction ps generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨x,fun _ _ => rfl,h⟩
    · rintro ⟨z,hz,h⟩
      exact (runs_congr hz (fun _ _ => rfl)).mpr h
  | cons p ps ih =>
    constructor
    · rintro ⟨w,h₁,h₂⟩
      obtain ⟨z,h₃,h₄⟩ := (ih w).mp h₂
      exact ⟨z,⟨w,h₁,h₃⟩,h₄⟩
    · rintro ⟨z,⟨w,h₁,h₂⟩,h₃⟩
      exact ⟨w,h₁,(ih w).mpr ⟨z,h₂,h₃⟩⟩

theorem runs_segment {l : ℕ} {ps : List Pattern} {x y : Word}
    (h : Runs l ps x y) (j k : ℕ) (hk : j+k≤l) :
    -(ps.length:ℤ) ≤ segment y j k-segment x j k ∧
      segment y j k-segment x j k≤ps.length := by
  induction ps generalizing x with
  | nil =>
    have h₁ := mass_congr (show agree l x y from h) hk
    have h₂ := mass_congr (show agree l x y from h) (show j≤l by omega)
    simp [segment,h₁,h₂]
  | cons p ps ih =>
    obtain ⟨z,⟨u,hu⟩,hr⟩ := h
    have ht := segment_balance hu j k hk
    have hb := ih hr
    have h₁ := unit_bounds (u j)
    have h₂ := unit_bounds (u (j+k))
    simp only [List.length_cons,Nat.cast_succ]
    omega

theorem repeated_pin {l m : ℕ} {p : Pattern} {x y : Word} {j : ℕ} {b : Bool} (hj : j<l)
    (hp : p j=pinKind b) (hr : Runs l (List.replicate m p) x y) : x j=y j := by
  induction m generalizing x with
  | zero => exact hr j hj
  | succ m ih =>
    rw [List.replicate_succ] at hr
    obtain ⟨z,⟨u,hu⟩,hr⟩ := hr
    have ht := hu j hj
    rw [hp] at ht
    have hs := (pinned .. |>.mp ht).1
    exact hs.symm.trans (ih hr)

theorem repeated_mass {l m : ℕ} {p : Pattern} {x y : Word} {j : ℕ} {b : Bool} (hj : j<l)
    (hp0 : p 0=pinKind false) (hp : p j=pinKind b) (hr : Runs l (List.replicate m p) x y) :
    mass y j - mass x j = (m:ℤ)*(unit (x 0) - unit (x j != b)) := by
  induction m generalizing x with
  | zero =>
    rw [mass_congr (show agree l x y from hr) hj.le]
    simp
  | succ m ih =>
    rw [List.replicate_succ] at hr
    obtain ⟨z,⟨u,hu⟩,hr⟩ := hr
    have h₀ := hu 0 (by omega)
    have hⱼ := hu j hj
    rw [hp0] at h₀
    rw [hp] at hⱼ
    obtain ⟨hz0,_,hu0⟩ := (pinned .. |>.mp h₀)
    obtain ⟨hzj,_,huj⟩ := (pinned .. |>.mp hⱼ)
    have ht := prefix_balance hu j hj.le
    have he := ih hr
    rw [hz0,hzj] at he
    rw [hu0,huj,show (x 0 != false)=x 0 by cases x 0 <;> rfl] at ht
    rw [Nat.cast_succ,add_mul,one_mul]
    omega

theorem repeated_guard {l : ℕ} {p : Pattern} {x y : Word} {j : ℕ} {b : Bool} (hj : j<l)
    (hp0 : p 0=pinKind false) (hp : p j=pinKind b)
    (hr : Runs l (List.replicate (l+1) p) x y) :
    x j=(x 0 != b) ∧ x j=y j ∧ mass x j=mass y j := by
  have he := repeated_mass hj hp0 hp hr
  have hx := mass_bounds x j
  have hy := mass_bounds y j
  have hu : x j = (x 0 != b) := by
    cases h₀ : x 0 <;> cases h₁ : x j <;> cases b <;>
      norm_num [h₀,h₁,unit] at he ⊢ <;> omega
  refine ⟨hu,repeated_pin hj hp hr,?_⟩
  rw [hu,show ((x 0 != b) != b)=x 0 by cases x 0 <;> cases b <;> rfl,sub_self,mul_zero] at he
  omega

theorem repeat_self {l : ℕ} {p : Pattern} {x : Word} (h : Relation l p x x) (n : ℕ) :
    Runs l (List.replicate n p) x x := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨x,h,ih⟩

end PEqualNP.Outside.L_lib_25682_aux

namespace PEqualNP.Outside.L_lib_25682_aux

def limit (r : ℕ) : ℕ := 5+11*r
def width (r : ℕ) : ℕ := limit r+2
def col (q k : ℕ) := 5+11*q+k
def group (j : ℕ) := (j-5)/11
def slot (j : ℕ) := (j-5)%11
def inside (r j : ℕ) : Prop := 5≤j ∧ j<limit r
def dataPos (r j : ℕ) : Prop := inside r j ∧ 4 ≤ slot j ∧ slot j < 9

instance (r j : ℕ) : Decidable (inside r j) :=
  inferInstanceAs (Decidable (5≤j ∧ j<limit r))
instance (r j : ℕ) : Decidable (dataPos r j) :=
  inferInstanceAs (Decidable (inside r j ∧ 4 ≤ slot j ∧ slot j < 9))

def marker (r j : ℕ) : Bool := decide (inside r j ∧ slot j=10)
def canonical (r : ℕ) (b : Word) (j : ℕ) : Bool :=
  if dataPos r j then b (group j) else marker r j
def markRow (r j : ℕ) : ℕ := if dataPos r j then 0 else pinKind (marker r j)
def uniformRow (r : ℕ) (p : Bool) (j : ℕ) : ℕ := if dataPos r j then pinKind p else 0

theorem col_inside {r q k : ℕ} (hq : q<r) (hk : k<11) : inside r (col q k) := by
  unfold inside col limit
  omega

theorem col_index (q : ℕ) {k : ℕ} (hk : k<11) :
    group (col q k)=q ∧ slot (col q k)=k := by
  unfold group slot col
  omega

theorem interior {r j : ℕ} (h : inside r j) :
    group j<r ∧ slot j<11 ∧ j=col (group j) (slot j) := by
  unfold inside limit at h
  unfold group slot col
  omega

theorem col_data {r q k : ℕ} (hq : q<r) (hk : k<11) :
    dataPos r (col q k) ↔ 4≤k ∧ k<9 := by
  simp [dataPos,col_inside hq hk,(col_index q hk).2]

theorem col_marker {r q k : ℕ} (hq : q<r) (hk : k<11) :
    marker r (col q k) = decide (k=10) := by
  unfold marker
  rw [(col_index q hk).2]
  simp [col_inside hq hk]

theorem canonical_data {r q k : ℕ} (b : Word) (hq : q<r) (hk : k<5) :
    canonical r b (col q (4+k)) = b q := by
  have hk' : 4+k<11 := by omega
  have h := col_index q hk'
  have hd := (col_data hq hk').mpr (by omega)
  simp [canonical,hd,h.1]

theorem canonical_before {r j : ℕ} (b : Word) (hj : j<5) : canonical r b j=false := by
  have h : ¬inside r j := fun h=>by have := h.1; omega
  simp [canonical,dataPos,marker,h]

theorem canonical_after {r j : ℕ} (b : Word) (hj : limit r≤j) : canonical r b j=false := by
  have h : ¬inside r j := fun h=>by have := h.2; omega
  simp [canonical,dataPos,marker,h]

theorem no_data_before {r j : ℕ} (h : j<5) : ¬ dataPos r j :=
  fun h' => (Nat.not_le_of_gt h) h'.1.1

theorem no_data_after {r j : ℕ} (h : limit r≤j) : ¬ dataPos r j :=
  fun h' => (Nat.not_lt_of_ge h) h'.1.2

theorem uniform_mark {r j : ℕ} (h : ¬dataPos r j) (b : Bool) :
    uniformRow r b j=0 := by simp [uniformRow,h]

theorem mark_start (r : ℕ) : markRow r 0 = pinKind false := by
  simp [markRow,no_data_before (by decide : 0<5),marker,inside]

theorem col_bound {r q k : ℕ} (hq : q<r) (hk : k<11) : col q k<width r :=
  (col_inside hq hk).2.trans_le (by unfold width; omega)

def uniformCarry (r : ℕ) (b : Word) (j : ℕ) : Bool :=
  if j<5 then b 0 else
  if j<limit r then
    let q := group j
    if slot j=10 ∧ q+1<r ∧ b (q+1)=false then b (q+1) else b q
  else b (r-1)

theorem carry_at {r q k : ℕ} (b : Word) (hq : q<r) (hk : k<11) :
    uniformCarry r b (col q k) =
      if k=10 ∧ q+1<r ∧ b (q+1)=false then b (q+1) else b q := by
  obtain ⟨h₁,h₂⟩ := col_inside hq hk
  obtain ⟨h₃,h₄⟩ := col_index q hk
  simp [uniformCarry, Nat.not_lt_of_ge h₁,h₂,h₃,h₄]

theorem carry_after {r j : ℕ} (b : Word) (hj : limit r≤j) :
    uniformCarry r b j = b (r-1) := by
  have h : 5≤j := by unfold limit at hj; omega
  simp [uniformCarry,Nat.not_lt_of_ge h,Nat.not_lt_of_ge hj]

theorem scan_uniform (r : ℕ) (hr : 0<r) (b : Word) (j : ℕ) :
    (dataPos r j → canonical r b j=uniformCarry r b j ∧
        uniformCarry r b j=uniformCarry r b (j+1)) ∧
    (uniformCarry r b j≠uniformCarry r b (j+1) →
        ¬dataPos r j ∧ canonical r b j=uniformCarry r b (j+1)) := by
  if h : inside r j then
    obtain ⟨hq,hk,hex⟩ := interior h
    generalize hq' : group j = q at hq hex
    generalize hk' : slot j = k at hk hex
    subst j
    clear hq' hk'
    have he := col_data hq hk
    have hj := carry_at b hq hk
    by_cases k9 : k<9
    · have hs : col q k+1=col q (k+1) := by unfold col; omega
      have hj' := carry_at b hq (show k+1<11 by omega)
      have hk₁ : ¬k=10 := by omega
      have hk₂ : ¬k+1=10 := by omega
      rw [hs,hj,hj']
      simp only [hk₁,hk₂,false_and,ite_false]
      refine ⟨?_,fun h => (h rfl).elim⟩
      intro hd
      simp [canonical,hd,(col_index q hk).1]
    · by_cases k10 : k=10
      · subst k
        have hd : ¬dataPos r (col q 10) := fun hd=>by have := he.mp hd; omega
        have hj' : canonical r b (col q 10)=true := by rw [canonical,if_neg hd,col_marker hq hk]; decide
        constructor
        · exact fun h => (hd h).elim
        · intro hne
          refine ⟨hd,?_⟩
          by_cases hq' : q+1<r
          · have hs : col q 10+1=col (q+1) 0 := by unfold col; omega
            have hc : uniformCarry r b (col q 10+1)=b (q+1) := by rw [hs,carry_at b hq' (by decide)]; simp
            rw [hj,hc] at hne
            cases hb : b (q+1)
            · simp [hq',hb] at hne
            · rw [hj',hc,hb]
          · have he : col q 10+1=limit r := by unfold col limit; omega
            have hc : uniformCarry r b (col q 10+1)=b q := by
              rw [he,carry_after b (by rfl),show r-1=q by omega]
            rw [hj,hc,if_neg (by simp [hq'])] at hne
            exact (hne rfl).elim
      · have hs : k=9 := by omega
        subst k
        have hd : ¬dataPos r (col q 9) := fun hd=>by have := he.mp hd; omega
        have hj' : canonical r b (col q 9)=false := by rw [canonical,if_neg hd,col_marker hq hk]; decide
        have hs : col q 9+1=col q 10 := by unfold col; omega
        rw [hj,hs,carry_at b hq (by decide)]
        simp only [show (9:ℕ)≠10 by decide,false_and,ite_false,true_and]
        refine ⟨fun h => (hd h).elim,?_⟩
        intro hne
        refine ⟨hd,?_⟩
        by_cases hz : q+1<r ∧ b (q+1)=false
        · rw [if_pos hz]
          exact hj'.trans hz.2.symm
        · rw [if_neg hz] at hne
          exact (hne rfl).elim
  else
    have hd : ¬dataPos r j := fun h' => h h'.1
    have he : uniformCarry r b j = uniformCarry r b (j+1) := by
      by_cases hj : j<5
      · by_cases h' : j+1<5
        · simp [uniformCarry,hj,h']
        · have hs : j+1=col 0 0 := by unfold col; omega
          rw [hs,carry_at b hr (by decide)]
          simp [uniformCarry,hj]
      · have h' : limit r≤j := by unfold inside at h; omega
        rw [carry_after b h',carry_after b (by omega)]
    exact ⟨fun h => (hd h).elim,fun h => (h he).elim⟩

def uniformPair (r : ℕ) : List Pattern := [uniformRow r false,uniformRow r true]

theorem uniform_self (r : ℕ) (hr : 0<r) (b : Word) :
    Runs (width r) (uniformPair r) (canonical r b) (canonical r b) := by
  let x := canonical r b
  let u := uniformCarry r b
  let y : Word := fun j => if u j=u (j+1) then x j else u j
  refine ⟨y,⟨u,?_⟩,x,⟨flip u,?_⟩,fun _ _ => rfl⟩
  · intro j hj
    change Tile (uniformRow r false j) (x j) (u j) (y j) (u (j+1))
    have h := scan_uniform r hr b j
    by_cases hd : dataPos r j
    · obtain ⟨hx,he⟩ := h.1 hd
      change x j=u j at hx
      change u j=u (j+1) at he
      rw [uniformRow,if_pos hd]
      exact (pinned ..).mpr (by simp [y,he,hx])
    · rw [uniform_mark hd]
      by_cases he : u j=u (j+1)
      · simpa only [y,he,ite_true] using freeKeep (x j) (u j)
      · have hx : x j=u (j+1) := (h.2 he).2
        simpa only [y,he,ite_false,hx] using freeSwap (u (j+1)) (u j)
  · intro j hj
    change Tile (uniformRow r true j) (y j) (flip u j) (x j) (flip u (j+1))
    have h := scan_uniform r hr b j
    by_cases hd : dataPos r j
    · obtain ⟨hx,he⟩ := h.1 hd
      change x j=u j at hx
      change u j=u (j+1) at he
      rw [uniformRow,if_pos hd]
      exact (pinned ..).mpr (by simp [y,he,hx,flip])
    · rw [uniform_mark hd]
      by_cases he : u j=u (j+1)
      · have hf : flip u j=flip u (j+1) := congrArg Bool.not he
        simpa only [y,he,hf,ite_true] using freeKeep (x j) (flip u j)
      · have hx : x j=u (j+1) := (h.2 he).2
        have hna : flip u j=u (j+1) := by
          unfold flip
          have hbool (u v : Bool) : u≠v → (!u)=v := by cases u <;> cases v <;> decide
          exact hbool _ _ he
        have hnb : flip u (j+1)=u j := by simp [flip,← hna]
        simpa only [y,he,ite_false,hx,hna,hnb] using freeSwap (u j) (u (j+1))

def Flat (r : ℕ) (x : Word) : Prop :=
  ∀ q<r, ∀ k<5, x (col q (4+k))=x (col q 4)

theorem flat_uniform {r : ℕ} {x y : Word} (h : Runs (width r) (uniformPair r) x y) :
    Flat r x ∧ ∀ j, dataPos r j → x j=y j := by
  obtain ⟨z,⟨u,hu⟩,z',⟨v,hv⟩,hzy⟩ := h
  have h₁ (j : ℕ) (hd : dataPos r j) :
      z j=x j ∧ u (j+1)=u j ∧ u j=x j := by
    have hj := hu j (hd.1.2.trans (by unfold width; omega))
    rw [uniformRow,if_pos hd] at hj
    simpa using (pinned .. |>.mp hj)
  refine ⟨?_,?_⟩
  · intro q hq k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hp₁ := h₁ (col q (4+k)) ((col_data hq (by omega)).mpr (by omega))
      have hp₂ := h₁ (col q (4+(k+1))) ((col_data hq (by omega)).mpr (by omega))
      have he : col q (4+(k+1))=col q (4+k)+1 := by unfold col; omega
      calc
        x (col q (4+(k+1))) = u (col q (4+(k+1))) := hp₂.2.2.symm
        _ = u (col q (4+k)) := by rw [he,hp₁.2.1]
        _ = x (col q (4+k)) := hp₁.2.2
        _ = x (col q 4) := ih (by omega)
  · intro j hd
    have hj' : j<width r := hd.1.2.trans (by unfold width; omega)
    have hj := hv j hj'
    rw [uniformRow,if_pos hd] at hj
    exact (h₁ j hd).1.symm.trans (((pinned .. |>.mp hj).1).symm.trans (hzy j hj'))

def markGuard (r : ℕ) : List Pattern := List.replicate (width r+1) (markRow r)

theorem markers_checked {r : ℕ} {x y : Word} (h : Runs (width r) (markGuard r) x y)
    (j : ℕ) (hj : j<width r) (hd : ¬dataPos r j) :
    x j=(x 0 != marker r j) ∧ x j=y j ∧ mass x j=mass y j :=
  repeated_guard hj (mark_start r) (by simp [markRow,hd]) h

theorem guard_segments {r : ℕ} {x y : Word} (h : Runs (width r) (markGuard r) x y)
    (q : ℕ) (hq : q<r) : segment x (col q 4) 5=segment y (col q 4) 5 := by
  have hl := markers_checked h (col q 3) (col_bound hq (by decide))
    (fun hd => by have := (col_data hq (by decide)).mp hd; omega)
  have hr := markers_checked h (col q 9) (col_bound hq (by decide))
    (fun hd => by have := (col_data hq (by decide)).mp hd; omega)
  have h₁ : col q 4=col q 3+1 := by simp [col,Nat.add_assoc]
  have h₂ : col q 4+5=col q 9 := by simp [col,Nat.add_assoc]
  rw [segment,segment,h₂,hr.2.2,h₁,mass_succ,mass_succ,hl.2.2,hl.2.1]

theorem mark_self (r : ℕ) (b : Word) :
    Runs (width r) (markGuard r) (canonical r b) (canonical r b) := by
  apply repeat_self
  refine ⟨fun _ => false,?_⟩
  intro j hj
  by_cases hd : dataPos r j
  · exact (show markRow r j=0 by simp [markRow,hd]).symm ▸ freeKeep _ _
  · rw [markRow,if_neg hd]
    apply (pinned ..).mpr
    simp [canonical,hd]

-- The marker checks preserve each block's population; the middle pair checks unanimity.
def project (r : ℕ) : List Pattern := markGuard r ++ (uniformPair r ++ markGuard r)

theorem project_self (r : ℕ) (hr : 0<r) (b : Word) :
    Runs (width r) (project r) (canonical r b) (canonical r b) :=
  (runs_append ..).mpr ⟨_, mark_self r b,
    (runs_append ..).mpr ⟨_,uniform_self r hr b,mark_self r b⟩⟩

def orient (o : Bool) (x : Word) : Word := fun j => x j != o

theorem orient_mask (r : ℕ) (o : Bool) (x : Word) : encode r (orient o x)=encode r x := by
  cases o
  · apply encode_congr
    intro j _
    simp [orient]
  · have h : orient true x=flip x := by funext j; cases x j <;> rfl
    rw [h,encode_flip]

theorem project_exact {r : ℕ} {x y : Word} (h : Runs (width r) (project r) x y) :
    ∃ b : Word, agree (width r) x (orient (x 0) (canonical r b)) ∧
      agree (width r) y (orient (x 0) (canonical r b)) := by
  obtain ⟨a,ha,ha'⟩ := (runs_append ..).mp h
  obtain ⟨b,hb,hc⟩ := (runs_append ..).mp ha'
  obtain ⟨flat,hpres⟩ := flat_uniform hb
  have inputMark (j : ℕ) (hj : j<width r) (hd : ¬dataPos r j) :
      x j=(x 0 != marker r j) ∧ a j=x j := by
    obtain ⟨h₁,h₂,_⟩ := markers_checked ha j hj hd
    exact ⟨h₁,h₂.symm⟩
  have outputMark (j : ℕ) (hj : j<width r) (hd : ¬dataPos r j) :
      y j=(y 0 != marker r j) ∧ b j=y j := by
    obtain ⟨h₁,h₂,_⟩ := markers_checked hc j hj hd
    have h₀ := repeated_pin (show 0<width r by unfold width limit; omega) (mark_start r) hc
    exact ⟨h₂ ▸ (h₀ ▸ h₁),h₂⟩
  have hf (j : ℕ) (hj : j<5) : a j=x 0 ∧ b j=y 0 := by
    have hm : marker r j = false := by simp [marker,inside,show ¬5≤j by omega]
    have hwidth : j<width r := by unfold width limit; omega
    obtain ⟨h₁,h₂⟩ := inputMark j hwidth (no_data_before hj)
    obtain ⟨h₃,h₄⟩ := outputMark j hwidth (no_data_before hj)
    simp [h₂,h₄,h₁,h₃,hm]
  have ho : x 0=y 0 := by
    have h₁ := segment_constant a 0 5 (x 0) (fun j hj => by simpa using (hf j hj).1)
    have h₂ := segment_constant b 0 5 (y 0) (fun j hj => by simpa using (hf j hj).2)
    have h₃ := runs_segment hb 0 5 (by unfold width limit; omega)
    rw [h₁,h₂] at h₃
    change -(2:ℤ) ≤ _ ∧ _ ≤ (2:ℤ) at h₃
    cases u : x 0 <;> cases v : y 0 <;> simp [unit,u,v] at h₃ ⊢
  let bits : Word := fun q => a (col q 4) != x 0
  refine ⟨bits,?_⟩
  have hx (q k : ℕ) (hq : q<r) (hk : k<5) :
      x (col q (4+k))=a (col q 4) ∧ y (col q (4+k))=a (col q 4) := by
    have he : col q 4+k=col q (4+k) := by unfold col; omega
    have hS := segment_constant a (col q 4) 5 _ (fun k hk => by
      rw [show col q 4+k=col q (4+k) by unfold col; omega]
      exact flat q hq k hk)
    have hS' := segment_constant b (col q 4) 5 (a (col q 4)) (fun k hk => by
      rw [show col q 4+k=col q (4+k) by unfold col; omega]
      have hd := (col_data hq (show 4+k<11 by omega)).mpr (by omega)
      exact (hpres _ hd).symm.trans (flat q hq k hk))
    exact ⟨he ▸ segment_extreme x _ _ _ ((guard_segments ha q hq).trans hS) k hk,
      he ▸ segment_extreme y _ _ _ ((guard_segments hc q hq).symm.trans hS') k hk⟩
  have atCol (j : ℕ) (hj : j<width r) :
      x j=orient (x 0) (canonical r bits) j ∧ y j=orient (x 0) (canonical r bits) j := by
    by_cases hd : dataPos r j
    · have hq := interior hd.1
      have hk : slot j-4<5 := by have := hd.2.1; have := hd.2.2; omega
      obtain ⟨h₁,h₂⟩ := hx (group j) (slot j-4) hq.1 hk
      have he : col (group j) (4+(slot j-4))=j := by
        rw [show 4+(slot j-4)=slot j by have := hd.2.1; omega, ← hq.2.2]
      rw [he] at h₁ h₂
      simp only [orient,canonical,if_pos hd,bits,h₁,h₂]
      cases a (col (group j) 4) <;> cases x 0 <;> exact ⟨rfl,rfl⟩
    · have h₁ := (inputMark j hj hd).1
      have h₂ := (outputMark j hj hd).1
      rw [← ho] at h₂
      simp only [orient,canonical,if_neg hd,h₁,h₂]
      cases x 0 <;> cases marker r j <;> exact ⟨rfl,rfl⟩
  exact ⟨fun j hj => (atCol j hj).1,fun j hj => (atCol j hj).2⟩

end PEqualNP.Outside.L_lib_25682_aux

namespace PEqualNP.Outside.L_lib_25682_aux

abbrev Token := Fin 4
abbrev Column := Bool × Pattern
def startToken : Token := 2
def endToken : Token := 0
def oneAt (u : Token) (r : ℕ) : Bool := decide (u.val=r)

def Col (s : Bool) (p : Pattern) (u v : Token) : Prop :=
  ∃ a b c : Bool,
    Tile (p 0) s (oneAt u 0) a (oneAt v 0) ∧
    Tile (p 1) a (oneAt u 1) b (oneAt v 1) ∧
    Tile (p 2) b (oneAt u 2) c (oneAt v 2) ∧
    Tile (p 3) c (oneAt u 3) s (oneAt v 3)

instance (p : ℕ) (s u t v : Bool) : Decidable (Tile p s u t v) := by
  unfold Tile
  split
  · infer_instance
  · split <;> infer_instance

instance (s : Bool) (p : Pattern) (u v : Token) : Decidable (Col s p u v) := by
  unfold Col
  infer_instance

def Path : List Column → Token → Token → Prop
  | [], u, v => u=v
  | (s,p)::cs, u, v => ∃ w, Col s p u w ∧ Path cs w v

theorem path_append (A B : List Column) (u v : Token) :
    Path (A++B) u v ↔ ∃ w, Path A u w ∧ Path B w v := by
  induction A generalizing u with
  | nil => simp [Path]
  | cons p A ih =>
    obtain ⟨s,p⟩ := p
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨z,hz,h'⟩ := (ih w).mp h
      exact ⟨z,⟨w,hw,hz⟩,h'⟩
    · rintro ⟨z,⟨w,hw,hz⟩,h'⟩
      exact ⟨w,hw,(ih w).mpr ⟨z,hz,h'⟩⟩

def pushCol (S : List Token) (p : Column) : List Token :=
  (List.finRange 4).filter (fun v => S.any (fun u => decide (Col p.1 p.2 u v)))

theorem push_spec (S : List Token) (s : Bool) (p : Pattern) (v : Token) :
    v ∈ pushCol S (s,p) ↔ ∃ u∈S, Col s p u v := by
  simp [pushCol,List.any_eq_true]

theorem path_eval (A : List Column) (S : List Token) (v : Token) :
    v∈A.foldl pushCol S ↔ ∃ u∈S, Path A u v := by
  induction A generalizing S with
  | nil => simp [Path]
  | cons p A ih =>
    obtain ⟨s,p⟩ := p
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨u,hu,hua⟩ := (push_spec ..).mp ha
      exact ⟨u,hu,a,hua,h⟩
    · rintro ⟨u,hu,a,hua,h⟩
      exact ⟨a,(push_spec ..).mpr ⟨u,hu,hua⟩,h⟩

theorem eval_path (A : List Column) (u v : Token) :
    v∈A.foldl pushCol [u] ↔ Path A u v := by rw [path_eval]; simp

def rect (p : ℕ → Pattern) (x : Word) : ℕ → ℕ → List Column
  | 0, _ => []
  | k+1, j => (x j,p j) :: rect p x k (j+1)

theorem rect_append (p : ℕ → Pattern) (x : Word) (a b j : ℕ) :
    rect p x (a+b) j = rect p x a j ++ rect p x b (j+a) := by
  induction a generalizing j with
  | zero => simp [rect]
  | succ a ih =>
    rw [show (a+1)+b=(a+b)+1 by omega]
    simp only [rect,List.cons_append,List.cons.injEq,true_and]
    rw [ih,show j+1+a=j+(a+1) by omega]

theorem rect_walk (p : ℕ → Pattern) (x : Word) (u : ℕ → Token) (k j : ℕ)
    (h : ∀ i<k, Col (x (j+i)) (p (j+i)) (u (j+i)) (u (j+i+1))) :
    Path (rect p x k j) (u j) (u (j+k)) := by
  induction k generalizing j with
  | zero => simp [rect,Path]
  | succ k ih =>
    have hfirst : Col (x j) (p j) (u j) (u (j+1)) := by simpa using h 0 (by omega)
    have htail (i : ℕ) (hi : i<k) :
        Col (x (j+1+i)) (p (j+1+i)) (u (j+1+i)) (u (j+1+i+1)) := by
      simpa only [show j+1+i=j+(i+1) by omega] using h (i+1) (by omega)
    have hrest := ih (j+1) htail
    rw [show j+1+k=j+(k+1) by omega] at hrest
    exact ⟨u (j+1),hfirst,hrest⟩

theorem rect_track (p : ℕ → Pattern) (x : Word) (k j : ℕ) (A B : Token)
    (h : Path (rect p x k j) A B) :
    ∃ u : ℕ → Token, u 0=A ∧ u k=B ∧
      ∀ i<k, Col (x (j+i)) (p (j+i)) (u i) (u (i+1)) := by
  induction k generalizing j A with
  | zero =>
    have he : A=B := h
    exact ⟨fun _ => A,rfl,he,by omega⟩
  | succ k ih =>
    obtain ⟨t,ht,hh⟩ := h
    obtain ⟨u,h₁,h₂,hu⟩ := ih (j+1) t hh
    let v : ℕ → Token | 0 => A | i+1 => u i
    refine ⟨v,rfl,h₂,?_⟩
    intro i hi
    cases i with
    | zero => simpa only [v,Nat.add_zero,h₁] using ht
    | succ i =>
      simpa only [v,show j+1+i=j+(i+1) by omega] using hu i (by omega)

def slab (l : ℕ) (p : ℕ → Pattern) (x y : Word) : Prop :=
  ∃ (a b c u v w z : Word),
    ∀ j<l,
      Tile (p j 0) (x j) (u j) (a j) (u (j+1)) ∧
      Tile (p j 1) (a j) (v j) (b j) (v (j+1)) ∧
      Tile (p j 2) (b j) (w j) (c j) (w (j+1)) ∧
      Tile (p j 3) (c j) (z j) (y j) (z (j+1))

def fourRows (p : ℕ → Pattern) : List Pattern :=
  [fun j => p j 0,fun j => p j 1,fun j => p j 2,fun j => p j 3]

theorem slab_runs (l : ℕ) (p : ℕ → Pattern) (x y : Word) :
    slab l p x y ↔ Runs l (fourRows p) x y := by
  constructor
  · rintro ⟨a,b,c,u,v,w,z,h⟩
    exact ⟨a,⟨u,fun j hj => (h j hj).1⟩,b,⟨v,fun j hj => (h j hj).2.1⟩,
      c,⟨w,fun j hj => (h j hj).2.2.1⟩,y,⟨z,fun j hj => (h j hj).2.2.2⟩,fun _ _ => rfl⟩
  · rintro ⟨a,⟨u,hu⟩,b,⟨v,hv⟩,c,⟨w,hw⟩,d,⟨z,hz⟩,he⟩
    exact ⟨a,b,c,u,v,w,z, fun j hj => ⟨hu j hj,hv j hj,hw j hj,he j hj ▸ hz j hj⟩⟩

theorem track_slab (l : ℕ) (p : ℕ → Pattern) (x : Word) (u : ℕ → Token)
    (h : ∀ j<l, Col (x j) (p j) (u j) (u (j+1))) : slab l p x x := by
  have h' (j : ℕ) : ∃ a b c : Bool, j<l →
      Tile (p j 0) (x j) (oneAt (u j) 0) a (oneAt (u (j+1)) 0) ∧
      Tile (p j 1) a (oneAt (u j) 1) b (oneAt (u (j+1)) 1) ∧
      Tile (p j 2) b (oneAt (u j) 2) c (oneAt (u (j+1)) 2) ∧
      Tile (p j 3) c (oneAt (u j) 3) (x j) (oneAt (u (j+1)) 3) := by
    by_cases hj : j<l
    · obtain ⟨a,b,c,hc⟩ := h j hj
      exact ⟨a,b,c,fun _ => hc⟩
    · exact ⟨false,false,false,fun h => (hj h).elim⟩
  choose a b c h' using h'
  exact ⟨a,b,c,fun j => oneAt (u j) 0,fun j => oneAt (u j) 1,
    fun j => oneAt (u j) 2,fun j => oneAt (u j) 3,h'⟩

def p4 (a b c d : ℕ) (i : ℕ) := ([a,b,c,d] : List ℕ).getD i 0
def lockToken (u : Token) : Pattern := fun j => pinKind (oneAt u j)
def lockZero := p4 0 2 0 2
def lockOne := p4 0 1 0 1
def shape (b : Bool) (j : ℕ) : Bool := if 4 ≤ j ∧ j<9 then b else decide (j=10)

def localRow (sel : Bool) (j : ℕ) : Pattern :=
  if sel then
    if j<4 ∨ j=9 then lockZero else if j=10 then lockOne else p4 0 0 0 0
  else match j with
    | 0 => lockZero
    | 1 => p4 0 2 0 0
    | 2 => p4 0 2 2 0
    | 4 => p4 0 0 2 0
    | 8 => p4 0 2 0 0
    | 10 => p4 0 1 0 0
    | _ => p4 0 0 0 0

def blockPath (s b : Bool) : List Column :=
  rect (localRow s) (shape b) 10 1 ++ [(false,lockZero)]

theorem locked (w u v : Token) :
    Col false (lockToken w) u v ↔ u=w ∧ v=w := by
  fin_cases w <;> fin_cases u <;> fin_cases v <;> decide

theorem guard_column (u v : Token) :
    Col false lockZero u v ↔ u=v ∧ (u=startToken ∨ u=endToken) := by
  fin_cases u <;> fin_cases v <;> decide

-- The sole forward move of the token is through a selected block whose bit is one.
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem block_table (s b : Bool) (u v : Token)
    (hu : u=startToken ∨ u=endToken) :
    Path (blockPath s b) u v ↔
      u=v ∨
      (u=startToken ∧ v=endToken ∧ (s && b)=true) ∨
      (u=endToken ∧ v=startToken ∧ (s && b)=false) := by
  rw [← eval_path]
  rcases hu with rfl | rfl <;> cases s <;> cases b <;> fin_cases v <;> decide +kernel

def token (a b c : Bool) : Token :=
  if a then 0 else if b then 1 else if c then 2 else 3

theorem token_bits (a b c d : Bool) (h : unit a+unit b+unit c+unit d=1) :
    a=oneAt (token a b c) 0 ∧ b=oneAt (token a b c) 1 ∧
    c=oneAt (token a b c) 2 ∧ d=oneAt (token a b c) 3 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [unit] at h <;>
    norm_num [token,oneAt]

theorem slab_track {l : ℕ} {p : ℕ → Pattern} {x y : Word}
    (hl : 0<l) (hx0 : x 0=false) (hp0 : p 0=lockToken startToken)
    (he : agree l x y) (hs : slab l p x y) :
    ∃ u : ℕ → Token, u 0=startToken ∧
      ∀ j<l, Col (x j) (p j) (u j) (u (j+1)) := by
  obtain ⟨a,b,c,u,v,w,z,h⟩ := hs
  obtain ⟨ht0,ht1,ht2,ht3⟩ := h 0 hl
  rw [hx0,hp0] at ht0
  change Tile (pinKind false) false (u 0) (a 0) (u 1) at ht0
  obtain ⟨ha,_,hu⟩ := (pinned ..).mp ht0
  rw [ha,hp0] at ht1
  change Tile (pinKind false) false (v 0) (b 0) (v 1) at ht1
  obtain ⟨hb,_,hv⟩ := (pinned ..).mp ht1
  rw [hb,hp0] at ht2
  change Tile (pinKind true) false (w 0) (c 0) (w 1) at ht2
  obtain ⟨hc,_,hw⟩ := (pinned ..).mp ht2
  rw [hc,hp0] at ht3
  change Tile (pinKind false) false (z 0) (y 0) (z 1) at ht3
  obtain ⟨_,_,hz⟩ := (pinned ..).mp ht3
  have hmass (j : ℕ) (hj : j≤l) : unit (u j)+unit (v j)+unit (w j)+unit (z j)=1 := by
    induction j with
    | zero => rw [hu,hv,hw,hz]; rfl
    | succ j ih =>
      have hlt : j<l := by omega
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h j hlt
      have hb₁ := tile_balance h₁
      have hb₂ := tile_balance h₂
      have hb₃ := tile_balance h₃
      have hb₄ := tile_balance h₄
      have hbase := ih (by omega)
      rw [← he j hlt] at hb₄
      omega
  let t : ℕ → Token := fun j => token (u j) (v j) (w j)
  refine ⟨t,?_ ,?_⟩
  · simp [t,hu,hv,hw,startToken,token]
  · intro j hj
    obtain ⟨hu₀,hv₀,hw₀,hz₀⟩ := token_bits _ _ _ _ (hmass j hj.le)
    obtain ⟨hu₁,hv₁,hw₁,hz₁⟩ := token_bits _ _ _ _ (hmass (j+1) (by omega))
    refine ⟨a j,b j,c j,?_⟩
    dsimp [t]
    rw [←hu₀,←hv₀,←hw₀,←hz₀,←hu₁,←hv₁,←hw₁,←hz₁]
    have hlocal := h j hj
    rw [← he j hj] at hlocal
    exact hlocal

def chart (r : ℕ) (s : Word) (j : ℕ) : Pattern :=
  if j<5 then lockToken startToken else
  if j<limit r then localRow (s (group j)) (slot j) else
  if j=limit r then lockZero else lockToken endToken

theorem chart_at {r q k : ℕ} (s : Word) (hq : q<r) (hk : k<11) :
    chart r s (col q k) = localRow (s q) k := by
  obtain ⟨h₁,h₂⟩ := col_inside hq hk
  obtain ⟨h₃,h₄⟩ := col_index q hk
  simp [chart,Nat.not_lt_of_ge h₁,h₂,h₃,h₄]

theorem code_at {r q k : ℕ} (b : Word) (hq : q<r) (hk : k<11) :
    canonical r b (col q k) = shape (b q) k := by
  simp [canonical,col_data hq hk,(col_index q hk).1,col_marker hq hk,shape]

theorem boundary_col {r q : ℕ} (s b : Word) (hq : q≤r) :
    (canonical r b (col q 0),chart r s (col q 0)) = (false,lockZero) := by
  rcases lt_or_eq_of_le hq with h | rfl
  · rw [chart_at s h (by decide),code_at b h (by decide)]
    cases s q <;> rfl
  · have he : col q 0=limit q := by rfl
    have hn : ¬limit q<5 := by unfold limit; omega
    rw [he,canonical_after b (show limit q≤limit q from le_rfl)]
    simp [chart,hn]

theorem group_path {r q : ℕ} (s b : Word) (hq : q<r) :
    rect (chart r s) (canonical r b) 11 (col q 1) = blockPath (s q) (b q) := by
  rw [show (11:ℕ)=10+1 by rfl,rect_append]
  have he : col q 1+10=col (q+1) 0 := by unfold col; omega
  rw [he]
  change _ ++ [(canonical r b (col (q+1) 0),chart r s (col (q+1) 0))] = _
  rw [boundary_col s b (by omega),blockPath]
  congr 1
  have hsame (i : ℕ) (hi : i<10) :
      (canonical r b (col q 1+i),chart r s (col q 1+i)) =
        (shape (b q) (1+i),localRow (s q) (1+i)) := by
    rw [show col q 1+i=col q (1+i) by unfold col; omega,
      code_at b hq (by omega),chart_at s hq (by omega)]
  have same (p p' : ℕ→Pattern) (x x' : Word) (k i j : ℕ)
      (h : ∀ a<k,(x (i+a),p (i+a))=(x' (j+a),p' (j+a))) :
      rect p x k i=rect p' x' k j := by
    induction k generalizing i j with
    | zero => rfl
    | succ k ih =>
      simp only [rect,List.cons.injEq]
      constructor
      · simpa using h 0 (by omega)
      · exact ih (i+1) (j+1) (fun a ha => by
          simpa only [show i+1+a=i+(a+1) by omega,show j+1+a=j+(a+1) by omega]
            using h (a+1) (by omega))
  exact same _ _ _ _ _ _ _ hsame

theorem check_from_track {r : ℕ} (hr : 0<r) (s b : Word) (u : ℕ→Token)
    (h : ∀ j<width r, Col (canonical r b j) (chart r s j) (u j) (u (j+1))) :
    ∃ q<r, s q=true ∧ b q=true := by
  have hL : u 5=startToken := by
    have h₄ := h 4 (by unfold width limit; omega)
    rw [canonical_before b (by decide),show chart r s 4=lockToken startToken from rfl] at h₄
    exact ((locked ..).mp h₄).2
  have hR : u (col r 1)=endToken := by
    have he : col r 1=limit r+1 := by rfl
    have hn : ¬col r 1<5 := by unfold col; omega
    have hchart : chart r s (col r 1)=lockToken endToken := by
      rw [chart,if_neg hn,he,if_neg (by omega),if_neg (by omega)]
    have hf := h (col r 1) (by rw [he]; unfold width; omega)
    rw [canonical_after b (by rw [he]; omega),hchart] at hf
    exact ((locked ..).mp hf).1
  by_contra! hn
  have stay (q : ℕ) (hq : q≤r) : u (col q 1)=startToken := by
    induction q with
    | zero =>
      have h₅ := h 5 (by unfold width limit; omega)
      have he := boundary_col s b (q:=0) (by omega : 0≤r)
      change (canonical r b 5,chart r s 5) = _ at he
      have hb' : canonical r b 5=false := congrArg Prod.fst he
      have hp' : chart r s 5=lockZero := congrArg Prod.snd he
      rw [hb',hp',hL] at h₅
      exact ((guard_column ..).mp h₅).1.symm
    | succ q ih =>
      have hs := ih (by omega)
      have hl (j : ℕ) (hj : j<11) : col q 1+j<width r := by unfold col width limit; omega
      have hrun := rect_walk (chart r s) (canonical r b) u 11 (col q 1) (fun j hj => h _ (hl j hj))
      rw [group_path s b (by omega : q<r),show col q 1+11=col (q+1) 1 by unfold col; omega,hs] at hrun
      have ht := (block_table _ _ _ _ (Or.inl rfl)).mp hrun
      rcases ht with he | ⟨_,_,ht⟩ | ⟨he,_,_⟩
      · exact he.symm
      · exact (hn q (by omega) (Bool.and_eq_true_iff.mp ht).1 (Bool.and_eq_true_iff.mp ht).2).elim
      · cases he
  exact (by decide : startToken≠endToken) ((stay r le_rfl).symm.trans hR)

theorem check_self (r : ℕ) (s b : Word) (h : ∃ q<r, s q=true ∧ b q=true) :
    Runs (width r) (fourRows (chart r s)) (canonical r b) (canonical r b) := by
  obtain ⟨a,ha,hs,hb⟩ := h
  let cut : ℕ → Token := fun j => if j≤a then startToken else endToken
  have cut0 : cut 0=startToken := by simp [cut]
  have cutR : cut r=endToken := by simp [cut,show ¬r≤a by omega]
  have startPath : Path (rect (chart r s) (canonical r b) 6 0) startToken startToken := by
    have h' (j : ℕ) (hj : j<6) :
        Col (canonical r b (0+j)) (chart r s (0+j)) startToken startToken := by
      rw [Nat.zero_add]
      by_cases hj' : j<5
      · rw [canonical_before b hj',chart,if_pos hj']
        exact (locked ..).mpr ⟨rfl,rfl⟩
      · have he := boundary_col s b (q:=0) (by omega : 0≤r)
        have hz : j=col 0 0 := by unfold col; omega
        have hb' : canonical r b (col 0 0)=false := congrArg Prod.fst he
        have hp' : chart r s (col 0 0)=lockZero := congrArg Prod.snd he
        rw [hz,hb',hp']
        exact (guard_column ..).mpr ⟨rfl,Or.inl rfl⟩
    exact rect_walk _ _ (fun _ => startToken) 6 0 (fun _ hj => h' _ hj)
  have middle (q : ℕ) (hq : q≤r) :
      Path (rect (chart r s) (canonical r b) (11*q) 6) startToken (cut q) := by
    induction q with
    | zero => exact cut0.symm
    | succ q ih =>
      rw [Nat.mul_succ,rect_append, show 6+11*q=col q 1 by unfold col; omega,group_path s b (by omega)]
      refine (path_append ..).mpr ⟨cut q,ih (by omega),?_⟩
      apply (block_table _ _ _ _ (by unfold cut; split <;> simp)).mpr
      rcases lt_trichotomy q a with hh | rfl | hh
      · exact Or.inl (by simp [cut,show q≤a by omega,show q+1≤a by omega])
      · exact Or.inr (Or.inl (by simp [cut,hs,hb]))
      · exact Or.inl (by simp [cut,show ¬q≤a by omega,show ¬q+1≤a by omega])
  have tailPath : Path (rect (chart r s) (canonical r b) 1 (limit r+1)) endToken endToken := by
    have hd : ¬limit r+1<5 := by unfold limit; omega
    have hp : chart r s (limit r+1)=lockToken endToken := by simp [chart,hd]
    have hx := canonical_after b (show limit r≤limit r+1 by omega)
    refine ⟨endToken,?_ ,rfl⟩
    rw [hp,hx]
    exact (locked ..).mpr ⟨rfl,rfl⟩
  have hw : width r=6+(11*r+1) := by unfold width limit; omega
  have hpath : Path (rect (chart r s) (canonical r b) (width r) 0) startToken endToken := by
    rw [hw,rect_append,Nat.zero_add,rect_append,
      show 6+11*r=limit r+1 by unfold limit; omega]
    apply (path_append ..).mpr
    refine ⟨startToken,startPath,(path_append ..).mpr ⟨endToken,?_ ,tailPath⟩⟩
    simpa only [cutR] using middle r le_rfl
  obtain ⟨u,_,_,hu⟩ := rect_track _ _ _ _ _ _ hpath
  exact (slab_runs ..).mp (track_slab _ _ _ u (fun j hj => by simpa using hu j hj))

end PEqualNP.Outside.L_lib_25682_aux

namespace PEqualNP.Outside.L_lib_25682_aux

-- A row can change a block's population by one; the five equal copies cannot change in four rows.
theorem code_preserved {r : ℕ} {s a b z : Word} {o : Bool}
    (h : Runs (width r) (fourRows (chart r s)) (canonical r a) z)
    (hz : agree (width r) z (orient o (canonical r b))) :
    agree (width r) (canonical r a) z := by
  have hw : 5≤width r := by unfold width limit; omega
  have hs₁ := segment_constant (canonical r a) 0 5 false (fun j hj =>
    by simpa only [Nat.zero_add] using canonical_before a hj)
  have hs₂ := segment_constant z 0 5 o (fun j hj => by
    rw [Nat.zero_add,hz j (hj.trans_le hw),orient,canonical_before b hj]
    cases o <;> rfl)
  have hb := runs_segment h 0 5 (by simpa using hw)
  change -(4:ℤ) ≤ _ ∧ _ ≤ (4:ℤ) at hb
  rw [hs₁,hs₂] at hb
  have ho : o=false := by cases o <;> simp [unit] at hb ⊢
  have he (i : ℕ) (hi : i<r) : a i=b i := by
    have hw : col i 4+5≤width r := by unfold col width limit; omega
    have hA := segment_constant (canonical r a) (col i 4) 5 (a i) (by
      intro k hk
      rw [show col i 4+k=col i (4+k) by unfold col; omega]
      exact canonical_data a hi hk)
    have hB := segment_constant z (col i 4) 5 (b i) (by
      intro k hk
      rw [show col i 4+k=col i (4+k) by unfold col; omega,
        hz _ (col_bound hi (by omega)),orient,ho,canonical_data b hi hk]
      cases b i <;> rfl)
    have hh := runs_segment h (col i 4) 5 hw
    change -(4:ℤ) ≤ _ ∧ _ ≤ (4:ℤ) at hh
    rw [hA,hB] at hh
    cases ha : a i <;> cases hb : b i <;> simp [ha,hb,unit] at hh ⊢
  intro j hj
  rw [hz j hj,orient,ho]
  by_cases ht : dataPos r j
  · rw [canonical,if_pos ht,canonical,if_pos ht,he _ (interior ht.1).1]
    cases b (group j) <;> rfl
  · rw [canonical,if_neg ht,canonical,if_neg ht]
    cases marker r j <;> rfl

theorem check_only {r : ℕ} (hr : 0<r) {s a z : Word}
    (h : Runs (width r) (fourRows (chart r s)) (canonical r a) z)
    (hz : agree (width r) (canonical r a) z) : ∃ i<r,s i=true ∧ a i=true := by
  have hw : 0<width r := by unfold width limit; omega
  have hs := (slab_runs ..).mpr h
  obtain ⟨u,_,hu⟩ := slab_track hw (canonical_before a (by decide))
    (show chart r s 0=lockToken startToken by rfl) hz hs
  exact check_from_track hr s a u hu

def Encoded (r g : ℕ) : Prop := ∃ b : Word, encode (width r) (canonical r b)=g
def bounded (l : ℕ) (S : ℕ→Prop) : Prop := ∀ f, S f → f<2^(l-1)

theorem encoded_bound {r : ℕ} {S : ℕ→Prop} (hs : ∀ f, S f → Encoded r f) :
    bounded (width r) S := by
  intro f hf
  obtain ⟨b,rfl⟩ := hs f hf
  exact encode_bound .. 

theorem trace_bound (l : ℕ) (S : ℕ→Prop) (hS : bounded l S) (p : List Pattern) :
    bounded l (trace l S p) := by
  induction p generalizing S with
  | nil => exact hS
  | cons p ps ih => exact ih (Step l p S) (fun _ h => h.1)

theorem trace_append (l : ℕ) (S : ℕ→Prop) (A B : List Pattern) :
    trace l S (A++B) = trace l (trace l S A) B := by simp [trace,List.foldl_append]

theorem base_encoding (r : ℕ) (hr : 0<r) (f : ℕ) :
    trace (width r) (fun f => f<2^(width r-1)) (project r) f ↔ Encoded r f := by
  constructor
  · intro h
    have hf := trace_bound _ _ (fun _ h => h) _ _ h
    obtain ⟨x,y,_,hy,h⟩ :=
      (trace_rel _ _ _ decode (fun f hf => decode_spec f (width r) hf) hf).mp h
    obtain ⟨b,_,hb⟩ := project_exact h
    exact ⟨b,(orient_mask _ _ _).symm.trans ((encode_congr hb).symm.trans hy)⟩
  · rintro ⟨b,rfl⟩
    have hb := encode_bound (width r) (canonical r b)
    exact (trace_rel _ _ _ decode (fun f hf => decode_spec f (width r) hf) hb).mpr
      ⟨_,_,hb,rfl,project_self r hr b⟩

def testRows (r : ℕ) (s : Word) : List Pattern :=
  fourRows (chart r s) ++ project r

theorem test_encoding {r : ℕ} (hr : 0<r) {S : ℕ→Prop} (hs : ∀ f, S f → Encoded r f)
    (s : Word) (g : ℕ) :
    trace (width r) S (testRows r s) g ↔
      ∃ b : Word, encode (width r) (canonical r b)=g ∧ S g ∧ ∃ i<r, s i=true ∧ b i=true := by
  constructor
  · intro h
    have hg := trace_bound _ _ (encoded_bound hs) _ _ h
    obtain ⟨x,y,hx,hy,h⟩ :=
      (trace_rel _ _ _ decode (fun f hf => decode_spec f (width r) hf) hg).mp h
    obtain ⟨a,ha⟩ := hs _ hx
    obtain ⟨y',hy',h'⟩ := runs_mask ha h
    obtain ⟨z,hz,hP⟩ := (runs_append ..).mp h'
    obtain ⟨b,h₁,h₂⟩ := project_exact hP
    have hcode := code_preserved hz h₁
    have hq := check_only hr hz hcode
    have he : encode (width r) (canonical r a)=g :=
      (encode_congr hcode).trans (((encode_congr h₁).trans (encode_congr h₂).symm).trans (hy'.trans hy))
    exact ⟨a,he,(ha.symm.trans he) ▸ hx,hq⟩
  · rintro ⟨b,rfl,hg,h⟩
    have hz := encode_bound (width r) (canonical r b)
    apply (trace_rel _ _ _ decode (fun f hf => decode_spec f (width r) hf) hz).mpr
    exact ⟨_,_,hg,rfl,(runs_append ..).mpr ⟨_,check_self r s b h,project_self r hr b⟩⟩

theorem mask_data_eq (r : ℕ) {a b : Word}
    (h : encode (width r) (canonical r a)=encode (width r) (canonical r b)) :
    ∀ j<r, a j=b j := by
  have h0 : canonical r a 0=canonical r b 0 :=
    (canonical_before a (by decide)).trans (canonical_before b (by decide)).symm
  have hh := encode_agree h h0
  intro j hj
  have he := hh (col j 4) (col_bound hj (by decide))
  simpa only [canonical_data (k:=0) a hj (by decide),canonical_data (k:=0) b hj (by decide)] using he

abbrev Key := Fin 16 → Bool

def pairCode (a : Key) (j : ℕ) : Bool :=
  if h : j/2 < 16 then
    if j%2=0 then a ⟨j/2,h⟩ else !(a ⟨j/2,h⟩)
  else false

theorem pair_even (a : Key) (i : Fin 16) : pairCode a (2*i.val)=a i := by
  have hh : (2*i.val)/2=i.val := by omega
  have hp : (2*i.val)%2=0 := by omega
  simp only [pairCode,hh,hp,dif_pos i.isLt,ite_true]

theorem pair_odd (a : Key) (i : Fin 16) : pairCode a (2*i.val+1)= !(a i) := by
  have hh : (2*i.val+1)/2=i.val := by omega
  have hp : (2*i.val+1)%2≠0 := by omega
  simp only [pairCode,hh,hp,dif_pos i.isLt,ite_false]

theorem pair_sep (a b : Key) :
    (∃ j<32, pairCode a j=false ∧ pairCode b j=true) ↔ b≠a := by
  constructor
  · rintro ⟨j,hj,h₁,h₂⟩ rfl
    rw [h₁] at h₂
    contradiction
  · intro h
    have hh : ∃ i : Fin 16, a i≠b i := by
      by_contra! he
      exact h (funext he).symm
    obtain ⟨i,hi⟩ := hh
    have hb := i.isLt
    cases ha : a i <;> cases hv : b i
    · exact (hi (ha.trans hv.symm)).elim
    · exact ⟨2*i.val,by omega,(pair_even a i).trans ha,(pair_even b i).trans hv⟩
    · exact ⟨2*i.val+1,by omega,by rw [pair_odd,ha]; rfl,by rw [pair_odd,hv]; rfl⟩
    · exact (hi (ha.trans hv.symm)).elim

def index (a : Key) : ℕ := encode (width 32) (canonical 32 (pairCode a))

theorem index_bound (a : Key) : index a<2^(width 32-1) := encode_bound .. 
theorem index_injective : Function.Injective index := by
  intro a b he
  have hh := mask_data_eq 32 he
  funext i
  have hb := i.isLt
  have h := hh (2*i.val) (by omega)
  rw [pair_even,pair_even] at h
  exact h

def exclusions : List Key → List Pattern
  | [] => project 32
  | a::L => exclusions L ++ testRows 32 (flip (pairCode a))

set_option maxRecDepth 4096 in
theorem exclusions_spec (L : List Key) :
    let S := trace (width 32) (fun f => f<2^(width 32-1)) (exclusions L)
    (∀ f,S f → Encoded 32 f) ∧ (∀ b : Key,S (index b) ↔ b∉L) := by
  induction L with
  | nil =>
    exact ⟨fun f h => (base_encoding 32 (by decide) f).mp h,
      fun b => ⟨fun _ => by simp,fun _ => (base_encoding 32 (by decide) (index b)).mpr ⟨pairCode b,rfl⟩⟩⟩
  | cons a L ih =>
    simp only [exclusions,trace_append]
    let S := trace (width 32) (fun f => f<2^(width 32-1)) (exclusions L)
    have ht := test_encoding (r:=32) (S:=S) (by decide) ih.1 (flip (pairCode a))
    constructor
    · intro f h
      obtain ⟨z,hz,_,_⟩ := (ht f).mp h
      exact ⟨z,hz⟩
    · intro b
      constructor
      · intro hb
        obtain ⟨z,hz,hS,j,hj,he,hh⟩ := (ht (index b)).mp hb
        have hg : pairCode b j=true := (mask_data_eq 32 hz j hj).symm.trans hh
        have hN : b≠a := (pair_sep a b).mp ⟨j,hj,by simpa [flip] using he,hg⟩
        exact fun hin => (List.mem_cons.mp hin).elim hN ((ih.2 b).mp hS)
      · intro hb
        have hN : b≠a := fun h => hb (List.mem_cons.mpr (Or.inl h))
        have hL : b∉L := fun h => hb (List.mem_cons_of_mem _ h)
        obtain ⟨j,hj,he,hh⟩ := (pair_sep a b).mpr hN
        exact (ht (index b)).mpr ⟨pairCode b,rfl,(ih.2 b).mpr hL,
          j,hj,by simp [flip,he],hh⟩

def Reach (l : ℕ) (S : ℕ→Prop) : Prop :=
  ∀ Q : (ℕ → Prop) → Prop, Q (fun f => f<2^(l-1)) →
    (∀ p B, Q B → Q (Step l p B)) → Q S

def Free (l : ℕ) (F : Finset ℕ) : Prop :=
  (∀ f ∈ F,f<2^(l-1)) ∧ ∀ A : Finset ℕ, A ⊆ F →
    ∃ S : ℕ→Prop, Reach l S ∧ ∀ f∈F, S f ↔ f∈A

theorem trace_reach (l : ℕ) (P : List Pattern) :
    Reach l (trace l (fun f => f<2^(l-1)) P) := by
  intro Q h₀ hstep
  have ht (P : List Pattern) (S : ℕ→Prop) (hS : Q S) : Q (trace l S P) := by
    induction P generalizing S with
    | nil => exact hS
    | cons p ps ih => exact ih (Step l p S) (hstep p S hS)
  exact ht P _ h₀

noncomputable def witness : Finset ℕ := (Finset.univ : Finset Key).image index

theorem witness_free : Free (width 32) witness := by
  classical
  constructor
  · intro f hf
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
    exact index_bound a
  · intro A hA
    let L := ((Finset.univ : Finset Key).filter (fun a => index a∉A)).toList
    refine ⟨_,trace_reach (width 32) (exclusions L),?_⟩
    intro f hf
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
    rw [(exclusions_spec L).2 a]
    simp [L]

theorem witness_size : witness.card = 2^16 := by
  unfold witness
  rw [Finset.card_image_of_injective _ index_injective,Finset.card_univ,Fintype.card_fun]
  simp

def rawStep (p : ℕ→ℕ) (S : ℕ→Prop) (g : ℕ) : Prop :=
  g < 2 ^ (360 - 2) ∧
  ∃ (m a : ℕ→Bool) (f : ℕ),
    (∀ j : ℕ, j + 1 < 360 → (p j = 1 → m j = true ∧ a j = false) ∧
      (p j = 2 → m j = false ∧ a j = true) ∧ (m j = true ∨ a j = true)) ∧
    f < 2 ^ (360 - 2) ∧ S f ∧
    (∀ k : ℕ, k + 2 < 360 → f.testBit k = (a k != m (k + 1)) ∧
      g.testBit k = (m k != a (k + 1)))

theorem original_step : rawStep = Step (width 32) := by
  funext p S g
  apply propext
  have h₀ : width 32-1=(360:ℕ)-2 := by decide
  have h₁ (j : ℕ) : j+1<360 ↔ j<width 32 := by unfold width limit; omega
  have h₂ (j : ℕ) : j+2<360 ↔ j+1<width 32 := by unfold width limit; omega
  simp only [rawStep,Step,h₀,Legal,h₁,h₂]

def freeWith (N : ℕ) (step : Pattern → (ℕ→Prop) → ℕ→Prop) (F : Finset ℕ) : Prop :=
  (∀ f∈F, f<N) ∧ ∀ A : Finset ℕ, A ⊆ F →
    ∃ S : ℕ→Prop,
      (∀ Q : (ℕ→Prop)→Prop, Q (fun f => f<N) →
        (∀ p T, Q T → Q (step p T)) → Q S) ∧ ∀ f∈F, S f↔f∈A

theorem refutation : ¬ (∀ C : ℕ, 3 ≤ C →
  let step : (ℕ → ℕ) → (ℕ → Prop) → ℕ → Prop := fun p S g =>
    g < 2 ^ (C - 2) ∧
    ∃ (m a : ℕ → Bool) (f : ℕ),
      (∀ j : ℕ, j + 1 < C → (p j = 1 → m j = true ∧ a j = false) ∧ (p j = 2 → m j = false ∧ a j = true) ∧ (m j = true ∨ a j = true)) ∧
      f < 2 ^ (C - 2) ∧ S f ∧
      (∀ k : ℕ, k + 2 < C → f.testBit k = (a k != m (k + 1)) ∧ g.testBit k = (m k != a (k + 1)))
  let reach : (ℕ → Prop) → Prop := fun S =>
    ∀ Q : (ℕ → Prop) → Prop, Q (fun f => f < 2 ^ (C - 2)) → (∀ (p : ℕ → ℕ) (S' : ℕ → Prop), Q S' → Q (step p S')) → Q S
  let free : Finset ℕ → Prop := fun Fm =>
    (∀ f ∈ Fm, f < 2 ^ (C - 2)) ∧ ∀ A : Finset ℕ, A ⊆ Fm → ∃ S : ℕ → Prop, reach S ∧ ∀ f ∈ Fm, ((S f) ↔ (f ∈ A))
  (∃ Fm : Finset ℕ, free Fm ∧ Fm.card = C ^ 2 / 4) ∧ (∀ Fm : Finset ℕ, free Fm → Fm.card ≤ C ^ 2 / 4)) := by
  intro h
  have hh := h 360 (by decide)
  have hu : ∀ F, freeWith (2^(360-2)) rawStep F → F.card ≤ 360^2/4 := hh.2
  rw [original_step] at hu
  have hc := hu witness (show freeWith _ (Step (width 32)) witness from witness_free)
  rw [witness_size] at hc
  exact (by decide : ¬ (2:ℕ)^16 ≤ 360^2/4) hc

end PEqualNP.Outside.L_lib_25682_aux

theorem PEqualNP.Outside.L_lib_25682 :
    ¬ (∀ C : ℕ, 3 ≤ C →
  let step : (ℕ → ℕ) → (ℕ → Prop) → ℕ → Prop := fun p S g =>
    g < 2 ^ (C - 2) ∧
    ∃ (m a : ℕ → Bool) (f : ℕ),
      (∀ j : ℕ, j + 1 < C → (p j = 1 → m j = true ∧ a j = false) ∧ (p j = 2 → m j = false ∧ a j = true) ∧ (m j = true ∨ a j = true)) ∧
      f < 2 ^ (C - 2) ∧ S f ∧
      (∀ k : ℕ, k + 2 < C → f.testBit k = (a k != m (k + 1)) ∧ g.testBit k = (m k != a (k + 1)))
  let reach : (ℕ → Prop) → Prop := fun S =>
    ∀ Q : (ℕ → Prop) → Prop, Q (fun f => f < 2 ^ (C - 2)) → (∀ (p : ℕ → ℕ) (S' : ℕ → Prop), Q S' → Q (step p S')) → Q S
  let free : Finset ℕ → Prop := fun Fm =>
    (∀ f ∈ Fm, f < 2 ^ (C - 2)) ∧ ∀ A : Finset ℕ, A ⊆ Fm → ∃ S : ℕ → Prop, reach S ∧ ∀ f ∈ Fm, ((S f) ↔ (f ∈ A))
  (∃ Fm : Finset ℕ, free Fm ∧ Fm.card = C ^ 2 / 4) ∧ (∀ Fm : Finset ℕ, free Fm → Fm.card ≤ C ^ 2 / 4)) := by
  exact PEqualNP.Outside.L_lib_25682_aux.refutation


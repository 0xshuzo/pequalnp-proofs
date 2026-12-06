import PEqualNP.Defs

namespace MiddleBand.Endpoints
open PEqualNP.ReadOnceFormula
variable {n m : Nat}

def rank (x : Fin n → Bool) := (Finset.univ.filter (fun i => x i=true)).card
def score (w : Fin n → Nat) (x : Fin n → Bool) :=
  ∑ i ∈ Finset.univ.filter (fun i => x i=true), w i
def lo (n : Nat) := (n - Nat.log 2 n)/2
def hi (n : Nat) := lo n + Nat.log 2 n

def dummy (m k : Nat) (i : Fin m) : Bool := decide (i.val<k)
def extend (m k : Nat) (x : Fin n → Bool) := Fin.append x (dummy m k)
def weights (m : Nat) (w : Fin n → Nat) : Fin (n+m) → Nat :=
  Fin.append (fun i => (m+1)*w i) (fun _ => 1)

theorem dummy_count (m k : Nat) (hk : k≤m) :
    (Finset.univ.filter (fun i : Fin m => i.val<k)).card=k := by
  by_cases h : k=m
  · subst k
    simp
  · let t : Fin m := ⟨k,by omega⟩
    have eq : Finset.univ.filter (fun i : Fin m => i.val<k) = Finset.Iio t := by
      ext j; simp [t] <;> rfl
    rw [eq]; exact Fin.card_Iio t

theorem extend_rank (k : Nat) (hk : k≤m) (x : Fin n → Bool) :
    rank (extend m k x)=rank x+k := by
  have hcard (b : Nat) (z : Fin b → Bool) : rank z = ∑ i : Fin b, (if z i=true then 1 else 0 : Nat) := by
    simp [rank]
  rw [hcard,Fin.sum_univ_add,hcard]
  simp [extend,Fin.append_left,Fin.append_right,dummy,dummy_count m k hk]

theorem extend_score (w : Fin n → Nat) (x : Fin n → Bool) (k : Nat) (hk : k≤m) :
    score (weights m w) (extend m k x)=(m+1)*score w x+k := by
  unfold score
  rw [Finset.sum_filter, Fin.sum_univ_add, Finset.sum_filter,Finset.mul_sum]
  simp [extend,weights,Fin.append_left,Fin.append_right,dummy,
    mul_ite,dummy_count m k hk]

theorem survive (w : Fin n → Nat) (x : Fin n → Bool) (t k : Nat) (hk : k≤m) :
    (m+1)*t ≤ score (weights m w) (extend m k x) ↔ t≤score w x := by
  rw [extend_score w x k hk]
  constructor
  · intro h
    by_contra hbad
    have hle : score w x+1≤t := by omega
    have hh := Nat.mul_le_mul_left (m+1) hle
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  · intro h; exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)

theorem impMono (f : Formula n) (x y : Fin n → Bool)
    (xy : ∀i,x i=true → y i=true) (h : f.eval x=true) : f.eval y=true := by
  induction f with
  | leaf i => exact xy i h
  | node op l r hl hr =>
    cases op <;> cases ex : l.eval x <;> cases ey : r.eval x <;>
      simp_all [Formula.eval]

theorem extend_imp {p q : Nat} (h : p≤q) (x : Fin n → Bool) (i : Fin (n+m)) :
    extend m p x i=true → extend m q x i=true := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [extend,dummy,Fin.append_left,Fin.append_right] <;> omega

theorem sandwich (a d A D m : Nat) (f : Formula (n+m)) (w : Fin n → Nat) (t : Nat)
    (roomL : a+d≤A) (wider : d≤D) (roomR : A+D≤m+a)
    (bottom : ∀ y, rank y=A → (m+1)*t≤score (weights m w) y → f.eval y=true)
    (top : ∀ y, rank y=A+D → ¬ (m+1)*t≤score (weights m w) y → f.eval y=false)
    (x : Fin n → Bool) (low : a≤rank x) (high : rank x≤a+d) :
    f.eval (extend m (A-a) x)=decide (t≤score w x) := by
  by_cases h : t≤score w x
  · simp only [h,decide_true]
    let k := A-rank x
    have hk : k≤m := by dsimp [k]; omega
    apply impMono f (extend m k x) _ (extend_imp (by dsimp [k];omega) x)
    apply bottom
    · rw [extend_rank k hk];dsimp [k];omega
    · exact (survive w x t k hk).2 h
  · simp only [h,decide_false]
    let k := A+D-rank x
    have hk : k≤m := by dsimp [k];omega
    have hf := top (extend m k x) (by rw [extend_rank k hk];dsimp [k];omega)
      (fun hn => h ((survive w x t k hk).1 hn))
    cases he : f.eval (extend m (A-a) x) with
    | false => rfl
    | true =>
      have ht := impMono f _ (extend m k x) (extend_imp (by dsimp [k];omega) x) he
      simp_all

def plug (p : Fin m → Formula n) : Formula m → Formula n
  | .leaf i => p i
  | .node op l r => .node op (plug p l) (plug p r)

theorem plug_eval (p : Fin m → Formula n) (f : Formula m) (x : Fin n → Bool) :
    (plug p f).eval x = f.eval (fun i => (p i).eval x) := by
  induction f with
  | leaf => rfl
  | node op l r hl hr => cases op <;> simp [plug,Formula.eval,hl,hr]

theorem plug_size (p : Fin m → Formula n) (K : Nat) (hp : ∀i,(p i).leaves.length≤K)
    (f : Formula m) : (plug p f).leaves.length≤f.leaves.length*K := by
  induction f with
  | leaf i => simpa [plug,Formula.leaves] using hp i
  | node op l r hl hr =>
    simp only [plug,Formula.leaves,List.length_append,Nat.add_mul]
    exact Nat.add_le_add hl hr

def gather (op : Op) (j : Fin n) : List (Fin n) → Formula n
  | [] => .leaf j
  | i::a => .node op (.leaf i) (gather op j a)

theorem gather_size (op : Op) (j : Fin n) (a : List (Fin n)) :
    (gather op j a).leaves.length=a.length+1 := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [gather,Formula.leaves,ih] <;> omega

theorem gather_or (j : Fin n) (a : List (Fin n)) (x : Fin n → Bool) :
    (gather .or j a).eval x=true ↔ x j=true ∨ ∃i∈a,x i=true := by
  induction a with
  | nil => simp [gather,Formula.eval]
  | cons i a ih => simp [gather,Formula.eval,ih] <;> tauto

theorem gather_and (j : Fin n) (a : List (Fin n)) (x : Fin n → Bool) :
    (gather .and j a).eval x=true ↔ x j=true ∧ ∀i∈a,x i=true := by
  induction a with
  | nil => simp [gather,Formula.eval]
  | cons i a ih => simp [gather,Formula.eval,ih] <;> tauto

theorem zero_eval (f : Formula n) : f.eval (fun _ => false)=false := by
  induction f with
  | leaf => rfl
  | node op l r hl hr => cases op <;> simp [Formula.eval,hl,hr]

noncomputable def pins (j : Fin n) (m k : Nat) : Fin (n+m) → Formula n :=
  Fin.append Formula.leaf (fun i => gather (if dummy m k i then .or else .and) j Finset.univ.toList)

theorem pin_size (j : Fin n) (m k : Nat) (i : Fin (n+m)) :
    ((pins j m k) i).leaves.length≤n+1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [pins,Fin.append_left,Fin.append_right,Formula.leaves,gather_size]

theorem pin_eval (j : Fin n) (m k : Nat) (x : Fin n → Bool) (hp : 0<rank x) (hm : rank x<n) :
    (fun i => (pins j m k i).eval x) = extend m k x := by
  have yes : ∃ i, x i=true := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hp;exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  have no : ¬∀i,x i=true := by
    intro h; simp [rank,h] at hm
  funext i;refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [pins,extend,Fin.append_left,Formula.eval]
  · cases h : dummy m k i
    · simp only [pins,extend,Fin.append_right,h,Bool.false_eq_true,ite_false]
      cases e : (gather .and j Finset.univ.toList).eval x with
      | false => rfl
      | true => exact False.elim (no (by simpa using ((gather_and _ _ _).1 e).2))
    · simp [pins,extend,Fin.append_right,h,gather_or,yes]

theorem geom (n : Nat) (hn : 0<n) :
    hi n≤lo (n+3*n) ∧ Nat.log 2 n≤Nat.log 2 (n+3*n) ∧
    hi (n+3*n)≤3*n+lo n ∧ hi n<n := by
  have h1 := Nat.log_lt_self 2 (Nat.ne_of_gt hn)
  have hal (k : Nat) (hk : 0<k) : Nat.log 2 (2*k)=Nat.log 2 k+1 := by
    rw [Nat.log_of_one_lt_of_le (by decide : 1<2) (by omega : 2≤2*k)]
    rw [show 2*k/2=k by omega]
  have h2 : Nat.log 2 (n+3*n)=Nat.log 2 n+2 := by
    rw [show n+3*n=2*(2*n) by omega,hal _ (by omega),hal _ hn];omega
  simp only [hi,lo,h2]
  omega

-- Only positives of the bottom endpoint and negatives of the top endpoint are required.
def EndpointUniform : Prop := ∃ C : Nat, ∀ (n t : Nat) (w : Fin n → Nat), 1≤n →
  (∀i,0<w i) → 1≤t → ∃ f : Formula n, f.leaves.length≤n^C ∧
  (∀x,rank x=lo n → t≤score w x → f.eval x=true) ∧
  (∀x,rank x=hi n → ¬t≤score w x → f.eval x=false)

def BandUniform : Prop := ∃ C : Nat, ∀ (n t : Nat) (w : Fin n → Nat), 1≤n →
  (∀i,0<w i) → 1≤t → ∃ f : Formula n, f.leaves.length≤n^C ∧
  ∀x,lo n≤rank x → rank x≤hi n → f.eval x=decide (t≤score w x)

theorem endpoint_of_band (h : BandUniform) : EndpointUniform := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,fun n t w hn hw ht => ?_⟩
  obtain ⟨f,hs,hf⟩ := h n t w hn hw ht
  refine ⟨f,hs,?_,?_⟩
  · intro x hx hv;simpa [hv] using hf x (by omega) (by unfold hi;omega)
  · intro x hx hv;simpa [hv] using hf x (by unfold hi at hx;omega) (by omega)

theorem band_of_endpoint (h : EndpointUniform) : BandUniform := by
  obtain ⟨C,h⟩ := h
  refine ⟨3*C+2,fun n t w hn hw ht => ?_⟩
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨hL,hW,hR,hU⟩ := geom n (by omega)
  by_cases one : n=1
  · subst n;refine ⟨.leaf j,by simp [Formula.leaves],?_⟩
    intro x _ high
    have hr : rank x=0 := by omega
    have em : Finset.univ.filter (fun i => x i=true)=∅ := Finset.card_eq_zero.mp hr
    have hzero (i : Fin 1) : x i=false := by
      cases e : x i with
      | false => rfl
      | true =>
        have mem : i∈Finset.univ.filter (fun k => x k=true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
        rw [em] at mem;exact False.elim (Finset.notMem_empty i mem)
    simp [Formula.eval,hzero,score,Nat.not_le.mpr (by omega : 0<t)]
  have n2 : 2≤n := by omega
  let m := 3*n
  let A := lo (n+m)
  let D := Nat.log 2 (n+m)
  obtain ⟨f,hsize,hpos,hneg⟩ := h (n+m) ((m+1)*t) (weights m w) (by omega)
    (by intro i;refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [weights,Fin.append_left,Fin.append_right,hw]) (Nat.mul_pos (by omega) (by omega))
  let k := A-lo n
  refine ⟨plug (pins j m k) f,?_,?_⟩
  · have hn3 : n+m≤n^3 := by dsimp [m]; nlinarith [Nat.mul_le_mul_left n (show 4≤n*n by nlinarith)]
    have hn_sq : n+1≤n^2 := by nlinarith
    have hpow := Nat.pow_le_pow_left hn3 C
    calc
      _ ≤ f.leaves.length*(n+1) := plug_size _ _ (pin_size j m k) _
      _ ≤ (n^3)^C*n^2 := Nat.mul_le_mul (hsize.trans hpow) hn_sq
      _ = n^(3*C+2) := by rw [pow_add,pow_mul]
  · intro x low high
    by_cases hz : rank x=0
    · have em : Finset.univ.filter (fun i => x i=true)=∅ := Finset.card_eq_zero.mp hz
      have zero : x=(fun _ => false) := by
        funext i;cases e : x i with
        | false => rfl
        | true =>
          have mem : i∈Finset.univ.filter (fun k => x k=true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
          rw [em] at mem;exact False.elim (Finset.notMem_empty i mem)
      rw [zero,zero_eval];simp [score,Nat.not_le.mpr (by omega : 0<t)]
    · rw [plug_eval,pin_eval j m k x (by omega) (by omega)]
      exact sandwich (lo n) (Nat.log 2 n) A D m f w t hL hW hR hpos hneg x low high

theorem endpoint_iff_band : EndpointUniform ↔ BandUniform := ⟨band_of_endpoint,endpoint_of_band⟩
end MiddleBand.Endpoints

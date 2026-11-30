import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.GridSearch
def incl (x y : Nat) := (x &&& y)==x
def apart (x y m : Nat) := !(incl x (y ||| m)) && !(incl y (x ||| m))
def future (b x : Nat) (l : List Nat) :=
  l.filter fun y => decide (x<y) && apart x y b
def compatible (b x : Nat) (prev pool : List Nat) :=
  pool.filter fun y => apart b y x && prev.all (fun w => apart x w y)
def check (b : Nat) : Nat → List Nat → List Nat → List Nat → Bool
  | 0,_,_,pool => decide (pool.length<4)
  | n+1,prev,tail,pool =>
    decide (pool.length<4) || decide (tail.length<n+1) ||
    tail.all fun x => check b n (x::prev) (future b x tail) (compatible b x prev pool)
theorem obstruct (b : Nat) (A B : Finset Nat) (four : 4≤B.card)
    (baseOK : ∀ a ∈ A,∀ y ∈ B, apart b y a=true)
    (pairOK : ∀ a ∈ A, ∀ c ∈ A, a≠c → apart a c b=true ∧ ∀ y∈B, apart a c y=true)
    (xs prev tail pool : List Nat) (ord : xs.Pairwise (· < ·))
    (lefts : ∀ a ∈ xs, a∈A) (used : ∀ a∈prev,a∈A) (free : ∀ a∈xs,a∉prev)
    (candidates : ∀ a∈xs,a∈tail) (rights : ∀ y∈B,y∈pool) :
    check b xs.length prev tail pool=false := by
  induction xs generalizing prev tail pool with
  | nil =>
    have h : B ⊆ pool.toFinset := fun y hy => List.mem_toFinset.mpr (rights y hy)
    have h1 := Finset.card_le_card h
    have h2 := List.toFinset_card_le pool
    simp [check,show ¬pool.length<4 by omega]
  | cons x xs ih =>
    have h : B ⊆ pool.toFinset := fun y hy => List.mem_toFinset.mpr (rights y hy)
    have h1 := Finset.card_le_card h
    have h2 := List.toFinset_card_le pool
    have ord' := List.pairwise_cons.mp ord
    have nodup : (x::xs).Nodup := ord.imp (fun h => Nat.ne_of_lt h)
    have inclTail : (x::xs).toFinset ⊆ tail.toFinset :=
      fun y hy => List.mem_toFinset.mpr (candidates y (List.mem_toFinset.mp hy))
    have h3 := Finset.card_le_card inclTail
    rw [List.toFinset_card_of_nodup nodup] at h3
    have h4 := List.toFinset_card_le tail
    simp only [List.length_cons,check,show ¬pool.length<4 by omega,
      show ¬tail.length<xs.length+1 by simp only [List.length_cons] at h3; omega,
      decide_false,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro all
    have branch := List.all_eq_true.mp all x (candidates x (by simp))
    have hxA := lefts x (by simp)
    have hU : ∀ v∈x::prev,v∈A := by simp only [List.mem_cons]; aesop
    have hL : ∀ v∈xs,v∈A := fun v hv => lefts v (by simp [hv])
    have hF : ∀ v∈xs,v∉x::prev := by
      intro v hv
      have neq := Nat.ne_of_gt (ord'.1 v hv)
      simp only [List.mem_cons,not_or]
      exact ⟨neq,free v (by simp [hv])⟩
    have hT : ∀ v∈xs,v∈future b x tail := by
      intro v hv
      have lt := ord'.1 v hv
      exact List.mem_filter.mpr ⟨candidates v (by simp [hv]),by
        simp [lt,(pairOK x hxA v (hL v hv) (Nat.ne_of_lt lt)).1]⟩
    have hR : ∀ y∈B,y∈compatible b x prev pool := by
      intro y hy
      refine List.mem_filter.mpr ⟨rights _ hy,?_⟩
      simp only [baseOK x hxA y hy,Bool.true_and]
      apply List.all_eq_true.mpr
      intro w hw
      have ne : x≠w := by intro eq; exact free x (by simp) (eq ▸ hw)
      exact (pairOK x hxA w (used w hw) ne).2 y hy
    have no := ih (x::prev) (future b x tail) (compatible b x prev pool) ord'.2 hL hU hF hT hR
    simp_all
end PEqualNP.Outside.L_meta_10025.GridSearch

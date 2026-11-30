import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605
def pushBit {n : Nat} (b : Bool) (w : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases b w

def enumBits : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | n+1 => (enumBits n).map (pushBit false) ++ (enumBits n).map (pushBit true)

theorem enum_complete (n : Nat) (w : Fin n → Bool) : w ∈ enumBits n := by
  induction n with
  | zero =>
    have eq : w = fun _ => false := funext fun i => Fin.elim0 i
    simp [enumBits,eq]
  | succ n ih =>
    let t : Fin n → Bool := fun i => w i.succ
    have eq : pushBit (w 0) t = w := funext (Fin.cases rfl (fun i => rfl))
    simp only [enumBits, List.mem_append, List.mem_map]
    cases h : w 0
    · exact Or.inl ⟨t,ih t,by simpa [h] using eq⟩
    · exact Or.inr ⟨t,ih t,by simpa [h] using eq⟩

def asSet {n : Nat} (bits : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => bits i = true)

def candidates (n : Nat) : List (Finset (Fin n) × (Fin n → Bool)) :=
  (enumBits n).flatMap fun del => (enumBits n).map fun c => (asSet del,c)

theorem complete_pairs {n : Nat} (X : Finset (Fin n)) (c : Fin n → Bool) :
    (X,c) ∈ candidates n := by
  let del : Fin n → Bool := fun i => decide (i ∈ X)
  have ex : asSet del = X := by ext i; simp [asSet,del]
  exact List.mem_flatMap.mpr ⟨del,enum_complete _ _,List.mem_map.mpr ⟨c,enum_complete _ _,by rw [ex]⟩⟩

def allowed {n : Nat} (neg : List (Finset (Fin n) × Finset (Fin n))) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e =>
    e.1 < e.2 ∧ ∀ z ∈ neg, ¬({e.1,e.2} : Finset (Fin n)) ⊆ z.1 ∧ ¬({e.1,e.2} : Finset (Fin n)) ⊆ z.2)

def valid {n : Nat} (q : Nat) (E : Finset (Fin n × Fin n))
    (v : Finset (Fin n) × (Fin n → Bool)) : Prop :=
  v.1.card ≤ q ∧ ∀ e ∈ E, e.1 ∉ v.1 → e.2 ∉ v.1 → v.2 e.1 ≠ v.2 e.2

instance {n : Nat} (q : Nat) (E : Finset (Fin n × Fin n)) (v : Finset (Fin n) × (Fin n → Bool)) :
    Decidable (valid q E v) := by unfold valid; infer_instance

def select {n : Nat} (q : Nat) (E : Finset (Fin n × Fin n)) :=
  (candidates n).find? (fun v => decide (valid q E v))

theorem select_none {n : Nat} (q : Nat) (E : Finset (Fin n × Fin n)) :
    select q E = none ↔ ¬∃ X c, valid q E (X,c) := by
  constructor
  · rintro hn ⟨X,c,h⟩
    have z := List.find?_eq_none.mp hn (X,c) (complete_pairs X c)
    simpa [h] using z
  · intro hn
    apply List.find?_eq_none.mpr
    rintro ⟨X,c⟩ _
    simp [show ¬valid q E (X,c) from fun h => hn ⟨X,c,h⟩]

theorem select_sound {n : Nat} {q : Nat} {E : Finset (Fin n × Fin n)} {v} (h : select q E = some v) :
    valid q E v := of_decide_eq_true (List.find?_some (p := fun w => decide (valid q E w)) h)

end PEqualNP.Outside.L_meta_33605

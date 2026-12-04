import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_3410.Writer
abbrev Word := List Bool
def un (n:ℕ):List Bool:=List.replicate n true
def pairB (a b:List Bool):List Bool:=un a.length++false :: (a++b)
def unpairB (s:List Bool):List Bool × List Bool :=
  (((s.dropWhile id).tail).take (s.takeWhile id).length,
   ((s.dropWhile id).tail).drop (s.takeWhile id).length)
theorem unpairB_pairB (a b:List Bool):unpairB (pairB a b)=(a,b):=by
  have h1:(pairB a b).takeWhile id=un a.length:=by
    simp [pairB,un]
  have h2:(pairB a b).dropWhile id=false :: (a++b):=by
    simp [pairB,un]
  simp [unpairB,h1,h2,un]
def sel (f a b:List Bool):List Bool:=if f=[] then a else b

namespace Prefix

def ask (O : Word → Word) (x h p : Word) : Word := O (pairB (pairB x h) p)
def inc (O : Word → Word) (x h : Word) : Word :=
  sel (ask O x (true::h) []) h (true::h)
def putBit (O : Word → Word) (e p : Word) : Word :=
  sel (O (pairB e (p++[false])))
    (sel (O (pairB e (p++[true]))) p (p++[true])) (p++[false])
def pushState (f : Word → Word → Word) (s : Word) := pairB (unpairB s).1 (f (unpairB s).1 (unpairB s).2)
def runPrefix (f : Word → Word → Word) (env : Word) (k : ℕ) :=
  (unpairB ((pushState f)^[k] (pairB env []))).2
def score (O : Word → Word) (x : Word) := runPrefix (inc O) x x.length
def mask (O : Word → Word) (x : Word) := runPrefix (putBit O) (pairB x (score O x)) x.length
def result (O : Word → Word) (x : Word) :=
  sel (ask O x [] []) [false] ([true] ++ mask O x ++ score O x ++ [false])

theorem repeat_eq (f : Word → Word → Word) (env : Word) (k : ℕ) :
    runPrefix f env k = (f env)^[k] [] := by
  have I (n : ℕ) : (pushState f)^[n] (pairB env []) = pairB env ((f env)^[n] []) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,pushState,unpairB_pairB]
  simp only [runPrefix,I,unpairB_pairB]

def works {E : Type} (legal : E → Prop) (value : E → ℕ) (bits : E → Word) (k : ℕ) (p : Word) :=
  ∃ e, legal e ∧ k ≤ value e ∧ ∃ q, bits e = p++q

theorem score_eq {E : Type} {legal : E → Prop} {value : E → ℕ} {bits : E → Word}
    {O : Word → Word} {x : Word} {e : E} (live : legal e)
    (best : ∀ z, legal z → value z ≤ value e) (bound : value e ≤ x.length)
    (oracle : ∀ k p, ask O x (un k) p ≠ [] ↔ works legal value bits k p) :
    score O x = un (value e) := by
  have act (k : ℕ) : inc O x (un k) = if k < value e then un (k+1) else un k := by
    change sel (ask O x (un (k+1)) []) (un k) (un (k+1)) = _
    by_cases hr : k < value e
    · have yes := (oracle (k+1) []).mpr ⟨e,live,hr,bits e,rfl⟩
      simp only [sel,if_neg yes,if_pos hr]
    · have no : ask O x (un (k+1)) [] = [] := by
        by_contra hn
        obtain ⟨z,hz,sz,_⟩ := (oracle _ _).mp hn
        have := best z hz
        omega
      simp only [sel,if_pos no,if_neg hr]
  have loop (j : ℕ) : (inc O x)^[j] [] = un (min j (value e)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,act]
      split <;> congr 1 <;> omega
  simp only [score,repeat_eq,loop,Nat.min_eq_right bound]

theorem singleExtension {E : Type} {legal : E → Prop} {value : E → ℕ} {bits : E → Word}
    {k m : ℕ} (width : ∀ z, legal z → (bits z).length = m) {p : Word}
    (good : works legal value bits k p) (short : p.length<m) :
    works legal value bits k (p++[false]) ∨ works legal value bits k (p++[true]) := by
  obtain ⟨z,hz,sz,q,eq⟩ := good
  have len := width z hz
  rw [eq,List.length_append] at len
  cases q with
  | nil => simp only [List.length_nil,Nat.add_zero] at len; omega
  | cons b q =>
    cases b
    · exact Or.inl ⟨z,hz,sz,q,by simpa only [List.append_assoc,List.singleton_append] using eq⟩
    · exact Or.inr ⟨z,hz,sz,q,by simpa only [List.append_assoc,List.singleton_append] using eq⟩

theorem recoverBits {E : Type} {legal : E → Prop} {value : E → ℕ} {bits : E → Word}
    {O : Word → Word} {x : Word} {k m : ℕ} (width : ∀ z, legal z → (bits z).length=m)
    (limit : m ≤ x.length) (start : works legal value bits k [])
    (oracle : ∀ p, ask O x (un k) p ≠ [] ↔ works legal value bits k p) :
    ∃ z, legal z ∧ k ≤ value z ∧ runPrefix (putBit O) (pairB x (un k)) x.length = bits z := by
  classical
  let G := works legal value bits k
  let env := pairB x (un k)
  have oldlen {p : Word} (ok : G p) : p.length ≤ m := by
    obtain ⟨z,hz,_,q,eq⟩ := ok
    have := width z hz
    rw [eq,List.length_append] at this
    omega
  have step {p : Word} (ok : G p) : G (putBit O env p) ∧ (putBit O env p).length = min (p.length+1) m := by
    change G (sel (ask O x (un k) (p++[false])) (sel (ask O x (un k) (p++[true])) p (p++[true])) (p++[false])) ∧ _
    by_cases a : ask O x (un k) (p++[false]) = []
    · by_cases b : ask O x (un k) (p++[true]) = []
      · have ns : ¬p.length<m := by
          intro sm
          rcases singleExtension width ok sm with f | t
          · exact (oracle _).mpr f a
          · exact (oracle _).mpr t b
        have atmost := oldlen ok
        have eq : putBit O env p = p := by
          change sel (ask O x (un k) (p++[false])) (sel (ask O x (un k) (p++[true])) p _) _ = _
          simp only [sel,if_pos a,if_pos b]
        change G (putBit O env p) ∧ _
        rw [eq]
        exact ⟨ok,by omega⟩
      · have hp := (oracle _).mp b
        have le := oldlen hp
        simp only [List.length_append,List.length_cons,List.length_nil] at le
        have eq : putBit O env p = p++[true] := by
          change sel (ask O x (un k) (p++[false])) (sel (ask O x (un k) (p++[true])) p (p++[true])) _ = _
          simp only [sel,if_pos a,if_neg b]
        change G (putBit O env p) ∧ _
        rw [eq]
        exact ⟨hp,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
    · have hp := (oracle _).mp a
      have le := oldlen hp
      simp only [List.length_append,List.length_cons,List.length_nil] at le
      have eq : putBit O env p = p++[false] := by
        change sel (ask O x (un k) (p++[false])) _ (p++[false]) = _
        simp only [sel,if_neg a]
      change G (putBit O env p) ∧ _
      rw [eq]
      exact ⟨hp,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
  have loop (j : ℕ) : G ((putBit O env)^[j] []) ∧ ((putBit O env)^[j] []).length = min j m := by
    induction j with
    | zero => exact ⟨start,by simp⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨good,ln⟩ := step ih.1
      refine ⟨good,?_⟩
      rw [ln,ih.2]
      omega
  obtain ⟨g,ln⟩ := loop x.length
  obtain ⟨z,hz,sz,q,eq⟩ := g
  have le := width z hz
  rw [eq,List.length_append,ln,Nat.min_eq_right limit] at le
  have nq : q=[] := List.length_eq_zero_iff.mp (by omega)
  subst q
  exact ⟨z,hz,sz,by simpa only [repeat_eq,List.append_nil,env] using eq.symm⟩
theorem wordSpec {E : Type} [Fintype E] {legal : E → Prop} {value : E → ℕ} {bits : E → Word}
    {O : Word → Word} {x : Word} {m : ℕ} (width : ∀ z, legal z → (bits z).length=m)
    (limit : m ≤ x.length) (pay : ∀ z, legal z → value z ≤ x.length)
    (oracle : ∀ k p, ask O x (un k) p ≠ [] ↔ works legal value bits k p) :
    ((¬∃ z, legal z) → result O x = [false]) ∧
    ((∃ z, legal z) → ∃ z, legal z ∧ (∀ s, legal s → value s ≤ value z) ∧
      result O x = [true] ++ bits z ++ (un (value z) ++ [false])) := by
  classical
  constructor
  · intro no
    have eq : ask O x [] [] = [] := by
      by_contra hn
      obtain ⟨z,hz,_⟩ := (oracle 0 []).mp hn
      exact no ⟨z,hz⟩
    simp [result,sel,eq]
  · rintro ⟨e,he⟩
    let s : Finset E := Finset.univ.filter legal
    have hs : s.Nonempty := ⟨e,by simp [s,he]⟩
    obtain ⟨a,hsA,maximal⟩ := s.exists_max_image value hs
    have ha : legal a := (Finset.mem_filter.mp hsA).2
    have best (z) (hz : legal z) : value z ≤ value a := maximal z (by simp [s,hz])
    have cost := score_eq (bits:=bits) ha best (pay a ha) oracle
    have base : works legal value bits (value a) [] := ⟨a,ha,le_rfl,bits a,rfl⟩
    obtain ⟨z,hz,val,maskOf⟩ := recoverBits width limit base (oracle (value a))
    have same := Nat.le_antisymm val (best z hz)
    have live : ask O x [] [] ≠ [] := (oracle 0 []).mpr ⟨e,he,Nat.zero_le _,bits e,rfl⟩
    refine ⟨z,hz,fun b hb => (best b hb).trans val,?_⟩
    simp only [result,sel,if_neg live,mask,cost,maskOf,same,List.append_assoc]

def hdr (n : ℕ) := List.replicate n true ++ [false]
def edges (n : ℕ) := (List.finRange n).flatMap (fun i =>
  ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
def inp {E : Type} (n t : ℕ) (es : List E) (allow : E → Bool) (w : E → ℕ) :=
  hdr n ++ hdr t ++ es.flatMap (fun e => [allow e] ++ hdr (w e))
def matchOK (n t : ℕ) (allow : Fin n × Fin n → Bool) (S : Finset (Fin n × Fin n)) :=
  S ⊆ (edges n).toFinset ∧ (∀ e ∈ S, allow e=true) ∧
    (∀ e ∈ S, ∀ z ∈ S, e≠z → Disjoint ({e.1,e.2} : Finset (Fin n)) {z.1,z.2}) ∧ S.card=t
def bitsS {E : Type} [DecidableEq E] (es : List E) (S : Finset E) := es.map (fun e => decide (e∈S))
def oracleExact (O : Word → Word) := ∀ n t (allow : Fin n × Fin n → Bool) (w : Fin n × Fin n → ℕ) k p,
  ask O (inp n t (edges n) allow w) (un k) p ≠ [] ↔
    works (matchOK n t allow) (fun S => S.sum w) (bitsS (edges n)) k p

theorem inputBudget {E : Type} [DecidableEq E] (n t : ℕ) (L : List E) (a : E → Bool) (w : E → ℕ) :
    L.length ≤ (inp n t L a w).length ∧ L.toFinset.sum w ≤ (inp n t L a w).length := by
  classical
  let recs (ll : List E) := ll.flatMap (fun e => [a e] ++ hdr (w e))
  have bb (ll : List E) : ll.length ≤ (recs ll).length ∧ ll.toFinset.sum w ≤ (recs ll).length := by
    induction ll with
    | nil => simp [recs]
    | cons e l ih =>
      have le : (insert e l.toFinset).sum w ≤ w e+l.toFinset.sum w := by
        by_cases h : e∈l.toFinset
        · simp [Finset.insert_eq_of_mem h]
        · simp [Finset.sum_insert h]
      have len : (recs (e::l)).length = w e + (recs l).length + 2 := by
        simp [recs,hdr]; omega
      rw [len,List.length_cons,List.toFinset_cons]
      omega
  have b := bb L
  change _ ≤ (hdr n ++ hdr t ++ recs L).length ∧ _ ≤ (hdr n ++ hdr t ++ recs L).length
  simp only [List.length_append]
  omega

theorem postedData {O : Word → Word} (orac : oracleExact O) (n t : ℕ)
    (allow : Fin n × Fin n → Bool) (w : Fin n × Fin n → ℕ) :
    let x := inp n t (edges n) allow w
    ((¬∃ S, matchOK n t allow S) → result O x = [false]) ∧
      ((∃ S, matchOK n t allow S) → ∃ S, matchOK n t allow S ∧
        (∀ S', matchOK n t allow S' → S'.sum w ≤ S.sum w) ∧
        result O x = [true] ++ bitsS (edges n) S ++ hdr (S.sum w)) := by
  have b := inputBudget n t (edges n) allow w
  apply wordSpec (m:=(edges n).length) (bits:=bitsS (edges n))
  · intro z _; simp [bitsS]
  · exact b.1
  · intro z hz
    exact (Finset.sum_le_sum_of_subset_of_nonneg hz.1 (fun _ _ _ => Nat.zero_le _)).trans b.2
  · exact orac n t allow w

end Prefix
end PEqualNP.Outside.L_lib_3410.Writer

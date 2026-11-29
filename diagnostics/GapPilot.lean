import PEqualNP.Defs
namespace PEqualNP.Outside.Lpcx119Pivot
def raw : List (Nat × Bool) := [(7,false),(56,false),(448,false),(3584,false),(9,true),(65,true),(72,true),(513,true),(520,true),(576,true),(18,true),(130,true),(144,true),(1026,true),(1040,true),(1152,true),(36,true),(260,true),(288,true),(2052,true),(2080,true),(2304,true)]
def ref : List Nat := [672,644,532,84,1289,1121,1100,673,652,596,786,674,660,1122,1108,1164,676,788,802,2132,2146,2314]
def faults (x : Nat) := (List.range 22).filter (fun k =>
  let (m,edge) := raw.getD k (0,false)
  if edge then (x &&& m)==m else (x &&& m)==0)
def clear (m x : Nat) : Bool := (faults x).all (fun k => !m.testBit k)
def phase (φ : Nat → Bool) (m : Nat) : Prop := ∀ x, clear m x = true →
  ∃ k ∈ faults x, φ (x ^^^ ref.getD k 0) = false
def pick : List (Nat × Bool) → Nat → Nat × Bool
  | [],_ => (0,false)
  | v::s,n =>
    let q := pick s (n/2)
    if n%2=1 then (v.1 ^^^ q.1, v.2 ^^ q.2) else q

theorem pick_sound (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (st : List (Nat × Bool)) (n : Nat)
    (ok : ∀ v∈st, φ v.1 = v.2) : φ (pick st n).1 = (pick st n).2 := by
  induction st generalizing n with
  | nil => exact zero
  | cons v st ih =>
    have h := ih (n/2) (fun u hu => ok u (by simp [hu]))
    have hv := ok v (by simp)
    by_cases b : n%2=1 <;> simp [pick,b,lin,h,hv]

def localCheck (st : List (Nat × Bool)) (w d : Nat) (b : Bool) (c : Nat) :=
  let q := pick st (c/2)
  if c%2=1 then q == (w,true) else q == (w ^^^ d,b)

theorem local_sound (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (st : List (Nat × Bool)) (ok : ∀ v∈st, φ v.1 = v.2)
    {w d c : Nat} {b : Bool} (hw : φ w=false) (hc : localCheck st w d b c = true) : φ d=b := by
  have eq := pick_sound φ lin zero st (c/2) ok
  unfold localCheck at hc
  dsimp only at hc
  split at hc
  · have p := beq_iff_eq.mp hc
    rw [p] at eq
    simp [hw] at eq
  · have p := beq_iff_eq.mp hc
    rw [p] at eq
    simpa [lin,hw] using eq

inductive T where
  | close (cs : List Nat)
  | step (x d : Nat) (b : Bool) (cs : List Nat) (next : T)
  | fork (d : Nat) (off onBranch : T)

def run (m : Nat) : T → List (Nat × Bool) → Bool
  | .close cs, st =>
    cs.any (fun c => pick st c == (0,true)) ||
    (List.range 12).all (fun i => cs.any (fun c => pick st c == (2^i,false)))
  | .step x d b cs next,st =>
    clear m x && (faults x).all (fun k => cs.any (localCheck st (x ^^^ ref.getD k 0) d b)) &&
      run m next ((d,b)::st)
  | .fork d a b, st => run m a ((d,false)::st) && run m b ((d,true)::st)

theorem sound (m : Nat) (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (nonzero : ∃ i<12, φ (2^i)=true) (valid : phase φ m)
    (tr : T) (st : List (Nat × Bool)) (ok : ∀ v∈st, φ v.1=v.2)
    (h : run m tr st=true) : False := by
  induction tr generalizing st with
  | close cs =>
    simp only [run,Bool.or_eq_true] at h
    rcases h with hc | hu
    · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hc
      have p := beq_iff_eq.mp hc
      have eq := pick_sound φ lin zero st c ok
      rw [p] at eq
      simp [zero] at eq
    · obtain ⟨i,hi,ht⟩ := nonzero
      obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hu i (List.mem_range.mpr hi))
      have eq := pick_sound φ lin zero st c ok
      rw [beq_iff_eq.mp hc] at eq
      simp [ht] at eq
  | step x d b cs next ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨k,hk,w⟩ := valid x h.1.1
    obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.2 k hk)
    have hd := local_sound φ lin zero st ok w hc
    apply ih ((d,b)::st) _ h.2
    intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · exact hd
    · exact ok _ old
  | fork d a b ia ib =>
    simp only [run,Bool.and_eq_true] at h
    cases eq : φ d with
    | false =>
      apply ia ((d,false)::st) _ h.1
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact eq
      · exact ok _ old
    | true =>
      apply ib ((d,true)::st) _ h.2
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact eq
      · exact ok _ old

def tree0 : T := (.step 1185 45 false [0] (.step 1297 325 false [0] (.step 1313 1539 false [0] (.step 2193 2565 false [0] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 1169 6 false [2,4,16] (.step 1329 11 false [36,194] (.step 1441 67 false [80,388] (.step 3233 515 false [160,584] (.step 1172 3 false [32,64,256] (.step 1173 1 false [66,130,514] (.close [1,3,35,516,6,292,136,1064,10,80,2096,18])))))))))))))
theorem actual0 : run 733183 tree0 [] = true := by decide +kernel
end PEqualNP.Outside.Lpcx119Pivot

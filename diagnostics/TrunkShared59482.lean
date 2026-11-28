import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59482
private def packedNum36 : Nat := ([0x550012002a80,0x90014940040054a550,0x150015200240055001,0x20029280080092a5001,0x2002928008000000000,0x0,0x0,0x0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def packedNum37 : Nat := ([0x3fffff,0xdfbfffffdfffffefbff,0xfffdf7fffffbfffffdf,0x7fffffbefffffefbedf,0x7bdffffaaffedffd57f,0xf6ffeb6bffbffab5aaf,0xfeaffeadffdbffaaffe,0xdffd6d7ff7ff6d5affe,0xdffd6d7ff7ff0000000,0x0,0x0,0x0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def packedNum39 : Nat := ([0x400000,0x2040000020000010400,0x2080000040000020,0x8000004100000104120,0x8420000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 859
def AA : Nat := packedNum37
def HX : Nat := packedNum36
def HY : Nat := packedNum39
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  st (wst d l v) (fun shared => (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l shared v))
  (mid f m g e (Nat.pred n) z v))
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
end BinarySearch
private def testWord0 : Nat := ([0x1f9f778ec000,0x1ef79f800,0x0,0x77bdf879e60000000,0x46226c84232100005,0xb191191008004420000,0x5288c111044820000b6,0x2422420025486090800,0x0,0x0,0x0,0x3f3c82,0x1dbd90821ec181093dc,0xa32100000003d880c12,0xee6260f3cd0,0x421d9042afd6dfac57d,0xb0000b6bebbeb830000,0xadf5c00008000,0x16c000000005af6e,0xff00f,0xf00ff00ff00ff00ff00,0xff00ff00f000f000f00,0xf000f000f000f000f0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord1 : Nat := ([0x800,0x0,0x4000800100,0x4000000000000000000,0x0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord2 : Nat := ([0x210842108421] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord3 : Nat := ([0x800,0x0,0x4000800100,0x4000000000000000000,0x210842108421] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord4 : Nat := ([0x1f9f778ec000,0x0,0x0,0x0,0x46004c00230000001,0x2180180000004000000,0x80010000400000000,0x2002000000400080000,0x0,0x0,0x0,0x3f3c80,0x1dbd90801ec180093dc,0x800100000003d880010,0xee6000c3090,0x421d9002afd6dfac57d,0xb0000b6bebbeb830000,0xadf5c00000000,0x0,0xff00f,0xf00ff00ff00ff00ff00,0xff00ff00f000f000f00,0xf00000000000000000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord5 : Nat := ([0x4000800,0x0,0x4210800100,0x4000000000000000000,0x0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord6 : Nat := ([0x1eef,0x778f7cfbc6c00000000,0x0,0x0,0x111c0030000c000000,0x60060112c13800000,0x47008e000300000000,0x1801800000300060000,0x0,0x0,0x0,0x3002c0,0x10305ec01839e00da06,0xc0000000000206c0008,0x81700041088,0x20105802afd60000000,0x2358af,0xb60000adf5dbeb80000,0x0,0xff00f,0xf00ff00ff0000000000,0xff00ff00ff0,0xff0000000000000000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord7 : Nat := ([0x4000000,0x1084210000000000000,0x100000004210000000,0x10842108421000000,0x210800100000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord8 : Nat := ([0x1eef,0x77800000001ef79f8d8,0x0,0x0,0x1012022c000a000000,0x5005011a802400000,0x480090042c0000024,0x1601600000280050000,0x0,0x0,0x0,0xc002c,0x8285c2c04201600184,0x33c1b00000010036004,0x400b8020804,0x110805820000dfac000,0x235800,0xafb6,0x16d7d77d70000000,0xff00f,0xf0000000000ff00ff00,0xff00ff00000,0xff00ff00000000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord9 : Nat := ([0x200000,0x1000000842100000000,0x8000000000842000,0x10840000000084210,0x8400000000000000000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord10 : Nat := ([0xf7cfbc0000000000,0x0,0x77bdf801e0f01c000,0x10820104004100004,0x1421021800411020000,0x46208c4100102000082,0x8820830021104220c00,0x0,0x0,0x0,0x1405,0x80840510714280008,0x150100000000802301,0xa42d003c1e,0x38080a020000000000,0x868003eb801820,0x8c00180000000,0x10d0007d70042000,0xdedc0000000000aa00a,0xa00aa00aa00aa00aa00,0xaa00aa00aa00aa00aa0,0xaa00aa00aa00aa00aa] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord11 : Nat := ([0x2,0x10000100020084,0x80010002008,0x200040008021000200,0x8401084000802000020] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord12 : Nat := ([0x1ef7b78f800000,0x0,0x80010080c00000,0x4004000040180000,0x2000401018000000,0x80080008030406000,0x0,0x0,0x0,0x30223,0x404422302181184042,0x303080000000c630f1f,0x21087010442,0x8444600000000057d,0xb0000000000002000af,0xb60000000000000afb6,0x5af6e,0xdedc0000000000ff000,0xff000000ff000000,0xff000000ff000000ff0,0xff000000ff0000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord13 : Nat := ([0x10000,0x80000800008420000,0x400000000000108,0x2108000084200,0x21080200042008000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord14 : Nat := ([0x1ef7b780000000,0x77bdf87800f380000,0xa0014080900004,0x8405805000040120000,0x5002840581012000090,0x80b00a002c024604800,0x0,0x0,0x0,0x2848,0x101084800806400810,0x4280200000009464a00,0xc5340f001e,0x7001090000000000100,0xb0beb800004080,0xa0001beb82000,0x1617d70000058000,0xc0000000000000cc00c,0xc00cc00cc00cc00cc00,0xcc00cc00cc00cc00cc0,0xcc00cc00cc00cc00cc] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord15 : Nat := ([0x40,0x200002000401004,0x1000200040000,0x4200800100401004010,0x420084010040000400] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord16 : Nat := ([0x3f3eef,0x1dbddeef1ef9f78dbde,0xf3f1b0000003def6f1f,0xef7bf0f3cde,0x739ddde2afd6dfac57d,0xb0000b6bebbeba358af,0xb60000adf5dbeb8afb6,0x16d7d77d7005af6e,0xdedc000000000000000,0x0,0x0,0x0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord17 : Nat := ([0x1f9f778edeef,0x778f7cfbc6def79f8d8,0x1ef7b78f800000,0x77bdf879e6f39ceee,0xf157eb6fd62bed80005,0xb5f5df5d1ac57db0000,0x56faedf5c57db0000b6,0xbebbeb802d7b76f6e00,0x0,0x0,0x0,0x3f3eef,0x1dbddeef1ef9f78dbde,0xf3f1b0000003def6f1f,0xef7bf0f3cde,0x739ddde2afd6dfac57d,0xb0000b6bebbeba358af,0xb60000adf5dbeb8afb6,0x16d7d77d7005af6e,0xdedc0000000000ff00f,0xf00ff00ff00ff00ff00,0xff00ff00ff00ff00ff0,0xff00ff00ff00ff00ff] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord18 : Nat := ([0x42108421,0x842108421084210842,0x1084210842108421084,0x2108421084210842108,0x4210842108421084210] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord19 : Nat := ([0x46748c67,0x3a4632a4e739ce72a4e,0x3194a319463294e72a4,0x6739d274a4673a5694a,0x5294ad2318ca5194a52] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord20 : Nat := ([0x1f9f778edeef,0x778f7cfbc6def79f8d8,0x0,0x0,0x157e06fc023e000001,0x21f01f011ac17c00000,0x4f809f0047c0000024,0x3e03e000007800f0000,0x0,0x0,0x0,0x3f3eec,0x1dbddeec1ef9f60dbde,0xf3c1b0000003def601c,0xef7b80e389c,0x731ddd82afd6dfac57d,0xb0000b6bebbeba358af,0xb60000adf5dbeb8afb6,0x16d7d77d70000000,0xff00f,0xf00ff00ff00ff00ff00,0xff00ff00ff00ff00ff0,0xff00ff00ff00000000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord21 : Nat := ([0x1f9f778edeef,0x778f7cfbc6c00000000,0x0,0x0,0x157c04f0023c000001,0x21e01e0112c17800000,0x4f009e000700000000,0x38038000007000e0000,0x0,0x0,0x0,0x3f3ec0,0x1dbddec01ef9e00dbde,0xc00100000003dec0018,0xef7000c3098,0x621dd802afd6dfac57d,0xb0000b6bebbeba358af,0xb60000adf5dbeb80000,0x0,0xff00f,0xf00ff00ff00ff00ff00,0xff00ff00ff00ff00ff0,0xff0000000000000000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord22 : Nat := ([0x4000000,0x0,0x4210000000,0x0,0x0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord23 : Nat := ([0x46549c67,0x2a46329ca529ce72a4e,0x318ca31946329ca54a4,0xe7294e74a46739d2739,0xce94ad25294e729ce73] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord24 : Nat := ([0x1f9f778edeef,0x778f7cfbc6c00000000,0x0,0x77bdf801e0f01c000,0x157c24f0423c100005,0x35e11e1912c17820000,0x46f08de100702000082,0xb8238300217042e0c00,0x0,0x0,0x0,0x3f3ec5,0x1dbddec51ef9e28dbde,0xc15110000003dec2319,0xef72d0c3c9e,0x639dd8a2afd6dfac57d,0xb0000b6bebbeba358af,0xb60000adf5dbeb80000,0x10d0007d70042000,0xdedc0000000000ff00f,0xf00ff00ff00ff00ff00,0xff00ff00ff00ff00ff0,0xff00aa00aa00aa00aa] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord25 : Nat := ([0x10000000,0x0,0x0] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord26 : Nat := ([0x46749c65,0x3a4631a4e729ce529ca,0x3194a318c631a4e549c,0xe539ce749c652a56749,0xce93a4e528ce529ce53] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord27 : Nat := ([0x1f9f778edeef,0x778f7cfbc6c00000000,0x1ef7b78f800000,0x0,0x157c84f102bcc00001,0x21e41e4112c57980000,0x4f209e401718000000,0x38838800087304e6000,0x0,0x0,0x0,0x3f3ee3,0x1dbddee31ef9f18dbde,0xf03180000003def0f1f,0xef7870d34da,0x629ddc62afd6dfac57d,0xb0000b6bebbeba358af,0xb60000adf5dbeb8afb6,0x5af6e,0xdedc0000000000ff00f,0xf00ff00ff00ff00ff00,0xff00ff00ff00ff00ff0,0xff00ff000000ff0000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord28 : Nat := ([0x46739c67,0x39c6329ce7394a52a4e,0x319463194632a4e739c,0xe739d2539c6739d274a,0x5273a523294a5294e73] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord29 : Nat := ([0x300080,0x1030108018018009204,0x8000000000020080000,0x80600041080,0x101002afd60000000,0x30000,0xadf5c00000000,0x0,0xff00f,0xf00ff00ff0000000000,0xf000f000f00,0xf00000000000000000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord30 : Nat := ([0x4000800,0x1084210000000000000,0x100000004210800100,0x4010842108421000000,0x210800100000] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def testWord31 : Nat := ([0x46748c67,0x29c211a4e739ce72a4e,0x3094a319463294e72a4,0x67294e539c252a5694a,0x5294ad2318ca5194a52] : List Nat).foldl (fun a b => (a <<< 76) ||| b) 0
private def sample0 : List W := [⟨testWord0, testWord1, testWord2, testWord3, 0⟩, ⟨testWord4, testWord5, 0, testWord5, 0⟩, ⟨testWord6, testWord7, 0, testWord7, 3⟩, ⟨testWord8, testWord9, 0, testWord9, 3⟩, ⟨testWord10, testWord11, 0, testWord11, 3⟩, ⟨testWord12, testWord13, 0, testWord13, 3⟩, ⟨testWord14, testWord15, 0, testWord15, 3⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rejects0 : BinarySearch.look testWord16 testWord17 testWord18 13 10 1 testWord19 sample0 = false := by decide +kernel
private def sample1 : List W := [⟨testWord20, 0, 0, 0, 0⟩, ⟨testWord21, testWord22, 0, testWord22, 0⟩, ⟨testWord0, testWord1, testWord2, testWord3, 0⟩, ⟨testWord6, testWord7, 0, testWord7, 3⟩, ⟨testWord8, testWord9, 0, testWord9, 3⟩, ⟨testWord10, testWord11, 0, testWord11, 3⟩, ⟨testWord12, testWord13, 0, testWord13, 3⟩, ⟨testWord14, testWord15, 0, testWord15, 3⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rejects1 : BinarySearch.look testWord16 testWord17 testWord18 13 10 1 testWord23 sample1 = false := by decide +kernel
private def sample2 : List W := [⟨testWord24, testWord25, 0, testWord25, 0⟩, ⟨testWord21, testWord22, 0, testWord22, 0⟩, ⟨testWord0, testWord1, testWord2, testWord3, 0⟩, ⟨testWord6, testWord7, 0, testWord7, 3⟩, ⟨testWord8, testWord9, 0, testWord9, 3⟩, ⟨testWord10, testWord11, 0, testWord11, 3⟩, ⟨testWord12, testWord13, 0, testWord13, 3⟩, ⟨testWord14, testWord15, 0, testWord15, 3⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rejects2 : BinarySearch.look testWord16 testWord17 testWord18 13 10 1 testWord26 sample2 = false := by decide +kernel
private def sample3 : List W := [⟨testWord27, 0, 0, 0, 0⟩, ⟨testWord21, testWord22, 0, testWord22, 0⟩, ⟨testWord0, testWord1, testWord2, testWord3, 0⟩, ⟨testWord6, testWord7, 0, testWord7, 3⟩, ⟨testWord8, testWord9, 0, testWord9, 3⟩, ⟨testWord10, testWord11, 0, testWord11, 3⟩, ⟨testWord12, testWord13, 0, testWord13, 3⟩, ⟨testWord14, testWord15, 0, testWord15, 3⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rejects3 : BinarySearch.look testWord16 testWord17 testWord18 13 10 1 testWord28 sample3 = false := by decide +kernel
private def sample4 : List W := [⟨testWord21, testWord22, 0, testWord22, 0⟩, ⟨testWord0, testWord1, testWord2, testWord3, 0⟩, ⟨testWord8, testWord9, 0, testWord9, 3⟩, ⟨testWord10, testWord11, 0, testWord11, 3⟩, ⟨testWord12, testWord13, 0, testWord13, 3⟩, ⟨testWord14, testWord15, 0, testWord15, 3⟩, ⟨testWord29, testWord30, 0, testWord30, 0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem rejects4 : BinarySearch.look testWord16 testWord17 testWord18 13 10 1 testWord31 sample4 = false := by decide +kernel
end PEqualNP.Outside.L_meta_59482

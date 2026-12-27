import Std

namespace GirthFourteen

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def bit (w k : Nat) := (w / (2^k)) % 2 == 1

def pack7 (a b c d e f g : Bool) :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat

theorem digits : ∀ a b c d e f g : Bool,
    let w := pack7 a b c d e f g
    w < 128 ∧ bit w 0 = a ∧ bit w 1 = b ∧ bit w 2 = c ∧ bit w 3 = d ∧
      bit w 4 = e ∧ bit w 5 = f ∧ bit w 6 = g := by
  simp only
  decide +kernel

def changes (a b c d : Bool) :=
  (a && b) || (c && d) || ((a || b) && (c || d))

def vertical (w i : Nat) := if i = 0 then false else bit w (3+i)

def testPair (a b i j : Nat) :=
  changes (bit a i != bit b i) (bit a j != bit b j)
    (vertical a i != vertical a j) (vertical b i != vertical b j)

def fits (a b : Nat) :=
  testPair a b 0 1 && testPair a b 0 2 && testPair a b 0 3 &&
  testPair a b 1 2 && testPair a b 1 3 && testPair a b 2 3

def profiles : Nat → List Nat
  | 48 => [48,63,83,92,101,106]
  | 80 => [51,60,80,95,102,105]
  | 96 => [53,58,86,89,96,111]
  | _ => []

def triangleIn (xs : List Nat) := xs.any fun x =>
  xs.any fun y => fits x y && xs.any fun z => fits x z && fits y z

def neighborhood (a : Nat) := (List.range 128).filter (fits a)

def profileTest (a : Nat) := (neighborhood a).all fun d =>
  (profiles a).contains a && (profiles a).contains d ||
    !triangleIn ((neighborhood a).filter (fits d))

theorem tested : ([0,16,32,48,64,80,96,112].all profileTest) = true := by
  decide +kernel

theorem profile {a b c d e : Nat} (ha : a ∈ [0,16,32,48,64,80,96,112])
    (hb : b < 128) (hc : c < 128) (hd : d < 128) (he : e < 128)
    (ab : fits a b = true) (ac : fits a c = true) (ad : fits a d = true)
    (ae : fits a e = true) (bc : fits b c = true) (bd : fits b d = true)
    (be : fits b e = true) (cd : fits c d = true) (ce : fits c e = true)
    (de : fits d e = true) : a ∈ profiles a ∧ b ∈ profiles a := by
  have t := List.all_eq_true.mp tested a ha
  have mem (x) (bound : x < 128) (ax : fits a x = true) : x ∈ neighborhood a :=
    List.mem_filter.mpr ⟨List.mem_range.mpr bound,ax⟩
  have tri : triangleIn ((neighborhood a).filter (fits b)) = true := by
    refine List.any_eq_true.mpr ⟨c,List.mem_filter.mpr ⟨mem _ hc ac,bc⟩,?_⟩
    refine List.any_eq_true.mpr ⟨d,List.mem_filter.mpr ⟨mem _ hd ad,bd⟩,?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨cd,List.any_eq_true.mpr
      ⟨e,List.mem_filter.mpr ⟨mem _ he ae,be⟩,by simp [ce,de]⟩⟩
  have out := List.all_eq_true.mp t _ (mem _ hb ab)
  simpa only [tri,Bool.not_true,Bool.or_false,Bool.and_eq_true,List.contains_iff] using out

end GirthFourteen

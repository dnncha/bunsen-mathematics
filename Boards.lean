import TokenData

namespace GirthFourteen

abbrev Entry := Option (Bool × Bool)

def turn (a b : Bool) (e : Entry) : Entry := e.map fun t => (t.1 != a,t.2 != b)

structure Board where
  cols : List Nat
  first : List Nat
  second : List Nat

def Board.height (b : Board) := if b.first = [] then 4 else if b.second = [] then 5 else 6

def Board.rows (b : Board) := List.range b.height

def Board.size (b : Board) := b.height + b.cols.length

def lookup (l : List Nat) (w : Nat) : Entry :=
  (l.find? fun t => t/4 == w).map fun t => (horizontal t,upright t)

def Board.cell (b : Board) (i w : Nat) : Entry :=
  if i < 4 then some (bit w i,vertical w i) else lookup (if i = 4 then b.first else b.second) w

def insideCols (cs l : List Nat) := l.all fun t => cs.contains (t/4)

def coexist (l d : List Nat) := l.all fun t => d.all fun u =>
  t/4 != u/4 || l.all fun v => d.all fun w =>
    v/4 != w/4 || t/4 == v/4 ||
      changes (horizontal t != horizontal v) (horizontal u != horizontal w)
        (upright t != upright u) (upright v != upright w)

def trials (a : Nat) := (0::profiles a).flatMap fun hole =>
  let cs := (profiles a).erase hole
  let src := (patterns a).filter (insideCols cs)
  (⟨cs,[],[]⟩ : Board) :: src.flatMap fun l =>
    ⟨cs,l,[]⟩ :: (if cs.length = 6 then (src.filter (coexist l)).map fun d => ⟨cs,l,d⟩ else [])

def standard (n : Nat) (second : Bool) : Board :=
  let full := [48,63,83,92,101,106]
  let five := [63,83,92,101,106]
  let l := [192,253,334,371]
  match n with
  | 9 => ⟨five,[],[]⟩
  | 10 => if second then ⟨five,[332,369,407,426],[]⟩ else ⟨full,[],[]⟩
  | 11 => ⟨full,l,[]⟩
  | _ => ⟨full,l,if second then [193,252,335,370] else [193,252,407,426]⟩

structure Move where
  variant : Bool
  xs : List Nat
  ys : List Nat

def Move.row (u : Move) (i : Nat) := u.xs.getD i 0 / 2

def Move.col (u : Move) (b : Board) (w : Nat) := u.ys.getD (b.cols.indexOf w) 0 / 2

def Move.rf (u : Move) (i : Nat) := upright (u.xs.getD i 0)

def Move.cf (u : Move) (b : Board) (w : Nat) := upright (u.ys.getD (b.cols.indexOf w) 0)

def verifies (b : Board) (u : Move) :=
  let t := standard b.size u.variant
  (!u.variant || b.size == 10 || b.size == 12) &&
  (b.rows.map u.row).isPerm t.rows && (b.cols.map (u.col b)).isPerm t.cols &&
    b.rows.all fun i => b.cols.all fun w =>
      turn (u.rf i) (u.cf b w) (b.cell i w) == t.cell (u.row i) (u.col b w)

def checkedMoves : List Board → List Move → Bool
  | [], [] => true
  | b::bs, u::us => verifies b u && checkedMoves bs us
  | _, _ => false

theorem movesCover {bs : List Board} {ms : List Move} (ok : checkedMoves bs ms = true)
    {b : Board} (hb : b ∈ bs) : ∃ u, verifies b u = true := by
  induction bs generalizing ms with
  | nil => contradiction
  | cons c cs ih =>
    cases ms with
    | nil => contradiction
    | cons u us =>
      simp only [checkedMoves,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hb with rfl | mem
      · exact ⟨_,ok.1⟩
      · exact ih ok.2 mem

end GirthFourteen

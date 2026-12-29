import Std
namespace GirthFourteen.Extensions
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

def frame (u v j : Nat) : Nat :=
  if j < 2 then 2*(j%2) + u
  else if j < 4 then 2*((1+u+v+j)%2)+v
  else 2*((v+j)%2)+(u+v)%2

def separation (a b : Nat) := (a-b)+(b-a)

def ok (a b c d : Nat) : Bool :=
  decide (2 ≤ separation (a/2) (b/2) + separation (c/2) (d/2) +
    separation (a%2) (c%2) + separation (b%2) (d%2))

def checks (i j a b : Nat) : Bool :=
  [0,1].all fun u => [0,1].all fun v => ok a b (frame u v i) (frame u v j)

def second (i j a b : Nat) := checks i j a b && ok a b i j

def short (i j a b : Nat) := a == 4 || b == 4 || second i j a b

def baseRows : List (List Nat) :=
  [[0,1,2,3,4,5],[1,0,3,2,5,4],[0,1,5,4,3,2],
   [1,0,4,5,2,3],[2,3,0,1,5,4],[3,2,1,0,4,5]]

def reversePath (l : List Nat) := l.map fun i => 2*(2-i/2)+i%2

def shortRows : List (List Nat) :=
  [[1,0,3,2,4,4],[3,2,1,0,4,4],[4,4,1,0,3,2],[4,4,3,2,1,0]]

theorem firstPath :
    ∀ a : Fin 6,
    ∀ b : Fin 6,
    checks 0 1 a b = true →
    ∀ c : Fin 6,
    checks 0 2 a c = true → checks 1 2 b c = true →
    ∀ d : Fin 6,
    checks 0 3 a d = true → checks 1 3 b d = true → checks 2 3 c d = true →
    ∀ e : Fin 6,
    checks 0 4 a e = true → checks 1 4 b e = true → checks 2 4 c e = true → checks 3 4 d e = true →
    ∀ f : Fin 6,
    checks 0 5 a f = true → checks 1 5 b f = true → checks 2 5 c f = true → checks 3 5 d f = true → checks 4 5 e f = true →
    let row := [a.val,b.val,c.val,d.val,e.val,f.val]
    row ∈ baseRows ∨ row ∈ baseRows.map reversePath := by
  simp only
  decide +kernel

#print axioms firstPath

theorem secondPath :
    ∀ a : Fin 6,
    ∀ b : Fin 6,
    second 0 1 a b = true →
    ∀ c : Fin 6,
    second 0 2 a c = true → second 1 2 b c = true →
    ∀ d : Fin 6,
    second 0 3 a d = true → second 1 3 b d = true → second 2 3 c d = true →
    ∀ e : Fin 6,
    second 0 4 a e = true → second 1 4 b e = true → second 2 4 c e = true → second 3 4 d e = true →
    ∀ f : Fin 6,
    second 0 5 a f = true → second 1 5 b f = true → second 2 5 c f = true → second 3 5 d f = true → second 4 5 e f = true →
    let row := [a.val,b.val,c.val,d.val,e.val,f.val]
    row = [1,0,3,2,5,4] ∨ row = [5,4,3,2,1,0] := by
  simp only
  decide +kernel

#print axioms secondPath

theorem extraPair :
    ∀ a : Fin 5,
    ∀ b : Fin 5,
    short 0 1 a b = true →
    ∀ c : Fin 5,
    short 0 2 a c = true → short 1 2 b c = true →
    ∀ d : Fin 5,
    short 0 3 a d = true → short 1 3 b d = true → short 2 3 c d = true →
    ∀ e : Fin 5,
    short 0 4 a e = true → short 1 4 b e = true → short 2 4 c e = true → short 3 4 d e = true →
    ∀ f : Fin 5,
    short 0 5 a f = true → short 1 5 b f = true → short 2 5 c f = true → short 3 5 d f = true → short 4 5 e f = true →
    let row := [a.val,b.val,c.val,d.val,e.val,f.val]
    (row.filter (· != 4)).length = 4 → row ∈ shortRows := by
  simp only
  decide +kernel

#print axioms extraPair

end GirthFourteen.Extensions

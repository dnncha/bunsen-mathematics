import Recognize

namespace GirthFourteen

structure Matched where
  pairs : List Nat
  links : Nat → Nat → List (Bool × Bool)

structure Visit where
  pair : Nat
  enter : Bool
  leave : Bool

namespace Visit

def apart (a b : Visit) := a.pair ≠ b.pair ∨
  (a.enter = a.leave ∧ b.enter = b.leave ∧ a.enter ≠ b.enter)

def cost (a : Visit) := if a.enter = a.leave then 1 else 2

def total : List Visit → Nat
  | [] => 0
  | a::l => a.cost + total l

theorem lower (l : List Visit) : l.length ≤ total l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [List.length_cons,total,cost]
    split <;> omega

end Visit

namespace Matched

def step (D : Matched) (a b : Visit) :=
  a.pair ∈ D.pairs ∧ (a.leave,b.enter) ∈ D.links a.pair b.pair

def circuit (D : Matched) (last : Visit) : Visit → List Visit → Prop
  | a, [] => D.step a last
  | a, b::l => D.step a b ∧ D.circuit last b l

def cycleRule (D : Matched) :=
  ∀ a l, D.circuit a a l → (a::l).Pairwise Visit.apart → 3 ≤ Visit.total (a::l) →
    6 ≤ Visit.total (a::l) ∧ ¬ ((a::l).length = 3 ∧ Visit.total (a::l) = 6)

def twiceSize (D : Matched) := 2*D.pairs.length +
  (D.pairs.flatMap fun i => D.pairs.flatMap fun j => D.links i j).length

def edges (D : Matched) := D.twiceSize / 2

structure SimplePairs (D : Matched) : Prop where
  unique : D.pairs.Nodup
  nodup : ∀ i j, (D.links i j).Nodup
  loop : ∀ i, D.links i i = []
  sym : ∀ i j x y, (x,y) ∈ D.links i j → (y,x) ∈ D.links j i

structure Qualifies (D : Matched) extends SimplePairs D where
  degree : ∀ i ∈ D.pairs, ∀ b, ∃ j ∈ D.pairs, ∃ c, (b,c) ∈ D.links i j
  connected : ∀ f : Nat → Bool, (∀ i ∈ D.pairs, ∀ j ∈ D.pairs, D.links i j ≠ [] → f i = f j) →
    ∀ i ∈ D.pairs, ∀ j ∈ D.pairs, f i = f j
  girth : D.cycleRule

def edge (D : Matched) (i j : Nat) := !(D.links i j).isEmpty

def mark (D : Matched) (i j : Nat) := ((D.links i j).headD (false,false)).1

variable {D : Matched}

theorem memEdge {i j : Nat} : D.edge i j = true ↔ ∃ x y, (x,y) ∈ D.links i j := by
  unfold edge
  cases D.links i j with
  | nil => simp
  | cons a l => exact ⟨fun _ => ⟨a.1,a.2,by simp⟩,fun _ => rfl⟩

theorem SimplePairs.symm (h : D.SimplePairs) (i j : Nat) : D.edge i j = D.edge j i := by
  have one (u v) (e : D.edge u v = true) : D.edge v u = true := by
    obtain ⟨a,b,m⟩ := memEdge.mp e
    exact memEdge.mpr ⟨b,a,h.sym _ _ _ _ m⟩
  exact Bool.eq_iff_iff.mpr ⟨one i j,one j i⟩

theorem SimplePairs.diff (h : D.SimplePairs) {i j : Nat} (e : D.edge i j = true) : i ≠ j := by
  intro eq
  subst j
  simp [edge,h.loop] at e

namespace Qualifies
variable (h : D.Qualifies)
include h

theorem singleton {i j : Nat} (hi : i ∈ D.pairs) (hj : j ∈ D.pairs)
    {x y u v : Bool} (one : (x,y) ∈ D.links i j) (two : (u,v) ∈ D.links i j) :
    x = u ∧ y = v := by
  have ne := h.toSimplePairs.diff (memEdge.mpr ⟨_,_,one⟩)
  let a := Visit.mk i u x
  let b := Visit.mk j y v
  have e : D.circuit a a [b] := ⟨⟨hi,one⟩,hj,h.sym _ _ _ _ two⟩
  have dis : [a,b].Pairwise Visit.apart := by simp [a,b,Visit.apart,ne]
  have z := h.girth a [b] e dis
  simp only [a,b,Visit.total,Visit.cost] at z
  split at z <;> split at z <;> first | exact ⟨by symm; assumption,by assumption⟩ | omega

theorem marks {i j : Nat} (hi : i ∈ D.pairs) (hj : j ∈ D.pairs)
    {x y : Bool} (one : (x,y) ∈ D.links i j) : D.mark i j = x := by
  unfold mark
  cases eq : D.links i j with
  | nil => rw [eq] at one; contradiction
  | cons a l => exact (h.singleton hi hj (x := a.1) (y := a.2) (by rw [eq]; simp) one).1

theorem stored {i j : Nat} (hi : i ∈ D.pairs) (hj : j ∈ D.pairs) (e : D.edge i j = true) :
    (D.mark i j,D.mark j i) ∈ D.links i j := by
  obtain ⟨a,b,m⟩ := memEdge.mp e
  rw [h.marks hi hj m,h.marks hj hi (h.sym _ _ _ _ m)]
  exact m

theorem sizeEq : D.twiceSize = 2*D.pairs.length + arcs D.edge D.pairs D.pairs := by
  have cell (i j) (hi : i ∈ D.pairs) (hj : j ∈ D.pairs) :
      (D.links i j).length = if D.edge i j then 1 else 0 := by
    unfold edge
    cases eq : D.links i j with
    | nil => rfl
    | cons a l =>
      cases l with
      | nil => rfl
      | cons b l =>
        have same := h.singleton hi hj (x := a.1) (y := a.2) (u := b.1) (v := b.2)
          (by rw [eq]; simp) (by rw [eq]; simp)
        have ab := Prod.ext same.1 same.2
        have := h.nodup i j
        simp [eq,ab] at this
  have row (i) (hi : i ∈ D.pairs) (l : List Nat) (sub : l ⊆ D.pairs) :
      (l.flatMap (D.links i)).length = (l.filter (D.edge i)).length := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons,List.length_append,cell i j hi (sub (by simp)),
        ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)),List.filter_cons]
      split <;> simp [Nat.add_comm]
  have sum (l : List Nat) (sub : l ⊆ D.pairs) :
      (l.flatMap fun i => D.pairs.flatMap (D.links i)).length = arcs D.edge l D.pairs := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,row i (sub (by simp)) _ (List.Subset.refl _),
        ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)),arcs]
  exact congrArg (2*D.pairs.length + ·) (sum _ (List.Subset.refl _))

end Qualifies
end Matched
end GirthFourteen

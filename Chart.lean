import Pattern
import Boards

namespace GirthFourteen

theorem inverseOn {a b : List Nat} {f : Nat → Nat} (perm : (a.map f).Perm b)
    (nd : b.Nodup) : ∃ g : Nat → Nat, (b.map g).Perm a ∧
      (∀ y ∈ b, f (g y) = y) ∧ (∀ x ∈ a, g (f x) = x) := by
  have pick : ∀ y, ∃ x, y ∈ b → x ∈ a ∧ f x = y := by
    intro y
    by_cases mem : y ∈ b
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp (perm.symm.subset mem)
      exact ⟨x,fun _ => ⟨hx,eq⟩⟩
    · exact ⟨0,fun h => False.elim (mem h)⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice pick
  have left (x : Nat) (hx : x ∈ a) : g (f x) = x := by
    have e := hg (f x) (perm.subset (List.mem_map.mpr ⟨x,hx,rfl⟩))
    exact mapUnique (perm.symm.nodup nd) e.1 hx e.2
  refine ⟨g,?_,fun y hy => (hg y hy).2,left⟩
  have h := perm.symm.map g
  rw [List.map_map] at h
  have eq : a.map (g ∘ f) = a.map id := List.map_inj_left.mpr left
  simpa only [eq,List.map_id] using h

def raw (r m : Relation) (i j : Nat) : Entry := if r i j then some (m i j,m j i) else none

def Chart (r m : Relation) (rs cs : List Nat) (b : Board) :=
  ∃ (x y : Nat → Nat) (u v : Nat → Bool),
    (rs.map x).Perm b.rows ∧ (cs.map y).Perm b.cols ∧
    ∀ i ∈ rs, ∀ j ∈ cs, turn (u i) (v j) (raw r m i j) = b.cell (x i) (y j)

theorem turnTwice (a b c d : Bool) (e : Entry) :
    turn a b (turn c d e) = turn (c != a) (d != b) e := by
  have eq : ∀ x y z : Bool, ((x != y) != z) = (x != (y != z)) := by decide
  cases e <;> simp [turn,eq]

theorem canonical {r m : Relation} {rs cs : List Nat} {b : Board} (ch : Chart r m rs cs b)
    {u : Move} (ok : verifies b u = true) :
    b.size = rs.length+cs.length ∧ (u.variant = true → b.size = 10 ∨ b.size = 12) ∧
    Chart r m rs cs (standard b.size u.variant) := by
  obtain ⟨x,y,s,t,px,py,entry⟩ := ch
  simp only [verifies,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    List.isPerm_iff,List.all_eq_true] at ok
  obtain ⟨⟨⟨v,hx⟩,hy⟩,test⟩ := ok
  have len := px.length_eq
  simp only [Board.rows,List.length_map,List.length_range] at len
  have len' := py.length_eq
  rw [List.length_map] at len'
  refine ⟨by unfold Board.size; omega,by intro h; simp [h] at v; exact v,
    u.row ∘ x,u.col b ∘ y,fun i => s i != u.rf (x i),fun j => t j != u.cf b (y j),
    by simpa only [List.map_map] using (px.map u.row).trans hx,
    by simpa only [List.map_map] using (py.map (u.col b)).trans hy,?_⟩
  intro i hi j hj
  rw [← turnTwice,entry i hi j hj]
  exact test _ (px.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)) _
    (py.subset (List.mem_map.mpr ⟨j,hj,rfl⟩))

end GirthFourteen

import Relabel

namespace GirthFourteen
namespace Packing

variable {g h : Graph} {n : Nat} {s t : List Nat} {c d : Nat → Nat} {p q : List Nat}
  (F : Packing g n s c p []) (G : Packing h n t d q [])

theorem rootMem {x : Nat} (hx : x < n) : F.root x ∈ p := by simpa using F.valid x hx

include F

theorem pairMem {x : Nat} (hx : x ∈ s) : c x ∈ p := by
  simpa [root,F.fixed x hx] using F.rootMem (List.mem_range.mp (F.dom.2.1 hx))

theorem endpoint {i : Nat} (hi : i ∈ p) (b : Bool) :
    ∃ x ∈ s, c x = i ∧ (x != i) = b := by
  obtain ⟨sel,center⟩ := (F.sets.centers i).mp (List.mem_append.mpr (.inl hi))
  cases b with
  | false => exact ⟨i,sel,center,by simp⟩
  | true =>
    obtain ⟨y,hy,ne,eq⟩ := F.star.leaf _ sel center
    exact ⟨y,hy,eq,bne_iff_ne.mpr ne⟩

theorem sameEndpoint {x y : Nat} (hx : x ∈ s) (hy : y ∈ s)
    (eq : c x = c y) (b : (x != c x) = (y != c y)) : x = y := by
  rw [← eq] at b
  by_cases e : x = c x
  · have a := (show (c x != c x) = false by simp).symm.trans ((congrArg (fun z => z != c x) e).symm.trans b)
    have : y = c x := by simpa using a.symm
    exact e.trans this.symm
  have ne : y ≠ c x := bne_iff_ne.mp (b.symm.trans (bne_iff_ne.mpr e))
  exact shortList (by simp [fiber,hx]) (by simp [fiber,hy,eq])
    (by simp [fiber,F.star.closed _ hx,F.star.fixed _ hx]) (F.sets.pair _ (F.pairMem hx)) e ne

theorem selectedAdj (full : F.Exhausts) {x y : Nat} (hx : x ∈ s) (hy : y ∈ s) :
    y ∈ g x ↔ x ≠ y ∧ c x = c y := by
  have vx := List.mem_range.mp (F.dom.2.1 hx)
  refine ⟨fun e => ⟨((F.simple _ vx).2 _ e).2.1,F.mateRoot full hx hy e⟩,?_⟩
  rintro ⟨ne,eq⟩
  obtain ⟨z,hz,adj,_⟩ := F.matching full x hx
  have same := F.mateRoot full hx hz adj
  have : y = z := shortList (by simp [fiber,hy,eq]) (by simp [fiber,hz,same])
    (by simp [fiber,hx]) (F.sets.pair _ (F.pairMem hx)) ne.symm
    ((F.simple _ vx).2 _ adj).2.1.symm
  exact this.symm ▸ adj

theorem markOf {x y : Nat} (a : F.Link x y) :
    F.mark (F.root x) (F.root y) = (F.anchor x != F.root x) := by
  rw [mark,F.tip_eq (show F.Joins (F.root x) (F.root y) x y from ⟨a,rfl,rfl⟩)]

structure Corresponds (f : Nat → Nat) (v : Nat → Bool) (x y : Nat) : Prop where
  bound : y < n
  side : x ∈ s ↔ y ∈ t
  center : G.root y = f (F.root x)
  label : (G.anchor y != G.root y) = ((F.anchor x != F.root x) != v (F.root x))
  partner : ∀ z, F.Link x z → ∃ w, G.Link y w ∧ G.root w = f (F.root z)

variable {f : Nat → Nat} {v : Nat → Bool}

theorem transport (full : F.Exhausts) (all : G.Exhausts)
    (iso : Relabel F.edge F.mark G.edge G.mark p q f v) :
    ∃ u : Nat → Nat, ∀ x < n, F.Corresponds G f v x (u x) := by
  have each (x : Nat) : ∃ y, x < n → F.Corresponds G f v x y := by
    by_cases vx : x < n
    · have hp := F.rootMem vx
      by_cases sel : x ∈ s
      · obtain ⟨y,hy,eq,b⟩ := G.endpoint (iso.perm.subset (List.mem_map.mpr ⟨_,hp,rfl⟩))
          ((F.anchor x != F.root x) != v (F.root x))
        have rt : G.root y = f (F.root x) := by rw [root,G.fixed y hy,eq]
        refine ⟨y,fun _ => ⟨List.mem_range.mp (G.dom.2.1 hy),iff_of_true sel hy,rt,?_,?_⟩⟩
        · rw [rt,G.fixed y hy,b]
        · intro z l; exact False.elim (F.offSet full l sel)
      · obtain ⟨z,l⟩ := F.outside vx sel
        have e := F.edge_iff.mpr (show ∃ a b, F.Joins (F.root x) (F.root z) a b from ⟨x,z,l,rfl,rfl⟩)
        obtain ⟨edge,label⟩ := iso.link _ hp _ (F.rootMem (F.linkSym l).1) e
        obtain ⟨link,rt,other⟩ := G.tips edge
        refine ⟨_,fun _ => ⟨link.1,iff_of_false sel (G.offSet all link),rt,?_,?_⟩⟩
        · rw [rt,← F.markOf l]
          exact label
        · intro a la
          rw [F.exclusive full la l]
          exact ⟨_,link,other⟩
    · exact ⟨0,fun h => False.elim (vx h)⟩
  exact Classical.axiomOfChoice each

end Packing
end GirthFourteen

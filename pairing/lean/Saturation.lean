import Equality
import Upper

namespace GirthFourteen
namespace Packing

variable {g : Graph} {n : Nat} {s : List Nat} {c : Nat → Nat} {p b : List Nat}
  (F : Packing g n s c p b)

def sharpExhausts := (List.range n).Perm (s ++ F.ends (p++b) (p++b))

theorem sharpOffSet (h : F.sharpExhausts) {x y : Nat} (e : F.Link x y) : x ∉ s := by
  have nd := h.nodup (List.nodup_range n)
  have dis := (List.pairwise_append.mp nd).2.2
  have j : F.Joins (F.root x) (F.root y) x y := ⟨e,rfl,rfl⟩
  have mem : x ∈ F.ends (p++b) (p++b) :=
    List.mem_flatMap.mpr ⟨_,F.valid x e.1,List.mem_map.mpr ⟨_,
      List.mem_filter.mpr ⟨F.valid y (F.linkSym e).1,F.edge_iff.mpr ⟨x,y,j⟩⟩,F.tip_eq j⟩⟩
  exact fun hx => dis x hx x mem rfl

theorem sharpMateRoot (h : F.sharpExhausts) {x y : Nat} (hx : x ∈ s) (hy : y ∈ s)
    (e : y ∈ g x) : c x = c y := by
  have bound := List.mem_range.mp (F.dom.2.1 hx)
  have ne := ((F.simple x bound).2 y e).2.1
  by_cases tree : F.Tree x y
  · rcases tree.2.2 with a | b | t
    · exact False.elim (ne ((F.fixed x hx).symm.trans a))
    · exact False.elim (ne (b.symm.trans (F.fixed y hy)))
    · exact t.2.2
  exact False.elim (F.sharpOffSet h ⟨bound,e,tree⟩ hx)

theorem sharpExclusive (h : F.sharpExhausts) {x y z : Nat} (a : F.Link x y) (d : F.Link x z) :
    y = z := by
  have nd := (List.pairwise_append.mp (h.nodup (List.nodup_range n))).2.1
  have row := (List.pairwise_flatMap.mp nd).1 _ (F.valid _ a.1)
  have e : F.Joins (F.root x) (F.root y) x y := ⟨a,rfl,rfl⟩
  have f : F.Joins (F.root x) (F.root z) x z := ⟨d,rfl,rfl⟩
  have eq := mapUnique row
    (List.mem_filter.mpr ⟨F.valid _ (F.linkSym a).1,F.edge_iff.mpr ⟨_,_,e⟩⟩)
    (List.mem_filter.mpr ⟨F.valid _ (F.linkSym d).1,F.edge_iff.mpr ⟨_,_,f⟩⟩)
    ((F.tip_eq e).trans (F.tip_eq f).symm)
  exact (F.unique a d rfl eq).2

theorem sharpInterior (h : F.sharpExhausts) {x y : Nat} (a : F.Link x y) :
    (g x).Perm [F.anchor x,y] := by
  have no := F.sharpOffSet h a
  have bound : 2 ≤ (g x).length := F.degree _ a.1
  refine exhaust (F.simple _ a.1).1 ?_ bound
  intro z hz
  have le := ((F.simple _ a.1).2 _ hz).1
  by_cases eq : z = F.anchor x
  · simp [eq]
  have link : F.Link x z := by
    refine ⟨a.1,hz,?_⟩
    rintro ⟨_,_,e | e | t⟩
    · exact eq e.symm
    · exact no (e ▸ F.selected z le)
    · exact no t.1
  simp [F.sharpExclusive h link a]

end Packing

theorem saturation {g : Graph} {n z : Nat} (ok : Eligible g n z)
    (hi : z ≤ 26) (odd : z%2 = 1 ∨ z = 26) (eq : n = z + 2*budgetOrder z)
    {s : List Nat} (dom : Dominates g n s) (budget : s.length ≤ z) :
    s.length = z ∧
    (∃ c, StarMap g s c ∧ ∀ x ∈ s, ∀ y ∈ s, y ∈ g x → c x = c y) ∧
    ∀ x < n, x ∉ s → ∃ u ∈ s, ∃ y < n, y ∉ s ∧ (g x).Perm [u,y] := by
  obtain ⟨c,p,b,⟨F⟩⟩ := pack ok dom
  have cap := F.capLinks budget hi odd
  have bound := F.order
  have sharp : F.sharpExhausts := F.exactCover (by omega)
  refine ⟨by omega,⟨c,F.star,fun _ hx _ hy => F.sharpMateRoot sharp hx hy⟩,?_⟩
  intro x hx out
  obtain ⟨y,e⟩ := F.outside hx out
  exact ⟨F.anchor x,F.selected _ hx,y,(F.linkSym e).1,F.sharpOffSet sharp (F.linkSym e),
    F.sharpInterior sharp e⟩

#print axioms saturation
end GirthFourteen

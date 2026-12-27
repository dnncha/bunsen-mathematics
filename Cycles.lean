import Matched

namespace GirthFourteen
namespace Matched

variable {D : Matched}

def corner (D : Matched) (i j k : Nat) : Visit :=
  ⟨i,D.mark i j,D.mark i k⟩

namespace Qualifies

variable (h : D.Qualifies)
include h

theorem triangleFree : QuotientData D.edge D.pairs [] := by
  refine ⟨h.toSimplePairs.symm,fun i => by simp [edge,h.loop],?_⟩
  intro i hi j hj k hk ij ik
  rw [List.append_nil] at hi
  cases eq : D.edge j k with
  | false => rfl
  | true =>
    let a := D.corner i k j
    let b := D.corner j i k
    let c := D.corner k j i
    have e : D.circuit a a [b,c] := ⟨⟨hi,h.stored hi hj ij⟩,⟨hj,h.stored hj hk eq⟩,
      hk,h.stored hk hi ((h.toSimplePairs.symm _ _).trans ik)⟩
    have dis : [a,b,c].Pairwise Visit.apart := by
      simp [a,b,c,corner,Visit.apart,h.toSimplePairs.diff ij,h.toSimplePairs.diff ik,h.toSimplePairs.diff eq]
    have z := h.girth a [b,c] e dis (Visit.lower [a,b,c])
    have bound (u : Visit) : u.cost ≤ 2 := by unfold Visit.cost; split <;> decide
    have cap : Visit.total [a,b,c] ≤ 6 := by
      simp only [Visit.total]
      have := bound a
      have := bound b
      have := bound c
      omega
    exact False.elim (z.2 ⟨rfl,Nat.le_antisymm cap z.1⟩)

theorem rectangle : Law D.edge D.mark D.pairs := by
  intro i hi j hj k hk l hl ij kl ik il jk jl
  let a := D.corner i l k
  let b := D.corner k i j
  let c := D.corner j k l
  let d := D.corner l j i
  have e : D.circuit a a [b,c,d] := ⟨⟨hi,h.stored hi hk ik⟩,
    ⟨hk,h.stored hk hj ((h.toSimplePairs.symm _ _).trans jk)⟩,⟨hj,h.stored hj hl jl⟩,
    hl,h.stored hl hi ((h.toSimplePairs.symm _ _).trans il)⟩
  have dis : [a,b,c,d].Pairwise Visit.apart := by
    simp [a,b,c,d,corner,Visit.apart,h.toSimplePairs.diff ik,h.toSimplePairs.diff il,
      (h.toSimplePairs.diff jk).symm,h.toSimplePairs.diff jl,ij,kl]
  have z := (h.girth a [b,c,d] e dis (Nat.le_trans (by decide : 3 ≤ 4) (Visit.lower [a,b,c,d]))).1
  have rule : ∀ a b c d e f g h : Bool,
      6 ≤ ((if b = a then 1 else 2) + ((if e = f then 1 else 2) +
         ((if c = d then 1 else 2) + ((if h = g then 1 else 2) + 0)))) →
      changes (a != b) (c != d) (e != f) (g != h) = true := by decide +kernel
  exact rule _ _ _ _ _ _ _ _ z

end Qualifies
end Matched
end GirthFourteen

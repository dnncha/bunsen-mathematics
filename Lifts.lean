import Links
import Near

namespace GirthFourteen.Packing

variable {g : Graph} {n : Nat} {s : List Nat} {c : Nat → Nat} {p b : List Nat}
  (F : Packing g n s c p b)

theorem rev {i j : Nat} (e : F.edge i j = true) : F.edge j i = true := (F.edge_sym j i).trans e

theorem different {i j : Nat} (e : F.edge i j = true) : i ≠ j := by
  intro eq; subst j; simp [F.irreflexive] at e

theorem shortStep {i j k : Nat} (e : F.edge i j = true) (f : F.edge i k = true) :
    Walk F.Tree (F.tip i j) (F.tip i k) 4 :=
  F.within (F.tips e).1.1 (F.tips f).1.1 ((F.tips e).2.1.trans (F.tips f).2.1.symm)

theorem pairStep {i j k : Nat} (hi : i ∈ p) (e : F.edge i j = true) (f : F.edge i k = true) :
    Walk F.Tree (F.tip i j) (F.tip i k) 3 :=
  (F.pairWalk hi e f).mono (by split <;> decide)

theorem crossStep {i j k l : Nat} (e : F.edge i j = true) (f : F.edge k l = true)
    (ne : i ≠ k ∨ j ≠ l) :
    Walk (Avoid g (F.tip i j) (F.tip j i)) (F.tip k l) (F.tip l k) 1 := by
  apply Walk.single
  refine ⟨(F.tips f).1.2.1,?_⟩
  intro a d
  have x := (F.tips f).2.1
  have y := (F.tips f).2.2
  rw [a,(F.tips e).2.1] at x
  rw [d,(F.tips e).2.2] at y
  exact ne.elim (fun h => h x) (fun h => h y)

theorem triangle {i j k a d t : Nat}
    (ij : F.edge i j = true) (ik : F.edge i k = true) (kj : F.edge k j = true)
    (u : Walk F.Tree (F.tip i j) (F.tip i k) a)
    (v : Walk F.Tree (F.tip k i) (F.tip k j) d)
    (w : Walk F.Tree (F.tip j k) (F.tip j i) t) : 13 ≤ a + 1 + d + 1 + t := by
  have e := (F.tips ij).1
  have first := F.crossStep ij ik (.inr (F.different (F.rev kj)))
  have last := F.crossStep ij kj (.inl (F.different ik))
  have lift := fun x y => F.avoid (i := x) (j := y) e
  exact detour F.simple F.girth e.1 e.2.1
    (((((u.map lift).join first).join (v.map lift)).join last).join (w.map lift))

theorem quotient : QuotientData F.edge p b := by
  refine ⟨F.edge_sym,F.irreflexive,?_⟩
  intro z _ x hx y hy zx zy
  cases xy : F.edge x y with
  | false => rfl
  | true =>
    have := F.triangle zx zy (F.rev xy) (F.shortStep zx zy)
      (F.pairStep hy (F.rev zy) (F.rev xy)) (F.pairStep hx xy (F.rev zx))
    omega

theorem colors : TriangleMarks F.edge F.mark p b := by
  intro u hu x _ y _ ux uy xy eq
  have := F.triangle ux uy (F.rev xy) (F.pairWalk hu ux uy)
    (F.shortStep (F.rev uy) (F.rev xy)) (F.shortStep xy (F.rev ux))
  rw [if_pos eq] at this
  omega

theorem switches {i j k l : Nat} (hi : i ∈ p) (hj : j ∈ p) (hk : k ∈ p) (hl : l ∈ p)
    (ij : i ≠ j) (kl : k ≠ l) (ik : F.edge i k = true) (il : F.edge i l = true)
    (jk : F.edge j k = true) (jl : F.edge j l = true) :
    2 ≤ (if F.mark i k = F.mark i l then 0 else 1) +
        (if F.mark j k = F.mark j l then 0 else 1) +
        (if F.mark k i = F.mark k j then 0 else 1) +
        (if F.mark l i = F.mark l j then 0 else 1) := by
  have e := (F.tips ik).1
  have lift := fun x y => F.avoid (i := x) (j := y) e
  have u := (F.pairWalk hi ik il).map lift
  have v := (F.pairWalk hl (F.rev il) (F.rev jl)).map lift
  have w := ((F.pairWalk hj jk jl).reverse F.treeSym).map lift
  have z := ((F.pairWalk hk (F.rev ik) (F.rev jk)).reverse F.treeSym).map lift
  have one := F.crossStep ik il (.inr kl)
  have two := F.crossStep ik (F.rev jl) (.inl (F.different il))
  have three := F.crossStep ik jk (.inl ij)
  have path := ((((((u.join one).join v).join two).join w).join three).join z)
  have := detour F.simple F.girth e.1 e.2.1 path
  omega

end GirthFourteen.Packing

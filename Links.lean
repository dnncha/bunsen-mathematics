import Walk
import Census

namespace GirthFourteen

structure Packing (g : Graph) (n : Nat) (s : List Nat) (c : Nat → Nat) (p b : List Nat) where
  simple : Simple g n
  girth : Girth g n
  degree : ∀ x < n, 2 ≤ (g x).length
  dom : Dominates g n s
  star : StarMap g s c
  sets : Census s c p b
  anchor : Nat → Nat
  selected : ∀ x < n, anchor x ∈ s
  fixed : ∀ x ∈ s, anchor x = x
  attach : ∀ x < n, x ∉ s → anchor x ∈ g x

namespace Packing

variable {g : Graph} {n : Nat} {s : List Nat} {c : Nat → Nat} {p b : List Nat}
  (F : Packing g n s c p b)

def root (x : Nat) := c (F.anchor x)

def Tree : Step := fun i j =>
  i < n ∧ j ∈ g i ∧ (F.anchor i = j ∨ F.anchor j = i ∨ (i ∈ s ∧ j ∈ s ∧ c i = c j))

def Link (x y : Nat) := x < n ∧ y ∈ g x ∧ ¬ F.Tree x y

theorem treeSym (x y : Nat) (h : F.Tree x y) : F.Tree y x := by
  obtain ⟨le,e,t⟩ := h
  have a := (F.simple x le).2 _ e
  refine ⟨a.1,a.2.2,?_⟩
  rcases t with h | h | ⟨hx,hy,eq⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨hy,hx,eq.symm⟩)

theorem linkSym {x y : Nat} (h : F.Link x y) : F.Link y x := by
  have a := (F.simple _ h.1).2 _ h.2.1
  exact ⟨a.1,a.2.2,fun t => h.2.2 (F.treeSym _ _ t)⟩

theorem valid (x : Nat) (hx : x < n) : F.root x ∈ p++b :=
  (F.sets.centers _).mpr ⟨F.star.closed _ (F.selected x hx), F.star.fixed _ (F.selected x hx)⟩

theorem branch (x : Nat) (hx : x < n) : Walk F.Tree x (F.anchor x) 1 := by
  by_cases h : x ∈ s
  · rw [F.fixed x h]; exact (Walk.stay _).mono (by decide)
  · exact Walk.single ⟨hx,F.attach _ hx h,.inl rfl⟩

theorem center (x : Nat) (hx : x < n) : Walk F.Tree x (F.root x) 2 := by
  have sel := F.selected x hx
  have conn : Walk F.Tree (F.anchor x) (F.root x) 1 := by
    by_cases h : F.anchor x = F.root x
    · rw [h]; exact (Walk.stay _).mono (by decide)
    exact Walk.single ⟨List.mem_range.mp (F.dom.2.1 sel),F.star.spoke _ sel h,
      .inr (.inr ⟨sel,F.star.closed _ sel,(F.star.fixed _ sel).symm⟩)⟩
  exact (F.branch _ hx).join conn

theorem within {x y : Nat} (hx : x < n) (hy : y < n) (same : F.root x = F.root y) :
    Walk F.Tree x y 4 := by
  have u := F.center _ hx
  rw [same] at u
  exact u.join ((F.center _ hy).reverse F.treeSym)

theorem avoid {x y i j : Nat} (h : F.Link x y) (t : F.Tree i j) : Avoid g x y i j := by
  refine ⟨t.2.1,?_⟩
  intro u v
  subst i; subst j
  exact h.2.2 t

theorem apart {x y : Nat} (h : F.Link x y) : F.root x ≠ F.root y := by
  intro eq
  have route := F.within h.1 (F.linkSym h).1 eq
  have := detour F.simple F.girth h.1 h.2.1 (route.map (fun _ _ => F.avoid h))
  omega

theorem unique {x y u v : Nat} (h : F.Link x y) (k : F.Link u v)
    (a : F.root x = F.root u) (b' : F.root y = F.root v) : x = u ∧ y = v := by
  apply Classical.byContradiction
  intro no
  have start := (F.within h.1 k.1 a).map (fun _ _ => F.avoid h)
  have finish := (F.within (F.linkSym k).1 (F.linkSym h).1 b'.symm).map (fun _ _ => F.avoid h)
  have mid : Avoid g x y u v := ⟨k.2.1,fun e f => no ⟨e.symm,f.symm⟩⟩
  have := detour F.simple F.girth h.1 h.2.1 ((start.join (Walk.single mid)).join finish)
  omega

def Joins (i j x y : Nat) := F.Link x y ∧ F.root x = i ∧ F.root y = j

noncomputable def edge (i j : Nat) : Bool := by
  classical
  exact decide (∃ x y, F.Joins i j x y)

theorem edge_iff {i j : Nat} : F.edge i j = true ↔ ∃ x y, F.Joins i j x y := by
  simp [edge]

theorem edge_sym (i j : Nat) : F.edge i j = F.edge j i := by
  apply Bool.eq_iff_iff.mpr
  rw [F.edge_iff,F.edge_iff]
  constructor <;> rintro ⟨x,y,h,a,t⟩ <;> exact ⟨y,x,F.linkSym h,t,a⟩

theorem irreflexive (i : Nat) : F.edge i i = false := by
  cases h : F.edge i i with
  | false => rfl
  | true =>
    obtain ⟨x,y,e,hx,hy⟩ := F.edge_iff.mp h
    exact False.elim (F.apart e (hx.trans hy.symm))

noncomputable def tip (i j : Nat) : Nat :=
  if h : F.edge i j = true then Classical.choose (F.edge_iff.mp h) else 0

theorem tip_eq {i j x y : Nat} (h : F.Joins i j x y) : F.tip i j = x := by
  have e := F.edge_iff.mpr ⟨x,y,h⟩
  rw [tip,dif_pos e]
  obtain ⟨v,k,a,b'⟩ := Classical.choose_spec (F.edge_iff.mp e)
  exact (F.unique k h.1 (a.trans h.2.1.symm) (b'.trans h.2.2.symm)).1

theorem tips {i j : Nat} (e : F.edge i j = true) :
    F.Joins i j (F.tip i j) (F.tip j i) := by
  obtain ⟨x,y,h⟩ := F.edge_iff.mp e
  have k : F.Joins j i y x := ⟨F.linkSym h.1,h.2.2,h.2.1⟩
  rw [F.tip_eq h,F.tip_eq k]
  exact h

noncomputable def mark (i j : Nat) := F.anchor (F.tip i j) != i

theorem pairWalk {i j k : Nat} (hi : i ∈ p) (e : F.edge i j = true) (f : F.edge i k = true) :
    Walk F.Tree (F.tip i j) (F.tip i k) (2 + if F.mark i j = F.mark i k then 0 else 1) := by
  have a := F.tips e
  have d := F.tips f
  have u := F.selected _ a.1.1
  have v := F.selected _ d.1.1
  have z := (F.sets.centers i).mp (List.mem_append.mpr (.inl hi))
  have card := F.sets.pair i hi
  have left := F.branch _ a.1.1
  have right := (F.branch _ d.1.1).reverse F.treeSym
  have ax : c (F.anchor (F.tip i j)) = i := a.2.1
  have ay : c (F.anchor (F.tip i k)) = i := d.2.1
  by_cases eq : F.mark i j = F.mark i k
  · rw [if_pos eq]
    have same : F.anchor (F.tip i j) = F.anchor (F.tip i k) := by
      by_cases hx : F.anchor (F.tip i j) = i
      · simp [mark,hx] at eq
        exact hx.trans eq.symm
      have hy : F.anchor (F.tip i k) ≠ i := by
        intro h; simp [mark,hx,h] at eq
      exact shortList (by simp [fiber,u,ax]) (by simp [fiber,v,ay])
        (by simp [fiber,z]) card hx hy
    rw [same] at left
    exact left.join right
  · rw [if_neg eq]
    have one : F.anchor (F.tip i j) = i ∨ F.anchor (F.tip i k) = i := by
      by_cases hx : F.anchor (F.tip i j) = i
      · exact .inl hx
      by_cases hy : F.anchor (F.tip i k) = i
      · exact .inr hy
      exact False.elim (eq ((bne_iff_ne.mpr hx).trans (bne_iff_ne.mpr hy).symm))
    rcases one with hx | hy
    · rw [hx] at left
      have r := F.center _ d.1.1
      rw [d.2.1] at r
      exact left.join (r.reverse F.treeSym)
    · rw [hy] at right
      have l := F.center _ a.1.1
      rw [a.2.1] at l
      exact l.join right

end Packing
end GirthFourteen

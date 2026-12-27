import Graph

namespace GirthFourteen

abbrev Step := Nat → Nat → Prop

def Walk (r : Step) (x y k : Nat) : Prop :=
  ∃ (l : Nat) (p : Nat → Nat), l ≤ k ∧ p 0 = x ∧ p l = y ∧
    ∀ i < l, r (p i) (p (i+1))

namespace Walk

variable {r s : Step} {x y z a b : Nat}

theorem stay (x : Nat) : Walk r x x 0 :=
  ⟨0,fun _ => x,Nat.le_refl _,rfl,rfl,by omega⟩

theorem single (h : r x y) : Walk r x y 1 := by
  refine ⟨1,fun i => if i = 0 then x else y,Nat.le_refl _,rfl,rfl,?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact h

theorem mono (h : Walk r x y a) (le : a ≤ b) : Walk r x y b := by
  obtain ⟨l,p,hl,e,f,g⟩ := h
  exact ⟨l,p,Nat.le_trans hl le,e,f,g⟩

theorem map (h : Walk r x y a) (imp : ∀ i j, r i j → s i j) : Walk s x y a := by
  obtain ⟨l,p,hl,e,f,g⟩ := h
  exact ⟨l,p,hl,e,f,fun i hi => imp _ _ (g i hi)⟩

theorem join (h : Walk r x y a) (t : Walk r y z b) : Walk r x z (a+b) := by
  obtain ⟨l,p,hl,e,f,g⟩ := h
  obtain ⟨m,q,hm,u,v,w⟩ := t
  let s := fun i => if i ≤ l then p i else q (i-l)
  have left (i) (hi : i ≤ l) : s i = p i := if_pos hi
  have right (i) (hi : l ≤ i) : s i = q (i-l) := by
    by_cases eq : i = l
    · subst i; simp [s,u,f]
    · exact if_neg (by omega)
  refine ⟨l+m,s,by omega,(left 0 (by omega)).trans e,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,v]
  · intro i hi
    by_cases lt : i < l
    · rw [left _ (by omega),left _ (by omega)]
      exact g _ lt
    · rw [right _ (by omega),right _ (by omega),show i+1-l=i-l+1 by omega]
      exact w _ (by omega)

theorem reverse (h : Walk r x y a) (sym : ∀ i j, r i j → r j i) : Walk r y x a := by
  obtain ⟨l,p,hl,e,f,g⟩ := h
  refine ⟨l,fun i => p (l-i),hl,f,by simp [e],?_⟩
  intro i hi
  apply sym
  have := g (l-(i+1)) (by omega)
  rw [show l-(i+1)+1 = l-i by omega] at this
  exact this

theorem simple (h : Walk r x y a) :
    ∃ (l : Nat) (p : Nat → Nat), l ≤ a ∧ p 0 = x ∧ p l = y ∧
      (∀ i < l, r (p i) (p (i+1))) ∧ (∀ i j, i < j → j ≤ l → p i ≠ p j) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    obtain ⟨l,p,hl,e,f,g⟩ := h
    by_cases dup : ∃ i j, i < j ∧ j ≤ l ∧ p i = p j
    · obtain ⟨i,j,lt,le,eq⟩ := dup
      have pre : Walk r x (p i) i :=
        ⟨i,p,Nat.le_refl _,e,rfl,fun _ hi => g _ (by omega)⟩
      have post : Walk r (p j) y (l-j) := by
        refine ⟨l-j,fun t => p (j+t),Nat.le_refl _,rfl,?_,?_⟩
        · dsimp; rw [show j+(l-j) = l by omega]; exact f
        · intro t ht
          exact g (j+t) (by omega)
      rw [eq] at pre
      obtain ⟨m,q,hm,start,finish,steps,inj⟩ := ih _ (by omega : i+(l-j) < a) (pre.join post)
      exact ⟨m,q,by omega,start,finish,steps,inj⟩
    exact ⟨l,p,hl,e,f,g,fun i j h1 h2 eq => dup ⟨i,j,h1,h2,eq⟩⟩

end Walk

def Avoid (g : Graph) (x y : Nat) : Step :=
  fun i j => j ∈ g i ∧ (i = x → j ≠ y)

theorem detour {g : Graph} {n x y k : Nat} (simple : Simple g n) (girth : Girth g n)
    (hx : x < n) (edge : y ∈ g x) (w : Walk (Avoid g x y) x y k) : 13 ≤ k := by
  obtain ⟨l,p,hl,start,finish,steps,inj⟩ := w.simple
  have a := (simple _ hx).2 y edge
  have pos : 2 ≤ l := by
    by_cases z : l = 0
    · subst l; exact False.elim (a.2.1 (start.symm.trans finish))
    by_cases o : l = 1
    · subst l; exact False.elim ((steps 0 (by decide)).2 start finish)
    omega
  let q := fun i => if i ≤ l then p i else x
  have eq (i) (h : i ≤ l) : q i = p i := if_pos h
  have cycle : 14 ≤ l+1 := by
    apply girth q (l+1) (by omega)
    · rw [eq 0 (by omega),start]; exact hx
    · simp [q,start,show ¬ l+1 ≤ l by omega]
    · intro i hi
      rw [eq _ (by omega)]
      by_cases last : i = l
      · subst i; rw [finish]; simpa [q,show ¬ l+1 ≤ l by omega] using a.2.2
      · rw [eq _ (by omega)]
        exact (steps i (by omega)).1
    · intro i j ij jl
      rw [eq _ (by omega),eq _ (by omega)]
      exact inj i j ij (by omega)
  omega

end GirthFourteen

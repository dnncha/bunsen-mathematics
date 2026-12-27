import Stars

namespace GirthFourteen

theorem flipArcs (r : Relation) (xs ys : List Nat) :
    arcs r xs ys = arcs (Flipped r) ys xs := by
  have add (a : Nat) (as bs : List Nat) :
      arcs (Flipped r) bs (a :: as) = (bs.filter (r a)).length + arcs (Flipped r) bs as := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [arcs,ih,arcs]
      cases h : r a b <;> simp [Flipped,h] <;> omega
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [arcs] at ih ⊢; exact ih
  | cons x xs ih => rw [arcs,add,ih]

theorem arcs_lower {r : Relation} {xs ys : List Nat} {n : Nat}
    (h : ∀ x ∈ xs, n ≤ (ys.filter (r x)).length) : n * xs.length ≤ arcs r xs ys := by
  induction xs with
  | nil => simp [arcs]
  | cons x xs ih =>
    rw [arcs, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem twoMem {xs : List Nat} {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) :
    2 ≤ xs.length := by
  have pos := List.length_pos_of_mem ((List.mem_erase_of_ne (l := xs) ne).mpr hx)
  rw [List.length_erase_of_mem hy] at pos
  omega

theorem shortList {xs : List Nat} {x y z : Nat} (hx : x ∈ xs) (hy : y ∈ xs)
    (hz : z ∈ xs) (len : xs.length ≤ 2) (ne : x ≠ z) (ne' : y ≠ z) : x = y := by
  by_cases eq : x = y
  · exact eq
  have both := twoMem ((List.mem_erase_of_ne ne).mpr hx) ((List.mem_erase_of_ne ne').mpr hy) eq
  rw [List.length_erase_of_mem hz] at both
  omega

def fiber (c : Nat → Nat) (z x : Nat) := c x == z

structure Census (s : List Nat) (c : Nat → Nat) (p b : List Nat) : Prop where
  unique : (p++b).Nodup
  centers : ∀ z, z ∈ p++b ↔ z ∈ s ∧ c z = z
  size : 2*(p.length+b.length)+b.length ≤ s.length
  pair : ∀ z ∈ p, (s.filter (fiber c z)).length ≤ 2

theorem census {g : Graph} {s : List Nat} {c : Nat → Nat}
    (h : StarMap g s c) (hs : s.Nodup) : ∃ p b, Census s c p b := by
  let centers := s.filter (fun z => c z == z)
  let pair := fun z => decide ((s.filter (fiber c z)).length ≤ 2)
  let p := centers.filter pair
  let b := centers.filter fun z => !pair z
  have perm : centers.Perm (p++b) := splitFilter _ _
  have unique := perm.nodup (hs.sublist (List.filter_sublist s))
  have mem (z : Nat) : z ∈ p++b ↔ z ∈ s ∧ c z = z := by
    rw [← perm.mem_iff]
    simp [centers]
  have low : 2 * p.length ≤ arcs (fiber c) p s := by
    apply arcs_lower
    intro z hz
    obtain ⟨sel,fix⟩ := (mem z).mp (List.mem_append.mpr (.inl hz))
    obtain ⟨y,hy,ne,cy⟩ := h.leaf z sel fix
    exact twoMem (x := y) (y := z) (by simp [fiber,hy,cy]) (by simp [fiber,sel,fix]) ne
  have high : 3 * b.length ≤ arcs (fiber c) b s := by
    apply arcs_lower
    intro z hz
    have := (List.mem_filter.mp hz).2
    simp [pair] at this
    omega
  have count : arcs (Flipped (fiber c)) s (p++b) ≤ 1*s.length := by
    apply arcs_le
    intro x _
    let l := (p++b).filter (Flipped (fiber c) x)
    have nd : l.Nodup := unique.sublist (List.filter_sublist _)
    have all (y : Nat) (hy : y ∈ l) : c x = y :=
      beq_iff_eq.mp (List.mem_filter.mp hy).2
    change l.length ≤ 1
    generalize l = v at *
    cases v with
    | nil => decide
    | cons a t =>
      cases t with
      | nil => simp
      | cons z zs =>
        have eq := (all a (by simp)).symm.trans (all z (by simp))
        exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))
  rw [← flipArcs,arcsAppend] at count
  refine ⟨p,b,unique,mem,by omega,?_⟩
  intro z hz
  exact of_decide_eq_true (List.mem_filter.mp hz).2

theorem twiceArcs {r : Relation} (sym : ∀ x y, r x y = r y x) (loop : ∀ x, r x x = false)
    (xs : List Nat) : ∃ e, 2*e = arcs r xs xs := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e+(xs.filter (r x)).length,?_⟩
    rw [arcs,arcs_swap sym xs (x::xs),arcs]
    simp [loop]
    omega

theorem doubled {r : Relation} {p b : List Nat} (q : QuotientData r p b) :
    twiceLinks r p b = arcs r (p++b) (p++b) := by
  unfold twiceLinks
  rw [arcsAppend,arcs_swap q.sym p (p++b),arcs_swap q.sym b (p++b),
    arcsAppend,arcsAppend,arcs_swap q.sym p b]
  omega

end GirthFourteen

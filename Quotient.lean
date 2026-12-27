import Std
namespace GirthFourteen

theorem squares (x y : Nat) : 2 * (x * y) ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm]
    omega
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm]
    omega

theorem mixed (m a d b e : Nat) (size : 2*(a+d+b)+b ≤ 2*m)
    (edges : 2*e + b ≤ 2*(a*(d+b)) + b*b) : 4*e + 2*b ≤ m*m := by
  have sq := squares (2*a) (2*d+b)
  have lim := Nat.mul_le_mul size size
  simp only [Nat.two_mul, Nat.mul_two, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] at sq lim edges ⊢
  omega

abbrev Relation := Nat → Nat → Bool

def arcs (r : Relation) : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: xs, ys => (ys.filter (r x)).length + arcs r xs ys

theorem arcs_split (r : Relation) (p : Nat → Bool) (xs ys : List Nat) :
    arcs r xs ys = arcs r (xs.filter p) ys + arcs r (xs.filter fun x => !p x) ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, arcs, ih] <;> omega

theorem size_split (p : Nat → Bool) (xs : List Nat) :
    xs.length = (xs.filter p).length + (xs.filter fun x => !p x).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih] <;> omega

theorem arcs_swap {r : Relation} (sym : ∀ x y, r x y = r y x) (xs ys : List Nat) :
    arcs r xs ys = arcs r ys xs := by
  have add (a : Nat) (as bs : List Nat) :
      arcs r bs (a :: as) = (bs.filter (r a)).length + arcs r bs as := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      cases h : r a b <;> simp [arcs, ih, sym b a, h] <;> omega
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [arcs] at ih ⊢; exact ih
  | cons x xs ih => rw [arcs, add, ih]

theorem arcs_le {r : Relation} {xs ys : List Nat} {n : Nat}
    (h : ∀ x ∈ xs, (ys.filter (r x)).length ≤ n) : arcs r xs ys ≤ n * xs.length := by
  induction xs with
  | nil => simp [arcs]
  | cons x xs ih =>
    rw [arcs, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (by simp [hy]))) (h x (by simp))

theorem apex (f : Nat → Nat) (xs : List Nat) (hne : xs ≠ []) :
    ∃ z ∈ xs, ∀ x ∈ xs, f x ≤ f z := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : xs = []
    · simp [h]
    obtain ⟨z,hz,hmax⟩ := ih h
    rcases Nat.le_total (f a) (f z) with le | le
    · exact ⟨z, by simp [hz], by simpa using And.intro le hmax⟩
    · exact ⟨a, by simp, by simpa using (show ∀ x ∈ xs, f x ≤ f a from
        fun x hx => Nat.le_trans (hmax x hx) le)⟩

structure QuotientData (r : Relation) (p b : List Nat) : Prop where
  sym : ∀ x y, r x y = r y x
  loopless : ∀ x, r x x = false
  triangles : ∀ z ∈ p ++ b, ∀ x ∈ p, ∀ y ∈ p, r z x = true → r z y = true → r x y = false

def twiceLinks (r : Relation) (p b : List Nat) :=
  arcs r p p + 2 * arcs r b p + arcs r b b

theorem countMixed {r : Relation} {p b : List Nat} (q : QuotientData r p b) :
    ∃ a d : List Nat, p.length = a.length + d.length ∧
      a.Sublist p ∧ d.Sublist p ∧
      twiceLinks r p b + b.length ≤ 2*(a.length*(d.length+b.length)) + b.length*b.length ∧
      arcs r p p ≤ arcs r a d + a.length*d.length := by
  by_cases h : p ++ b = []
  · simp at h
    exact ⟨[], [], by simp [h.1,h.2,twiceLinks,arcs]⟩
  obtain ⟨z,hz,hmax⟩ := apex (fun x => (p.filter (r x)).length) (p ++ b) h
  let a := p.filter (r z)
  let d := p.filter fun x => !r z x
  refine ⟨a, d, size_split (r z) p, List.filter_sublist _, List.filter_sublist _, ?_⟩
  have zero : arcs r a a ≤ 0 * a.length := by
    apply arcs_le
    intro x hx
    obtain ⟨hx, ex⟩ := List.mem_filter.mp hx
    have e : a.filter (r x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      obtain ⟨hy, ey⟩ := List.mem_filter.mp hy
      simp [q.triangles z hz x hx y hy ex ey]
    rw [e]
    exact Nat.le_refl _
  have small : arcs r d p ≤ a.length * d.length := by
    apply arcs_le
    exact fun x hx => hmax x (List.mem_append.mpr (.inl (List.mem_filter.mp hx).1))
  have cross : arcs r b p ≤ a.length * b.length := by
    apply arcs_le
    exact fun x hx => hmax x (List.mem_append.mpr (.inr hx))
  have large : arcs r b b + b.length ≤ b.length * b.length := by
    cases b with
    | nil => simp [arcs]
    | cons u us =>
      have ub : arcs r (u::us) (u::us) ≤ us.length * (u::us).length := by
        apply arcs_le
        intro x hx
        have lt := List.length_filter_lt_length_iff_exists.mpr
          (show ∃ y ∈ u::us, ¬r x y = true from ⟨x,hx,by simp [q.loopless]⟩)
        simp only [List.length_cons] at lt
        omega
      rw [List.length_cons, Nat.succ_mul]
      exact Nat.add_le_add_right ub _
  have part (xs : List Nat) : arcs r p xs = arcs r a xs + arcs r d xs :=
    arcs_split r (r z) p xs
  have pa := part a
  have pd := part d
  rw [arcs_swap q.sym p a] at pa
  rw [arcs_swap q.sym p d, arcs_swap q.sym a d] at pd
  unfold twiceLinks
  rw [part p, Nat.mul_add a.length, arcs_swap q.sym a d]
  constructor <;> omega

theorem linkBound {r : Relation} {p b : List Nat} {m e : Nat}
    (q : QuotientData r p b) (sz : 2*(p.length+b.length)+b.length ≤ 2*m)
    (links : 2*e = twiceLinks r p b) : 4*e + 2*b.length ≤ m*m := by
  obtain ⟨a,d,card,_,_,bound,_⟩ := countMixed q
  rw [card] at sz
  rw [← links] at bound
  exact mixed m a.length d.length _ e sz bound


theorem squareFloor (m : Nat) : m*m ≤ 4*(m*m/4)+1 := by
  have split : m = 2*(m/2) ∨ m = 2*(m/2)+1 := by omega
  have form : ∃ t, m*m = 4*t ∨ m*m = 4*t+1 := by
    rcases split with h | h
    · refine ⟨(m/2)*(m/2), .inl ?_⟩
      conv => lhs; rw [h]
      simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add]
      omega
    · refine ⟨(m/2)*(m/2)+(m/2), .inr ?_⟩
      conv => lhs; rw [h]
      simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  obtain ⟨t, ht⟩ := form
  omega

theorem productBound (a d : Nat) : 4*(a*d) ≤ (a+d)*(a+d) := by
  have h := squares a d
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm] at *
  omega

theorem balanced (a d : Nat) (h : (a+d)*(a+d) ≤ 4*(a*d)+1) : a ≤ d+1 := by
  by_cases e : a ≤ d+1
  · exact e
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show d+2 ≤ a by omega)
  simp only [Nat.mul_add,Nat.add_mul,Nat.two_mul,Nat.mul_two,Nat.mul_comm] at h
  omega

theorem full {r : Relation} {a d : List Nat} (h : a.length*d.length ≤ arcs r a d) :
    ∀ x ∈ a, ∀ y ∈ d, r x y = true := by
  induction a with
  | nil => simp
  | cons z zs ih =>
    rw [arcs, List.length_cons, Nat.succ_mul] at h
    have sub : arcs r zs d ≤ d.length * zs.length :=
      arcs_le fun _ _ => List.length_filter_le _ _
    rw [Nat.mul_comm] at sub
    have hz := List.length_filter_le (r z) d
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hm
    · by_cases e : r x y = true
      · exact e
      have := List.length_filter_lt_length_iff_exists.mpr
        (show ∃ u ∈ d, ¬r x u = true from ⟨y,hy,e⟩)
      omega
    · exact ih (by omega) x hm y hy

theorem equalityPartition {r : Relation} {p b : List Nat} {m : Nat}
    (q : QuotientData r p b) (sz : 2*(p.length+b.length)+b.length ≤ 2*m)
    (links : 2*(m*m/4) = twiceLinks r p b) (pos : 2 ≤ m) :
    b = [] ∧ ∃ a d : List Nat, a.Sublist p ∧ d.Sublist p ∧
      m = a.length+d.length ∧ a.length ≤ d.length+1 ∧ d.length ≤ a.length+1 ∧
      ∀ x ∈ a, ∀ y ∈ d, r x y = true := by
  have h := linkBound q sz links
  have sf := squareFloor m
  have hb : b = [] := by
    cases b with
    | nil => rfl
    | cons x xs => simp only [List.length_cons] at h; omega
  subst b
  obtain ⟨a,d,card,ha,hd,bound,second⟩ := countMixed q
  simp only [twiceLinks,arcs,List.length_nil,Nat.add_zero,Nat.mul_zero] at links bound sz
  have prod := productBound a.length d.length
  have le : a.length+d.length ≤ m := by omega
  have sq := Nat.mul_le_mul le le
  have he : m = a.length+d.length := by
    by_cases he : m ≤ a.length+d.length
    · omega
    have h1 := Nat.mul_le_mul (show a.length+d.length+1 ≤ m by omega)
      (show a.length+d.length+1 ≤ m by omega)
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h1
    have low := Nat.mul_le_mul pos pos
    by_cases empty : a.length + d.length = 0
    · rw [empty] at prod
      omega
    omega
  have left := balanced a.length d.length (by omega)
  have right := balanced d.length a.length (by rw [Nat.add_comm, Nat.mul_comm d.length]; omega)
  exact ⟨rfl,a,d,ha,hd,he,left,right,full (by omega)⟩

end GirthFourteen

import ShortRows

namespace GirthFourteen

theorem dropAtMostOne {l ws : List Nat} (sub : l ⊆ ws) (nd : l.Nodup)
    (len : 5 ≤ l.length) (size : ws.length = 6) (nz : 0 ∉ ws) :
    ∃ k ∈ 0::ws, l.Perm (ws.erase k) := by
  obtain ⟨t,p⟩ := front sub nd
  have n := p.length_eq
  rw [List.length_append] at n
  match t with
  | [] => exact ⟨0,by simp,by simpa [List.erase_of_not_mem nz] using p.symm⟩
  | [k] =>
    have h := p.trans List.perm_append_comm
    exact ⟨k,List.mem_cons_of_mem _ (h.symm.subset (by simp)),
      by simpa using (h.erase k).symm⟩
  | _::_::t => simp at n; omega

namespace Core
variable {r m : Relation} {rs cs : List Nat} {f : Nat → Nat} (h : Core r m rs cs f)

include h in
theorem columns (fr : Frame r rs cs) :
    ∃ a A k, A ∈ bases ∧ k ∈ 0::profiles A ∧
      (cs.map (code m f a)).Perm ((profiles A).erase k) := by
  obtain ⟨a,ha,b,hb,ab⟩ := twoDistinct fr.cols (Nat.le_trans (by decide) fr.width)
  let A := code m f a a
  have self : A ∈ profiles A := (h.allowed fr.cols fr.width ha hb ab).1
  have base : A ∈ bases := by
    have mem : A ∈ [0,16,32,48,64,80,96,112] := baseCode _ _ _
    revert self mem
    generalize A = z
    intro self mem
    simp at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [profiles,bases] at self ⊢
  have props : (profiles A).length = 6 ∧ 0 ∉ profiles A := by
    clear self
    revert base
    generalize A = z
    intro base
    simp [bases] at base
    rcases base with rfl | rfl | rfl <;> decide
  have sub : cs.map (code m f a) ⊆ profiles A := by
    intro w hw
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    by_cases same : a = c
    · rw [← same]; exact self
    exact (h.allowed fr.cols fr.width ha hc same).2
  obtain ⟨k,hk,p⟩ := dropAtMostOne sub
    (distinctMap fr.cols (fun _ hx _ hy => h.inject a hx hy))
    (by simpa using fr.width) props.1 props.2
  exact ⟨a,A,k,base,hk,p⟩

include h in
theorem chartOf (fr : Frame r rs cs) {a : Nat} {b : Board} (pc : (cs.map (code m f a)).Perm b.cols)
    (x : Nat → Nat) (pr : (b.rows.map x).Perm rs)
    (core : ∀ i < 4, x i = f i)
    (extra : ∀ i ∈ b.rows, 4 ≤ i → Row r m cs f a (x i) (if i = 4 then b.first else b.second)) :
    Chart r m rs cs b := by
  obtain ⟨g,pg,right,left⟩ := inverseOn pr fr.rows
  refine ⟨g,code m f a,fun i => if g i < 4 then m i a else false,fun j => m j (f 0),pg,pc,?_⟩
  intro i hi j hj
  have mem := pg.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)
  by_cases lt : g i < 4
  · have eq := (core _ lt).symm.trans (right i hi)
    have full := h.full _ lt j hj
    have d := (codeFacts m f a j).2 _ lt
    rw [eq] at full d
    simp [Board.cell,lt,d.1,d.2,turn,raw,full]
  · have row := extra _ mem (by omega)
    rw [right i hi] at row
    simpa only [Board.cell,if_neg lt] using h.rowValue row hj

def arrange (f : Nat → Nat) (i j k : Nat) := if k < 4 then f k else if k = 4 then i else j

set_option maxHeartbeats 1000000

include h in
theorem normalize (checked : bases.all tokenTest = true) (fr : Frame r rs cs) :
    ∃ A ∈ bases, ∃ b ∈ trials A, Chart r m rs cs b := by
  obtain ⟨a,A,k,base,hk,pc⟩ := h.columns fr
  let ws := (profiles A).erase k
  let src := (patterns A).filter (insideCols ws)
  have all (c) (hc : c ∈ cs) : code m f a c ∈ profiles A :=
    List.mem_of_mem_erase (pc.subset (List.mem_map.mpr ⟨c,hc,rfl⟩))
  have inTrial (b : Board) (mem : b ∈ (⟨ws,[],[]⟩ : Board) :: src.flatMap fun l =>
      ⟨ws,l,[]⟩ :: (if ws.length = 6 then (src.filter (coexist l)).map fun d => ⟨ws,l,d⟩ else [])) :
      b ∈ trials A := List.mem_flatMap.mpr ⟨k,hk,mem⟩
  obtain ⟨t,p⟩ := front (a := four f) (b := rs) (fun _ hx => (h.fourMem hx).1) h.fourNodup
  have nd := List.pairwise_append.mp (p.nodup fr.rows)
  have short (i) (hi : i ∈ t) : ∃ l ∈ src, l ≠ [] ∧ Row r m cs f a i l := by
    obtain ⟨l,hl,n,row⟩ := h.extra checked fr base all
      (p.symm.subset (List.mem_append.mpr (.inr hi))) (fun hx => nd.2.2 i hx i hi rfl)
    exact ⟨l,List.mem_filter.mpr ⟨hl,inCols row pc⟩,n,row⟩
  have size := p.length_eq
  simp [four] at size
  have order := fr.order
  have cap := fr.cap
  refine ⟨A,base,?_⟩
  match t with
  | [] =>
    refine ⟨⟨ws,[],[]⟩,inTrial _ (by simp),h.chartOf fr pc f ?_ (fun _ _ => rfl) ?_⟩
    · simpa only [List.append_nil] using p.symm
    · intro i hi le
      change i ∈ List.range 4 at hi
      exact False.elim (Nat.not_lt_of_le le (List.mem_range.mp hi))
  | [i] =>
    obtain ⟨l,hl,n,row⟩ := short i (by simp)
    refine ⟨⟨ws,l,[]⟩,inTrial _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)),
      h.chartOf fr pc (arrange f i 0) ?_ (fun _ lt => if_pos lt) ?_⟩
    · simp only [Board.rows,Board.height,if_neg n,if_pos rfl]
      exact p.symm
    · intro z hz le
      simp [Board.rows,Board.height,n] at hz
      have : z = 4 := by omega
      subst z
      exact row
  | [i,j] =>
    obtain ⟨l,hl,n,row⟩ := short i (by simp)
    obtain ⟨d,hd,o,row'⟩ := short j (by simp)
    have len : ws.length = 6 := by
      have len := pc.length_eq
      change _ = ws.length at len
      rw [List.length_map] at len
      simp at size; omega
    have check := h.bothRows row row' (p.symm.subset (by simp)) (p.symm.subset (by simp))
      (by have := nd.2.1; simpa using this)
    refine ⟨⟨ws,l,d⟩,inTrial _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,?_⟩)),
      h.chartOf fr pc (arrange f i j) ?_ (fun _ lt => if_pos lt) ?_⟩
    · rw [if_pos len]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,check⟩,rfl⟩)
    · simp only [Board.rows,Board.height,if_neg n,if_neg o]
      exact p.symm
    · intro z hz le
      simp [Board.rows,Board.height,n,o] at hz
      have : z = 4 ∨ z = 5 := by omega
      rcases this with rfl | rfl
      · exact row
      · exact row'
  | _::_::_::t => simp at size; omega

end Core
end GirthFourteen

import TenRosterPack

namespace LangtonsAnt.WidthTen

/-- Target data for the five possible east launches. The checker verifies
each selected row; the table lookup may be resolved in separate proofs. -/
structure LaunchTargets where
  t2 : Row
  t4 : Row
  t6 : Row
  t8 : Row
  t10 : Row

def LaunchTargets.at (t : LaunchTargets) (y : Int) : Row :=
  if y = 2 then t.t2 else if y = 4 then t.t4 else if y = 6 then t.t6
  else if y = 8 then t.t8 else t.t10

def LocalRule (D : Row → Prop) (r : Row) : Prop :=
  leftCheck r = true ∧ ∀ y ∈ launches, ∃ f t, D t ∧ rightCheck f r t y = true

def localCheck (k : Nat) (r : Row) (t : LaunchTargets) : Bool :=
  leftCheck r && launches.all (fun y => fastRightCheck k r (t.at y) y)

theorem localRule_of_check {D : Row → Prop} {r : Row} {t : LaunchTargets} {k : Nat}
    (h : localCheck k r t = true)
    (h₂ : D t.t2) (h₄ : D t.t4) (h₆ : D t.t6) (h₈ : D t.t8) (h₁₀ : D t.t10) :
    LocalRule D r := by
  simp only [localCheck,Bool.and_eq_true,List.all_eq_true] at h
  refine ⟨h.1,fun y hy => ⟨2*k+1,t.at y,?_,?_⟩⟩
  · simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> simp [LaunchTargets.at, h₂,h₄,h₆,h₈,h₁₀]
  · have hpos : 0 ≤ y := by
      simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
      omega
    exact (fastRightCheck_eq hpos) ▸ h.2 y hy

def CheckedRange (rows : Nat → Row) (n lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → LocalRule (RowAt rows n) (rows i)

theorem CheckedRange.combine {rows : Nat → Row} {n lo m hi : Nat}
    (h₁ : CheckedRange rows n lo m) (h₂ : CheckedRange rows n m hi) : CheckedRange rows n lo hi :=
  fun i hlo hhi => if h : i < m then h₁ i hlo h else h₂ i (by omega) hhi

theorem roster_of_local_ranges {rows : Nat → Row} {n : Nat}
    (hn : 0 < n) (hz : (rows 0).z = 0) (h0 : (rows 0).l.w.testBit 0 = true)
    (h : CheckedRange rows n 0 n) : Roster (RowAt rows n) := by
  refine ⟨⟨rows 0,⟨0,hn,rfl⟩,hz,h0⟩,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact (h i (by omega) hi).1
  · rintro _ ⟨i,hi,rfl⟩ y hy
    exact (h i (by omega) hi).2 y hy

#print axioms localRule_of_check
#print axioms roster_of_local_ranges

end LangtonsAnt.WidthTen

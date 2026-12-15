import RibbonRawScan

/-!
# Historical signed edges with their arrival and departure clocks

A record at departure tick t places the head on the corresponding
signed edge at t+1. Conversely an arrival beyond that edge forces a
record. The initial envelope need not be tight.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

variable {s : State} {q : Direction} {a b c d : Int} {t i : Nat}

/-- Signed historical front along one compass direction. -/
def front (s : State) (a b c d : Int) (q : Direction) : Nat → Int :=
  edge (fun i => along q (run s i).pos)
    (match q with | .east => b | .west => -a | .north => d | .south => -c)

theorem front_head (s : State) (a b c d : Int) (q : Direction) (t : Nat) :
    along q (run s t).pos ≤ front s a b c d q t := edge_ge _ _ t

theorem front_step (s : State) (a b c d : Int) (q : Direction) (t : Nat) :
    front s a b c d q (t+1)=max (front s a b c d q t) (along q (run s (t+1)).pos) := by
  unfold front;rw [edge]

theorem grows (h : front s a b c d q t < along q (run s (t+1)).pos) :
    (run s (t+1)).dir=q := by
  have hu := Int.lt_of_le_of_lt (front_head _ _ _ _ _ _ _ ) h
  have hh : (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl
  rw [hh] at hu
  cases q <;> cases he : (run s (t+1)).dir <;> rw [he] at hu <;>
    simp only [along,move] at hu <;> first | rfl | omega

private theorem vertical (s : State) (t : Nat) :
    (run (rotateState .east s) t).pos.1=(run s t).pos.2 := by rw [rotate_run];rfl

theorem mark :
    record s a b c d t=true ↔ ∃ q, front s a b c d q t < along q (run s (t+1)).pos := by
  rw [record,Bool.or_eq_true,newColumn,newColumn,decide_eq_true_eq,decide_eq_true_eq]
  simp only [eastEnd,westEnd,vertical]
  constructor
  · rintro ((hw|he)|(hs|hn))
    · exact ⟨.west,by simp only [front,along];omega⟩
    · exact ⟨.east,he⟩
    · exact ⟨.south,by simp only [front,along];omega⟩
    exact ⟨.north,hn⟩
  rintro ⟨q,hq⟩
  cases q <;> simp only [front,along] at hq <;> omega

theorem marked (h : record s a b c d t=true) :
    front s a b c d (run s (t+1)).dir (t+1)=along (run s (t+1)).dir (run s (t+1)).pos := by
  obtain ⟨q,hq⟩ := mark.mp h
  rw [grows hq,front_step];omega

theorem stays (h : ∀ j<i, (run s (t+j+1)).dir=q → record s a b c d (t+j)=false) :
    front s a b c d q (t+i)=front s a b c d q t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := ih (fun j hj => h j (by omega))
    rw [←Nat.add_assoc,front_step,←he]
    apply Classical.byContradiction;intro ha
    have hz : front s a b c d q (t+i) < along q (run s (t+i+1)).pos := by omega
    have hx := h i (by omega) (grows hz)
    rw [mark.mpr ⟨q,hz⟩] at hx
    contradiction

theorem over (h : ∀ j<i, along q (run s (t+j+1)).pos ≤ front s a b c d q t)
    (hu : front s a b c d q t < along q (run s (t+i+1)).pos) :
    record s a b c d (t+i)=true := by
  have hh : front s a b c d q (t+i)=front s a b c d q t := by
    clear hu
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [←Nat.add_assoc,front_step,ih (fun j hj => h j (by omega))]
      have := h i (by omega)
      omega
  exact mark.mpr ⟨q,hh.symm ▸ hu⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.front_head
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.front_step
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.grows
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.mark
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.marked
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.stays
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Raw.over

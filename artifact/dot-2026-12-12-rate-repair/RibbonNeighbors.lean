import RibbonParity

/-!
# The two neighbors of a possible flipped bit

Inside a 611-bit panel whose initial relative phase is 14, offsets
90 through 553 form the potential 464-bit trigger. Each interior
offset has two strict neighbors on its own parity. If the offset
is a mark, its deletion would leave a gap of 104. If not, its
insertion would split a gap that is two modulo four.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

structure Bracket (i l r : Nat) : Prop where
  lower : l<i
  upper : i<r
  bound : r<611
  back : i-l≤94
  ahead : r-i≤94
  reach : r-l≤104
  leftParity : l%2=i%2
  rightParity : i%2=r%2
  leftMark : beat (14+l)
  rightMark : beat (14+r)
  scale : (beat (14+i) → r-l=104) ∧ (¬beat (14+i) → (r-l)%4=2)
  clear : ∀ j, l<j → j<r → j%2=i%2 → j≠i → ¬beat (14+j)

private theorem marks (i : Nat) :
    beat (14+i) ↔ i%104=0 ∨ i%104=33 ∨ i%104=43 ∨ i%104=90 := by
  unfold beat;omega

set_option maxHeartbeats 1200000 in
theorem neighbors (i : Nat) (hl : 90≤i) (hu : i≤553) : ∃ l r, Bracket i l r := by
  let x := 104*(i/104)
  have hx : x+i%104=i := Nat.div_add_mod _ _
  rcases show
      i%104=0 ∨ i%104=90 ∨
      i%2=0 ∧ 0<i%104 ∧ i%104<90 ∨ i%2=0 ∧ 90<i%104 ∨
      i%104=33 ∨ i%104=43 ∨
      i%2=1 ∧ i%104<33 ∨ i%2=1 ∧ 33<i%104 ∧ i%104<43 ∨ i%2=1 ∧ 43<i%104
      by omega with h|h|h|h|h|h|h|h|h
  · refine ⟨x-14,x+90,?_⟩
    constructor <;> first | omega | (simp only [marks]; intros; omega)
  · refine ⟨x,x+104,?_⟩
    constructor <;> first | omega | (simp only [marks]; intros; omega)
  · refine ⟨x,x+90,?_⟩
    constructor <;> first | omega | (simp only [marks]; intros; omega)
  · refine ⟨x+90,x+104,?_⟩
    constructor <;> first | omega | (simp only [marks]; intros; omega)
  · refine ⟨x-61,x+43,?_⟩
    constructor <;> first | omega | (simp only [marks]; intros; omega)
  · refine ⟨x+33,x+137,?_⟩
    constructor <;> first | omega | (simp only [marks]; intros; omega)
  · refine ⟨x-61,x+33,?_⟩
    constructor <;> first | omega | (simp only [marks]; intros; omega)
  · refine ⟨x+33,x+43,?_⟩
    constructor <;> first | omega | (simp only [marks]; intros; omega)
  refine ⟨x+43,x+137,?_⟩
  constructor <;> first | omega | (simp only [marks]; intros; omega)

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.neighbors

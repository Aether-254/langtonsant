import TipPrimitive

/-!
# Canonical eastern-arrival seeds and a checked inverse for triangular packing
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

/-- The boundary x=0 itself is white. No pixels lie off the strict triangle,
even if w has bits above its intended range. -/
def pixel (m w : Nat) (p : Point) : Bool :=
  if p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 - p.1 ≤ ↑m then
    w.testBit ((triangle m).idxOf ((-p.1).toNat, p.2.toNat))
  else false

/-- A new initial view. Its rectangle need not equal the translated historical
rectangle from which the launch and the bits will be taken. -/
def seed (m d w : Nat) : View :=
  ⟨{ pos := (0,d), dir := .east, board := pixel m w }, -↑m, 0, 0, ↑m⟩

theorem legit_seed (m d w : Nat) : (seed m d w).Legit := by
  intro p h
  change pixel m w p=true at h
  unfold pixel at h
  split at h
  · change (-↑m≤p.1 ∧ p.1≤0) ∧ (0≤p.2 ∧ p.2≤↑m)
    omega
  contradiction

theorem read_pack {α : Type} [BEq α] [LawfulBEq α] {p : α}
    (f : α → Bool) {ps : List α} (hp : p ∈ ps) :
    (pack f ps).testBit (ps.idxOf p)=f p := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    rw [List.idxOf_cons]
    split
    · next he =>
        have := beq_iff_eq.mp he
        subst a
        rw [pack,Nat.testBit_zero]
        cases f p <;> simp <;> omega
    next he =>
      rw [pack,Nat.testBit_succ,show (2*pack f ps+(if f a then 1 else 0))/2=pack f ps by
        split <;> omega]
      exact ih ((List.mem_cons.mp hp).resolve_left (by intro e;exact he (beq_iff_eq.mpr e.symm)))

def crop (m : Nat) (s : State) (X Y : Int) := pack (slice s X Y) (triangle m)

variable {m : Nat} {s : State} {X Y : Int}

theorem pixel_exact (h : Interval m false s X Y) (p : Point) (hq : p.2 - p.1 ≤ ↑m) :
    pixel m (crop m s X Y) p=s.board (X+p.1,Y+p.2) := by
  unfold pixel
  split
  · next hh =>
      unfold crop
      rw [read_pack _ (inside (by omega) (by omega))]
      simp only [slice]
      rw [show X-↑(-p.1).toNat=X+p.1 by omega,show Y+↑p.2.toNat=Y+p.2 by omega]
  exact (outside h _ (by dsimp only;omega)).symm

theorem eastern_index (h : Interval m false s X Y) (hm : 0<m) :
    ∃ i<(m+1)/2, s.pos=(X,Y+↑(m-2*i)) := by
  obtain ⟨d,hd,hp⟩ := h.lag hm
  simp only [allowed,launchPoint,Bool.false_eq_true,ite_false] at hd hp
  exact ⟨(m-d)/2,by omega,by rw [show m-2*((m-d)/2)=d by omega];exact hp⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.legit_seed
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.read_pack
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.pixel_exact
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.eastern_index

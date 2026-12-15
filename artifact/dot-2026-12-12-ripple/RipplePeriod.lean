import RippleBit
import ReadTail

/-!
# Exact periods of the position bit

A read period P translates the pose. For this to be a period of the
raw position bit rather than just its two-step difference, the drift
must be even in both coordinates and have coordinate sum divisible by
four. Doubling a translating period always suffices.
-/
namespace LangtonsAnt.Ripple
variable {s : State} {T P : Nat} {v : Point}

def Preserves (v : Point) := v.1%2=0 ∧ v.2%2=0 ∧ (v.1+v.2)%4=0

private def value (p : Point) := (p.1+1)/2+p.2/2

private theorem mark_eq (p q : Point) : mark p = mark q ↔ (value p-value q)%2=0 := by
  change decide (value p%2=1)=decide (value q%2=1) ↔ _
  simp only [decide_eq_decide]
  omega

theorem mark_add (hp : Point) (h : Preserves v) :
    mark (hp.1+v.1,hp.2+v.2) = mark hp := by
  rw [mark_eq]
  unfold value
  unfold Preserves at h
  omega

theorem detect (p : Point) (d : Direction) (he : v.1%2=v.2%2)
    (ha : mark (p.1+v.1,p.2+v.2)=mark p)
    (hb : mark ((move p d).1+v.1,(move p d).2+v.2)=mark (move p d)) :
    Preserves v := by
  rw [mark_eq] at ha hb
  unfold value at ha hb
  unfold Preserves
  cases d <;> simp only [move] at hb <;> omega

theorem parity (h : HighwayFrom s T P v) : v.1%2=v.2%2 := by
  have he := (axisParity_run s (T+P)).trans (axisParity_run s T).symm
  obtain ⟨hp,hd⟩ := h T (Nat.le_refl T)
  unfold axisParity at he
  rw [hp,hd] at he
  unfold weight at he
  omega

/-- A translated heading at phase n+1 locates the previous position,
    even if the incoming heading at phase n was not yet periodic. -/
theorem back (h : HighwayFrom s (T+1) P v) {n : Nat} (hn : T≤n) :
    (run s (n+P)).pos = ((run s n).pos.1+v.1,(run s n).pos.2+v.2) := by
  obtain ⟨hp,hd⟩ := h (n+1) (by omega)
  rw [show n+1+P=n+P+1 by omega] at hp hd
  change move (run s (n+P)).pos (run s (n+P+1)).dir =
    ((move (run s n).pos (run s (n+1)).dir).1+v.1,
     (move (run s n).pos (run s (n+1)).dir).2+v.2) at hp
  rw [hd] at hp
  cases he : (run s (n+1)).dir <;> rw [he] at hp <;>
    apply Prod.ext <;> simp only [move,Prod.mk.injEq] at hp ⊢ <;> omega

theorem translates (h : Periodic (signal s) T P) : ∃ v, HighwayFrom s (T+1) P v :=
  highwayFrom_iff_reads.mpr (reads h)

theorem preserves_iff (h : HighwayFrom s (T+1) P v) :
    Periodic (signal s) T P ↔ Preserves v := by
  constructor
  · intro hs
    have eq (i : Nat) (hi : T≤i) :
        mark ((run s i).pos.1+v.1,(run s i).pos.2+v.2)=mark (run s i).pos := by
      rw [← back h hi]
      exact hs i hi
    exact detect (run s T).pos (run s (T+1)).dir (parity h)
      (eq T (Nat.le_refl T)) (eq (T+1) (by omega))
  · intro hv n hn
    rw [signal,back h hn]
    exact mark_add _ hv

theorem period_iff :
    Periodic (signal s) T P ↔ ∃ v, HighwayFrom s (T+1) P v ∧ Preserves v := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := translates h
    exact ⟨v,hv,(preserves_iff hv).mp h⟩
  · rintro ⟨v,hv,hp⟩
    exact (preserves_iff hv).mpr hp

theorem twice (h : HighwayFrom s (T+1) P v) : Periodic (signal s) T (2*P) := by
  apply period_iff.mpr
  refine ⟨(2*v.1,2*v.2),?_,?_⟩
  · intro n hn
    rw [show n+2*P=n+P+P by omega]
    obtain ⟨hp,hd⟩ := h n hn
    obtain ⟨hp',hd'⟩ := h (n+P) (by omega)
    rw [hp',hd',hp,hd]
    exact ⟨Prod.ext (by dsimp;omega) (by dsimp;omega),rfl⟩
  · have := parity h
    unfold Preserves
    omega

theorem delta_period_iff :
    Periodic (delta (signal s)) T P ↔ ∃ v, HighwayFrom s (T+1) P v := by
  rw [delta_iff,highwayFrom_iff_reads]
  rfl

end LangtonsAnt.Ripple

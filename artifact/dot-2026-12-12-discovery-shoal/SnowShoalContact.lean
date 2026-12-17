import SnowShoalRate
import SnowCape

/-!
# Exact offsets on clean windows, over varying finite seeds

The omitted next mark lets the same line realize a pair
of triples starting immediately after its last fresh mark.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal
open Ink Survey Rail Late Ratchet

variable {B M C : Nat}

theorem line_clean (hb : 0<B) : Clean (evenLine B).toState (8*B+5) := by
  refine ⟨by omega,?_,?_⟩
  · intro t ht hf
    apply Bool.eq_false_iff.mpr
    intro hr
    obtain ⟨j,hj,he⟩ := on_line.mp (hf.ink.symm.trans hr)
    have hx := (Cape.block (Nat.le_of_lt hj)).2.2.1
    rw [show -2*(j:Int)-2=0-2*(j:Int)-2 by omega] at hx
    exact hf _ (by omega : 8*j+12<t) (hx.trans he)
  intro t ht hn
  apply Classical.byContradiction
  intro he
  apply hn
  intro i hi hp
  cases i with
  | zero =>
    have hx : (run (evenLine B).toState 8).pos=(evenLine B).toState.pos :=
      (Cape.ready (Nat.zero_le B)).1.pose.1
    exact he ⟨7,by omega,hx.trans hp⟩
  | succ k => exact he ⟨k,hi,hp⟩

theorem pair_contact (hb : 0<B) :
    gain (evenLine B).toState (8*B+5) 8=6 := by
  have hl := (Cape.block (show B-1≤B by omega)).2.1
  rw [show 8*(B-1)+13=8*B+5 by omega] at hl
  have hu := (Cape.contact B).2.2.1
  unfold gain
  rw [show 8*B+5+8=8*B+13 by omega,hl,hu]
  omega

theorem cofinal (M : Nat) :
    ∃ (f : FiniteState) (T : Nat), f.black.Nodup ∧ f.black.length=M+1 ∧ M≤T ∧
      Clean f.toState T ∧ gain f.toState T 8=6 := by
  obtain ⟨hd,hb,_⟩ := even (M+1)
  exact ⟨evenLine (M+1),8*(M+1)+5,hd,hb,by omega,line_clean (by omega),
    pair_contact (by omega)⟩

theorem sharp :
    (∀ (s : State) T n, FiniteSupport s.board → M≤T → Clean s T →
      9*gain s T n≤5*n+C) ↔ 14≤C := by
  constructor
  · intro h
    obtain ⟨f,T,_,_,ht,hc,hv⟩ := cofinal M
    have := h _ T 8 f.finiteSupport ht hc
    omega
  intro hc s T n _ _ h
  have := rate h n
  omega

#print axioms line_clean
#print axioms pair_contact
#print axioms cofinal
#print axioms sharp
end LangtonsAnt.Oblique.Clock.Snow.Wake.Shoal

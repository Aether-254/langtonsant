import RampCore
import TenCrossing

/-!
# Two forced rim motifs

The peak is a first record. Its southeast predecessor alternative is
therefore impossible. Its overlapping pair of loops has one additional
black read: a white turn would enter another singly visited top site
from the wrong side. The compulsory low witness 24 columns to the west
already obeys the dual square criterion.
-/
namespace LangtonsAnt.Oblique.Ramp
open Meridian DiagonalStrip WidthTen

variable {s : State} {a b W k N i : Nat} {B : Int} {p : Point}

theorem Edge.rim (h : Edge a b W k) (hp : linear a b p+k=B+W) :
    Rim a b (B+W) p := by
  have := h.short
  have := h.tall
  unfold Rim
  omega

theorem Edge.exit_black (h : Edge a b W k) (ht : Tube s 0 a b B W)
    (hp : linear a b p+k=B+W) (hc : ∀ q : Point, p.1-2≤q.1 → Fresh s q)
    (hi : (run s i).pos=p) (hd : Double s i .east) :
    readColor s (i+4)=true := by
  obtain ⟨u,hu,he⟩ := east_before (hc p (by omega)).1 hi hd.first.enter
  have hx : (run s (i+3)).pos=move p .west := by
    have hh := hd.second.closed
    rw [show i+1-2=u by omega] at hh
    exact hh.trans he
  have hw : (run s (i+4)).dir=.west := by
    have hdir : (run s (i+3)).dir=.north := hd.second.exit
    rw [depart s (i+3),hd.finish,hdir];rfl
  have hy : (run s (i+4)).pos=move (move p .west) .west := by
    rw [arrive s (i+3),hw,hx]
  cases hv : readColor s (i+4) with
  | true => rfl
  | false =>
    have hn : (run s (i+5)).dir=.north := by rw [depart s (i+4),hv,hw];rfl
    have hq : (run s (i+5)).pos=move (move (move p .west) .west) .north := by
      rw [arrive s (i+4),hn,hy]
    have htop : Top a b (B+W) (move (move (move p .west) .west) .north) := by
      simp only [Top,lin_north,lin_west]
      have := h.short
      omega
    have := (htop.white (fun j => (ht j (Nat.zero_le _)).2)
      (hc _ (by simp only [move];omega)) hq).1
    rw [hn] at this
    contradiction

/-- Actual visits, a width-24 witness separation, first-passage
chronology, and the seven colour reads at the peak. -/
theorem Edge.motifs (h : Edge a b W k) (ht : Tube s 0 a b B W)
    (hp : linear a b p+k=B+W) (ha : (weight p+1)%2=axisParity s)
    (h₀ : s.pos.1<p.1-26) (hf : ∀ q : Point, p.1-25≤q.1 → s.board q=false)
    (hr : p.1≤(run s N).pos.1) :
    ∃ j m i, j<m ∧ m<i ∧ i≤N ∧ (run s j).pos=partner p ∧
      (run s m).pos.1=p.1-1 ∧ (run s i).pos=p ∧
      (∀ t, t<m → (run s t).pos.1<p.1-1) ∧ (∀ t, t<i → (run s t).pos.1<p.1) ∧
      Choice s j .west ∧ Double s i .east ∧ readColor s (i+4)=true := by
  obtain ⟨j,m,i,hjm,hmi,hi,hj,hm,hp',hml,hil⟩ := h.pair ht hp ha (by omega) hf hr
  have fresh (q : Point) (hx : p.1-25≤q.1) : Fresh s q := by
    refine ⟨?_,hf q hx⟩
    intro he
    rw [he] at h₀
    omega
  have hi₀ : 3≤i := by have := crossing_displacement s i;rw [hp'] at this;omega
  have hj₀ : 3≤j := by
    have := crossing_displacement s j
    rw [hj] at this
    simp only [partner] at this
    omega
  have hlow : Choice s j .west := by
    apply floor_options (a:=a) (b:=b) (B:=B) (fun u => (ht u (Nat.zero_le _)).1)
      _ hj₀
    · rw [hj,partner_linear h.shallow]
      have := h.span
      have := h.tall
      have := h.short
      omega
    · rw [hj]
      intro q hx _
      exact fresh _ (by simp only [partner] at hx;omega)
  have hd : Double s i .east := by
    rcases (h.rim hp).options (fun u => (ht u (Nat.zero_le _)).2)
      (fun q hx _ => fresh q (by omega)) hp' hi₀ with hd | ⟨v,hv,he⟩
    · exact hd
    have := hil v (by omega)
    rw [he] at this
    simp only [move] at this
    omega
  exact ⟨j,m,i,hjm,hmi,hi,hj,hm,hp',hml,hil,hlow,hd,
    h.exit_black ht hp (fun q hx => fresh q (by omega)) hp' hd⟩

#print axioms Edge.exit_black
#print axioms Edge.motifs
end LangtonsAnt.Oblique.Ramp

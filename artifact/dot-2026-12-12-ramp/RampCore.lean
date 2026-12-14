import MeridianDouble
import GapPrice

/-!
# Compulsory record pairs on shallow tubes

The width-thirteen detector is applied twice, in adjacent windows.
First the rightmost roof exception is forced at a fresh record. Then
the leftmost floor exception of the preceding window must already have
been visited. The argument concerns actual visits, not possible ranks.
-/
namespace LangtonsAnt.Oblique.Ramp
open Meridian DiagonalStrip WidthTen

variable {s : State} {a b W k N i : Nat} {B : Int} {p q : Point}

structure Edge (a b W k : Nat) : Prop where
  short : k<b-a
  tall : 3*(b-a)≤b
  span : W+23*(b-a)<16*b+k

def partner (p : Point) : Point := (p.1-24,p.2+8)

theorem Edge.shallow (h : Edge a b W k) : a<b := by have := h.short;omega

theorem Edge.positive (h : Edge a b W k) : 0<a := by
  have := h.short;have := h.tall;omega

theorem reframe (hab : a<b) (p : Point) :
    linear a b p=(b:Int)*weight p-((b-a:Nat):Int)*p.1 := by
  have hc : ((b-a:Nat):Int)=(b:Int)-a := by omega
  simp only [linear,weight,hc,Int.mul_add,Int.sub_mul]
  omega

theorem partner_weight (p : Point) : weight (partner p)=weight p-16 := by
  simp only [partner,weight];omega

theorem partner_linear (hab : a<b) (p : Point) :
    linear a b (partner p)=linear a b p-16*b+24*((b-a:Nat):Int) := by
  rw [reframe hab, reframe hab p,partner_weight]
  change (b:Int)*(weight p-16)-((b-a:Nat):Int)*(p.1-24)=_
  rw [Int.mul_sub,Int.mul_sub,Int.mul_comm _ 16,Int.mul_comm _ 24]
  omega

theorem Edge.guard (h : Edge a b W k) (hp : linear a b p+k=B+W)
    (hq : B≤linear a b q ∧ linear a b q≤B+W) :
    (p.1-23≤q.1 → weight p-15≤weight q) ∧
    (p.1-24≤q.1 → q≠partner p → weight p-15≤weight q) ∧
    (q.1≤p.1 → q≠p → weight q≤weight p-1) := by
  let c : Int := ↑(b-a : Nat)
  have hc : 0≤c := by unfold c;omega
  have hs : (k:Int)<c := by unfold c;have := h.short;omega
  have hu : 3*c≤b := by unfold c;have := h.tall;omega
  have hw : (W:Int)+23*c<16*b+k := by unfold c;have := h.span;omega
  rw [reframe h.shallow] at hp hq
  change (b:Int)*weight p-c*p.1+k=B+W at hp
  change B≤(b:Int)*weight q-c*q.1 ∧ (b:Int)*weight q-c*q.1≤B+W at hq
  have low (hx : p.1-23≤q.1) : weight p-15≤weight q := by
    by_cases hv : weight q≤weight p-16
    · have h₁ := Int.mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg b)
      have h₂ := Int.mul_le_mul_of_nonneg_left hx hc
      rw [Int.mul_sub,Int.mul_comm _ 16] at h₁
      rw [Int.mul_sub,Int.mul_comm c 23] at h₂
      omega
    · omega
  refine ⟨low,?_,?_⟩
  · intro hx hn
    by_cases hx' : p.1-23≤q.1
    · exact low hx'
    have he : q.1=p.1-24 := by omega
    have hmin : weight p-16≤weight q := by
      by_cases hv : weight q≤weight p-17
      · have h₁ := Int.mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg b)
        rw [Int.mul_sub,Int.mul_comm _ 17] at h₁
        rw [he,Int.mul_sub c,Int.mul_comm c 24] at hq
        omega
      · omega
    by_cases hh : weight p-16=weight q
    · exact (hn (Prod.ext he (by unfold weight at hh;simp only [partner];omega))).elim
    · omega
  · intro hx hn
    by_cases hv : weight p≤weight q
    · have h₁ := Int.mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg b)
      have h₂ := Int.mul_le_mul_of_nonneg_left hx hc
      have he : q.1=p.1 := by
        by_cases hu' : q.1+1≤p.1
        · have hd := Int.mul_le_mul_of_nonneg_left hu' hc
          rw [Int.mul_add,Int.mul_one] at hd
          omega
        · omega
      by_cases hv' : weight p+1≤weight q
      · have hd := Int.mul_le_mul_of_nonneg_left hv' (Int.natCast_nonneg b)
        rw [Int.mul_add,Int.mul_one] at hd
        omega
      · exact (hn (Prod.ext he (by unfold weight at hv hv';omega))).elim
    · omega

private theorem no_capture (h : Edge a b W k) (ht : Tube s 0 a b B W)
    {X Y : Int} (h₀ : s.pos.1<X-5) (hf : ∀ q : Point, X-5≤q.1 → s.board q=false)
    (ha : Y%2=axisParity s)
    (hl : ∀ i, i≤N → X-6≤(run s i).pos.1 → (run s i).pos.1≤X+11 →
      Y≤weight (run s i).pos)
    (hu : ∀ i, i≤N → X≤(run s i).pos.1 → (run s i).pos.1≤X+17 →
      weight (run s i).pos≤Y+14)
    (hr : X+17≤(run s N).pos.1) : False := by
  obtain ⟨j,_,hseed⟩ := Gap.finite h₀ hf ha hl hu hr
  obtain ⟨t,hs⟩ := Subband.embedded_standard hseed
  have hn := Test.not_standard_of_unequal ht h.positive (by have := h.shallow;omega)
    (by have := h.shallow;omega)
  exact hn ⟨j+t,_,⟨.inl rfl,.inr rfl⟩,standard_of_suffix hs⟩

/-- The witness at the low end lies exactly 24 columns to the west.
It precedes even the first record one column west of the peak. -/
theorem Edge.pair (h : Edge a b W k) (ht : Tube s 0 a b B W)
    (hp : linear a b p+k=B+W) (ha : (weight p+1)%2=axisParity s)
    (h₀ : s.pos.1<p.1-25) (hf : ∀ q : Point, p.1-25≤q.1 → s.board q=false)
    (hr : p.1≤(run s N).pos.1) :
    ∃ j m i, j<m ∧ m<i ∧ i≤N ∧ (run s j).pos=partner p ∧
      (run s m).pos.1=p.1-1 ∧ (run s i).pos=p ∧
      (∀ t, t<m → (run s t).pos.1<p.1-1) ∧ ∀ t, t<i → (run s t).pos.1<p.1 := by
  have hg (u : Nat) := h.guard hp (ht u (Nat.zero_le _))
  obtain ⟨i,hi,hx,_,hm⟩ := Gap.first_edge (s:=s) (X:=p.1-17) (N:=N)
    (by omega) (by omega)
  rw [show p.1-17+17=p.1 by omega] at hx hm
  have he : (run s i).pos=p := by
    apply Classical.byContradiction
    intro hn
    apply no_capture (X:=p.1-17) (Y:=weight p-15) (N:=i) h ht (by omega)
      (fun q hq => hf q (by omega)) (by omega)
      (fun t _ hx _ => (hg t).1 (by omega)) _ (by omega)
    intro t hti _ hu
    have hn' : (run s t).pos≠p := by
      by_cases hy : t=i
      · rwa [hy]
      · intro hz;have := hm t (by omega);rw [hz] at this;omega
    have := (hg t).2.2 (by omega) hn'
    omega
  obtain ⟨m,hmi,hx',_,hm'⟩ := Gap.first_edge (s:=s) (X:=p.1-18) (N:=i)
    (by omega) (by omega)
  rw [show p.1-18+17=p.1-1 by omega] at hx' hm'
  have hlt : m<i := by
    by_cases hm : m=i
    · rw [hm] at hx';omega
    · omega
  have hw : ∃ j, j<m ∧ (run s j).pos=partner p := by
    apply Classical.byContradiction
    intro hn
    apply no_capture (X:=p.1-18) (Y:=weight p-15) (N:=m) h ht (by omega)
      (fun q hq => hf q (by omega)) (by omega) _ _ (by omega)
    · intro t htm hl _
      apply (hg t).2.1 (by omega)
      intro hz
      have hlt' : t<m := by
        by_cases hy : t=m
        · rw [hy] at hz;rw [hz] at hx';simp only [partner] at hx';omega
        · omega
      exact hn ⟨t,hlt',hz⟩
    · intro t _ _ hu
      have hz : (run s t).pos≠p := by intro he;rw [he] at hu;omega
      have := (hg t).2.2 (by omega) hz
      omega
  obtain ⟨j,hj,hj'⟩ := hw
  exact ⟨j,m,i,hj,hlt,hi,hj',hx',he,hm',hm⟩

#print axioms Edge.guard
#print axioms Edge.pair
end LangtonsAnt.Oblique.Ramp

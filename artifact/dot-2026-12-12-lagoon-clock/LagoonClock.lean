import LagoonCertified
import WideTwinBridge

/-! The two-lane sixfold seam ledger as a charge inequality between
arbitrary odd prefix cuts, on either edge of a diagonal strip. -/
namespace LangtonsAnt.RankPorts.WideWord
open OddTransit

theorem complementary_mass (w : WideWord) (s : Bool) {d n : Nat}
    (he : d+n=w.span) : w.mass s d+w.mass (!s) n=w.P/2 := by
  have h₀ := w.cost_split s he false
  have h₁ := w.cost_split s he true
  have hp := w.period
  have hp0 := w.pos
  simp only [Bool.not_true,Bool.not_false] at h₀ h₁
  unfold mass
  cases s <;> simp [money] at h₀ h₁ ⊢ <;> omega

private theorem bottom_incidence (w : WideWord) : Flint.Incidence w.P w.read (w.mass false) := by
  have hS : (w.span : Int)=layerWidth w.P w.read := w.span_cast
  obtain ⟨u,hp,hr,_,_,_⟩ := TwinWall.choose w.ok w.drift true 0 (by rw [←hS];omega)
  have hu := u.incidence
  have he : u.mass false=w.mass false := by
    funext j
    rw [u.mass_charge,w.mass_twin_charge,hp,hr]
  rw [hp,hr,he] at hu
  exact hu

theorem lower_sixfold_gap (w : WideWord) {d n : Nat}
    (hd : 1≤d) (hle : d≤n) (hn : n≤w.span) (ha : d%2=1) (hb : n%2=1) :
    w.mass false d+3*(n-d)≤w.mass false n+4 := by
  have hS : (w.span : Int)=layerWidth w.P w.read := w.span_cast
  have hmass := w.complementary_mass false (d:=n) (n:=w.span-n) (by omega)
  simp only [Bool.not_false] at hmass
  have hP := w.period
  have hs := Lagoon.splice w.ok w.drift (w.bottom_incidence)
    (d:=d) (n:=n) (a:=w.mass false d) (c:=w.mass true (w.span-n))
    hd hle (by omega) ha hb (Nat.le_refl _) (by omega)
  omega

theorem sixfold_gap (w : WideWord) (s : Bool) {d n : Nat}
    (hd : 1≤d) (hle : d≤n) (hn : n<w.span) (ha : d%2=1) (hb : n%2=1) :
    w.mass s d+3*(n-d)≤w.mass s n+4 := by
  cases s
  · exact w.lower_sixfold_gap hd hle (by omega) ha hb
  · have hspan := w.span_even
    have g := w.lower_sixfold_gap (d:=w.span-n) (n:=w.span-d)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have h₀ := w.complementary_mass true (d:=d) (n:=w.span-d) (by omega)
    have h₁ := w.complementary_mass true (d:=n) (n:=w.span-n) (by omega)
    simp only [Bool.not_true] at h₀ h₁
    omega

#print axioms complementary_mass
#print axioms lower_sixfold_gap
#print axioms sixfold_gap
end LangtonsAnt.RankPorts.WideWord

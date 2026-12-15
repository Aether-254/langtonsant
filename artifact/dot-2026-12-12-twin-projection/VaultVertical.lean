import VaultPartner
import VaultTwo

/-!
# Flat incidences for a turning path, in any nonzero drift

A lift uses just one coordinate. Every vertex is incident to a
vertical and a horizontal edge, including across phase zero by the
heading closure. One of these edges preserves that coordinate.
-/
namespace LangtonsAnt.RankPorts.Vault.Wall
variable (w : Wall) {r : Nat → Bool} {v : Point}

private theorem flat (r : Nat → Bool) (v : Point) {a : Nat}
    (he : (outDir r a).horizontal=decide (v.1=0)) :
    Drift.lift v (wordPos r (a+1)) = Drift.lift v (wordPos r a) := by
  rw [show wordPos r (a+1)=move (wordPos r a) (outDir r a) by rfl]
  cases hd : outDir r a <;> by_cases hz : v.1=0 <;>
    simp [Drift.lift,hz,move,hd,Direction.horizontal] at he ⊢

private theorem turns (r : Nat → Bool) (i : Nat) :
    (outDir r i).horizontal = !(inDir r i).horizontal := by
  unfold outDir
  cases inDir r i <;> cases r i <;> rfl

theorem ant_partner (h : inDir r w.period=.north) (v : Point) :
    w.Partner (fun i => Drift.lift v (wordPos r i)) := by
  intro i hi
  by_cases hf : (outDir r i).horizontal=decide (v.1=0)
  · exact ⟨i,hi,.inl rfl,flat _ _ hf⟩
  rw [turns] at hf
  have ht : (inDir r i).horizontal=decide (v.1=0) := by
    cases ha : (inDir r i).horizontal <;> cases hb : decide (v.1=0) <;>
      simp [ha,hb] at hf ⊢
  cases i with
  | zero =>
    obtain ⟨a,ha⟩ : ∃ a, a+1=w.period := ⟨w.period-1,by omega⟩
    have he : outDir r a=inDir r 0 := by
      change inDir r (a+1)=.north
      rw [ha,h]
    have hn : w.window.next a=0 := by
      change (a+1)%w.period=0
      rw [ha,Nat.mod_self]
    exact ⟨a,by omega,.inr hn.symm,flat _ _ (by rw [he,ht])⟩
  | succ i =>
    exact ⟨i,by omega,.inr (Nat.mod_eq_of_lt hi).symm,flat _ _ ht⟩

theorem lift_cycle (hd : wordDrift w.period r=v) (hv : v≠(0,0)) :
    Drift.lift v (wordPos r w.period)=Drift.lift v (wordPos r 0)+1 := by
  rw [show wordPos r w.period=v from hd,show wordPos r 0=(0,0) by rfl]
  by_cases hx : v.1=0
  · have hy : v.2≠0 := fun h => hv (Prod.ext hx h)
    simp [Drift.lift,hx,Int.ediv_self hy]
  · simp [Drift.lift,hx,Int.ediv_self hx]

theorem ant_height (h : inDir r w.period=.north)
    (hd : wordDrift w.period r=v) (hv : v≠(0,0)) (i : Nat) :
    w.window.height (fun j => Drift.lift v (wordPos r j)) i ≤ w.charge w.depth :=
  w.height_le_charge (w.ant_partner h v) (w.lift_cycle hd hv) i

theorem ant_small (h : inDir r w.period=.north)
    (hd : wordDrift w.period r=v) (hv : v≠(0,0))
    (hdp : 0<w.depth) {H : Nat} (ht : w.window.Fits H) (hh : H≤148)
    (g : Nat → Int) {i : Nat} (hg : -128 ≤ g i ∧ g i ≤ 128) :
    -6000 ≤ w.window.clock H (fun j => Drift.lift v (wordPos r j)) g i ∧
    w.window.clock H (fun j => Drift.lift v (wordPos r j)) g i ≤ 6000 :=
  w.small_of_fit (w.ant_partner h v) (w.lift_cycle hd hv) hdp ht hh g hg

end LangtonsAnt.RankPorts.Vault.Wall

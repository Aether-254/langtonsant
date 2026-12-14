import VaultFloor

/-!
# Cost of the lower wall

The same selected-phase logic applies at the lower wall. One finite
search rejects two targets at once: depth seven at cost at most 23
and depth eight at cost at most 28. At depth seven the check tests the
new charge itself; depth eight has no accepting terminal.
-/
namespace LangtonsAnt.RankPorts.Vault
open Packed

namespace Floor
variable {w : Word}

def Cheap (w : Word) :=
  (w.depth = 7 ∧ w.mass false w.depth ≤ 23) ∨
  (w.depth = 8 ∧ w.mass false w.depth ≤ 28)

theorem reject (ht : w.Trimmed) (hk : w.Canonical false) (hb : Cheap w)
    {c : Triad.Cursor} {n : Nat} (hf : Fits w false c)
    (hd : c.d < w.depth) (hn : c.d+n = 8) (hv : verify n c = true) : False := by
  induction n generalizing c with
  | zero => contradiction
  | succ n ih =>
    have hw := w.depth_le
    have hc : w.cross false c.d ≤ cap c := by
      have h := w.mass_gap false (show c.d+1 ≤ w.depth by omega) hw
      rw [w.mass_step] at h
      rw [cap,hf.spent]
      unfold Cheap at hb
      omega
    have hp : possible (c.d+1) (w.ticket false (c.d+1)) = true := by
      have h := w.need ht hk.1 (c.d+1) w.depth (by omega) (Nat.le_refl _)
      change w.mass false (c.d+1) + Triad.reserve (w.depth-(c.d+1)) (odd (c.d+1))
        (w.ticket false (c.d+1)).sig ≤ _ at h
      simp only [possible,Word.tick_total,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      rcases hb with ⟨h7,hs⟩|⟨h8,hs⟩
      · rw [h7] at h hs
        exact .inr ⟨by omega,decide_eq_true (Nat.le_trans h hs)⟩
      · rw [h8] at h hs
        exact .inl (decide_eq_true (Nat.le_trans h hs))
    obtain ⟨x,hx,y,hy,z,hz,ts,hp'⟩ := Triad.proposals hf.model (w.strip_legal ht hk.1 hd)
      (w.strip_small ht hk.1 hd) (cap:=cap c) (fun a => by rw [w.far_flow];exact hc)
    have hcharge : c.charge x.length y.length z.length = w.cross false c.d := hf.charge hp'
    have hmark : c.mark false x.length y.length z.length = w.ticket false (c.d+1) := hf.mark hp'
    have hbasic : basic c x.length y.length z.length = true := by
      simp only [basic,hcharge,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne]
      refine ⟨⟨w.cross_pos false (by omega),hc⟩,?_⟩
      by_cases h0 : c.d = 0
      · exact .inr (Fits.ordered hp' hk h0)
      · exact .inl h0
    have hallow : allow c x.length y.length z.length = true := by
      simp only [allow,hmark,hbasic,hp,Bool.and_self]
    have hm : Model (Triad.times (w.strip false c.d)) (Triad.matrix (x,y,z)) :=
      Bulk.close_ok hp'.raw_ok
    obtain ⟨hg,hv'⟩ := take hv hx hy hz hallow hm.consistent_eq
    rw [hmark,Word.tick_total] at hg
    by_cases he : c.d+1=w.depth
    · rcases hb with ⟨h7,hs⟩|⟨h8,_⟩
      · specialize hg (by omega)
        rw [he] at hg
        omega
      · rw [show n=0 by omega] at hv'
        contradiction
    let b := advance c (x,y,z) (Triad.matrix (x,y,z))
    have hbd : b.d = c.d+1 := rfl
    apply ih (c:=b) _ (by omega) (by omega) hv'
    refine ⟨?_,congrArg Triad.Mark.e hmark,congrArg Triad.Mark.o hmark⟩
    change Triad.Models (Triad.project false (odd c.d) (Triad.three x y z)
      (Triad.matrix (x,y,z))) (w.front false (c.d+1))
    rw [w.front_step hk.1 (by omega)]
    exact hp'.project_ok hm false (odd c.d)

theorem not_cheap (hv : floorWork.good) (hs : false = w.side) : ¬ Cheap w := by
  intro hb
  obtain ⟨a,ha⟩ := w.canonical hs
  let v := w.orient a
  have ht : v.Trimmed := by
    have hb' : Cheap v := hb
    unfold Cheap at hb'
    apply v.trimmed_of_mass (by omega) (by omega)
    rw [← ha.1]
    omega
  have hd : Triad.start.d < v.depth := by
    change 0 < w.depth
    unfold Cheap at hb
    omega
  exact reject (n:=8) ht ha hb (fits_start v false) hd rfl (Work.done hv)

end Floor

variable {P : Nat} {r : Nat → Bool}

theorem bottom_seven_of_check (hv : Floor.floorWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 7 ≤ layerWidth P r) : 24 ≤ charge P r false 7 := by
  obtain ⟨w,rfl,rfl,hs,he⟩ := choose h hd false 7 hw
  have hx := Floor.not_cheap hv hs.symm
  rw [← w.mass_charge]
  unfold Floor.Cheap at hx
  rw [he] at hx
  omega

theorem bottom_eight_of_check (hv : Floor.floorWork.good)
    (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 8 ≤ layerWidth P r) : 29 ≤ charge P r false 8 := by
  obtain ⟨w,rfl,rfl,hs,he⟩ := choose h hd false 8 hw
  have hx := Floor.not_cheap hv hs.symm
  rw [← w.mass_charge]
  unfold Floor.Cheap at hx
  rw [he] at hx
  omega

end LangtonsAnt.RankPorts.Vault

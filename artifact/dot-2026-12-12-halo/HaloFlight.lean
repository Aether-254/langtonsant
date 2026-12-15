import HaloSolid

/-!
# Complete checked flights

A permitted launch must return west *before* its translated copy.
The result exports a new exact decomposition, with no assumptions on
the walk or on the cells to the west of the cut.
-/

namespace LangtonsAnt.FreshPieces.Halo
open EastExcursionReplay
open Tenth (count counts_mono Allowed Inside travel nibble bump bump_count)

variable {f c b u a q v w : Nat}

private theorem allowed_inside {p : Point} (hp : Allowed p)
    (he : Nat.mod (Eight.slot p) 16 ≠ 0)
    (h : Nat.mod (Eight.slot p) 16 ≤ 13 ∧ 640 ≤ Eight.slot p) :
    Inside p ∧ -24 ≤ p.2 := by
  change Eight.slot p%16 ≠ 0 at he
  change Eight.slot p%16 ≤ 13 ∧ 640 ≤ Eight.slot p at h
  rw [nibble hp] at he h
  unfold Allowed at hp
  unfold Eight.slot at h
  unfold Inside
  omega

def Packed (X parity : Int) (n d₁ d₂ d₃ : Nat) (b : Board) : Prop :=
  ∃ r₁ r₂ r₃ W, r₁ ≤ d₁ ∧ r₂ ≤ d₂ ∧ r₃ ≤ d₃ ∧ Stash X parity n r₁ r₂ r₃ W ∧
     ∀ r, X ≤ r.1 → (b r=true ↔ W r)

variable {s : State} {X Y y parity : Int} {P t e n r₁ r₂ r₃ : Nat} {W : Ink}

theorem pass_sound (ready : Complete) (h : Data s P X y) (hc : Crossing X s e)
    (hx : (run s (e+1)).pos=(X,Y))
    (hi : Initial X Y (run s (e+1)) a W)
    (hs : walk f c b u a (pack c q v w) (Eight.slot (rel X Y (run s t).pos))
      (dir (run s t).dir)=true)
    (hclock : Clock f (run s t).dir)
    (hpos : 0<c)
    (ha : Linked X Y parity n r₁ r₂ r₃ (run s t) b W)
    (hclear : Eight.Clear X Y u W)
    (hy : (X+Y+1)%2=parity)
    (hp : Allowed (rel X Y (run s t).pos))
    (h₀ : c+n≤count s t X)
    (h₁ : q+r₁≤count s t (X+1)) (h₂ : v+r₂≤count s t (X+2))
    (h₃ : w+r₃≤count s t (X+3))
    (ht : e+1≤t) (ht' : t≤e+1+P) (hf : t+f=e+1+146) :
    ∃ j, t≤j ∧ j<e+1+P ∧ (run s j).pos.1<X ∧
      Packed X parity (c+n) (count s j (X+1)) (count s j (X+2)) (count s j (X+3)) (run s j).board := by
  have hd := (crossing_pose hc).2
  induction f generalizing t n b u a q v w r₁ r₂ r₃ W c with
  | zero =>
    rw [walk,index_slot hp,decDir_dir] at hs
    have := before_end h hx hd ha hi hclear (by simp) hf ht' hs
    have := h.periods
    omega
  | succ f ih =>
    rw [walk,Bool.cond_eq_ite] at hs
    simp only [Nat.beq_eq] at hs
    have htot := h.first_bound t
    by_cases hfull : c=12
    · rw [ite_eq_left hfull,decDir_dir] at hs
      have hn : n=0 := by omega
      subst n
      subst c
      exact (direct_sound h hc hx hi (solid_refines hclock hs) ha hp (by omega) h₁ h₂ h₃ ht ht' hf).elim
    rw [ite_eq_right hfull,Bool.and_eq_true] at hs
    have hpermit : permit false (f+1) b u a (rel X Y (run s t).pos) (run s t).dir=true := by
      rcases Bool.or_eq_true_iff.mp hs.1 with hh|hh
      · rw [Nat.ble_eq] at hh
        rw [permit,ite_eq_right (by omega : ¬(f+1=8 ∨ f+1=4 ∨ f+1=0))]
      · rwa [index_slot hp,decDir_dir] at hh
    have hle := before_end h hx hd ha hi hclear (by simp) hf ht' hpermit
    obtain ⟨hh,hwest⟩ := h.reserves hc ht hle
    have hcr : Credits c q v w := hh.reduce (by omega) (by omega) (by omega) (by omega)
    have hz : Nat.beq (Nat.land (pack c q v w) 17315143744) 0=true := Nat.beq_eq.mpr hcr.clear
    have hstep := hs.2
    rw [hz,Bool.cond_true,Bool.cond_eq_ite] at hstep
    simp only [Nat.beq_eq] at hstep
    split at hstep
    · rename_i hleft
      change Eight.slot (rel X Y (run s t).pos)%16=0 at hleft
      rw [nibble hp] at hleft
      have hret : (run s t).pos.1<X := by simp only [rel] at hleft;omega
      have hwcr : Credits (c+1) (q+1) (v+1) (w+1) :=
        (hwest hret).2.reduce (by omega) (by omega) (by omega) (by omega)
      rw [pack_west,hwcr.no_over,Bool.false_or,hcr.unpack.1,hcr.unpack.2.1,hcr.unpack.2.2] at hstep
      obtain ⟨m₁,m₂,m₃,Q,hm₁,hm₂,hm₃,hst,hb⟩ := close ha hy hpos hstep
      exact ⟨t,Nat.le_refl _,hle,hret,m₁,m₂,m₃,Q,by omega,by omega,by omega,hst,hb⟩
    rename_i he
    simp only [Bool.and_eq_true,Nat.ble_eq] at hstep
    obtain ⟨hin,hl⟩ := allowed_inside hp he hstep.1.1
    have hframe : Eight.Frame (rel X Y (run s t).pos) := by
      unfold Inside at hin; unfold Eight.Frame; omega
    obtain ⟨k,m,x,a',g₁,g₂,g₃,tq,tv,tw,Q,hk,hm,hfee₁,hfee₂,hfee₃,
        hq,hi',hp',hcl,hnext⟩ :=
      choose (q:=q) (v:=v) (w:=w) ready ha hi hclear hy (by omega) hpos hframe hl hin.2.1 hstep.2
    rw [after_step hin] at hnext
    have han := hq.step hframe hp'
    have hrun : walk f k (x ^^^ 2^Eight.cell (rel X Y (run s t).pos))
        (u ||| 2^Eight.cell (rel X Y (run s t).pos)) a'
      (pack k
        (bump 1 tq (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 2 tv (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 3 tw (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos)))
        (Eight.slot (rel X Y (run s (t+1)).pos)) (dir (run s (t+1)).dir)=true := by
      simp only [run_succ,step,hq.read hframe hp',rel_move]
      exact hnext
    have hclock' : Clock f (run s (t+1)).dir := by
      simpa only [run_succ,step] using hclock.step ((run s t).board (run s t).pos)
    have hallowed : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hin _).1
    have h₀' : k+m ≤ count s (t+1) X := by
      rw [hm]; exact Nat.le_trans h₀ (counts_mono _ _ (by omega))
    have h₁' : tq+g₁ ≤ count s t (X+1) := by omega
    have h₂' : tv+g₂ ≤ count s t (X+2) := by omega
    have h₃' : tw+g₃ ≤ count s t (X+3) := by omega
    obtain ⟨j,hj,hj',hjx,hjp⟩ :=
      ih hi' hrun hclock' (by omega) han (hcl.touch hframe hp') hallowed h₀'
        (bump_count h₁') (bump_count h₂') (bump_count h₃') (by omega) hle (by omega)
    exact ⟨j,by omega,hj',hjx,hm ▸ hjp⟩

theorem launch (ready : Certificate)
    (h : Data s P X y) (hc : Crossing X s e)
    (hp : Packed X (axisParity s) n (count s (e+1) (X+1))
      (count s (e+1) (X+2)) (count s (e+1) (X+3)) (run s (e+1)).board)
    (hn : n+1≤count s (e+1) X) :
    ∃ j, e+1≤j ∧ j<e+1+P ∧ (run s j).pos.1<X ∧
      Packed X (axisParity s) (n+1) (count s j (X+1))
        (count s j (X+2)) (count s j (X+3)) (run s j).board := by
  obtain ⟨hx,hd⟩ := crossing_pose hc
  let H := height s e-X
  obtain ⟨r₁,r₂,r₃,W,h₁,h₂,h₃,hs,hb⟩ := hp
  have hy : (X+H+1)%2=axisParity s := by
    rw [←axisParity_run s (e+1)]
    simp only [axisParity,weight,hd,hx,H]; rfl
  have hlink : Linked X H (axisParity s) n r₁ r₂ r₃ (run s (e+1)) 0 W :=
    ⟨hs,fun r hr => by simp [Eight.live] at hr,
      fun r hr => by simpa [Eight.live] using hb r hr⟩
  have hpass : walk 146 1 0 0 0 (pack 1 0 0 0) (Eight.slot (rel X H (run s (e+1)).pos))
      (dir (run s (e+1)).dir)=true := by
    rw [hx,hd,show rel X H (X,height s e-X)=(0,0) by simp [rel,H]]
    exact ready.2
  have ha : Allowed (rel X H (run s (e+1)).pos) := by rw [hx];simp [Allowed,rel,H]
  rw [Nat.add_comm n 1]
  exact pass_sound ready.1 h hc hx hlink.board hpass (by rw [hd,Clock]) (by decide) hlink
    (fun r hr => by simp [Eight.live] at hr) hy ha (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms pass_sound
#print axioms launch

end LangtonsAnt.FreshPieces.Halo

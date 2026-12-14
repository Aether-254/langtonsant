import DawnSolid

/-!
# Complete checked flights

A permitted launch must return west *before* its translated copy.
The result exports a new exact decomposition, with no assumptions on
the walk or on the cells to the west of the cut.
-/

namespace LangtonsAnt.FreshPieces.Dawn
open EastExcursionReplay
open Tenth (count counts_mono Allowed Inside travel)

variable {f c b u a q v w k x z a' tq tv tw : Nat} {p : Point} {d : Direction}

private theorem Passes.some (h : Passes f c b u a q v w p d) :
    ∃ i, i<251 ∧ check i f c b u a q v w p d = true := by
  unfold Passes at h
  split at h
  · exact ⟨0,by decide,h _ (by decide)⟩
  · exact h

private theorem Passes.advance (h : Passes (f+1) c b u a q v w p d)
    (hc : c≠11) (hcheap : ¬(13<q ∨ 34<2*c+v ∨ 35<c+q+v ∨ 10<w))
    (hx : 0 ≤ p.1) (hk : c ≤ k) (hz : z<251)
    (hu : ∀ i next, (c<6 → 6≤k → i=z) →
      attach i c b u a q v w p next = true → next k x a' tq tv tw = true) :
    let e := turn (x.testBit (Eight.cell p)) d
    let r := move p e
    Passes f k (x ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) a'
      (bump 1 tq p r) (bump 2 tv p r) (bump 3 tw p r) r e := by
  let e := turn (x.testBit (Eight.cell p)) d
  let r := move p e
  have go (i : Nat) (hi : check i (f+1) c b u a q v w p d = true)
      (hkeep : c<6 → 6≤k → i=z) :
      check i f k (x ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) a'
        (bump 1 tq p r) (bump 2 tv p r) (bump 3 tw p r) r e = true := by
    rw [check,ite_eq_right hc,Bool.and_eq_true,ite_eq_right hcheap,
      ite_eq_right (by omega : ¬ p.1 < 0),Bool.and_eq_true] at hi
    exact hu i _ hkeep hi.2.2
  unfold Passes at *
  split
  · rw [ite_eq_left (by omega : c<6)] at h
    exact fun i hi => go i (h i hi) (by omega)
  · by_cases hc : c<6
    · rw [ite_eq_left hc] at h
      exact ⟨z,hz,go _ (h _ hz) (by omega)⟩
    rw [ite_eq_right hc] at h
    obtain ⟨i,hi,hok⟩ := h
    exact ⟨i,hi,go i hok (by omega)⟩

def Packed (X parity : Int) (n d₁ d₂ d₃ : Nat) (b : Board) : Prop :=
  ∃ r₁ r₂ r₃ W, r₁ ≤ d₁ ∧ r₂ ≤ d₂ ∧ r₃ ≤ d₃ ∧ Stash X parity n r₁ r₂ r₃ W ∧
     ∀ r, X ≤ r.1 → (b r=true ↔ W r)

variable {s : State} {X Y y parity : Int} {P t e n r₁ r₂ r₃ : Nat} {W : Ink}

theorem pass_sound (h : Data s P X y) (hc : Crossing X s e)
    (hx : (run s (e+1)).pos=(X,Y))
    (hi : Initial X Y (run s (e+1)) a W)
    (hs : Passes f c b u a q v w (rel X Y (run s t).pos) (run s t).dir)
    (hpos : 0<c)
    (ha : Linked X Y parity n r₁ r₂ r₃ (run s t) b W)
    (hclear : Eight.Clear X Y u W)
    (hy : (X+Y+1)%2=parity)
    (hp : Allowed (rel X Y (run s t).pos))
    (h₀ : c+n≤count s t X)
    (h₁ : q+r₁≤count s t (X+1)) (h₂ : v+r₂≤count s t (X+2))
    (h₃ : w+r₃≤count s t (X+3))
    (ht : e+1≤t) (ht' : t≤e+1+P) (hf : t+f=e+1+134) :
    ∃ j, t≤j ∧ j<e+1+P ∧ (run s j).pos.1<X ∧
      Packed X parity (c+n) (count s j (X+1)) (count s j (X+2)) (count s j (X+3)) (run s j).board := by
  have hd := (crossing_pose hc).2
  induction f generalizing t n b u a q v w r₁ r₂ r₃ W c with
  | zero =>
    obtain ⟨_,_,h₄⟩ := hs.some
    rw [check] at h₄
    have := before_end h hx hd ha hi hclear (by simp) hf ht' h₄
    have := h.periods
    omega
  | succ f ih =>
    obtain ⟨i,_,hcheck⟩ := hs.some
    rw [check] at hcheck
    have htot := h.first_bound t
    by_cases hfull : c=11
    · rw [ite_eq_left hfull] at hcheck
      have hn : n=0 := by omega
      subst n
      exact (solid_sound h hc hx hi hcheck ha hp (by omega) h₁ h₂ h₃ ht ht' hf).elim
    rw [ite_eq_right hfull,Bool.and_eq_true] at hcheck
    have hle := before_end h hx hd ha hi hclear (by simp) hf ht' hcheck.1
    obtain ⟨hu₁,hu₂,hu₃,hu₄,hwest⟩ := h.reserves hc ht hle
    have hsmall : ¬(13<q ∨ 34<2*c+v ∨ 35<c+q+v ∨ 10<w) := by omega
    have hstep := hcheck.2
    rw [ite_eq_right hsmall] at hstep
    split at hstep
    · rename_i hleft
      have hret : (run s t).pos.1<X := by simp only [rel] at hleft;omega
      have hr := hwest hret
      rw [ite_eq_right (show ¬(12<q ∨ 31<2*c+v ∨ 32<c+q+v ∨ 9<w) by omega)] at hstep
      obtain ⟨m₁,m₂,m₃,Q,hm₁,hm₂,hm₃,hst,hb⟩ := close ha hy hpos hstep
      exact ⟨t,Nat.le_refl _,hle,hret,m₁,m₂,m₃,Q,by omega,by omega,by omega,hst,hb⟩
    rename_i he
    rw [Bool.and_eq_true,decide_eq_true_eq] at hstep
    obtain ⟨hu,hl,_⟩ := hstep.1
    have hin : Inside (rel X Y (run s t).pos) := by unfold Inside; omega
    have hframe : Eight.Frame (rel X Y (run s t).pos) := by unfold Eight.Frame; omega
    obtain ⟨k,m,x,a',z,g₁,g₂,g₃,tq,tv,tw,Q,hk,hm,hz,hfee₁,hfee₂,hfee₃,
        hq,hi',hp',hcl,hnext⟩ :=
      choose (q:=q) (v:=v) (w:=w) ha hi hclear hy (by omega) hpos hframe hl
    have hgo := hs.advance hfull hsmall hin.1 hk hz hnext
    have han := hq.step hframe hp'
    have hrun : Passes f k (x ^^^ 2^Eight.cell (rel X Y (run s t).pos))
        (u ||| 2^Eight.cell (rel X Y (run s t).pos)) a'
        (bump 1 tq (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 2 tv (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 3 tw (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir := by
      simp only [run_succ,step,hq.read hframe hp',rel_move]
      exact hgo
    have hallowed : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hin _).1
    have h₀' : k+m ≤ count s (t+1) X := by
      rw [hm]; exact Nat.le_trans h₀ (counts_mono _ _ (by omega))
    have h₁' : tq+g₁ ≤ count s t (X+1) := by omega
    have h₂' : tv+g₂ ≤ count s t (X+2) := by omega
    have h₃' : tw+g₃ ≤ count s t (X+3) := by omega
    obtain ⟨j,hj,hj',hjx,hjp⟩ :=
      ih hi' hrun (by omega) han (hcl.touch hframe hp') hallowed h₀'
        (bump_count h₁') (bump_count h₂') (bump_count h₃') (by omega) hle (by omega)
    exact ⟨j,by omega,hj',hjx,hm ▸ hjp⟩

theorem launch (ready : Passes 134 1 0 0 0 0 0 0 (0,0) .east)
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
  have hpass : Passes 134 1 0 0 0 0 0 0 (rel X H (run s (e+1)).pos) (run s (e+1)).dir := by
    rw [hx,hd,show rel X H (X,height s e-X)=(0,0) by simp [rel,H]]
    exact ready
  have ha : Allowed (rel X H (run s (e+1)).pos) := by rw [hx];simp [Allowed,rel,H]
  rw [Nat.add_comm n 1]
  exact pass_sound h hc hx hlink.board hpass (by decide) hlink
    (fun r hr => by simp [Eight.live] at hr) hy ha (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms pass_sound
#print axioms launch

end LangtonsAnt.FreshPieces.Dawn

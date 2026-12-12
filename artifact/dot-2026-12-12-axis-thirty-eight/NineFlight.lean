import NineCertificate
import NineSolid

/-! A cheap launch must return west, with a disjoint partition of the
remaining board available for the next launch. -/

namespace LangtonsAnt.FreshPieces.Nine
open EastExcursionReplay

variable {c b f k a u v z qv : Nat} {p : Point} {d : Direction}

private theorem Passes.some (h : Passes f c b u v p d) :
    ∃ i, i<67 ∧ check i f c b u v p d = true := by
  unfold Passes at h
  split at h
  · exact ⟨0,by decide,h _ (by decide)⟩
  · exact h

private theorem Passes.advance (h : Passes (f+1) c b u v p d)
    (hc : c≠9) (hcheap : ¬40≤2*c+v) (hx : 0 ≤ p.1) (hk : c ≤ k) (hz : z<67)
    (hu : ∀ i next, (c<5 → 5≤k → i=z) →
      attach i c b u v p next = true → next k a qv = true) :
    let e := turn (a.testBit (Eight.cell p)) d
    let q := move p e
    Passes f k (a ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) (bump qv p q) q e := by
  let e := turn (a.testBit (Eight.cell p)) d
  let q := move p e
  have go (i : Nat) (hi : check i (f+1) c b u v p d = true)
      (hkeep : c<5 → 5≤k → i=z) :
      check i f k (a ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) (bump qv p q) q e = true := by
    rw [check,ite_eq_right hc,ite_eq_right hcheap,
      ite_eq_right (by omega : ¬ p.1 < 0),Bool.and_eq_true] at hi
    exact hu i _ hkeep hi.2
  unfold Passes at *
  split
  · rw [ite_eq_left (by omega : c<5)] at h
    exact fun i hi => go i (h i hi) (by omega)
  · by_cases hc : c<5
    · rw [ite_eq_left hc] at h
      exact ⟨z,hz,go _ (h _ hz) (by omega)⟩
    rw [ite_eq_right hc] at h
    obtain ⟨i,hi,hok⟩ := h
    exact ⟨i,hi,go i hok (by omega)⟩

def Packed (X parity : Int) (n d : Nat) (q : Board) : Prop :=
  n < 9 → ∃ w P, w ≤ d ∧ Stash X parity n w P ∧ ∀ r, X ≤ r.1 → (q r=true ↔ P r)

variable {s : State} {X Y parity : Int} {t N n w : Nat} {P : Ink}

theorem pass_sound
    (h : Passes f c b u v (rel X Y (run s t).pos) (run s t).dir)
    (hpos : 0<c) (hc : c+n ≤ 9)
    (ha : Linked X Y parity n w (run s t) b P)
    (hclear : Eight.Clear X Y u P)
    (hy : (X+Y+1)%2=parity)
    (hp : Allowed (rel X Y (run s t).pos))
    (hv : v+w ≤ income X s t)
    (ht : t ≤ N) (hcheap : 2*(c+n)+income X s N < 40)
    (hend : X+11 ≤ (run s N).pos.1) :
    ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X ∧
      Packed X parity (c+n) (income X s j) (run s j).board := by
  induction f generalizing t n b u v w P c with
  | zero =>
    obtain ⟨_,_,h₀⟩ := h.some
    contradiction
  | succ f ih =>
    obtain ⟨i,_,hi⟩ := h.some
    rw [check] at hi
    by_cases hfull : c=9
    · rw [ite_eq_left hfull] at hi
      have hn : n=0 := by omega
      subst n
      obtain ⟨j,hj,hj',hjx⟩ := solid_sound hi ha hp hv ht (by omega) hend
      exact ⟨j,hj,hj',hjx,fun hlt => by omega⟩
    have hsmall : ¬40≤2*c+v := by have := income_mono X s ht; omega
    rw [ite_eq_right hfull,ite_eq_right hsmall] at hi
    split at hi
    · rename_i hw
      simp only [rel] at hw
      obtain ⟨m,Q,h₁,h₂,h₃⟩ := close ha hy hpos hi
      exact ⟨t,Nat.le_refl _,ht,by omega,fun _ => ⟨m,Q,by omega,h₂,h₃⟩⟩
    rename_i he
    rw [Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨hu,hl,_⟩ := hi.1
    have hin : Inside (rel X Y (run s t).pos) := by unfold Inside; omega
    have hf : Eight.Frame (rel X Y (run s t).pos) := by unfold Eight.Frame; omega
    have hn : t+1 ≤ N := by
      by_cases h0 : t=N
      · rw [h0] at hu; simp only [rel] at hu; omega
      · omega
    obtain ⟨k,m,a,z,g,tv,Q,hk,hm,hz,hfee,hq,hp',hcl,hstep⟩ :=
      choose (v:=v) ha hclear hy hc hf hl
    have hnext := h.advance hfull hsmall hin.1 hk hz hstep
    have han := hq.step hf hp'
    have hrun : Passes f k (a ^^^ 2^Eight.cell (rel X Y (run s t).pos))
        (u ||| 2^Eight.cell (rel X Y (run s t).pos))
        (bump tv (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir := by
      simp only [run_succ,step,hq.read hf hp',rel_move]
      exact hnext
    have hallowed : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hin _).1
    have hcredit : tv+g ≤ income X s t := by omega
    obtain ⟨j,h₁,h₂,h₃,h₄⟩ :=
      ih hrun (by omega) (by omega) han (hcl.touch hf hp') hallowed (bump_count hcredit) hn (by omega)
    exact ⟨j,by omega,h₂,h₃,hm ▸ h₄⟩

theorem launch (hp : Packed X (axisParity s) n (income X s t) (run s t).board)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir=.east)
    (hc : n<9) (ht : t ≤ N)
    (hcheap : 2*(n+1)+income X s N < 40)
    (hend : X+11 ≤ (run s N).pos.1) :
    ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X ∧
      Packed X (axisParity s) (n+1) (income X s j) (run s j).board := by
  let H := (run s t).pos.2
  obtain ⟨w,P,hw,hs,hb⟩ := hp hc
  have hy : (X+H+1)%2=axisParity s := by
    rw [←axisParity_run s t]
    simp [axisParity,weight,Direction.horizontal,hd,hx,H]
  have hlink : Linked X H (axisParity s) n w (run s t) 0 P :=
    ⟨hs,fun r hr => by simp [Eight.live] at hr,
      fun r hr => by simpa [Eight.live] using hb r hr⟩
  have hpass : Passes 320 1 0 0 0 (rel X H (run s t).pos) (run s t).dir := by
    simpa [rel,hx,H,hd] using checked
  have ha : Allowed (rel X H (run s t).pos) := by simp [Allowed,rel,H,hx]
  rw [Nat.add_comm n 1]
  exact pass_sound hpass (by decide) (by omega) hlink
    (fun r hr => by simp [Eight.live] at hr) hy ha (by omega) ht (by omega) hend

#print axioms pass_sound
#print axioms launch
end LangtonsAnt.FreshPieces.Nine

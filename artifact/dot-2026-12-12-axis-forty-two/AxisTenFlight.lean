import AxisTenCertificate
import AxisTenSolid

/-! A cheap launch must return west, with a disjoint partition of the
remaining board available for the next launch. -/

namespace LangtonsAnt.FreshPieces.Tenth
open EastExcursionReplay

variable {c b f k a u v w z qv qw : Nat} {p : Point} {d : Direction}

private theorem Passes.some (h : Passes f c b u v w p d) :
    ∃ i, i<307 ∧ check i f c b u v w p d = true := by
  unfold Passes at h
  split at h
  · exact ⟨0,by decide,h _ (by decide)⟩
  · exact h

private theorem Passes.advance (h : Passes (f+1) c b u v w p d)
    (hc : c≠10) (hcheap : ¬11≤c+credit₂ v+credit₅ w) (hx : 0 ≤ p.1) (hk : c ≤ k) (hz : z<307)
    (hu : ∀ i next, (c<6 → 6≤k → i=z) →
      attach i c b u v w p next = true → next k a qv qw = true) :
    let e := turn (a.testBit (Eight.cell p)) d
    let q := move p e
    Passes f k (a ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) (bump 2 qv p q) (bump 5 qw p q) q e := by
  let e := turn (a.testBit (Eight.cell p)) d
  let q := move p e
  have go (i : Nat) (hi : check i (f+1) c b u v w p d = true)
      (hkeep : c<6 → 6≤k → i=z) :
      check i f k (a ^^^ 2^(Eight.cell p)) (u ||| 2^(Eight.cell p)) (bump 2 qv p q) (bump 5 qw p q) q e = true := by
    rw [check,ite_eq_right hc,ite_eq_right hcheap,
      ite_eq_right (by omega : ¬ p.1 < 0),Bool.and_eq_true] at hi
    exact hu i _ hkeep hi.2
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

def Packed (X parity : Int) (n d₂ d₅ : Nat) (q : Board) : Prop :=
  n < 10 → ∃ r₂ r₅ P, r₂ ≤ d₂ ∧ r₅ ≤ d₅ ∧ Stash X parity n r₂ r₅ P ∧
     ∀ r, X ≤ r.1 → (q r=true ↔ P r)

variable {s : State} {X Y parity : Int} {t N n r₂ r₅ : Nat} {P : Ink}

theorem pass_sound
    (h : Passes f c b u v w (rel X Y (run s t).pos) (run s t).dir)
    (hpos : 0<c) (hc : c+n ≤ 10)
    (ha : Linked X Y parity n r₂ r₅ (run s t) b P)
    (hclear : Eight.Clear X Y u P)
    (hy : (X+Y+1)%2=parity)
    (hp : Allowed (rel X Y (run s t).pos))
    (hv : v+r₂ ≤ count s t (X+2)) (hw : w+r₅ ≤ count s t (X+5))
    (ht : t ≤ N)
    (hcheap : c+n+credit₂ (count s N (X+2))+credit₅ (count s N (X+5)) < 11)
    (hend : X+13 ≤ (run s N).pos.1) :
    ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X ∧
      Packed X parity (c+n) (count s j (X+2)) (count s j (X+5)) (run s j).board := by
  induction f generalizing t n b u v w r₂ r₅ P c with
  | zero =>
    obtain ⟨_,_,h₀⟩ := h.some
    contradiction
  | succ f ih =>
    obtain ⟨i,_,hi⟩ := h.some
    rw [check] at hi
    by_cases hfull : c=10
    · rw [ite_eq_left hfull] at hi
      have hn : n=0 := by omega
      subst n
      unfold credit₂ credit₅ at hcheap
      obtain ⟨j,hj,hj',hjx⟩ := solid_sound hi ha hp hv hw ht (by omega) (by omega) hend
      exact ⟨j,hj,hj',hjx,fun hlt => by omega⟩
    have hsmall : ¬11≤c+credit₂ v+credit₅ w := by
      have := counts_mono s (X+2) ht
      have := counts_mono s (X+5) ht
      have hm := paid_mono (show c≤c+n by omega)
        (show v≤count s N (X+2) by omega) (show w≤count s N (X+5) by omega)
      omega
    rw [ite_eq_right hfull,ite_eq_right hsmall] at hi
    split at hi
    · rename_i hwest
      simp only [rel] at hwest
      obtain ⟨m₂,m₅,Q,h₂,h₅,h₆,h₇⟩ := close ha hy hpos hi
      exact ⟨t,Nat.le_refl _,ht,by omega,fun _ => ⟨m₂,m₅,Q,by omega,by omega,h₆,h₇⟩⟩
    rename_i he
    rw [Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨hu,hl,_⟩ := hi.1
    have hin : Inside (rel X Y (run s t).pos) := by unfold Inside; omega
    have hf : Eight.Frame (rel X Y (run s t).pos) := by unfold Eight.Frame; omega
    have hn : t+1 ≤ N := by
      by_cases h0 : t=N
      · rw [h0] at hu; simp only [rel] at hu; omega
      · omega
    obtain ⟨k,m,a,z,g₂,g₅,tv,tw,Q,hk,hm,hz,hfee₂,hfee₅,hq,hp',hcl,hstep⟩ :=
      choose (v:=v) (w:=w) ha hclear hy hc hpos hf hl
    have hnext := h.advance hfull hsmall hin.1 hk hz hstep
    have han := hq.step hf hp'
    have hrun : Passes f k (a ^^^ 2^Eight.cell (rel X Y (run s t).pos))
        (u ||| 2^Eight.cell (rel X Y (run s t).pos))
        (bump 2 tv (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (bump 5 tw (rel X Y (run s t).pos) (rel X Y (run s (t+1)).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir := by
      simp only [run_succ,step,hq.read hf hp',rel_move]
      exact hnext
    have hallowed : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hin _).1
    have h₂' : tv+g₂ ≤ count s t (X+2) := by omega
    have h₅' : tw+g₅ ≤ count s t (X+5) := by omega
    obtain ⟨j,h₁,h₂,h₃,h₄⟩ :=
      ih hrun (by omega) (by omega) han (hcl.touch hf hp') hallowed
        (bump_count h₂') (bump_count h₅') hn (by omega)
    exact ⟨j,by omega,h₂,h₃,hm ▸ h₄⟩

theorem launch (hp : Packed X (axisParity s) n (count s t (X+2)) (count s t (X+5)) (run s t).board)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir=.east)
    (hc : n<10) (ht : t ≤ N)
    (hcheap : n+1+credit₂ (count s N (X+2))+credit₅ (count s N (X+5)) < 11)
    (hend : X+13 ≤ (run s N).pos.1) :
    ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X ∧
      Packed X (axisParity s) (n+1) (count s j (X+2)) (count s j (X+5)) (run s j).board := by
  let H := (run s t).pos.2
  obtain ⟨r₂,r₅,P,h₂,h₅,hs,hb⟩ := hp hc
  have hy : (X+H+1)%2=axisParity s := by
    rw [←axisParity_run s t]
    simp [axisParity,weight,Direction.horizontal,hd,hx,H]
  have hlink : Linked X H (axisParity s) n r₂ r₅ (run s t) 0 P :=
    ⟨hs,fun r hr => by simp [Eight.live] at hr,
      fun r hr => by simpa [Eight.live] using hb r hr⟩
  have hpass : Passes 350 1 0 0 0 0 (rel X H (run s t).pos) (run s t).dir := by
    simpa [rel,hx,H,hd] using checked
  have ha : Allowed (rel X H (run s t).pos) := by simp [Allowed,rel,H,hx]
  rw [Nat.add_comm n 1]
  exact pass_sound hpass (by decide) (by omega) hlink
    (fun r hr => by simp [Eight.live] at hr) hy ha (by omega) (by omega) ht (by omega) hend

#print axioms pass_sound
#print axioms launch
end LangtonsAnt.FreshPieces.Tenth

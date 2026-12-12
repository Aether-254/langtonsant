import OctetCertificate
import OctetSolid

/-! A bounded launch either triggers a directed seed or returns to the
west with a disjoint partition available for the next launch. -/

namespace LangtonsAnt.FreshPieces.Octet

variable {c b f k a u z : Nat} {p : Point} {d : Direction}

private theorem Passes.some (h : Passes f c b u p d) :
    ∃ i, i<31 ∧ check i f c b u p d = true := by
  unfold Passes at h
  split at h
  · exact ⟨0,by decide,h _ (by decide)⟩
  · exact h

private theorem Passes.advance (h : Passes (f+1) c b u p d)
    (hc : c≠8) (hcheap : ¬(7≤c ∧ ready b p d=true)) (hx : 0 ≤ p.1) (hk : c ≤ k) (hz : z<31)
    (hu : ∀ i next, (c<5 → 5≤k → i=z) →
      attach i c b u p next = true → next k a = true) :
    let e := turn (a.testBit (cell p)) d
    let q := move p e
    Passes f k (a ^^^ 2^(cell p)) (u ||| 2^(cell p)) q e := by
  let e := turn (a.testBit (cell p)) d
  let q := move p e
  have go (i : Nat) (hi : check i (f+1) c b u p d = true)
      (hkeep : c<5 → 5≤k → i=z) :
      check i f k (a ^^^ 2^(cell p)) (u ||| 2^(cell p)) q e = true := by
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

def Packed (X parity : Int) (n : Nat) (q : Board) : Prop :=
  n < 8 → ∃ P, Stash X parity n P ∧ ∀ r, X ≤ r.1 → (q r=true ↔ P r)

variable {s : State} {X Y parity : Int} {t N n : Nat} {P : Ink}

theorem pass_sound
    (h : Passes f c b u (rel X Y (run s t).pos) (run s t).dir)
    (hpos : 0<c) (hc : c+n ≤ 8)
    (ha : Linked X Y parity n (run s t) b P)
    (hclear : Clear X Y u P)
    (hy : (X+Y+1)%2=parity)
    (hp : Allowed (rel X Y (run s t).pos))
    (ht : t ≤ N)
    (hend : X+18 ≤ (run s N).pos.1) :
    Arrived s X N ∨ ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X ∧
      Packed X parity (c+n) (run s j).board := by
  induction f generalizing t n b u P c with
  | zero =>
    obtain ⟨_,_,h₀⟩ := h.some
    contradiction
  | succ f ih =>
    obtain ⟨i,_,hi⟩ := h.some
    rw [check] at hi
    by_cases hfull : c=8
    · rw [ite_eq_left hfull] at hi
      have hn : n=0 := by omega
      subst n
      rcases solid_sound hi ha hp ht hend with harr|⟨j,hj,hj',hjx⟩
      · exact .inl harr
      exact .inr ⟨j,hj,hj',hjx,fun hlt => by omega⟩
    by_cases hsmall : 7≤c ∧ ready b (rel X Y (run s t).pos) (run s t).dir=true
    · exact .inl (ready_sound ha (by omega) ht hsmall.2)
    rw [ite_eq_right hfull,ite_eq_right hsmall] at hi
    split at hi
    · rename_i hw
      simp only [rel] at hw
      exact .inr ⟨t,Nat.le_refl _,ht,by omega,fun _ => close ha hy hpos hi⟩
    rename_i he
    rw [Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨hu,hl,_⟩ := hi.1
    have hin : Inside (rel X Y (run s t).pos) := by unfold Inside; omega
    have hf : Frame (rel X Y (run s t).pos) := by unfold Frame; omega
    have hn : t+1 ≤ N := by
      by_cases h0 : t=N
      · rw [h0] at hu; simp only [rel] at hu; omega
      · omega
    obtain ⟨k,m,a,z,Q,hk,hm,hz,hq,hp',hcl,hstep⟩ := choose ha hclear hy hc hpos hf hl
    have hnext := h.advance hfull hsmall hin.1 hk hz hstep
    have han := hq.step hf hp'
    have hrun : Passes f k (a ^^^ 2^cell (rel X Y (run s t).pos))
        (u ||| 2^cell (rel X Y (run s t).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir := by
      simp only [run_succ,step,hq.read hf hp',rel_move]
      exact hnext
    have hallowed : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hin _).1
    rcases ih hrun (by omega) (by omega) han (hcl.touch hf hp') hallowed hn with
      harr|⟨j,h₁,h₂,h₃,h₄⟩
    · exact .inl harr
    · exact .inr ⟨j,by omega,h₂,h₃,hm ▸ h₄⟩

theorem launch (hp : Packed X (axisParity s) n (run s t).board)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir=.east)
    (hc : n<8) (ht : t ≤ N)
    (hend : X+18 ≤ (run s N).pos.1) :
    Arrived s X N ∨ ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X ∧
      Packed X (axisParity s) (n+1) (run s j).board := by
  let H := (run s t).pos.2
  obtain ⟨P,hs,hb⟩ := hp hc
  have hy : (X+H+1)%2=axisParity s := by
    rw [←axisParity_run s t]
    simp [axisParity,weight,Direction.horizontal,hd,hx,H]
  have hlink : Linked X H (axisParity s) n (run s t) 0 P :=
    ⟨hs,fun r hr => by simp [live] at hr,
      fun r hr => by simpa [live] using hb r hr⟩
  have hpass : Passes 1500 1 0 0 (rel X H (run s t).pos) (run s t).dir := by
    simpa [rel,hx,H,hd] using checked
  have ha : Allowed (rel X H (run s t).pos) := by simp [Allowed,rel,H,hx]
  rw [Nat.add_comm n 1]
  exact pass_sound hpass (by decide) (by omega) hlink
    (fun r hr => by simp [live] at hr) hy ha ht hend

#print axioms pass_sound
#print axioms launch
end LangtonsAnt.FreshPieces.Octet

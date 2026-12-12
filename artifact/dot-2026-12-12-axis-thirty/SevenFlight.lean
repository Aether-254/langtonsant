import SevenCertificate
import SevenContacts
import SevenBridge

namespace LangtonsAnt.FreshPieces.Seven

variable {c b f k a : Nat} {p : Point} {d : Direction}

private theorem Passes.some (h : Passes f c b p d) :
    ∃ i, i<19 ∧ check i f c b p d = true := by
  unfold Passes at h
  split at h
  · exact ⟨0,by decide,h _ (by decide)⟩
  · exact h

private theorem Passes.advance (h : Passes (f+1) c b p d)
    (hc : c≠7) (hx : 0 ≤ p.1) (hk : c ≤ k)
    (hu : ∀ next, attach c b p next = true → next k a = true) :
    let e := turn (a.testBit (cell p)) d
    Passes f k (a ^^^ 2^(cell p)) (move p e) e := by
  let e := turn (a.testBit (cell p)) d
  have go (i : Nat) (hi : check i (f+1) c b p d = true)
      (hgood : ¬ (c < 5 ∧ 5 ≤ k ∧ pick i a = false)) :
      check i f k (a ^^^ 2^(cell p)) (move p e) e = true := by
    rw [check,ite_eq_right hc,ite_eq_right (by omega : ¬ p.1 < 0),Bool.and_eq_true] at hi
    have hg := hu _ hi.2
    rw [ite_eq_right hgood] at hg
    exact hg
  unfold Passes at *
  split
  · rename_i hlt
    rw [ite_eq_left (by omega : c<5)] at h
    exact fun i hi => go i (h i hi) (by omega)
  · by_cases hc : c<5
    · rw [ite_eq_left hc] at h
      have ha := Nat.mod_lt a (by decide : 0<19)
      exact ⟨a%19,ha,go _ (h _ ha) (by simp [pick])⟩
    rw [ite_eq_right hc] at h
    obtain ⟨i,hi,hok⟩ := h
    exact ⟨i,hi,go i hok (by omega)⟩

def Packed (X parity : Int) (n : Nat) (q : Board) : Prop :=
  n < 7 → ∃ P, Stash library X parity n P ∧ ∀ r, X ≤ r.1 → (q r=true ↔ P r)

variable {s : State} {X Y parity : Int} {t N n : Nat} {P : Ink}

theorem pass_sound
    (h : Passes f c b (rel X Y (run s t).pos) (run s t).dir)
    (hpos : 0<c) (hc : c+n ≤ 7)
    (ha : Linked library X Y parity n (run s t) b P)
    (hy : (X+Y+1)%2=parity) (hx : s.pos.1<X)
    (ht : t ≤ N) (hend : X+11 ≤ (run s N).pos.1) :
    Paid s X N ∨ ∃ u, t ≤ u ∧ u ≤ N ∧ (run s u).pos.1 < X ∧
      Packed X parity (c+n) (run s u).board := by
  induction f generalizing t n b P c with
  | zero =>
    obtain ⟨_,_,h₀⟩ := h.some
    contradiction
  | succ f ih =>
    obtain ⟨i,_,hi⟩ := h.some
    rw [check] at hi
    by_cases hfull : c=7
    · rw [ite_eq_left hfull] at hi
      have hnone (r : Point) : ¬ P r := by
        intro hr
        obtain ⟨j,m,_,_,_,hj,he,_⟩ := ha.stash.take hr
        omega
      have hlone : Lone (run s t) X Y b := by
        intro r hr
        simpa [hnone r] using ha.board r hr
      rcases solid_sound hi hlone hx ht hend with hpay|⟨u,hu,hu',hux⟩
      · exact .inl hpay
      exact .inr ⟨u,hu,hu',hux,fun hlt => by omega⟩
    rw [ite_eq_right hfull] at hi
    split at hi
    · rename_i hw
      simp only [rel] at hw
      exact .inr ⟨t,Nat.le_refl _,ht,by omega,fun _ => close ha hy hpos hi⟩
    rename_i he
    rw [Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨hu,hl,_⟩ := hi.1
    simp only [rel] at hu hl he
    have hf : Frame (rel X Y (run s t).pos) := by
      simp only [Frame,rel]; omega
    have hn : t+1≤N := by
      by_cases h0 : t=N
      · rw [h0] at hu; omega
      · omega
    obtain ⟨k,m,a,Q,hk,hm,hq,hp,hstep⟩ := choose ha hy hc hf hl
    have hnext := h.advance hfull (by simp only [rel]; omega) hk hstep
    have han := hq.step hf hp
    have hrun : Passes f k (a ^^^ 2^cell (rel X Y (run s t).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir := by
      simp only [run_succ,step,hq.read hf hp,rel_move]
      exact hnext
    rcases ih hrun (by omega) (by omega) han hn with hpay|⟨u,h₁,h₂,h₃,h₄⟩
    · exact .inl hpay
    · exact .inr ⟨u,by omega,h₂,h₃,hm ▸ h₄⟩

theorem launch (hp : Packed X (axisParity s) n (run s t).board)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir=.east)
    (hc : n<7) (ht : t ≤ N) (h0 : s.pos.1<X)
    (hend : X+11 ≤ (run s N).pos.1) :
    Paid s X N ∨ ∃ u, t ≤ u ∧ u ≤ N ∧ (run s u).pos.1 < X ∧
      Packed X (axisParity s) (n+1) (run s u).board := by
  let H := (run s t).pos.2
  obtain ⟨P,hs,hb⟩ := hp hc
  have hy : (X+H+1)%2=axisParity s := by
    rw [←axisParity_run s t]
    simp [axisParity,weight,Direction.horizontal,hd,hx,H]
  have hlink : Linked library X H (axisParity s) n (run s t) 0 P :=
    ⟨hs,fun r hr => by simp [live] at hr,
      fun r hr => by simpa [live] using hb r hr⟩
  have hpass : Passes 201 1 0 (rel X H (run s t).pos) (run s t).dir := by
    simpa [rel,hx,H,hd] using checked
  rw [Nat.add_comm n 1]
  exact pass_sound hpass (by decide) (by omega) hlink hy h0 ht hend

#print axioms pass_sound
#print axioms launch
end LangtonsAnt.FreshPieces.Seven

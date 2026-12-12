import FreshCatalog
import FreshStash

/-!
# Soundness of the unbounded-plane piece checker

Cost is conserved as active cost plus the sizes of the remaining passive
pieces.  A pass at cost six need not store the return mask because no
further launch is required from it.
-/

namespace LangtonsAnt.FreshPieces

variable {lib : Pool} {c b f k a : Nat} {p : Point} {d : Direction}

private theorem Passes.some (h : Passes lib f c b p d) :
    ∃ i, i<5 ∧ check lib (pick i) f c b p d = true := by
  unfold Passes at h
  split at h
  · exact ⟨0,by decide,h _ (by decide)⟩
  · exact h

private theorem Passes.advance (h : Passes lib (f+1) c b p d)
    (hx : 0 ≤ p.1) (hk : c ≤ k)
    (hu : ∀ next, attachments lib c b p next = true → next k a = true) :
    let e := turn (a.testBit (cell p)) d
    Passes lib f k (a ^^^ 2^(cell p)) (move p e) e := by
  let e := turn (a.testBit (cell p)) d
  have go (i : Nat) (hi : check lib (pick i) (f+1) c b p d = true)
      (hgood : ¬ (c < 5 ∧ 5 ≤ k ∧ pick i a = false)) :
      check lib (pick i) f k (a ^^^ 2^(cell p)) (move p e) e = true := by
    rw [check,ite_eq_right (by omega : ¬ p.1 < 0),Bool.and_eq_true] at hi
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
      have ha := Nat.mod_lt a (by decide : 0<5)
      exact ⟨a%5,ha,go _ (h _ ha) (by simp [pick])⟩
    rw [ite_eq_right hc] at h
    obtain ⟨i,hi,hok⟩ := h
    exact ⟨i,hi,go i hok (by omega)⟩

theorem reach_mono (h : c ≤ k) : reach c ≤ reach k := by
  unfold reach
  split <;> split <;> first | omega | split <;> first | omega | split <;> omega

theorem reach_le (c : Nat) : reach c ≤ 7 := by
  unfold reach; split <;> first | omega | split <;> omega

theorem rel_move (X Y : Int) (p : Point) (d : Direction) :
    rel X Y (move p d) = move (rel X Y p) d := by
  cases d <;> apply Prod.ext <;> simp only [rel,move] <;> omega

def Packed (lib : Pool) (X parity : Int) (n : Nat) (q : Board) : Prop :=
  n < 6 → ∃ P, Stash lib X parity n P ∧ ∀ r, X ≤ r.1 → (q r=true ↔ P r)

variable {s : State} {X Y parity : Int} {t N n : Nat} {P : Ink}

theorem pass_sound
    (h : Passes lib f c b (rel X Y (run s t).pos) (run s t).dir)
    (hpos : 0<c) (hc : c+n ≤ 6)
    (ha : Linked lib X Y parity n (run s t) b P)
    (hy : (X+Y+1)%2=parity)
    (ht : t ≤ N) (hend : X+reach (c+n)<(run s N).pos.1) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ (run s u).pos.1 < X ∧
      Packed lib X parity (c+n) (run s u).board := by
  induction f generalizing t n b P c with
  | zero =>
    obtain ⟨_,_,h₀⟩ := h.some
    contradiction
  | succ f ih =>
    obtain ⟨i,_,hi⟩ := h.some
    rw [check] at hi
    split at hi
    · rename_i hw
      simp only [rel] at hw
      refine ⟨t,Nat.le_refl _,ht,by omega,?_⟩
      intro hlt
      simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,show c≠6 by omega,false_or] at hi
      exact ha.close hy hpos hi
    rename_i he
    rw [Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨hx,hl,hu⟩ := hi.1
    simp only [rel] at hx hl hu he
    have hf : Frame (rel X Y (run s t).pos) := by
      have := reach_le c
      simp only [Frame,rel]
      omega
    have hn : t+1≤N := by
      by_cases h0 : t=N
      · rw [h0] at hx
        have := reach_mono (Nat.le_add_right c n)
        omega
      · omega
    obtain ⟨k,m,a,Q,hk,hm,hq,hp,hstep⟩ := ha.choose hy hc hf hl
    have hnext := h.advance (by simp only [rel];omega) hk hstep
    have han := hq.step hf hp
    have hrun : Passes lib f k (a ^^^ 2^cell (rel X Y (run s t).pos))
        (rel X Y (run s (t+1)).pos) (run s (t+1)).dir := by
      simp only [run_succ,step,hq.read hf hp,rel_move]
      exact hnext
    obtain ⟨u,h₁,h₂,h₃,h₄⟩ := ih hrun (by omega) (by omega) han hn (by rwa [hm])
    exact ⟨u,by omega,h₂,h₃,hm ▸ h₄⟩

theorem launch (hp : Packed catalog X (axisParity s) n (run s t).board)
    (hx : (run s t).pos.1=X) (hd : (run s t).dir=.east)
    (hc : n<6) (ht : t ≤ N)
    (hend : X+reach (n+1)<(run s N).pos.1) :
    ∃ u, t ≤ u ∧ u ≤ N ∧ (run s u).pos.1 < X ∧
      Packed catalog X (axisParity s) (n+1) (run s u).board := by
  let H := (run s t).pos.2
  obtain ⟨P,hs,hb⟩ := hp hc
  have hy : (X+H+1)%2=axisParity s := by
    rw [←axisParity_run s t]
    simp [axisParity,weight,Direction.horizontal,hd,hx,H]
  have hlink : Linked catalog X H (axisParity s) n (run s t) 0 P :=
    ⟨hs,fun r hr => by simp [live] at hr,
      fun r hr => by simpa [live] using hb r hr⟩
  have hpass : Passes catalog 200 1 0 (rel X H (run s t).pos) (run s t).dir := by
    simpa [rel,hx,H,hd] using checked
  rw [Nat.add_comm n 1] at hend ⊢
  exact pass_sound hpass (by decide) (by omega) hlink hy ht hend

#print axioms pass_sound
#print axioms launch

end LangtonsAnt.FreshPieces

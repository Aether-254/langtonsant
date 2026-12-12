import HammingBall

/-!
# Two changed cells must form a domino

A stripe containing just one changed cell needs an appropriately oriented
head at exactly one endpoint. Distinct x-coordinates force both heads
vertical, distinct y-coordinates force both horizontal. A gap between
them is excluded by the crossed-stripe bound.
-/
namespace LangtonsAnt.Hamming
open BoardTrace

structure Twin (u v : State) (p q : Point) : Prop where
  distinct : p ≠ q
  first : u.board p ≠ v.board p
  second : u.board q ≠ v.board q
  cover : Covers u.board v.board [p,q]

def Domino (p q : Point) : Prop :=
  (p.1-q.1).natAbs + (p.2-q.2).natAbs = 1

variable {s t : State} {p q : Point} {n : Nat} {b : Bool}

theorem Twin.swap (h : Twin s t p q) : Twin s t q p := by
  refine ⟨Ne.symm h.distinct,h.second,h.first,?_⟩
  intro z hz
  have := h.cover z hz
  simpa [or_comm] using this

theorem Twin.reverse (h : Twin s t p q) : Twin t s p q :=
  ⟨h.distinct,Ne.symm h.first,Ne.symm h.second,fun z hz => h.cover z (Ne.symm hz)⟩

theorem Twin.nodup (h : Twin s t p q) : [p,q].Nodup := by simp [h.distinct]

theorem Twin.odd (h : Twin s t p q) (he : coord b p ≠ coord b q) :
    stripe b (coord b p) s.board t.board [p,q] % 2 = 1 := by
  have hd := h.first
  rcases checkerSign_eq_one_or_neg_one p with hp | hp <;>
    cases hs : s.board p <;> cases ht : t.board p <;>
    simp [stripe,dye,delta,change,Ne.symm he,hp,hs,ht] at hd ⊢

private theorem ray_bit (u : State) (b : Bool) (X : Int) :
    ray b X u % 2 =
      if u.dir.horizontal = b ∧ coord b u.pos = X then 1 else 0 := by
  rw [← clip_parity,← ray_fold]
  unfold fold4
  omega

theorem Twin.endpoint (h : Twin s (run s n) p q) (he : coord b p ≠ coord b q) :
    (s.dir.horizontal = b ∧ coord b s.pos = coord b p) ∨
    ((run s n).dir.horizontal = b ∧ coord b (run s n).pos = coord b p) := by
  have hg := h.odd he
  have hv := stripe_run b (coord b p) s n h.nodup h.cover
  have ha := ray_bit s b (coord b p)
  have hb := ray_bit (run s n) b (coord b p)
  split at ha <;> split at hb <;> first | omega | solve | left;assumption | right;assumption

theorem Twin.ends (h : Twin s (run s n) p q) (he : coord b p ≠ coord b q) :
    s.dir.horizontal = b ∧ (run s n).dir.horizontal = b ∧
      ((coord b s.pos = coord b p ∧ coord b (run s n).pos = coord b q) ∨
       (coord b s.pos = coord b q ∧ coord b (run s n).pos = coord b p)) := by
  rcases h.endpoint he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases h.swap.endpoint (Ne.symm he) with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · omega
  · exact ⟨ha,hc,Or.inl ⟨hb,hd⟩⟩
  · exact ⟨hc,ha,Or.inr ⟨hd,hb⟩⟩
  · omega

theorem Twin.gap (h : Twin s (run s n) p q) (he : coord b p ≠ coord b q) :
    (coord b p - coord b q).natAbs = 1 := by
  have hv := (h.ends he).2.2
  apply Classical.byContradiction
  intro hn
  obtain ⟨X,hb⟩ : ∃ X, Between X (coord b p) (coord b q) := by
    refine ⟨min (coord b p) (coord b q)+1,?_⟩
    unfold Between
    omega
  have hx : Between X (coord b s.pos) (coord b (run s n).pos) := by
    unfold Between at *
    omega
  have ht := crossed_two b X s n h.nodup h.cover hx
  unfold Between at hb
  simp [tally,show coord b p ≠ X by omega,show coord b q ≠ X by omega] at ht

theorem Twin.domino (h : Twin s (run s n) p q) : Domino p q := by
  have hn := h.distinct
  rw [Ne,Prod.ext_iff] at hn
  unfold Domino
  by_cases hx : p.1 = q.1
  · have hy : coord true p ≠ coord true q := by simp only [coord,ite_true];omega
    have hg : (p.2-q.2).natAbs = 1 := h.gap hy
    omega
  · have h' : coord false p ≠ coord false q := hx
    have hg : (p.1-q.1).natAbs = 1 := h.gap h'
    by_cases hy : p.2 = q.2
    · omega
    · have haf := (h.ends h').1
      have hat := (h.ends (b := true) hy).1
      simp [haf] at hat

theorem twin_domino {i j : Nat} (h : Twin (run s i) (run s j) p q) :
    Domino p q := by
  rcases Nat.le_total i j with hij | hji
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [run_add] at h
    exact h.domino
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [run_add] at h
    exact h.reverse.domino

end LangtonsAnt.Hamming

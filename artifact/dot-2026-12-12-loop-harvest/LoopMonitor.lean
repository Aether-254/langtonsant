import LoopReturns

/-!
# Keeping finite observations while thinning for monotone deficits

Track a bounded observable together with its complement. If both are
nondecreasing the observable is the same at the two cuts.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
noncomputable section

theorem monitor (d u : Nat → Nat → Nat) (U R : Nat → Nat)
    (hu : ∀ i j, u i j ≤ U i) :
    ∃ a : Nat → Nat, (∀ k, R k ≤ a k) ∧ (∀ k, a k + R (k+1) < a (k+1)) ∧
      ∀ k, ∀ i ≤ k, d i (a k) ≤ d i (a (k+1)) ∧ u i (a k) = u i (a (k+1)) := by
  let g (m j : Nat) :=
    if m%3=0 then d (m/3) j else
    if m%3=1 then u (m/3) j else U (m/3) - u (m/3) j
  obtain ⟨a,ha,hb,hg⟩ := diagonal g R (fun k => 3*k+3) (by intro k;omega)
  refine ⟨a,ha,hb,?_⟩
  intro k i hi
  constructor
  · have hd := hg k (3*i) (by omega)
    simpa only [g,show 3*i%3=0 by omega,show 3*i/3=i by omega,↓reduceIte] using hd
  · have h₁ := hg k (3*i+1) (by omega)
    have h₂ := hg k (3*i+2) (by omega)
    simp only [g,Nat.one_ne_zero,show (3*i+1)%3=1 by omega,
      show (3*i+1)/3=i by omega,↓reduceIte] at h₁
    simp only [g,show (3*i+2)%3≠0 by omega,show (3*i+2)%3≠1 by omega,
      show (3*i+2)/3=i by omega,↓reduceIte] at h₂
    have := hu i (a k)
    have := hu i (a (k+1))
    omega

private def heading : Direction → Nat
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

private def code (s : State) : List Point → Nat
  | [] => heading s.dir
  | z::A => 2 * code s A + if s.board z then 1 else 0

private theorem bounded (s : State) (A : List Point) : code s A < 4*2^A.length := by
  induction A with
  | nil => simp only [code,List.length_nil]; cases s.dir <;> decide
  | cons z A ih =>
    rw [code,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    split <;> omega

private theorem decode {s t : State} {A : List Point} (h : code s A=code t A) :
    s.dir=t.dir ∧ ∀ z ∈ A, s.board z=t.board z := by
  induction A with
  | nil =>
    refine ⟨?_,by simp⟩
    simp only [code] at h
    have hin : ∀ d e, heading d=heading e → d=e := by
      intro d e
      cases d <;> cases e <;> decide
    exact hin _ _ h
  | cons z A ih =>
    rw [code,code] at h
    have he : code s A=code t A := by split at h <;> split at h <;> omega
    obtain ⟨hd,hu⟩ := ih he
    refine ⟨hd,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · cases hx : s.board p <;> cases hy : t.board p <;> simp [hx,hy] at h ⊢ <;> omega
    · exact hu p hm

theorem snapshots (d : Nat → Nat → Nat) (S : Nat → State) (A : Nat → List Point) (R : Nat → Nat) :
    ∃ a : Nat → Nat, (∀ k, R k ≤ a k) ∧ (∀ k, a k + R (k+1) < a (k+1)) ∧
      (∀ k, (S (a k)).dir = (S (a (k+1))).dir) ∧
      ∀ k, ∀ i ≤ k, d i (a k) ≤ d i (a (k+1)) ∧
        ∀ z ∈ A i, (S (a k)).board z = (S (a (k+1))).board z := by
  obtain ⟨a,ha,hb,hc⟩ := monitor d (fun i j => code (S j) (A i))
    (fun i => 4 * 2^(A i).length) R (fun i j => Nat.le_of_lt (bounded _ _))
  exact ⟨a,ha,hb,fun k => (decode (hc k 0 (Nat.zero_le _)).2).1,
    fun k i hi => ⟨(hc k i hi).1,(decode (hc k i hi).2).2⟩⟩

end
end LangtonsAnt.RangePower.Patch.Loop

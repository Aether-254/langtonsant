import ClusterSeed

/-! At full active cost there is no passive card at all.
A checked slot therefore suffices to finish the test deterministically. -/

namespace LangtonsAnt.FreshPieces.Cluster

def Allowed (p : Point) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 30 ∧ -40 ≤ p.2

def Inside (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < 30 ∧ -39 ≤ p.2

theorem column {p : Point} (hp : Allowed p) :
    Octet.slot p % 32 = (p.1+1).toNat := by
  unfold Allowed at hp
  unfold Octet.slot
  omega

theorem travel {p : Point} (h : Inside p) (d : Direction) :
    Allowed (move p d) ∧ Octet.jump (Octet.slot p) d = Octet.slot (move p d) ∧ (move p d).1 ≤ p.1+1 := by
  unfold Inside at h
  cases d <;> simp only [Allowed,move,Octet.jump,Octet.slot] <;> omega

theorem unpack_slot {p : Point} (hp : Allowed p) : Octet.unpack (Octet.slot p)=p := by
  unfold Allowed at hp
  apply Prod.ext <;> simp only [Octet.unpack,Octet.slot] <;> omega

variable {R : Plan} {s : State} {X Y parity : Int} {t N b f : Nat} {P : Ink}

def Back (s : State) (X : Int) (t N : Nat) : Prop :=
  ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1 < X

theorem solid_sound (hr : Valid R)
    (h : solid R.reach f b (Octet.slot (rel X Y (run s t).pos)) (run s t).dir = true)
    (ha : Linked R X Y parity 0 (run s t) b P)
    (hp : Allowed (rel X Y (run s t).pos))
    (ht : t≤N) (hend : X+(R.reach:Int) ≤ (run s N).pos.1) : Arrived s X N ∨ Back s X t N := by
  induction f generalizing t b with
  | zero => contradiction
  | succ f ih =>
    rw [solid] at h
    have hnib := column hp
    split at h
    · rename_i hz
      right
      refine ⟨t,Nat.le_refl _,ht,?_⟩
      simp only [Allowed,rel] at hp hz hnib
      omega
    rename_i hz
    split at h
    · rename_i hready
      rw [unpack_slot hp] at hready
      exact .inl (ready_sound hr ha (by decide) ht hready.2)
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have hreach := hr.reach
    have hlt : (rel X Y (run s t).pos).1 < (R.reach:Int) := by
      have := h.1; omega
    have hi : Inside (rel X Y (run s t).pos) := by
      have := h.1
      unfold Allowed at hp
      unfold Inside
      unfold Octet.slot at *
      omega
    have hf : Octet.Frame (rel X Y (run s t).pos) := by
      unfold Inside at hi; unfold Octet.Frame; omega
    have hs : t+1 ≤ N := by
      by_cases ht0 : t=N
      · rw [ht0] at hlt; simp only [rel] at hlt; omega
      · omega
    have hu : ¬P (run s t).pos := by
      intro hbad
      obtain ⟨k,m,_,_,_,hk,hm,_⟩ := ha.stash.take hbad
      omega
    have he : Octet.slot (rel X Y (run s t).pos)-1 = Octet.cell (rel X Y (run s t).pos) := by
      unfold Inside at hi; unfold Octet.slot Octet.cell; omega
    have hnext := h.2
    dsimp only at hnext
    rw [(travel hi _).2.1,he] at hnext
    have hh : solid R.reach f (b ^^^ 2^Octet.cell (rel X Y (run s t).pos))
        (Octet.slot (rel X Y (run s (t+1)).pos)) (run s (t+1)).dir = true := by
      simp only [run_succ,step,ha.read hf hu,rel_move]
      exact hnext
    have hp' : Allowed (rel X Y (run s (t+1)).pos) := by
      simp only [run_succ,step,rel_move]
      exact (travel hi _).1
    rcases ih hh (ha.step hf hu) hp' hs with harr|⟨j,hj,hj',hjx⟩
    · exact .inl harr
    · exact .inr ⟨j,by omega,hj',hjx⟩

#print axioms solid_sound
end LangtonsAnt.FreshPieces.Cluster

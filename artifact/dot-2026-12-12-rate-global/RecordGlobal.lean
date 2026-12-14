import RecordUnion

/-!
# Zero entropy of the union, not just each individual run

At each length one common finite dictionary covers every realized
record word. Its size grows subexponentially in integer arithmetic.
The seed, initial ink rectangle and start may vary independently
between all counted factors.
-/
namespace LangtonsAnt.FinitePassage.Span
open Signal

def Realized (n : Nat) (w : List Bool) : Prop :=
  ∃ (s : State) (a b c d : Int) (T : Nat), InkRectangle s a b c d ∧
    factor s a b c d T n=w

def globalBlock (k : Nat) : Nat := 2^(2^(8*k*(bitWidth (2*k)+1)))

def globalThreshold (k : Nat) : Nat := 16*k*(bitWidth (2*k)+1)*globalBlock k

theorem global_scale (k : Nat) :
    2*(8*k*(bitWidth (2*k)+1))≤recordCharge (globalBlock k) := by
  let D := 8*k*(bitWidth (2*k)+1)
  have h₁ : 2^D≤Nat.log2 (globalBlock k) :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.two_pow_pos _))).mpr (Nat.le_refl _)
  have h₂ : D≤Nat.log2 (Nat.log2 (globalBlock k)) :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h₁))).mpr h₁
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₂) (Nat.le_max_left _ _)

theorem global_dictionary {k n : Nat} (hk : 0<k) (hn : globalThreshold k≤n) :
    ∃ ws : List (List Bool), ws.length≤2^(n/k) ∧ ∀ w, Realized n w → w∈ws := by
  have hq : 4*k≤2^bitWidth (2*k) := by have := skip_size (2*k);omega
  obtain ⟨ws,hl,hw⟩ := union_bound (Nat.two_pow_pos _)
    (Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.succ_pos _)) (global_scale k)
    n (bitWidth (2*k))
  refine ⟨ws,Nat.le_trans (Nat.le_of_eq hl) (union_size hk hq hn),?_⟩
  rintro w ⟨s,a,b,c,d,T,h,rfl⟩
  exact hw s a b c d T h

theorem global_zero_entropy (k : Nat) :
    ∀ n≥globalThreshold k, ∀ ws : List (List Bool), ws.Nodup →
      (∀ w∈ws, Realized n w) → ws.length^k≤2^n := by
  intro n hn ws hd hw
  by_cases hk : 0<k
  · obtain ⟨ys,hl,hy⟩ := global_dictionary hk hn
    have hs : ws⊆ys := fun {w} hm => hy w (hw w hm)
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans (hd.length_le_of_subset hs) hl) k)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n k)
  rw [show k=0 by omega,Nat.pow_zero]
  exact Nat.two_pow_pos _

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.global_scale
#print axioms LangtonsAnt.FinitePassage.Span.global_dictionary
#print axioms LangtonsAnt.FinitePassage.Span.global_zero_entropy

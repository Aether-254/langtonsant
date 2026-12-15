import CriticalMass

/-!
# Long common misses despite positive lower frequencies

Every prefix threshold forces a simultaneous miss of all monitored
sites within an explicit deadline. At the beginning of the miss the
trajectory has already accumulated the full cost of the block.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)
noncomputable section

variable {s t : State} {A : List Point} {m a b d D N K : Nat}

def deadline (m a b d : Nat) := a*cap m d/b+1

def Swing (A : List Point) (t : State) (m a b d : Nat) :=
  ∃ i, 0<i ∧ i+d≤deadline m a b d ∧
    b*i+b*d≤a*inside A t i ∧ inside A (run t i) d=0

theorem Tall.swing (h : Tall A t a b (deadline m a b d))
    (hb : 0<b) (hd : 0<d) (ha : A.length≤m) :
    Swing A t m a b d := by
  have hu : a*cap m d < b*deadline m a b d := by
    rw [Nat.mul_comm b]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  have hv : cap m d < inside A t (deadline m a b d) := by
    apply Nat.lt_of_not_ge
    intro he
    have := Nat.mul_le_mul_left a he
    have := h _ (Nat.le_refl _)
    omega
  obtain ⟨i,hi,hz⟩ := empty ha hv
  have ht := h _ hi
  rw [Nat.mul_add,split,hz,Nat.add_zero] at ht
  refine ⟨i,?_,hi,ht,hz⟩
  have := Nat.mul_pos hb hd
  apply Nat.lt_of_not_ge
  intro he
  rw [show i=0 by omega,show inside A t 0=0 by rfl,Nat.mul_zero,Nat.mul_zero] at ht
  omega

theorem Full.swings (h : Full A t a b) (hb : 0<b) (ha : A.length≤m) :
    ∀ d, 0<d → Swing A t m a b d :=
  fun _ hd => Tall.swing (fun i _ => h i) hb hd ha

theorem Full.late (h : Full A t a b) (hb : 0<b) (U K d : Nat) :
    ∃ i>U, b*i + K < a*inside A t i ∧ inside A (run t i) d=0 := by
  let L := stepSize b (a*U+K)+d
  have ht : a*U+K<b*L := by
    have := step_le hb (a*U+K)
    rw [show L=stepSize b (a*U+K)+d by rfl,Nat.mul_add]
    omega
  have hl : 0<L := Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)
  obtain ⟨i,_,_,hv,hz⟩ := h.swings hb (Nat.le_refl _) L hl
  refine ⟨i,?_,by omega,?_⟩
  · apply Nat.lt_of_not_ge
    intro hi
    have := Phase.complement A t i
    have := Nat.mul_le_mul_left a (by omega : inside A t i ≤ U)
    omega
  · rw [show L=d+stepSize b (a*U+K) by unfold L;omega,split] at hz
    omega

theorem critical (hb : 0<b) (hs : ∀ t, Margin t m a b D N)
    (hn : ¬Uniform (m+1) a b) :
    ∃ t A, Canonical t ∧ Essential A t (m+1) a D N ∧
      Full A t a b ∧ ∀ d, 0<d → Swing A t (m+1) a b d := by
  obtain ⟨t,A,hc,hl,_,hu⟩ := (no_uniform hb).mp hn
  exact ⟨t,A,hc,hu.essential (hs _) hl,hu,hu.swings hb hl⟩

theorem critical_check (hb : 0<b) (hk : check m a b K=true)
    (hn : ¬Uniform (m+1) a b) :
    ∃ t A, Canonical t ∧
      Essential A t (m+1) a (2*coeff m a b K) (onset m a b K) ∧
      Full A t a b ∧ ∀ d, 0<d → Swing A t (m+1) a b d :=
  critical hb (fun t _ hl _ => ((check_iff hb).mp hk).strict hb t hl) hn

theorem critical_echo (hb : 0<b)
    (hs : ∀ T B, B.length≤m → ∀ n≥N, D*(a*inside B (run s T) n)+n ≤ D*(b*n))
    (hn : ¬Along s (m+1) a b) :
    ∃ t A, Canonical t ∧ Echo s t ∧ Essential A t (m+1) a D N ∧
      Full A t a b ∧ ∀ d, 0<d → Swing A t (m+1) a b d := by
  obtain ⟨t,A,hc,he,hl,_,hu⟩ := (no_along hb).mp hn
  exact ⟨t,A,hc,he,hu.essential (he.margin hs) hl,hu,hu.swings hb hl⟩

end
end LangtonsAnt.RangePower.Root.Adaptive

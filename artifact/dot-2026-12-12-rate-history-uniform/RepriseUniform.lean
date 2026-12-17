import RepriseTail
import NoisySparse

/-!
# Uniform prefix recurrence and sparse approximation on arbitrary windows
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Cost Noisy

/-- Every interval of length L contains a complete occurrence of the
n-symbol prefix. L may depend on n, but not on the interval start. -/
def Uniform (w : Nat → Bool) :=
  ∀ n, ∃ L, 0<L ∧ ∀ t, ∃ b≥t, b+n≤t+L ∧ ∀ i<n, w (b+i)=w i

/-- Arbitrarily small mismatch fractions along arbitrarily long
windows; neither start nor observer is required to be fixed. -/
def Near (s : State) (w : Nat → Bool) :=
  ∀ c N, ∃ n≥N, ∃ t p, c*errors s p w t n<n

/-- At least one 1 on every L-symbol interval. -/
def Dense (w : Nat → Bool) (L : Nat) := ∀ t, ∃ i<L, w (t+i)=true

variable {s : State} {w : Nat → Bool} {P L : Nat}

theorem uniform_of_cycle (h : Cycle w P) (hp : 0<P) : Uniform w := by
  intro n
  refine ⟨P+n,by omega,fun t => ?_⟩
  obtain ⟨l,ht,hl⟩ := round_up hp t
  exact ⟨P*l,ht,by omega,fun i _ => h.lift i l⟩

theorem Uniform.recurrent (h : Uniform w) : Recurrent w := by
  intro n A
  obtain ⟨_,_,he⟩ := h n
  obtain ⟨b,hb,_,hg⟩ := he A
  exact ⟨b,hb,hg⟩

theorem Uniform.dense (h : Uniform w) (hm : Nonempty w) :
    ∃ L, 0<L ∧ Dense w L := by
  obtain ⟨j,hj⟩ := hm
  obtain ⟨L,hL,he⟩ := h (j+1)
  refine ⟨L,hL,fun t => ?_⟩
  obtain ⟨b,hb,hg,hu⟩ := he t
  exact ⟨b+j-t,by omega,by rw [show t+(b+j-t)=b+j by omega,hu j (by omega),hj]⟩

theorem Dense.blocks (h : Dense w L) (k : Nat) : k≤marks w (L*k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.mul_succ,marks_add]
    obtain ⟨i,hi,hb⟩ := h (L*k)
    have hm : 0<marks (fun j => w (L*k+j)) L :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem
        (List.mem_filter.mpr ⟨List.mem_range.mpr hi,hb⟩))
    omega

theorem Dense.lower (h : Dense w L) (hL : 0<L) {n : Nat} (hn : L≤n) :
    n≤2*L*marks w n := by
  have hg := Nat.mod_add_div n L
  have hm := Nat.mod_lt n hL
  have hd := h.blocks (n/L)
  have hx : n/L≤marks w n := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show L*(n/L)≤n by omega)
    have he := congrArg (marks w) hr
    rw [marks_add] at he
    omega
  have h₁ := Nat.mul_le_mul_left L hx
  have h₂ := Nat.le_mul_of_pos_right L (Nat.le_trans (Nat.div_pos hn hL) hx)
  rw [Nat.mul_assoc]
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.uniform_of_cycle
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Uniform.recurrent
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Uniform.dense
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Dense.blocks
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.Dense.lower

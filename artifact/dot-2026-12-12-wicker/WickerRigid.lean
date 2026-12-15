import WickerSpread
import WickerCeiling

/-!
# Rigidity under parse interchange

A language may overaccept or underaccept away from the three-arm
family. It only needs to accept the repeated diagonal payloads and to
enforce the two coordinatewise inequalities on the entire aligned
family at this one length.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 1000000
variable {α : Type} {g : Grammar α} {P : List Bool → Prop}
  {n l w i : Nat} {xs ys : List Bool} {x y : Feed} {m : Mark α}

def Chain (k : Nat) (x y z : Feed) :=
  ∀ i<k, (x i=true → y i=true) ∧ (y i=true → z i=true)

structure Controls (P : List Bool → Prop) (n : Nat) : Prop where
  permits : ∀ xs, P (payload n xs)
  requires : ∀ x y z, P (weave (6*n) x y z) → Chain (6*n) x y z

theorem both (p : Controls P n) (h : l+w≤(diagonal (6*n) x).length)
    (v : Guards l w (diagonal (6*n) x) (diagonal (6*n) y))
    (a : P (splice l w (diagonal (6*n) x) (diagonal (6*n) y)))
    (b : P (splice l w (diagonal (6*n) y) (diagonal (6*n) x)))
    (k : i<6*n) (d : x i≠y i) :
    region l w (startA i)=region l w (startB (6*n) i) ∧
    region l w (startB (6*n) i)=region l w (startC (6*n) i) := by
  have h' : l+w≤(diagonal (6*n) y).length := by rw [diag_len] at h ⊢ <;> assumption
  rw [exchange h v] at a
  rw [exchange h' v.symm] at b
  obtain ⟨r,s⟩ := p.requires _ _ _ a i k
  obtain ⟨t,u⟩ := p.requires _ _ _ b i k
  exact ⟨lock d r t,lock d s u⟩

theorem rigid (p : Controls g.spells n)
    (u : xs.length=n) (v : ys.length=n)
    (a : Selected g (height n) (payload n xs) m)
    (b : Selected g (height n) (payload n ys) m) : xs=ys := by
  apply bit_ext (u.trans v.symm)
  intro j t
  have f := a.fits
  rw [length] at f
  obtain ⟨i,k,r,q⟩ := address (u ▸ t) a.big f
  by_cases e : bit xs j=bit ys j
  · exact e
  have d : again n xs i≠again n ys i := by unfold again;rw [r];exact e
  obtain ⟨s,z⟩ := both p a.fits (a.boundary b) (a.cross b) (b.cross a) k d
  exact (divided a.small q s z).elim

theorem grammar_bound (p : Controls g.spells n) :
    2^n≤g.labels.length*((144*n+32+1)^2*65536) := by
  apply budget (payload n) (length n) p.permits (H:=height n)
    (by unfold height;omega) (by unfold height;omega)
  exact fun _ _ u v _ => rigid p u v

theorem defeats (g : Grammar α) : ¬Controls g.spells (reach g.labels.length) := by
  intro p
  exact Nat.not_lt_of_le (grammar_bound p) (too_many _).2

#print axioms both
#print axioms rigid
#print axioms grammar_bound
#print axioms defeats
end LangtonsAnt.Pigment.Wicker

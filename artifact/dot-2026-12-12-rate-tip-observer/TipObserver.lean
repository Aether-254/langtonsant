import TipPerpetual

/-!
# A short-circuiting observer of a fixed departure signal
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

/-- A stream of untagged historical enlargement bits, not cell read colors. -/
def marks (v : View) (t : Nat) := Span.record v.s v.a v.b v.c v.d t

def compareAt (g : Nat → Bool) (t q : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => (g (t+i) == decide (i%q=0)) && compareAt g t q n (i+1)

/-- Test from a claimed mark. The first wrong bit terminates the scan. -/
def anchor (g : Nat → Bool) (t m : Nat) :=
  compareAt g t (delay m) (delay m*horizon m+1) 0

def seek (g : Nat → Bool) (m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, t => bif g t then anchor g t m else seek g m n (t+1)

/-- Locate the first mark within one period and then test its phase. -/
def findPhase (g : Nat → Bool) (t m : Nat) := seek g m (delay m) t

variable {v : View} {g f : Nat → Bool} {m n t q i : Nat}

theorem compareAt_iff :
    compareAt g t q n i=true ↔ ∀ j, i≤j → j<i+n → (g (t+j)=true ↔ j%q=0) := by
  induction n generalizing i with
  | zero => simp [compareAt];omega
  | succ n ih =>
    rw [compareAt,Bool.and_eq_true,beq_iff_eq,ih,Bool.eq_iff_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨h,k⟩ j hi hn
      by_cases he : i=j
      · exact he ▸ h
      exact k j (by omega) (by omega)
    exact fun h => ⟨h i (by omega) (by omega),fun j ha hb => h j (by omega) (by omega)⟩

theorem anchor_iff (hm : 0<m) (hl : v.Legit) :
    anchor (marks v) t m=true ↔ Train v t (delay m) := by
  rw [anchor,compareAt_iff]
  constructor
  · intro h
    apply (perpetual hm hl).mp
    constructor
    · intro i hi
      have hi' := Nat.mul_le_mul_left (delay m) hi
      exact (h _ (Nat.zero_le _) (by omega)).mpr (Nat.mul_mod_right _ _)
    intro i hi j hj he
    have hk := Nat.mul_le_mul_left (delay m) hi
    rw [Nat.mul_succ] at hk
    have hh := (h (delay m*i+(1+j)) (Nat.zero_le _) (by omega)).mp
      (by rw [←Nat.add_assoc,←Nat.add_assoc];exact he)
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at hh
    omega
  exact fun h i _ _ => h i

theorem anchor_window (he : ∀ i, t≤i → i≤t+delay m*horizon m → g i=f i) :
    anchor g t m=anchor f t m := by
  rw [Bool.eq_iff_iff,anchor,anchor,compareAt_iff,compareAt_iff]
  exact ⟨fun h i hi hj => by rw [←he _ (by omega) (by omega)];exact h i hi hj,
         fun h i hi hj => by rw [he _ (by omega) (by omega)];exact h i hi hj⟩

theorem seek_window (he : ∀ i, t≤i → i<t+n+delay m*horizon m → g i=f i) :
    seek g m n t=seek f m n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [seek,seek,he t (by omega) (by omega),anchor_window
      (g:=g) (f:=f) (t:=t) (m:=m) (fun i hi hj => he i hi (by omega)),
      ih (t:=t+1) (fun i hi hj => he i (by omega) (by omega))]

theorem findPhase_window
    (he : ∀ i, t≤i → i<t+delay m*(horizon m+1) → g i=f i) :
    findPhase g t m=findPhase f t m := by
  apply seek_window
  intro i hi hj
  apply he _ hi
  rw [Nat.mul_succ]
  omega

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.anchor_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.anchor_window
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.findPhase_window

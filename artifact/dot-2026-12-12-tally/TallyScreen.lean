import TallyFull

/-!
# An explicit classifier for all radius and count bounds

Filter the 104 possible offsets by mandatory radius and mandatory
ink count. For each surviving offset either the full query cone is
covered inside the box, or the support is already exhausted by the
mandatory cells.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Seal Fuse Meter SpanRay Pocket
set_option maxHeartbeats 0
variable {i : Fin 104} {n R C : Nat} {f : FiniteState}

def screen (R C : Nat) (xs : List Bool) : Bool :=
  (List.finRange 104).any fun i =>
    decide (capacity i≤R ∧ count i≤C) && xs == motif i xs.length

theorem at_eleven (a : 3≤R) (h : capacity i≤R) (m : (mask i).length≤11)
    (small : f.black.length≤11) (l : toll R 11≤n) (w : Window f.toState i n) :
    Signal f.toState i := by
  have z := (cardinal i).1
  have x := (cardinal i).2.2.1.mp (by omega)
  rw [eleven a] at l
  rcases x with x|x
  · rw [show i=12 from Fin.ext x] at w ⊢
    exact eligible small (w.shorten (m:=80) (by split at l <;> omega)) (by decide)
      (Or.inl rfl) known_fees.1
  rw [show i=83 from Fin.ext x] at h w ⊢
  change 4≤R at h
  exact eligible small (w.shorten (m:=96) (by split at l <;> omega)) (by decide)
    (Or.inr rfl) known_fees.2.1

theorem at_capacity (z : Chart) (d : DotOK) (a : 3≤R) (b : 12≤C)
    (size : capacity i≤R) (full : count i=C) (box : Bounded f.toState R)
    (cap : f.black.length≤C) (long : toll R C≤n) (w : Window f.toState i n) :
    Signal f.toState i := by
  by_cases l : 182≤i.val+n
  · exact force_full d l (by rw [←z.cardinal i,full];exact cap) w
  have r : R=3 := by
    by_cases e : 4≤R
    · have q := roomy e b;omega
    omega
  subst R
  by_cases e : 14≤C
  · rw [three e] at long
    exact Pocket.force Pocket.plan size long box w
  have q := z.few i size (by omega)
  have t := baseline a b
  omega

theorem force (z : Chart) (d : DotOK)
    (size : capacity i≤R) (pay : count i≤C) (box : Bounded f.toState R)
    (cap : f.black.length≤C) (long : toll R C≤n) (w : Window f.toState i n) :
    Signal f.toState i := by
  have a : 3≤R := Nat.le_trans (capacities i).1 size
  have m : (mask i).length≤C := by rw [←z.cardinal];exact pay
  have low := (cardinal i).1
  by_cases eleven : C=11
  · subst C;exact at_eleven a size m cap long w
  have b : 12≤C := by omega
  by_cases e : count i=C
  · exact at_capacity z d a b size e box cap long w
  exact force_spare z a b size (by omega) long box w

theorem recognizes (z : Chart) (d : DotOK) (box : Bounded f.toState R)
    (cap : f.black.length≤C) (long : toll R C≤n) :
    screen R C (sample f.toState n)=true ↔ Immediate f.toState := by
  have len : (sample f.toState n).length=n := by simp [sample]
  simp only [screen,len,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,motif_iff]
  constructor
  · rintro ⟨i,⟨u,v⟩,w⟩
    exact ⟨i,force z d u v box cap long w⟩
  rintro ⟨i,h⟩
  exact ⟨i,⟨(Pocket.fits_iff capacities).mp (Pocket.necessary box h),
    by rw [z.cardinal];exact Nat.le_trans h.lower cap⟩,fun k _ => h k⟩

#print axioms at_eleven
#print axioms at_capacity
#print axioms force
#print axioms recognizes
end LangtonsAnt.Pigment.Tally

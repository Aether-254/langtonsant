import StaircaseReceipt

/-!
# Unique minimum-support source for a maximal southeast endpoint

At fixed starting point and r>0 the entire starting state is
unique when no more than r−1 initial black marks in total
are allowed. This is stronger than an active-only condition.
-/
namespace LangtonsAnt.Foreland.Staircase
open Plimsoll Capstan Mooring
set_option maxHeartbeats 800000
variable {s : State} {r n j k : Nat} {p : Point}

def Small (s : State) (r : Nat) :=
  ∃ ps : List Point, ps.length≤r-1 ∧ ∀ p, s.board p=true → p∈ps

def source (o : Point) (r : Nat) : State :=
  ⟨fun p => decide (p∈marks o r),o,.north⟩

theorem Small.finite (g : Small s r) : FiniteSupport s.board := by
  obtain ⟨ps,_,y⟩ := g
  exact ⟨ps,y⟩

theorem Small.budget (g : Small s r) : (active s (2*r)).length≤r-1 := by
  obtain ⟨ps,z,y⟩ := g
  exact Nat.le_trans ((simple s _).1.length_le_of_subset
    (show active s (2*r) ⊆ ps from fun p m => y p (Plimsoll.active_iff.mp m).2)) z

theorem source_small (o : Point) (r : Nat) : Small (source o r) r :=
  ⟨marks o r,Nat.le_of_eq (marks_length _ _),fun _ h => of_decide_eq_true h⟩

theorem atEven_inj {o : Point} {m : Nat} (e : atEven o k=atEven o m) : k=m := by
  have h := congrArg Prod.fst e
  change o.1+k=o.1+m at h
  omega

theorem source_receipt (o : Point) (r : Nat) : Receipt (source o r) r := by
  refine ⟨rfl,?_⟩
  intro k q
  have g : atEven o k ∈ marks o r ↔ k≠0 := by
    rw [marks_iff]
    constructor
    · rintro ⟨m,e,_,a⟩
      have z := atEven_inj a
      omega
    exact fun v => ⟨k,by omega,q,rfl⟩
  have y : atOdd o k ∉ marks o r := by
    intro v
    obtain ⟨j,_,_,e⟩ := marks_iff.mp v
    have h := congrArg level e
    rw [odd_level,even_level] at h
    omega
  simp [Clue,source,g,y]

theorem Finish.exact_ink (h : Finish s r) (g : Small s r) (e : 0<r) :
    s.board p=true ↔ p∈marks s.pos r := by
  have w := h.receipt g.budget e
  obtain ⟨ps,z,y⟩ := g
  have a := all_used (Nat.le_refl _) (Nat.zero_le _) y z h.hlock
  rw [marks_iff,←w.active_iff]
  exact ⟨fun m => (a.2 p).mp (y p m),fun m => (Plimsoll.active_iff.mp m).2⟩

theorem Finish.unique (h : Finish s r) (g : Small s r) (e : 0<r) :
    s=source s.pos r := by
  have d := h.launch g.budget e
  have b : s.board=(source s.pos r).board := by
    funext p
    have a := h.exact_ink (p:=p) g e
    cases y : s.board p
    · exact (decide_eq_false (fun w => Bool.false_ne_true (y.symm.trans (a.mpr w)))).symm
    exact (decide_eq_true (a.mp y)).symm
  cases s with
  | mk f o t =>
    change f=(source o r).board at b
    change t=Direction.north at d
    rw [b,d];rfl

theorem source_iff (e : 0<r) :
    Finish s r ∧ Small s r ↔ s=source s.pos r := by
  constructor
  · exact fun ⟨h,g⟩ => h.unique g e
  intro a
  exact a.symm ▸ (show Finish (source s.pos r) r ∧ Small (source s.pos r) r from
    ⟨(source_receipt _ _).finish,source_small _ _⟩)

#print axioms Small.finite
#print axioms Small.budget
#print axioms source_small
#print axioms atEven_inj
#print axioms source_receipt
#print axioms Finish.exact_ink
#print axioms Finish.unique
#print axioms source_iff
end LangtonsAnt.Foreland.Staircase

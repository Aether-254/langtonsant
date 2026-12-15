import RibbonCounter

/-!
# Fixed-grid encoding of the known cells in a trace

The indexed square is [-16,15]². Cells not reached by the trace
remain free to the west of x=0, and are white on its other side.
Cells outside the square may be present in the memory; they are
deliberately ignored by the encoding and never queried in-grid.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Entry

def grid (p : Point) : Prop := -16≤p.1 ∧ p.1<16 ∧ -16≤p.2 ∧ p.2<16

instance (p : Point) : Decidable (grid p) := by unfold grid;infer_instance

def ux (p : Point) := (p.1+16).toNat
def uy (p : Point) := (p.2+16).toNat
def ix (x y : Nat) := Nat.add (Nat.mul 32 x) y
def index (p : Point) := ix (ux p) (uy p)

def paint (w i : Nat) (c : Bool) :=
  let b := Nat.shiftLeft 1 i
  let m := Nat.lor w b
  bif c then m else Nat.xor m b

def bit (w i : Nat) := Nat.beq (Nat.land 1 (Nat.shiftRight w i)) 1

def initWord (seen : Bool) : Memory → Nat
  | [] => 0
  | (p,c)::u =>
    if grid p then paint (initWord seen u) (index p) (seen || c)
    else initWord seen u

def Fits (s : State) (v b : Nat) : Prop :=
  ∀ p, grid p → 0≤p.1 ∨ bit v (index p)=true → s.board p=bit b (index p)

variable {s : State} {v b : Nat} {p q : Point}

theorem index_eq (hp : grid p) (hq : grid q) : index p=index q ↔ p=q := by
  constructor
  · intro he
    change 32*(p.1+16).toNat+(p.2+16).toNat=32*(q.1+16).toNat+(q.2+16).toNat at he
    unfold grid at hp hq
    exact Prod.ext (by omega) (by omega)
  rintro rfl
  rfl

theorem bit_test (w i : Nat) : bit w i=w.testBit i := by
  apply Bool.eq_iff_iff.mpr
  change Nat.beq (1 &&& (w >>> i)) 1=true ↔ _
  rw [Nat.beq_eq,Nat.one_and_eq_mod_two]
  conv => rhs; rw [←Nat.add_zero i,←Nat.testBit_shiftRight,Nat.testBit_zero,decide_eq_true_eq]

theorem bit_paint (w i j : Nat) (c : Bool) :
    bit (paint w i c) j=if j=i then c else bit w j := by
  rw [bit_test,bit_test]
  have hb : Nat.shiftLeft 1 i=2^i := by change (1 <<< i)=_;rw [Nat.shiftLeft_eq,Nat.one_mul]
  cases c <;> simp only [paint,hb,Bool.cond_true,Bool.cond_false,Nat.lor_eq,Nat.xor_eq,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
  all_goals by_cases h : j=i
  all_goals first | (subst j;simp) | (simp [h,Ne.symm h])

theorem bit_init (hp : grid p) (u : Memory) (v : Bool) :
    bit (initWord v u) (index p)=
      match u.lookup p with | none => false | some c => v || c := by
  induction u with
  | nil => rw [bit_test];exact Nat.zero_testBit _
  | cons w u ih =>
    obtain ⟨q,c⟩ := w
    rw [initWord,List.lookup_cons]
    by_cases he : p=q
    · subst q
      rw [ite_eq_left hp,bit_paint,ite_eq_left rfl]
      simp
    rw [beq_eq_false_iff_ne.mpr he]
    split
    next hq => rw [bit_paint,ite_eq_right (mt (index_eq hp hq).mp he)];exact ih
    exact ih

theorem init_fits {u : Memory} (h : Valid u s) :
    Fits s (initWord true u) (initWord false u) := by
  intro p hp hh
  rw [bit_init hp] at hh ⊢
  have ht := h p
  rw [options] at ht
  cases he : u.lookup p with
  | some c =>
    rw [he] at ht
    exact List.mem_singleton.mp ht
  | none =>
    rw [he] at hh ht
    have hx : 0≤p.1 := hh.resolve_right (by decide)
    simp only [ite_eq_left hx,List.mem_singleton] at ht
    exact ht

theorem Fits.step (h : Fits s v b) (hp : grid s.pos) :
    Fits (LangtonsAnt.step s) (paint v (index s.pos) true)
      (paint b (index s.pos) (!(s.board s.pos))) := by
  intro p hq hh
  change flip _ _ _=_
  rw [bit_paint] at hh ⊢
  by_cases he : p=s.pos
  · subst p
    rw [flip_same,ite_eq_left rfl]
  have hn := mt (index_eq hq hp).mp he
  rw [ite_eq_right hn] at hh ⊢
  rw [flip_other _ he]
  exact h p hq hh

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.index_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bit_test
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bit_paint
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.bit_init
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.init_fits
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Fits.step

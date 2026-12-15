import BookCharge

/-!
# Charge a designated initial color before toggling it

Normalize with either original color designated as the limited
one. Only undiscovered sites need agree with the initial list. A
fresh query of the designated color increases the charge by one.
A repeat does not, even after many toggles.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook

def Sparse (s : State) (A : List Point) (b : Bool) (F : List Point) :=
  ∀ p∈A, s.board p=b → p∈F

def quota (b : Bool) (k c : Nat) := if b then c else k-c

structure Saved (s : State) (A : List Point) (b : Bool) (F : List Point)
    (k c : Nat) (t : Tape) : Prop where
  paid : Charged F (quota b k c) t
  rest : ∀ p∈A, ¬Known t p → s.board p=b → p∈F

variable {s : State} {A F : List Point} {k c : Nat} {b : Bool} {t : Tape}

theorem Saved.boot (h : Sparse s A b F) (ho : O∈A) (hw : s.board O=false) :
    Saved s A b F 1 0 Profile.white := by
  refine ⟨?_,fun p hp _ => h p hp⟩
  cases b
  · exact Charged.boot (h _ ho hw)
  · exact Nat.zero_le _

theorem Saved.next (h : Saved s A b F k c t) (hg : t.Good s) :
    ∀ p∈A, ¬Known (t.advance (s.board s.pos)) p → (step s).board p=b → p∈F := by
  intro p hp hn he
  have hd : p≠s.pos := by intro hu;subst p;exact hn (now hg _)
  apply h.rest p hp (fun h₀ => hn (h₀.next _))
  simpa only [step,flip,ite_eq_right hd] using he

theorem Saved.old (h : Saved s A b F k c t) (hg : t.Good s) :
    Saved (step s) A b F k c (t.advance (s.board s.pos)) :=
  ⟨h.paid.keep _,h.next hg⟩

theorem Saved.fresh (h : Saved s A b F k c t) (hg : t.Good s)
    (hl : ¬lit t=true) (hp : s.pos∈A) :
    Saved (step s) A b F (k+1) (if s.board s.pos then c+1 else c)
      (t.advance (s.board s.pos)) := by
  refine ⟨?_,h.next hg⟩
  by_cases he : s.board s.pos=b
  · have ht := h.paid.new hg hl (h.rest _ hp (fun ht => hl ((lit_iff hg).mpr ht)) he)
      (s.board s.pos)
    apply Nat.le_trans _ ht
    rw [he]
    cases b <;> simp [quota] <;> omega
  · apply Nat.le_trans _ (h.paid.keep (s.board s.pos))
    cases b <;> cases ht : s.board s.pos <;> simp [ht,quota] at * <;> omega

theorem Saved.bound (h : Saved s A b F k c t) : min c (k-c) ≤ F.length := by
  apply Nat.le_trans _ h.paid.bound
  cases b
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_left _ _

theorem payment (h : Saved s A b F k c t) (hc : Charged A k t)
    (ha : A.length≤18) : fee k c ≤ chart A.length F.length :=
  chart_mono hc.bound ha h.bound

end LangtonsAnt.RangePower.Root.TraceBook

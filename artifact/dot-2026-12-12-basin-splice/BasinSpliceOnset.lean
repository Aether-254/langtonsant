import BasinSpliceSingle

/-! The sharp first-visit onset at unit displacement. -/
namespace LangtonsAnt.Basin.Splice.Unit
open Ripple.Fibre Spray Oblique.Clock

def firstAt (n : Nat) := decide (n%10≤1 ∨ n%10=4 ∨ n%10=9 ∨ n=2 ∨ n=3 ∨ n=5)

def darkAt (n : Nat) := decide (n%10=4 ∨ n=3 ∨ n=5)

theorem band (n : Nat) :
    ((n/10:Nat):Int)-2≤(run seed n).pos.1 ∧ (run seed n).pos.1≤((n/10:Nat):Int) := by
  obtain ⟨k,i,hi,rfl⟩ : ∃ k i : Nat,i<10 ∧ n=10*k+i := ⟨n/10,n%10,by omega,by omega⟩
  have hq : ∀ r : Fin 10, -2≤(phase r).1.1 ∧ (phase r).1.1≤0 := by decide +kernel
  have hh : -2≤(phase i).1.1 ∧ (phase i).1.1≤0 := hq ⟨i,hi⟩
  rw [((visit (entries k)).2 i hi).1]
  simp only [vec]
  omega

theorem shifted {n : Nat} (hn : 20≤n) : Fresh seed (n+10) ↔ Fresh seed n := by
  have he (i : Nat) : (run seed (i+10)).pos=(run seed (n+10)).pos ↔
      (run seed i).pos=(run seed n).pos := by
    rw [(moves i (by omega)).1,(moves n (by omega)).1]
    simp [Prod.ext_iff]
  constructor
  · exact fun h i hi e => h (i+10) (by omega) ((he i).mpr e)
  · intro h i hi e
    by_cases hb : i<10
    · have hh := (band i).2
      rw [e] at hh
      have hl := (band (n+10)).1
      omega
    obtain ⟨j,rfl⟩ : ∃ j,i=j+10 := ⟨i-10,by omega⟩
    exact h j (by omega) ((he j).mp e)

theorem starter : ∀ i : Fin 30,
    Survey.fresh seed i=firstAt i ∧ blackTest seed i=darkAt i := by decide +kernel

theorem signals (n : Nat) :
    (Fresh seed n ↔ firstAt n=true) ∧ blackTest seed n=darkAt n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<30
    · have h₁ : Survey.fresh seed n=firstAt n := (starter ⟨n,hn⟩).1
      exact ⟨by rw [←h₁,Survey.fresh_iff];rfl,(starter ⟨n,hn⟩).2⟩
    obtain ⟨i,rfl⟩ : ∃ i,n=i+10 := ⟨n-10,by omega⟩
    obtain ⟨hf,hb⟩ := ih i (by omega)
    have ha : firstAt (i+10)=firstAt i := by
      simp only [firstAt,decide_eq_decide];omega
    have hd : darkAt (i+10)=darkAt i := by
      simp only [darkAt,decide_eq_decide];omega
    rw [shifted (by omega),ha,hd,←hb]
    refine ⟨hf,Bool.eq_iff_iff.mpr ?_⟩
    rw [Spray.test,Spray.test,shifted (by omega),moves.reads_periodic (Nat.zero_le _)]

theorem passage (n : Nat) :
    (volume seed (n+10)=volume seed n+4 ↔ 6≤n) ∧
    (initiallyBlack seed (n+10)=initiallyBlack seed n+1 ↔ 6≤n) := by
  have early : ∀ i : Fin 7,
      (volume seed (i.val+10)=volume seed i.val+4 ↔ 6≤i.val) ∧
      (initiallyBlack seed (i.val+10)=initiallyBlack seed i.val+1 ↔ 6≤i.val) :=
    by decide +kernel
  by_cases hn : n<6
  · exact early ⟨n,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,n=6+j := ⟨n-6,by omega⟩
  clear hn
  induction j with
  | zero => exact early ⟨6,by decide⟩
  | succ j ih =>
    have hf : Fresh seed (6+j+10) ↔ Fresh seed (6+j) := by
      rw [(signals _).1,(signals _).1]
      simp only [firstAt,decide_eq_true_eq];omega
    have hb : blackTest seed (6+j+10)=blackTest seed (6+j) := by
      rw [(signals _).2,(signals _).2]
      simp only [darkAt,decide_eq_decide];omega
    have := matched hf
    rw [show 6+j.succ+10=6+j+10+1 by omega,show 6+j.succ=6+j+1 by omega,
      count_step seed (6+j+10),count_step seed (6+j),hb]
    omega

end LangtonsAnt.Basin.Splice.Unit

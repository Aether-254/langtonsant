import SnowLoopSplice

/-!
# A linear charge for repeats

The first repeat at time j=i+n+2 always consumes one repeat.
If the two departures coincide and j+1 is queried, the successor
p(j+1)=p(i+1) is a second repeat in the original path and a
first query in the retained one.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding

theorem total_dominated {f g : Nat → Int} {m : Nat}
    (h : ∀ k, k<m → f k≤g k) : total m f≤total m g := by
  induction m with
  | zero => exact Int.le_refl _
  | succ m ih =>
    rw [total,total]
    exact Int.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem total_nonneg {f : Nat → Int} {m : Nat} (h : ∀ k, 0≤f k) : 0≤total m f := by
  induction m with
  | zero => exact Int.le_refl _
  | succ m ih => rw [total];exact Int.add_nonneg ih (h _)

theorem total_bonus {f g : Nat → Int} {m : Nat} {x : Int}
    (h : ∀ k, k<m → f k≤g k)
    (hz : m=0 → x≤0) (he : 0<m → f 0+x≤g 0) :
    total m f+x≤total m g := by
  cases m with
  | zero =>
    have := hz rfl
    simp only [total];omega
  | succ m =>
    rw [total_head,total_head]
    have ht : total m (fun i => f (i+1))≤total m (fun i => g (i+1)) :=
      total_dominated (fun i hi => h (i+1) (by omega))
    have := he (by omega)
    omega

theorem ledger {f g : Nat → Int} {i n m : Nat} {x : Int}
    (hh : ∀ k, k<i → f k≤g k)
    (hn : ∀ k, 0≤g k)
    (ht : ∀ k, k<m → f (i+1+k)≤g (i+(n+2)+1+k))
    (hz : m=0 → x≤0) (he : 0<m → f (i+1)+x≤g (i+(n+2)+1)) :
    total (i+1+m) f+g i+g (i+(n+2))+x ≤ total (i+(n+2)+1+m) g+f i := by
  have add (k : Nat) (d : Nat → Int) : total (k+1) d=total k d+d k := rfl
  have hb := total_dominated hh
  have hs : total m (fun k => f (i+1+k))+x ≤ total m (fun k => g (i+(n+2)+1+k)) :=
    total_bonus ht hz he
  have h₀ : 0≤total (n+1) (fun k => g (i+1+k)) := total_nonneg (fun _ => hn _)
  have hu : total (i+(n+2)) g=total i g+g i+total (n+1) (fun k => g (i+1+k)) := by
    rw [show i+(n+2)=i+1+(n+1) by omega,total_pair,add i]
  rw [total_pair (i+1) m,total_pair (i+(n+2)+1) m,add i,add (i+(n+2)),hu]
  omega

namespace Path
section
open Classical
variable {s : Path} {i n k : Nat}

def Old (s : Path) (t : Nat) := ∃ j, j<t ∧ s.p j=s.p t
noncomputable def back (s : Path) (t : Nat) : Int := if s.Old t then 1 else 0
noncomputable def spent (s : Path) (N : Nat) := total N s.back

theorem back_range (s : Path) (t : Nat) : 0≤s.back t ∧ s.back t≤1 := by
  unfold back;split <;> omega

theorem unused (hs : s.Simple n) (hk : k<n) : s.back k=0 := by
  rw [back,ite_eq_right]
  rintro ⟨j,hj,he⟩
  exact hs j k hj hk he

theorem spent_nonneg (s : Path) (N : Nat) : 0≤s.spent N :=
  total_nonneg (fun k => (s.back_range k).1)

namespace Knot
variable (h : s.Knot i n)

theorem before_pos (hk : k≤i) : h.remain.p k=s.p k := by
  by_cases he : k<i
  · exact (h.start he).1
  rw [show k=i by omega,h.join_pos,h.again]

theorem before_unused (hk : k≤i) : h.remain.back k=0 := by
  rw [back,ite_eq_right]
  rintro ⟨j,hj,he⟩
  rw [h.before_pos (by omega : j≤i),h.before_pos hk] at he
  exact h.clear j k hj (by omega) he

theorem tail_pos (hk : i≤k) : h.remain.p k=s.p (k+(n+2)) := by
  by_cases he : i<k
  · exact (h.after he).1
  rw [show k=i by omega,h.join_pos]

theorem old_tail (hk : i<k) :
    h.remain.back k≤s.back (k+(n+2)) := by
  have := s.back_range (k+(n+2))
  by_cases ho : h.remain.Old k
  · have ht : s.Old (k+(n+2)) := by
      obtain ⟨j,hj,he⟩ := ho
      rw [h.tail_pos (by omega : i≤k)] at he
      by_cases hb : j<i
      · rw [(h.start hb).1] at he
        exact ⟨j,by omega,he⟩
      rw [h.tail_pos (by omega : i≤j)] at he
      exact ⟨j+(n+2),by omega,he⟩
    rw [back,ite_eq_left ho,back,ite_eq_left ht]
    omega
  rw [back,ite_eq_right ho]
  omega

def extra (_h : s.Knot i n) (m : Nat) : Int :=
  if s.d i=s.d (i+(n+2)) ∧ 0<m then 1 else 0

theorem successor (m : Nat) (hm : 0<m) :
    h.remain.back (i+1)+h.extra m≤s.back (i+(n+2)+1) := by
  by_cases he : s.d i=s.d (i+(n+2))
  · have hs : h.remain.p (i+1)=s.p (i+1) := by
      rw [h.tail_pos (by omega : i≤i+1),show i+1+(n+2)=i+(n+2)+1 by omega,
        s.walk (i+(n+2)),h.again,←he,←s.walk]
    have hb : ¬h.remain.Old (i+1) := by
      rintro ⟨j,hj,hh⟩
      rw [h.before_pos (by omega : j≤i),hs] at hh
      exact h.clear j _ hj (by omega) hh
    have ht : s.Old (i+(n+2)+1) :=
      ⟨i+1,by omega,by rw [s.walk (i+(n+2)),h.again,←he,s.walk i]⟩
    rw [back,ite_eq_right hb,back,ite_eq_left ht,extra,ite_eq_left ⟨he,hm⟩]
    omega
  rw [extra,ite_eq_right (fun a => he a.1),Int.add_zero,show i+(n+2)+1=i+1+(n+2) by omega]
  exact h.old_tail (by omega)

theorem pay (m : Nat) :
    h.remain.spent (i+1+m)+1+h.extra m≤s.spent (i+(n+2)+1+m) := by
  have ht (k : Nat) (_hk : k<m) : h.remain.back (i+1+k)≤s.back (i+(n+2)+1+k) := by
    rw [show i+(n+2)+1+k=i+1+k+(n+2) by omega]
    exact h.old_tail (by omega)
  have hb (k : Nat) (hk : k<i) : h.remain.back k≤s.back k := by
    rw [h.before_unused (by omega : k≤i)]
    exact (s.back_range k).1
  have hot : s.Old (i+(n+2)) := ⟨i,by omega,h.again.symm⟩
  have hh := ledger (f:=h.remain.back) (g:=s.back) (i:=i) (n:=n) (m:=m) (x:=h.extra m)
    hb (fun k => (s.back_range k).1) ht (by intro hz;simp [extra,hz]) (h.successor m)
  rw [unused h.clear (by omega : i<i+(n+2)),h.before_unused (Nat.le_refl i)] at hh
  have he : s.back (i+(n+2))=1 := ite_eq_left hot
  rw [he] at hh
  unfold spent
  omega

end Knot
end
#print axioms ledger
#print axioms Knot.successor
#print axioms Knot.pay
end Path
end LangtonsAnt.Oblique.Clock.Snow.Winding

/-!
# Conservative loss under repeated erasures

Every step of loop erasure deletes at least one repeat. No
assumption about same-site read colors is made. In particular
the retained path may be rerouted repeatedly.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path

def Supported (c : Path) (m : Nat) (s : Path) (N : Nat) :=
  ∀ k, k<m → ∃ t, t<N ∧ c.p k=s.p t

theorem Supported.chain {c s z : Path} {m N u : Nat}
    (h : Supported c m s N) (f : Supported s N z u) : Supported c m z u := by
  intro k hk
  obtain ⟨t,ht,he⟩ := h k hk
  obtain ⟨j,hj,hj'⟩ := f t ht
  exact ⟨j,hj,he.trans hj'⟩

theorem plain (s : Path) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      c.turns m-8*s.spent N≤s.turns N ∧ s.turns N≤c.turns m+8*s.spent N := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    rcases knot_or_simple s N with hs | ⟨i,n,k,rfl,h⟩
    · have := s.spent_nonneg N
      exact ⟨s,N,hs,fun j hj => ⟨j,hj,rfl⟩,by omega,by omega⟩
    obtain ⟨c,m,hs,hp,hlo,hhi⟩ := ih (i+1+k) (by omega) h.remain
    have hh := h.seam_cost k
    have he := h.pay k
    have hz : 0≤h.extra k := by unfold Knot.extra;split <;> omega
    refine ⟨c,m,hs,hp.chain (h.covered k),?_⟩
    dsimp only at hh
    omega

#print axioms Supported.chain
#print axioms plain
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

import SnowThirteen

/-!
# When an erasure loses another repeat

The predecessor at the end of a simple loop, the knot and the
first successor on the loop are three different sites.  If, in
the uncut tail, a later visit to the knot has the opposite
departure and opposite color, its arrival edge is forced.  Thus
the old predecessor must be visited again. Its first such visit
is a repeat that becomes fresh on erasure, independently of the
usual extra repeat at the successor.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding

theorem total_bump (f : Nat → Int) (l N : Nat) :
    total N (fun k => f k+(if k=l then 1 else 0))=total N f+(if l<N then 1 else 0) := by
  induction N with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total]
    split <;> split <;> split <;> omega

namespace Path
variable {s : Path} {i n k m : Nat}

theorem same_axis (s : Path) {u v : Nat} (hp : s.p u=s.p v) :
    axis (s.d u)=axis (s.d v) := by
  have h₀ := s.checker u
  have h₁ := s.checker v
  rw [hp] at h₀
  have := axis_range (s.d u)
  have := axis_range (s.d v)
  unfold phase at *
  omega

theorem separated (s : Path) (i : Nat) : s.p (i+2)≠s.p i := by
  rw [s.walk (i+1),s.bend i,s.walk i]
  intro hp
  have hh := congrArg Prod.fst hp
  cases hd : s.d i <;> cases hb : s.b (i+1) <;>
    simp [hd,hb,move,turn,Direction.left,Direction.right] at hh <;> omega

namespace Knot
variable (h : s.Knot i n)

include h in
theorem wide : 0<n := by
  by_cases hz : n=0
  · subst n;exact (s.separated i h.again).elim
  omega

include h in
theorem separate_sites :
    s.p i≠s.p (i+(n+1)) ∧ s.p (i+1)≠s.p (i+(n+1)) ∧ s.p i≠s.p (i+1) := by
  have := h.wide
  exact ⟨h.clear _ _ (by omega) (by omega),h.clear _ _ (by omega) (by omega),
    h.clear _ _ (by omega) (by omega)⟩

include h in
theorem prior_hit {t : Nat} (ht : i+(n+2)<t) (ht' : t<i+(n+2)+1+m)
    (hp : s.p t=s.p (i+(n+2))) (hd : s.d t≠s.d (i+(n+2)))
    (hb : s.b t≠s.b (i+(n+2))) :
    ∃ k, k<m ∧ s.p (i+(n+2)+1+k)=s.p (i+(n+1)) := by
  cases t with
  | zero => omega
  | succ t =>
    have he := previous (s:=s) (u:=t) (v:=i+(n+1)) hp (s.same_axis hp) hd hb
    have hn : t≠i+(n+2) := by
      intro hf
      rw [hf,h.again] at he
      exact h.separate_sites.1 he
    refine ⟨t-(i+(n+2)+1),by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega : i+(n+2)+1≤t)]
    exact he

theorem drop_prior (hh : ∃ k, k<m ∧ s.p (i+(n+2)+1+k)=s.p (i+(n+1))) :
    ∃ l, l<m ∧ h.remain.back (i+1+l)=0 ∧ s.back (i+(n+2)+1+l)=1 ∧
      (l=0 → h.extra m=0) := by
  obtain ⟨k,hk,hp⟩ := hh
  obtain ⟨l,he,hmin⟩ := exists_first_nat
    (fun l => s.p (i+(n+2)+1+l)=s.p (i+(n+1))) ⟨k,hp⟩
  have hl : l≤k := Nat.le_of_not_lt (fun ha => hmin k ha hp)
  refine ⟨l,by omega,?_,?_,?_⟩
  · rw [back,ite_eq_right]
    rintro ⟨u,hu,hq⟩
    rw [h.tail_pos (by omega : i≤i+1+l),show i+1+l+(n+2)=i+(n+2)+1+l by omega,he] at hq
    by_cases hs : u≤i
    · rw [h.before_pos hs] at hq
      exact h.clear u _ (by omega) (by omega) hq
    apply hmin (u-(i+1)) (by omega)
    rw [h.tail_pos (by omega : i≤u)] at hq
    rw [show i+(n+2)+1+(u-(i+1))=u+(n+2) by omega]
    exact hq
  · have ho : s.Old (i+(n+2)+1+l) := ⟨i+(n+1),by omega,he.symm⟩
    exact ite_eq_left ho
  · intro hz
    subst l
    unfold extra
    apply ite_eq_right
    rintro ⟨hd,_⟩
    rw [Nat.add_zero,s.walk (i+(n+2)),h.again,←hd,←s.walk i] at he
    exact h.separate_sites.2.1 he

theorem pay_prior (hh : ∃ k, k<m ∧ s.p (i+(n+2)+1+k)=s.p (i+(n+1))) :
    h.remain.spent (i+1+m)+1+h.extra m+1≤s.spent (i+(n+2)+1+m) := by
  obtain ⟨l,hl,h₀,h₁,h₂⟩ := h.drop_prior hh
  let f := fun u => h.remain.back u+(if u=i+1+l then 1 else 0)
  have ht (k : Nat) (_hk : k<m) : f (i+1+k)≤s.back (i+(n+2)+1+k) := by
    by_cases he : k=l
    · subst k;simp [f,h₀,h₁]
    unfold f
    rw [ite_eq_right (by omega : i+1+k≠i+1+l),Int.add_zero,
      show i+(n+2)+1+k=i+1+k+(n+2) by omega]
    exact h.old_tail (by omega)
  have hb (k : Nat) (hk : k≤i) : f k=0 := by
    unfold f
    rw [ite_eq_right (by omega : k≠i+1+l),Int.add_zero,h.before_unused hk]
  have hx (_hm : 0<m) : f (i+1)+h.extra m≤s.back (i+(n+2)+1) := by
    by_cases hz : l=0
    · rw [h₂ hz,Int.add_zero]
      exact ht 0 (by omega)
    unfold f
    rw [ite_eq_right (by omega : i+1≠i+1+l),Int.add_zero]
    exact h.successor m _hm
  have ht' (k : Nat) (hk : k<i) : f k≤s.back k := by
    rw [hb k (by omega)]
    exact (s.back_range k).1
  have hd := ledger (f:=f) (g:=s.back) (i:=i) (n:=n) (m:=m) (x:=h.extra m)
    ht' (fun k => (s.back_range k).1) ht (by omega) hx
  have hot : s.Old (i+(n+2)) := ⟨i,by omega,h.again.symm⟩
  have he : s.back (i+(n+2))=1 := ite_eq_left hot
  rw [unused h.clear (by omega : i<i+(n+2)),hb i (Nat.le_refl i),he] at hd
  unfold f at hd
  rw [total_bump,ite_eq_left (by omega : i+1+l<i+1+m)] at hd
  unfold spent
  omega

end Knot

#print axioms same_axis
#print axioms separated
#print axioms Knot.separate_sites
#print axioms Knot.prior_hit
#print axioms Knot.drop_prior
#print axioms Knot.pay_prior
end Path
end LangtonsAnt.Oblique.Clock.Snow.Winding

import SnowErasure

/-!
# The defect carried by the next query of the same site

Erasure does not necessarily preserve alternation of colors at
each site. To control the positive signed sum, count adjacent
pairs of white reads at each site, in that site's own subsequence.
Charge such a pair at its *first* member.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
section
open Classical
variable {s : Path} {i n k m N : Nat}

def Due (s : Path) (N k : Nat) :=
  ∃ t, k<t ∧ t<N ∧ s.p t=s.p k ∧ s.b t=false ∧
    ∀ l, k<l → l<t → s.p l≠s.p k

noncomputable def fee (s : Path) (N k : Nat) : Int :=
  if s.b k=false ∧ s.Due N k then 1 else 0

noncomputable def faults (s : Path) (N : Nat) := total N (s.fee N)

theorem fee_range (s : Path) (N k : Nat) : 0≤s.fee N k ∧ s.fee N k≤1 := by
  unfold fee;split <;> omega

theorem fee_in {x y : Path} {M N j k : Nat}
    (hb : x.b j=y.b k) (h : x.Due M j → y.Due N k) :
    x.fee M j≤y.fee N k := by
  have := y.fee_range N k
  unfold fee
  rw [hb]
  split
  next hh => rw [ite_eq_left ⟨hh.1,h hh.2⟩];omega
  next => exact this.1

theorem missing {s : Path} (hb : s.b k=true) (N : Nat) : s.fee N k=0 := by
  simp [fee,hb]

namespace Knot
variable (h : s.Knot i n)

theorem due_tail (hk : i≤k)
    (h₀ : h.remain.Due (i+1+m) k) : s.Due (i+(n+2)+1+m) (k+(n+2)) := by
  obtain ⟨t,ht,ht',he,hb,hf⟩ := h₀
  rw [h.tail_pos hk,h.tail_pos (by omega : i≤t)] at he
  rw [(h.after (by omega : i<t)).2] at hb
  refine ⟨t+(n+2),by omega,by omega,he,hb,?_⟩
  intro l hl hl'
  have hh := hf (l-(n+2)) (by omega) (by omega)
  rw [h.tail_pos hk,h.tail_pos (by omega : i≤l-(n+2)),Nat.sub_add_cancel (by omega : n+2≤l)] at hh
  exact hh

theorem due_before (hk : k<i)
    (h₀ : h.remain.Due (i+1+m) k) : s.Due (i+(n+2)+1+m) k := by
  obtain ⟨t,ht,ht',he,hb,hf⟩ := h₀
  rw [(h.start hk).1] at he
  by_cases ht₀ : t≤i
  · rw [h.before_pos ht₀] at he
    exact (h.clear k t ht (by omega) he.symm).elim
  rw [(h.after (by omega : i<t)).1] at he
  rw [(h.after (by omega : i<t)).2] at hb
  refine ⟨t+(n+2),by omega,by omega,he,hb,?_⟩
  intro l hl hl'
  by_cases hh : l<i+(n+2)
  · exact Ne.symm (h.clear k l hl hh)
  have hh' := hf (l-(n+2)) (by omega) (by omega)
  rw [(h.start hk).1,h.tail_pos (by omega : i≤l-(n+2)),Nat.sub_add_cancel (by omega : n+2≤l)] at hh'
  exact hh'

include h in
theorem due_join (m : Nat) (hb : s.b (i+(n+2))=false) : s.Due (i+(n+2)+1+m) i := by
  refine ⟨i+(n+2),by omega,by omega,h.again,hb,?_⟩
  intro k hk hk'
  exact Ne.symm (h.clear i k hk hk')

theorem fees (m : Nat) :
    h.remain.faults (i+1+m)+s.fee (i+(n+2)+1+m) i+s.fee (i+(n+2)+1+m) (i+(n+2)) ≤
      s.faults (i+(n+2)+1+m)+h.remain.fee (i+1+m) i := by
  have ht (k : Nat) (_hk : k<m) :
      h.remain.fee (i+1+m) (i+1+k)≤s.fee (i+(n+2)+1+m) (i+(n+2)+1+k) := by
    rw [show i+(n+2)+1+k=i+1+k+(n+2) by omega]
    exact fee_in (h.after (by omega : i<i+1+k)).2 (h.due_tail (by omega : i≤i+1+k))
  have hb (k : Nat) (hk : k<i) : h.remain.fee (i+1+m) k≤s.fee (i+(n+2)+1+m) k :=
    fee_in (h.start hk).2 (h.due_before hk)
  have he (hm : 0<m) :
      h.remain.fee (i+1+m) (i+1)+0≤s.fee (i+(n+2)+1+m) (i+(n+2)+1) := by
    rw [Int.add_zero]
    exact ht 0 hm
  have hh := ledger (f:=h.remain.fee (i+1+m)) (g:=s.fee (i+(n+2)+1+m))
    (i:=i) (n:=n) (m:=m) (x:=0) hb (fun k => (s.fee_range _ k).1) ht
    (fun _ => Int.le_refl _) he
  rw [Int.add_zero] at hh
  exact hh

end Knot
end
#print axioms Knot.due_tail
#print axioms Knot.due_before
#print axioms Knot.fees
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# Four units per repeat plus four per positive defect

Opposite departures produce the only nonzero correction. A
positive correction requires two white signs at the same site,
hence consumes an existing defect. A negative correction can
pay for any new one. For equal departures there is no correction;
a new defect needs a later return, so the successor-repeat
discount is then available.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
variable {s : Path} {i n : Nat}
namespace Knot
variable (h : s.Knot i n)

theorem compensate (m : Nat) :
    h.adjustment+4*h.remain.fee (i+1+m) i≤
      4*(h.extra m+s.fee (i+(n+2)+1+m) i+s.fee (i+(n+2)+1+m) (i+(n+2))) := by
  have hf := h.remain.fee_range (i+1+m) i
  have h₁ := s.fee_range (i+(n+2)+1+m) i
  have h₂ := s.fee_range (i+(n+2)+1+m) (i+(n+2))
  by_cases he : s.d i=s.d (i+(n+2))
  · have hc : h.adjustment=0 := by
      unfold adjustment fix swap
      rw [ite_eq_left he,ite_eq_left he]
      omega
    by_cases hm : 0<m
    · have hx : h.extra m=1 := ite_eq_left ⟨he,hm⟩
      omega
    have hx : h.extra m=0 := ite_eq_right (fun a => hm a.2)
    have hno : ¬h.remain.Due (i+1+m) i := by
      rintro ⟨t,ht,ht',_⟩
      omega
    have hz : h.remain.fee (i+1+m) i=0 := ite_eq_right (fun a => hno a.2)
    omega
  have hx : h.extra m=0 := ite_eq_right (fun a => he a.1)
  have hc : h.adjustment=2*weight (s.b i)+2*weight (s.b (i+(n+2))) := by
    unfold adjustment fix swap
    rw [ite_eq_right he,ite_eq_right he]
    cases s.b i <;> cases s.b (i+(n+2)) <;> decide
  have hj : h.remain.b i=(!s.b i) := by
    rw [h.join_bit]
    exact ite_eq_right he
  rw [hc]
  cases ha : s.b i with
  | false =>
    have hz := missing (s:=h.remain) (k:=i) (by rw [hj,ha] <;> rfl) (i+1+m)
    cases hb : s.b (i+(n+2)) with
    | false =>
      have hp : s.fee (i+(n+2)+1+m) i=1 := ite_eq_left ⟨ha,h.due_join m hb⟩
      have : weight false=1 := rfl
      omega
    | true =>
      have : weight false=1 := rfl
      have : weight true= -1 := rfl
      omega
  | true =>
    cases hb : s.b (i+(n+2)) with
    | false =>
      have hg : h.remain.fee (i+1+m) i≤s.fee (i+(n+2)+1+m) (i+(n+2)) :=
        fee_in (by rw [hj,ha,hb] <;> rfl) (h.due_tail (Nat.le_refl i))
      have : weight false=1 := rfl
      have : weight true= -1 := rfl
      omega
    | true =>
      have : weight true= -1 := rfl
      omega

theorem signed_step (m : Nat) :
    s.turns (i+(n+2)+1+m)+4*(h.remain.spent (i+1+m)+h.remain.faults (i+1+m))≤
      h.remain.turns (i+1+m)+4*(s.spent (i+(n+2)+1+m)+s.faults (i+(n+2)+1+m)) := by
  have := h.seams m
  have := h.closure.four
  have := h.compensate m
  have := h.fees m
  have := h.pay m
  omega
end Knot

theorem signed (s : Path) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ Supported c m s N ∧
      s.turns N≤c.turns m+4*(s.spent N+s.faults N) := by
  induction N using Nat.strongRecOn generalizing s with
  | ind N ih =>
    rcases knot_or_simple s N with hs | ⟨i,n,k,rfl,h⟩
    · have := s.spent_nonneg N
      have : 0≤s.faults N := total_nonneg (fun j => (s.fee_range N j).1)
      exact ⟨s,N,hs,fun j hj => ⟨j,hj,rfl⟩,by omega⟩
    obtain ⟨c,m,hs,hp,hhi⟩ := ih (i+1+k) (by omega) h.remain
    have := h.signed_step k
    exact ⟨c,m,hs,hp.chain (h.covered k),by omega⟩

#print axioms Knot.compensate
#print axioms Knot.signed_step
#print axioms signed
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

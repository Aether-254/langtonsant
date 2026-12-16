import SignTracePose

/-!
# Suffix injectivity of phase, site and direction sign

Two visits at equal signal phase and equal absolute pose
would force the entire future pose sequences to coincide.
That would trap the head in a finite set, contradicting escape.
-/

namespace LangtonsAnt.SignTrace

def Repeats (f : Nat → Bool) (T P : Nat) :=
  ∀ i, T≤i → f (i+P)=f i

def Eventual (f : Nat → Bool) (P : Nat) := ∃ T, Repeats f T P

def ticket (s : State) (P i : Nat) :=
  ((run s i).pos,sign (run s i).dir,i%P)

variable {R : Board} {s : State} {f : Nat → Bool} {T P a b : Nat}

theorem multiples (h : Repeats f T P) (ha : T≤a) (q : Nat) :
    f (a+q*P)=f a := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,←Nat.add_assoc,h _ (by omega),ih]

theorem phases (h : Repeats f T P) (ha : T≤a) (hb : T≤b) (hm : a%P=b%P) (i : Nat) :
    f (a+i)=f (b+i) := by
  have he : a+i+b/P*P=b+i+a/P*P := by
    have ha' := Nat.mod_add_div a P
    have hb' := Nat.mod_add_div b P
    rw [Nat.mul_comm (b/P),Nat.mul_comm (a/P)]
    omega
  exact (multiples h (by omega : T≤a+i) (b/P)).symm.trans
    ((congrArg f he).trans (multiples h (by omega : T≤b+i) (a/P)))

theorem trapped (hab : a<b)
    (he : ∀ i, view s (a+i)=view s (b+i)) : False := by
  let X := (List.range b).map (fun i => (run s i).pos)
  have hall (m : Nat) : (run s m).pos∈X := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m<b
      · exact List.mem_map.mpr ⟨m,List.mem_range.mpr hm,rfl⟩
      have hr : (run s (a+(m-b))).pos=(run s m).pos := by
        have hh := he (m-b)
        rw [Nat.add_sub_cancel' (by omega : b≤m)] at hh
        exact congrArg Prod.fst hh
      rw [←hr]
      exact ih _ (by omega)
  obtain ⟨m,hm⟩ := escapes_finite_set s X
  exact hm (hall m)

theorem injective (h : Repeats (signal R s) T P) (ha : T≤a) (hb : T≤b)
    (he : ticket s P a=ticket s P b) : a=b := by
  simp only [ticket,Prod.mk.injEq] at he
  have hv := same_pose he.1 he.2.1
  have hm := follow hv (phases h ha hb he.2.2)
  by_cases hx : a<b
  · exact (trapped hx hm).elim
  by_cases hy : b<a
  · exact (trapped hy (fun i => (hm i).symm)).elim
  omega

end LangtonsAnt.SignTrace

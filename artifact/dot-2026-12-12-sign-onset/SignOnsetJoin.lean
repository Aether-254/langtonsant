import SignOnsetPrimitive

/-!
# The three onset times

For two eventually equal binary streams sharing a primitive
period, consider their two least periodic starts and the least
time from which they agree. The only possible triple tie is zero.
-/

namespace LangtonsAnt.SignTrace.Onset

def Agree (f g : Stream) (L : Nat) := ∀ i, L≤i → f i=g i

structure Join (f g : Stream) (L : Nat) : Prop where
  after : Agree f g L
  first : ∀ N, Agree f g N → L≤N

def Fork (u a L : Nat) :=
  (u=0 ∧ a=0 ∧ L=0) ∨ (u=a ∧ L<u) ∨ (u=L ∧ a<u) ∨ (a=L ∧ u<a)

variable {f g : Stream} {u a L p i : Nat}

theorem join_of (h : ∃ N, Agree f g N) : ∃ L, Join f g L := by
  obtain ⟨L,hL,hm⟩ := exists_first_nat (Agree f g) h
  exact ⟨L,hL,fun N hn => Nat.le_of_not_lt (fun he => hm N he hn)⟩

theorem reverse (h : Join f g L) : Join g f L :=
  ⟨fun i hi => (h.after i hi).symm,
    fun N hn => h.first N (fun i hi => (hn i hi).symm)⟩

theorem bound (hf : Primitive f u p) (hg : Primitive g a p) (hj : Join f g L) :
    L≤max u a := by
  apply hj.first
  intro j h
  have h₀ := Nat.le_mul_of_pos_right L hf.pos
  rw [←multiples (base hf) (by omega : u≤j) L,
    ←multiples (base hg) (by omega : a≤j) L,hj.after _ (by omega)]

theorem compare (hf : Primitive f u p) (hg : Primitive g a p) (hj : Join f g L) :
    a≤max u L := by
  have hh : Repeats g (max u L) p := by
    intro j h
    rw [←hj.after _ (by omega : L≤j+p),←hj.after _ (by omega : L≤j),
      base hf _ (by omega)]
  exact (least hg hh hf.pos).1

theorem defect (h : Primitive f (i+1) p) : f (i+p)≠f i := by
  intro he
  have hh : Repeats f i p := by
    intro j hj
    by_cases hx : j=i
    · exact hx.symm ▸ he
    exact base h _ (by omega)
  have := (least h hh h.pos).1
  omega

theorem mismatch (h : Join f g (i+1)) : f i≠g i := by
  intro he
  have hh : Agree f g i := by
    intro j hj
    by_cases hx : j=i
    · exact hx.symm ▸ he
    exact h.after j (by omega)
  have := h.first i hh
  omega

theorem binary (x y z : Bool) (hx : z≠x) (hy : z≠y) : x=y := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem no_triple (hf : Primitive f (i+1) p) (hg : Primitive g (i+1) p)
    (hj : Join f g (i+1)) : False := by
  have hp := hf.pos
  have h₁ := defect hf
  have h₂ := defect hg
  rw [hj.after _ (by omega : i+1≤i+p)] at h₁
  exact mismatch hj (binary _ _ _ h₁ h₂)

theorem trichotomy (hf : Primitive f u p) (hg : Primitive g a p) (hj : Join f g L) :
    Fork u a L := by
  have := bound hf hg hj
  have := compare hf hg hj
  have := compare hg hf (reverse hj)
  have hnot : ¬(u=a ∧ a=L ∧ 0<L) := by
    rintro ⟨rfl,rfl,hh⟩
    cases u with
    | zero => omega
    | succ i => exact no_triple hf hg hj
  unfold Fork
  omega

end LangtonsAnt.SignTrace.Onset

import SignGridTrap

/-!
# Exact finite rosters from phase labels

At a fixed site the time modulo four is known. This leaves at most
P/d visits in the whole suffix for d dividing both 4 and P; there is
no extra factor for the heading sign.
-/

namespace LangtonsAnt.SignTrace.Grid

theorem roster {α β : Type} (A : α → Prop) (f : α → β) (D : List β)
    (hinj : ∀ x y, A x → A y → f x=f y → x=y) :
    ∃ I : List α, I.Nodup ∧ I.length≤D.length ∧ ∀ x, x∈I ↔ A x ∧ f x∈D := by
  induction D with
  | nil => exact ⟨[],by simp⟩
  | cons v D ih =>
    obtain ⟨I,hn,hl,he⟩ := ih
    by_cases h : ∃ x, A x ∧ f x=v
    · obtain ⟨x,hx,hf⟩ := h
      by_cases hx' : x∈I
      · refine ⟨I,hn,by simp;omega,?_⟩
        intro y
        rw [he,List.mem_cons]
        exact ⟨fun h => ⟨h.1,Or.inr h.2⟩,fun h =>
          ⟨h.1,h.2.elim (fun e => e.symm ▸ hf ▸ (he x).mp hx' |>.2) id⟩⟩
      refine ⟨x::I,List.nodup_cons.mpr ⟨hx',hn⟩,Nat.succ_le_succ hl,?_⟩
      intro y
      rw [List.mem_cons,he,List.mem_cons]
      constructor
      · rintro (rfl|⟨hy,hg⟩)
        · exact ⟨hx,Or.inl hf⟩
        exact ⟨hy,Or.inr hg⟩
      rintro ⟨hy,hg|hm⟩
      · exact Or.inl (hinj y x hy hx (hg.trans hf.symm))
      exact Or.inr ⟨hy,hm⟩
    refine ⟨I,hn,by simp;omega,?_⟩
    intro x
    rw [he,List.mem_cons]
    exact ⟨fun h => ⟨h.1,Or.inr h.2⟩,fun hh =>
      ⟨hh.1,hh.2.resolve_left (fun he => h ⟨x,hh.1,he⟩)⟩⟩

def stripe (P d i : Nat) := i%P/d

variable {s : State} {T P d i j : Nat}

theorem stripe_eq (hd : d∣P) (h4 : d∣4) (hr : i%4=j%4)
    (he : stripe P d i=stripe P d j) : i%P=j%P := by
  have hc : i%P%d=j%P%d := by
    rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd,
      ←Nat.mod_mod_of_dvd i h4,←Nat.mod_mod_of_dvd j h4,hr]
  have hh := Nat.mod_add_div (i%P) d
  unfold stripe at he
  rw [hc,he,Nat.mod_add_div] at hh
  exact hh.symm

theorem stripe_bound (hp : 0<P) (hd : d∣P) (h4 : d∣4) (i : Nat) : stripe P d i<P/d := by
  have hl := Nat.pos_of_dvd_of_pos h4 (by decide)
  exact (Nat.div_lt_iff_lt_mul hl).mpr (by
    rw [Nat.div_mul_cancel hd];exact Nat.mod_lt _ hp)

theorem visits (h : Forward s T P) (hp : 0<P) (hd : d∣P) (h4 : d∣4) (q : Point) :
    ∃ I : List Nat, I.Nodup ∧ I.length≤P/d ∧
      ∀ i, i∈I ↔ T≤i ∧ (run s i).pos=q := by
  obtain ⟨I,hn,hl,he⟩ := roster (fun i => T≤i ∧ (run s i).pos=q)
    (stripe P d) (List.range (P/d)) (by
      intro i j hi hj e
      have he := hi.2.trans hj.2.symm
      exact injective h hi.1 hj.1 he (stripe_eq hd h4 (Wall.clock he) e))
  rw [List.length_range] at hl
  exact ⟨I,hn,hl,fun i => by rw [he,List.mem_range,and_iff_left (stripe_bound hp hd h4 i)]⟩

theorem leaves (h : Forward s T P) (hp : 0<P) : Delta.Transient s := by
  intro q
  obtain ⟨I,_,_,he⟩ := visits h hp (Nat.one_dvd _) (Nat.one_dvd _) q
  by_cases hI : I=[]
  · refine ⟨T,?_⟩
    intro i hi hx
    have := (he i).mpr ⟨hi,hx⟩
    simp [hI] at this
  refine ⟨T+I.max hI+1,?_⟩
  intro i hi hx
  have : i≤I.max hI := List.le_max_of_mem ((he i).mpr ⟨by omega,hx⟩)
  omega

end LangtonsAnt.SignTrace.Grid

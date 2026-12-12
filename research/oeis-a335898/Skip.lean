import Profile
import Period
namespace QuotientWindow
open OMA.S_oeis_a335898

lemma constant_run (src : ℕ → Bool) (n t : ℕ) (b : Bool)
    (active : ∀ j<t, src (n+j)=b) :
    trace src (n+t) = (tick b false false)^[t] (trace src n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n+(t+1)=(n+t)+1 by omega,trace,active t (by omega),Function.iterate_succ_apply']
    rw [ih (fun j hj => active j (by omega))]

lemma block_advance (src : ℕ → Bool) {V : ℕ} (hV : 0<V) (q r : ℕ) (hr : r≤V) :
    trace (fun s=>src (s/V)) (q*V+r) =
      (tick (src q) false false)^[r] (trace (fun s=>src (s/V)) (q*V)) := by
  apply constant_run
  intro j h
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hV,Nat.div_eq_of_lt (by omega),Nat.zero_add]

lemma inactive_resets (r : ℕ) (hr : 2≤r) (s : Bool×Bool) :
    (tick false false false)^[r] s=(false,false) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm,Function.iterate_add_apply]
  have A : (tick false false false)^[2] s=(false,false) := by revert s;decide
  rw [A]
  clear hr
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih];rfl

lemma phase_skip (s t : ℕ) : (tick true false false)^[t] (phase s)=phase (s+t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,←phase_step];rfl

def origin_phase (V q : ℕ) (src : ℕ → Bool) :=
  if q=0 ∨ src (q-1)=false then 0
  else if q=1 ∨ src (q-2)=false then V else 2*V

lemma block_origin {V : ℕ} (hV : 2≤V) (src : ℕ → Bool) (q : ℕ)
    (three : ∀ k, k+2<q → src k=false ∨ src (k+1)=false ∨ src (k+2)=false) :
    trace (fun s=>src (s/V)) (q*V)=phase (origin_phase V q src) := by
  let f := fun s=>src (s/V)
  have step (k : ℕ) : trace f ((k+1)*V) = (tick (src k) false false)^[V] (trace f (k*V)) := by
    rw [Nat.succ_mul]
    exact block_advance src (by omega) k V le_rfl
  have reset (k : ℕ) (lo : src k=false) : trace f ((k+1)*V)=phase 0 := by
    rw [step,lo,inactive_resets _ hV];rfl
  change trace f (q*V)=_
  cases q with
  | zero => simp [trace,phase,origin_phase]
  | succ k =>
    cases hk : src k with
    | false => simpa [origin_phase,hk] using reset k hk
    | true =>
      rw [step,hk]
      cases k with
      | zero => simpa [origin_phase,hk,trace,show phase 0=(false,false) by rfl] using phase_skip 0 V
      | succ l =>
        cases hl : src l with
        | false =>
          rw [reset l hl,phase_skip]
          simp [origin_phase,hk,hl]
        | true =>
          rw [step,hl]
          have before : trace f (l*V)=phase 0 := by
            cases l with
            | zero => simp [trace,phase]
            | succ m =>
              have e:=three m (by omega)
              exact reset m (by simp [hl,hk] at e;exact e)
          rw [before,phase_skip,phase_skip]
          simp [origin_phase,hk,hl,two_mul]

def short_step (b : Bool) (r p : ℕ) : Bool×Bool :=
  if b then phase (p+r) else if r=0 then phase p
    else if r=1 then tick false false false (phase p) else (false,false)

lemma skip_read {V : ℕ} (hV : 2 ≤ V) (src : ℕ→Bool) (s : ℕ)
    (three : ∀ k, k+2<s/V → src k=false ∨ src (k+1)=false ∨ src (k+2)=false) :
    trace (fun t=>src (t/V)) s = short_step (src (s/V)) (s%V) (origin_phase V (s/V) src) := by
  let q:=s/V
  let r:=s%V
  have id : q*V+r=s := by simpa [q,r,Nat.mul_comm] using Nat.div_add_mod' s V
  have hs := block_advance src (by omega : 0<V) q r (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
  rw [id,block_origin hV src q three] at hs
  rw [hs]
  change _=short_step (src q) r (origin_phase V q src)
  cases h:src q with
  | true => exact phase_skip _ _
  | false =>
    by_cases z:r=0
    · simp [short_step,z]
    by_cases o:r=1
    · simp [short_step,o]
    rw [inactive_resets _ (by omega)]
    simp [short_step,z,o]

#print axioms block_origin
#print axioms skip_read
end QuotientWindow

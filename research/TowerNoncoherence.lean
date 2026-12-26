import Mathlib
open MvPowerSeries
noncomputable section
namespace RowFour
section
/-!
# Four elements with a non-finitely generated relation module

Work over MvPowerSeries ℕ (PowerSeries k). The coefficient variable t
records the obstruction. Variables 0,1 form the first pair and the shift
renames each variable by adding two. See TowerCounterexample.md.
-/
abbrev A (R : Type*) := MvPowerSeries ℕ R

def stepEmb : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩

variable {R : Type*} [CommRing R]

def step : A R →ₐ[R] A R := rename stepEmb
def shift : A R →ₐ[R] A R := step.comp step

@[simp] lemma step_X (i : ℕ) : step (X i : A R) = X (i+1) := rename_X stepEmb i
@[simp] lemma step_C (r : R) : step (C r : A R) = C r := rename_C stepEmb r
@[simp] lemma shift_X (i : ℕ) : shift (X i : A R) = X (i+2) := by
  rw [shift,AlgHom.comp_apply,step_X,step_X]
@[simp] lemma shift_C (r : R) : shift (C r : A R) = C r := by
  rw [shift,AlgHom.comp_apply,step_C,step_C]

private def agree (n : ℕ) (a b : A R) :=
  ∀ d : ℕ →₀ ℕ, d.degree < n → coeff d a = coeff d b

private lemma stepAgree {a b : A R} {n : ℕ} (h : agree n a b) :
    agree n (step a) (step b) := by
  intro d hd
  unfold step
  by_cases he : d ∈ Set.range (Finsupp.mapDomain stepEmb)
  · obtain ⟨e,rfl⟩ := he
    rw [Finsupp.degree_mapDomain] at hd
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, coeff_embDomain_rename]
    exact h e hd
  rw [coeff_rename_eq_zero stepEmb _ he, coeff_rename_eq_zero stepEmb _ he]

private lemma more (f g : A R) (hf : constantCoeff f = 0) {a b : A R} {n : ℕ}
    (h : agree n a b) : agree (n+1) (f * shift a + g) (f * shift b + g) := by
  intro d hd
  rw [map_add,map_add,coeff_mul,coeff_mul]
  congr 1
  refine Finset.sum_congr rfl ?_
  rintro ⟨x,y⟩ hxy
  have he : x+y=d := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases hx : x = 0
  · simp [hx,coeff_zero_eq_constantCoeff,hf]
  have hx' : x.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff x).mp hx
  rw [← he,map_add] at hd
  exact congrArg (fun v => coeff x f * v) (stepAgree (stepAgree h) y (by omega))

/-- Solve a shifted functional equation by coefficientwise iteration. -/
theorem fixed (f g : A R) (hf : constantCoeff f = 0) :
    ∃ z : A R, z = f * shift z + g := by
  let v : ℕ → A R := Nat.rec 0 (fun _ w => f * shift w + g)
  have hs (n m : ℕ) (hn : n ≤ m) : agree n (v n) (v m) := by
    induction n generalizing m with
    | zero => exact fun d hd => (Nat.not_lt_zero _ hd).elim
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m => exact more f g hf (ih m (by omega))
  let z : A R := fun d => coeff d (v (d.degree+1))
  have hz (n : ℕ) : agree n z (v n) := fun d hd => hs (d.degree+1) n hd d (by omega)
  refine ⟨z,MvPowerSeries.ext fun d => ?_⟩
  exact (more f g hf (hz d.degree) d (by omega)).symm
end
section
variable {R : Type*} [CommRing R]

def peelIndices : ℕ ≃ Option ℕ where
  toFun
    | 0 => none
    | n+1 => some n
  invFun
    | none => 0
    | some n => n+1
  left_inv n := by cases n <;> rfl
  right_inv n := by cases n <;> rfl

def peel : A R ≃ₐ[R] PowerSeries (A R) :=
  (renameEquiv R peelIndices).trans (optionEquivLeft ℕ R)

lemma peel_eq (p : A R) : peel p = optionEquivLeft ℕ R (rename peelIndices p) := rfl

@[simp] lemma peel_X_zero : peel (X 0 : A R) = PowerSeries.X := by
  rw [peel_eq,rename_X]
  exact optionEquivLeft_X_none

@[simp] lemma peel_C (r : R) : peel (C r : A R) = PowerSeries.C (C r) := by
  rw [peel_eq,rename_C,optionEquivLeft_C]

lemma peel_step (p : A R) : peel (step p) = PowerSeries.C p := by
  let e : ℕ ↪ Option ℕ := ⟨some,Option.some_injective ℕ⟩
  rw [peel_eq,step,rename_rename]
  change optionEquivLeft ℕ R (rename e p) = _
  refine PowerSeries.ext fun n => MvPowerSeries.ext fun d => ?_
  rw [coeff_coeff_optionEquivLeft,PowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst n
    have he : Finsupp.optionElim 0 d = Finsupp.embDomain e d := by
      ext i
      cases i with
      | none => rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp [e])];simp
      | some i =>
        rw [Finsupp.optionElim_apply_some]
        change d i = (Finsupp.embDomain e d) (e i)
        simp
    rw [he,coeff_embDomain_rename, if_pos rfl]
  rw [if_neg hn,map_zero]
  apply coeff_rename_eq_zero
  rintro ⟨a,ha⟩
  rw [← Finsupp.embDomain_eq_mapDomain] at ha
  have hl := congrArg (fun v : Option ℕ →₀ ℕ => v none) ha
  rw [Finsupp.optionElim_apply_none] at hl
  rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp [e])] at hl
  exact hn hl.symm

def part (i j : ℕ) (p : A R) : A R :=
  PowerSeries.coeff j (peel (PowerSeries.coeff i (peel p)))

@[simp] lemma part_add (i j : ℕ) (p q : A R) :
    part i j (p+q) = part i j p + part i j q := by simp [part]

@[simp] lemma part_zero (i j : ℕ) : part i j (0 : A R) = 0 := by simp [part]

lemma part_shift (i j : ℕ) (v p : A R) :
    part i j (shift v * p) = v * part i j p := by
  simp [part,shift,peel_step,PowerSeries.coeff_C_mul]

lemma part_X (i j n : ℕ) (p : A R) : part i j (X 0 ^ n * p) =
    if n ≤ i then part (i-n) j p else 0 := by
  simp only [part, map_mul, map_pow, peel_X_zero,PowerSeries.coeff_X_pow_mul']
  split <;> simp

lemma part_Y (i j n : ℕ) (p : A R) : part i j (X 1 ^ n * p) =
    if n ≤ j then part i (j-n) p else 0 := by
  have h : peel (X 1 : A R) = PowerSeries.C (X 0) := by
    simpa only [step_X] using peel_step (X 0 : A R)
  unfold part
  rw [map_mul,map_pow,h,←map_pow,PowerSeries.coeff_C_mul]
  simp only [map_mul,map_pow,peel_X_zero,PowerSeries.coeff_X_pow_mul']

lemma part_C (i j : ℕ) (r : R) (p : A R) :
    part i j (C r * p) = C r * part i j p := by
  rw [← shift_C (R := R) r,part_shift,shift_C]

@[simp] lemma part_one (i j : ℕ) :
    part i j (1 : A R) = if i = 0 ∧ j = 0 then 1 else 0 := by
  by_cases h : i = 0 <;> simp [part,PowerSeries.coeff_one,h]

lemma erasePeel (p : A R) :
    constantCoeff (PowerSeries.coeff 0 (peel p)) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff,peel_eq,coeff_coeff_optionEquivLeft]
  simp [Finsupp.optionElim_zero,coeff_zero_eq_constantCoeff]

lemma erasePart (p : A R) : constantCoeff (part 0 0 p) = constantCoeff p := by
  rw [part,erasePeel,erasePeel]
end
section
variable {R : Type*} [CommRing R]

/-- A homogeneous cubic in the first pair, with shifted coefficients. -/
def form (a b c d : A R) :=
  X 0 ^ 0 * (X 1 ^ 3 * shift a) + X 0 ^ 1 * (X 1 ^ 2 * shift b) +
  X 0 ^ 2 * (X 1 ^ 1 * shift c) + X 0 ^ 3 * (X 1 ^ 0 * shift d)

/-- The fixed point encodes its own four-entry row on the next pair. -/
def Ready (t : R) (g : A R) : Prop :=
  g = form (X 0 ^ 3 * g) (C t * X 1 * g) (X 0 ^ 4) (X 1 ^ 4)

theorem existsReady (t : R) : ∃ g, Ready t g := by
  let f : A R := X 1 ^ 3 * X 2 ^ 3 + X 0 * X 1 ^ 2 * C t * X 3
  let w : A R := X 0 ^ 2 * X 1 * X 2 ^ 4 + X 0 ^ 3 * X 3 ^ 4
  obtain ⟨g,hg⟩ := fixed f w (by simp [f])
  refine ⟨g,hg.trans ?_⟩
  simp only [form,f,w,map_mul,map_pow,shift_X,shift_C]
  ring

lemma read (a b c d p : A R) :
    part 3 3 (form a b c d * p) =
      a * part 3 0 p + b * part 2 1 p + c * part 1 2 p + d * part 0 3 p := by
  simp only [form,add_mul,part_add,mul_assoc,part_X,part_Y,part_shift]
  norm_num

lemma readSecond (a b c d : A R) : part 2 1 (form a b c d) = c := by
  have h : ∀ u : A R, part 0 0 (shift u) = u := by
    intro u
    simpa using part_shift 0 0 u 1
  simp only [form,part_add,part_X,part_Y]
  norm_num [h]

def admissible (t : R) (g a : A R) : Prop :=
  ∃ b c d : A R, X 0^3 * g * a + C t * X 1 * g * b + X 0^4*c + X 1^4*d = 0

lemma extract {t : R} {g a b c d : A R} (hg : Ready t g)
    (h : X 0^3 * g * a + C t * X 1 * g * b + X 0^4*c + X 1^4*d = 0) :
    X 0^3 * g * part 0 0 a +
      C t * (C t * X 1 * g * part 2 0 b + X 0^4 * part 1 1 b + X 1^4 * part 0 2 b) = 0 := by
  have eq : g * (X 0^3 * a + C t * (X 1^1 * b)) + X 0^4 * c + X 1^4 * d = 0 := by
    convert h using 1
    ring
  rw [show g = _ from hg] at eq
  have e := congrArg (part 3 3) eq
  simp only [part_add,read,part_C,part_X,part_Y,part_zero] at e
  norm_num at e
  convert e using 1
  ring
end
section
variable {k : Type*} [Field k]

abbrev V (k : Type*) := A (PowerSeries k)
abbrev tau (k : Type*) [Field k] : PowerSeries k := PowerSeries.X

/-- The ideal (t) is the kernel of coefficientwise reduction. -/
lemma divisor (a : V k) :
    C (tau k) ∣ a ↔ MvPowerSeries.map PowerSeries.constantCoeff a = (0 : A k) := by
  constructor
  · rintro ⟨p,rfl⟩
    simp [tau]
  intro h
  have he (d : ℕ →₀ ℕ) : tau k ∣ coeff d a := by
    rw [tau, PowerSeries.X_dvd_iff,← MvPowerSeries.coeff_map]
    rw [h,map_zero]
  choose p hp using he
  refine ⟨(fun d => p d : V k), MvPowerSeries.ext fun d => ?_⟩
  exact (hp d).trans (coeff_C_mul d (fun i => p i : V k) (tau k)).symm

lemma var_ne (K : Type*) [Field K] (i : ℕ) : (X i : A K) ≠ 0 := by
  intro h
  have he := congrArg (coeff (Finsupp.single i 1)) h
  simp [coeff_X] at he

lemma nonzeroMod {g : V k} (hg : Ready (tau k) g) :
    MvPowerSeries.map PowerSeries.constantCoeff (X 0 ^ 3 * g) ≠ (0 : A k) := by
  have hm : MvPowerSeries.map PowerSeries.constantCoeff g ≠ (0 : A k) := by
    intro he
    obtain ⟨b,hb⟩ := (divisor g).mpr he
    have h : part 2 1 g = X 0 ^ 4 := by
      rw [show g = _ from hg,readSecond]
    rw [hb,part_C] at h
    have e := (divisor (X 0 ^ 4 : V k)).mp ⟨_,h.symm⟩
    rw [map_pow, MvPowerSeries.map_X] at e
    exact pow_ne_zero _ (var_ne k 0) e
  rw [map_mul,map_pow,MvPowerSeries.map_X]
  exact mul_ne_zero (pow_ne_zero _ (var_ne k 0)) hm

/-- The next first component is obtained by deleting the first pair and
dividing by t. -/
lemma descend {g a : V k} (hg : Ready (tau k) g) (ha : admissible (tau k) g a) :
    ∃ a' : V k, admissible (tau k) g a' ∧ constantCoeff a = tau k * constantCoeff a' := by
  obtain ⟨b,c,d,h⟩ := ha
  have he := extract hg h
  have he' := congrArg (MvPowerSeries.map PowerSeries.constantCoeff) he
  rw [map_add, map_mul, map_mul _ (C (tau k)), MvPowerSeries.map_C] at he'
  simp only [tau,PowerSeries.constantCoeff_X,map_zero,zero_mul,add_zero] at he'
  obtain ⟨a',ha'⟩ := (divisor (part 0 0 a)).mpr
    ((mul_eq_zero.mp he').resolve_left (nonzeroMod hg))
  refine ⟨a',⟨part 2 0 b,part 1 1 b,part 0 2 b,?_⟩,?_⟩
  · rw [ha', mul_left_comm _ (C (tau k)), ← mul_add] at he
    have hn : (C (tau k) : V k) ≠ 0 := by
      intro h0
      have eq := congrArg constantCoeff h0
      rw [constantCoeff_C,map_zero] at eq
      exact PowerSeries.X_ne_zero eq
    have e := (mul_eq_zero.mp he).resolve_left hn
    simpa only [add_assoc] using e
  · rw [← erasePart a,ha',map_mul,constantCoeff_C]

theorem vanishes {g a : V k} (hg : Ready (tau k) g) (ha : admissible (tau k) g a) :
    constantCoeff a = 0 := by
  have h (n : ℕ) (z : V k) (hz : admissible (tau k) g z) :
      (tau k)^n ∣ constantCoeff z := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      obtain ⟨w,hw,e⟩ := descend hg hz
      rw [e,pow_succ']
      exact mul_dvd_mul_left _ (ih w hw)
  apply PowerSeries.ext
  intro i
  rw [map_zero]
  exact PowerSeries.X_pow_dvd_iff.mp (h (i+1) a ha) i (by omega)
end
section
variable {R : Type*} [CommRing R]

lemma product (x y a b c d u v w z : R) (e : a*u + b*v + c*w + d*z = 0) :
    ∃ p q : R,
      (x^0*(y^3*a)+x^1*(y^2*b)+x^2*(y^1*c)+x^3*(y^0*d)) *
        (x^3*u + y*(x^2*v+x*y*w+y^2*z)) + x^4*p + y^4*q = 0 := by
  refine ⟨-(b*u*y^2+c*u*x*y+c*v*y^2+d*u*x^2+d*v*x*y+d*w*y^2),
    -(a*v*x^2+a*w*x*y+a*z*y^2+b*w*x^2+b*z*x*y+c*z*x^2), ?_⟩
  linear_combination x^3*y^3*e

lemma ascend {t : R} {g a : A R} (hg : Ready t g) (ha : admissible t g a) :
    admissible t g (C t * shift a) := by
  obtain ⟨b,c,d,h⟩ := ha
  have he := congrArg shift h
  simp only [map_add,map_mul _ _ a,map_mul _ _ b,map_mul _ _ c,map_mul _ _ d,map_zero] at he
  obtain ⟨p,q,hq⟩ := product (X 0) (X 1) _ _ _ _ _ _ _ _ he
  unfold Ready form at hg
  rw [← hg] at hq
  refine ⟨X 0^2 * shift b + X 0 * X 1 * shift c + X 1^2 * shift d,C t * p,C t * q,?_⟩
  linear_combination C t * hq

theorem witnesses {t : R} {g : A R} (hg : Ready t g) (n : ℕ) :
    admissible t g (C (t^(n+1)) * X (2*n+1)) := by
  induction n with
  | zero =>
    refine ⟨-(X 0 ^ 3),0,0,?_⟩
    simp only [Nat.mul_zero, Nat.zero_add, pow_one]
    ring
  | succ n ih =>
    have he : 2*(n+1)+1=2*n+1+2 := by omega
    have h := ascend hg ih
    rw [map_mul shift,shift_C,shift_X,←mul_assoc,←map_mul,←pow_succ',←he] at h
    exact h
end
section
variable {R : Type*} [CommRing R]

def linearPart (a : A R) (n : ℕ) : R :=
  constantCoeff (pderiv R (2*n+1) a)

lemma linearPart_mul (a b : A R) (hb : constantCoeff b = 0) :
    linearPart (a*b) = constantCoeff a • linearPart b := by
  ext i
  simp [linearPart,Derivation.leibniz,smul_eq_mul,hb]

lemma linearPart_X (t : R) (n i : ℕ) :
    linearPart (C (t^(n+1)) * X (2*n+1)) i =
      if n = i then t^(n+1) else 0 := by
  rw [linearPart_mul _ _ (constantCoeff_X _)]
  by_cases h : n = i
  · subst n
    simp [linearPart,pderiv_X_self]
  have he : 2*n+1 ≠ 2*i+1 := by omega
  simp [linearPart,pderiv_X_of_ne he,h]

/-- No finitely generated ideal vanishing on the axis contains all the witnesses. -/
theorem infinitelyMany [IsDomain R] {t : R} (ht : t ≠ 0)
    (I : Ideal (A R)) (hi : ∀ a ∈ I, constantCoeff a = 0)
    (hs : ∀ n : ℕ, C (t^(n+1)) * X (2*n+1) ∈ I) : ¬ I.FG := by
  intro h
  obtain ⟨s,hf,he⟩ := Submodule.fg_def.mp h
  let W := Submodule.span R (linearPart '' s)
  have : Module.Finite R W := Module.Finite.iff_fg.mpr (Submodule.fg_span (hf.image _))
  have incl (a : A R) (ha : a ∈ I) : linearPart a ∈ W := by
    rw [← he] at ha
    refine Submodule.span_induction (p := fun z _ => linearPart z ∈ W)
      (fun z hz => Submodule.subset_span ⟨z,hz,rfl⟩) ?_ ?_ ?_ ha
    · convert W.zero_mem using 1
      ext i
      simp [linearPart]
    · intro x y _ _ hx hy
      convert W.add_mem hx hy using 1
      ext i
      simp [linearPart]
    · intro a z hz hz'
      rw [smul_eq_mul,linearPart_mul a z (hi z (he ▸ hz))]
      exact W.smul_mem _ hz'
  let f : ℕ → W := fun n => ⟨_,incl _ (hs n)⟩
  have hli : LinearIndependent R f := by
    rw [linearIndependent_iff']
    intro u g hg i hi'
    have hv := congrArg (fun w : W => w.val i) hg
    change (∑ j ∈ u, g j • f j).val i = 0 at hv
    rw [Submodule.coe_sum,Finset.sum_apply] at hv
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,f,linearPart_X,smul_eq_mul] at hv
    simpa [Finset.sum_ite_eq',hi',ht] using hv
  have : Finite ℕ := hli.finite
  exact not_finite ℕ
end
section
variable {k : Type*} [Field k]

def row (g : V k) : (Fin 4 → V k) →ₗ[V k] V k where
  toFun z := X 0^3 * g * z 0 + C (tau k) * X 1 * g * z 1 + X 0^4*z 2 + X 1^4*z 3
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

lemma first (g a : V k) :
    a ∈ (row g).ker.map (LinearMap.proj 0) ↔ admissible (tau k) g a := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x 1,x 2,x 3,LinearMap.mem_ker.mp hx⟩
  rintro ⟨b,c,d,e⟩
  exact ⟨![a,b,c,d],LinearMap.mem_ker.mpr e,rfl⟩

/-- The kernel of this one row of length four is not finitely generated. -/
theorem kernelNotFG {g : V k} (hg : Ready (tau k) g) : ¬ (row g).ker.FG := by
  intro h
  refine infinitelyMany (t := tau k) PowerSeries.X_ne_zero
    ((row g).ker.map (LinearMap.proj 0))
    (fun a ha => vanishes hg ((first g a).mp ha))
    (fun n => (first g _).mpr (witnesses hg n)) (h.map _)

theorem obstruction (k : Type*) [Field k] :
    ∃ f : (Fin 4 → V k) →ₗ[V k] V k, ¬ f.ker.FG := by
  obtain ⟨g,hg⟩ := existsReady (tau k)
  exact ⟨row g,kernelNotFG hg⟩

theorem idealFromKernel {B : Type*} [CommRing B] (f : (Fin 4 → B) →ₗ[B] B)
    (hf : ¬ f.ker.FG) :
    ∃ I : Ideal B, I.FG ∧ ¬ Module.FinitePresentation B I := by
  refine ⟨f.range,?_,fun h => hf ?_⟩
  · exact Module.Finite.iff_fg.mp (by infer_instance)
  · have hk := Module.FinitePresentation.fg_ker f.rangeRestrict f.surjective_rangeRestrict
    have he : f.rangeRestrict.ker = f.ker := by
      ext x
      rw [LinearMap.mem_ker,LinearMap.mem_ker,Subtype.ext_iff]
      rfl
    rwa [he] at hk

theorem noncoherentIterated (k : Type*) [Field k] :
    ∃ I : Ideal (V k), I.FG ∧ ¬ Module.FinitePresentation (V k) I := by
  obtain ⟨f,hf⟩ := obstruction k
  exact idealFromKernel f hf
end
section
variable {R : Type*} [CommRing R]

def switch (p : A (PowerSeries R)) : PowerSeries (A R) :=
  PowerSeries.mk fun i d => PowerSeries.coeff i (coeff d p)

def unswitch (p : PowerSeries (A R)) : A (PowerSeries R) :=
  fun d => PowerSeries.mk fun i => coeff d (PowerSeries.coeff i p)

lemma switch_spec (p : A (PowerSeries R)) (d : ℕ →₀ ℕ) (i : ℕ) :
    coeff d (PowerSeries.coeff i (switch p)) = PowerSeries.coeff i (coeff d p) := by
  exact congrArg (coeff d) (PowerSeries.coeff_mk (R := A R) i
    (fun n u => PowerSeries.coeff n (coeff u p)))

lemma unswitch_spec (p : PowerSeries (A R)) (d : ℕ →₀ ℕ) (i : ℕ) :
    PowerSeries.coeff i (coeff d (unswitch p)) = coeff d (PowerSeries.coeff i p) := by
  rw [coeff_apply,unswitch,PowerSeries.coeff_mk]

/-- Moving the coefficient variable out gives the ordinary ring on ℕ. -/
def switchEquiv : A (PowerSeries R) ≃+* PowerSeries (A R) where
  toFun := switch
  invFun := unswitch
  left_inv p := by
    refine MvPowerSeries.ext fun d => PowerSeries.ext fun i => ?_
    rw [unswitch_spec,switch_spec]
  right_inv p := by
    refine PowerSeries.ext fun i => MvPowerSeries.ext fun d => ?_
    rw [switch_spec,unswitch_spec]
  map_add' p q := by
    refine PowerSeries.ext fun i => MvPowerSeries.ext fun d => ?_
    simp only [switch_spec,map_add]
  map_mul' p q := by
    refine PowerSeries.ext fun i => MvPowerSeries.ext fun d => ?_
    rw [switch_spec,coeff_mul, PowerSeries.coeff_mul i (switch p) (switch q)]
    simp only [map_sum,PowerSeries.coeff_mul,coeff_mul,switch_spec]
    exact Finset.sum_comm

def toOrdinary : A (PowerSeries R) ≃+* A R :=
  switchEquiv.trans peel.symm.toRingEquiv
end
section
theorem transport {B D : Type*} [CommRing B] [CommRing D]
    (e : B ≃+* D) (f : (Fin 4 → B) →ₗ[B] B) (hf : ¬ f.ker.FG) :
    ∃ g : (Fin 4 → D) →ₗ[D] D, ¬ g.ker.FG := by
  let p : (Fin 4 → D) →ₛₗ[e.symm.toRingHom] (Fin 4 → B) :=
    { toFun := fun x i => e.symm (x i)
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro a x; ext i; simp }
  let g : (Fin 4 → D) →ₗ[D] D :=
    { toFun := fun x => e (f (p x))
      map_add' := by intro x y; rw [p.map_add,map_add,map_add]
      map_smul' := by intro a x; rw [p.map_smulₛₗ, f.map_smul]; simp }
  refine ⟨g,fun h => hf ?_⟩
  have hsurj : Function.Surjective p := fun x => ⟨fun i => e (x i),
    funext fun i => e.symm_apply_apply _⟩
  have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  have he : g.ker.map p = f.ker := by
    ext x
    simp only [Submodule.mem_map,LinearMap.mem_ker]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact e.injective (hy.trans (map_zero e).symm)
    · intro hx
      obtain ⟨y,rfl⟩ := hsurj x
      refine ⟨y,?_,rfl⟩
      change e (f (p y)) = 0
      rw [hx,map_zero]
  rw [← he]
  exact h.map p

theorem fourTerms (k : Type*) [Field k] :
    ∃ f : (Fin 4 → MvPowerSeries ℕ k) →ₗ[MvPowerSeries ℕ k] MvPowerSeries ℕ k,
      ¬ f.ker.FG := by
  obtain ⟨f,h⟩ := obstruction k
  exact transport toOrdinary f h

/-- The full formal power series ring in countably many variables over
any field has a finitely generated ideal which is not finitely presented. -/
theorem noncoherent (k : Type*) [Field k] :
    ∃ I : Ideal (MvPowerSeries ℕ k), I.FG ∧ ¬ Module.FinitePresentation (MvPowerSeries ℕ k) I := by
  obtain ⟨f,hf⟩ := fourTerms k
  exact idealFromKernel f hf
end

end RowFour
end

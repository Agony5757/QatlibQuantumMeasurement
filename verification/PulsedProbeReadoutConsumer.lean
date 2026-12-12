import QatlibQuantumMeasurement.Papers.DarkPulsed19.PulsedProbeReadout

open QatlibQuantumMeasurement.Papers.DarkPulsed19
open scoped Matrix

private example (A B ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (probeY * reducedProbe (pulse0 A B 1) (pulse1 A B 1) ρ).trace =
      ((((B * A)ᴴ * (A * B) - (A * B)ᴴ * (B * A)) * ρ).trace) /
        (2 * Complex.I) := by
  simpa only [pulse0, pulse1, pow_one] using trace_probeY (pulse0 A B 1) (pulse1 A B 1) ρ

private example (A B ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρᴴ = ρ) :
    (probeY * reducedProbe (pulse0 A B 1) (pulse1 A B 1) ρ).trace =
      (↑(((B * A)ᴴ * (A * B) * ρ).trace.im) : ℂ) := by
  simpa only [pulse0, pulse1, pow_one] using (probe_components (pulse0 A B 1) (pulse1 A B 1) ρ hρ).2
